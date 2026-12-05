"""Shared helpers for the veil broker/receiver pilot (review of 4 December 2026).

Python 3.9 standard library only. Every server binds 127.0.0.1. Every log is a JSON-lines write-ahead log that is
flushed with F_FULLFSYNC (macOS's durable flush) before the record is acted on, unless a world's config says otherwise.
"""
import os, sys, json, time, hmac, hashlib, socket, fcntl, subprocess, signal

CODE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(CODE)
PY = sys.executable


def now():
    return time.time()


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def sha(b):
    if isinstance(b, str):
        b = b.encode()
    return hashlib.sha256(b).hexdigest()


def durable_sync(fd, mode):
    if mode == "full" and hasattr(fcntl, "F_FULLFSYNC"):
        fcntl.fcntl(fd, fcntl.F_FULLFSYNC)
    elif mode == "fsync":
        os.fsync(fd)


def read_wal(path, repair=False):
    """Return (records, torn). A final line without a newline or not valid JSON is a torn write: it is dropped and,
    with repair, cut from the file. A bad line before the last raises."""
    if not os.path.exists(path):
        return [], 0
    with open(path, "rb") as f:
        data = f.read()
    lines = data.split(b"\n")
    recs, torn, good_len = [], 0, 0
    for i, line in enumerate(lines):
        last = (i == len(lines) - 1)
        if last and line == b"":
            break
        try:
            if last:
                raise ValueError("no newline")
            recs.append(json.loads(line))
            good_len += len(line) + 1
        except ValueError:
            if last or all(l == b"" for l in lines[i + 1:]):
                torn += 1
                break
            raise RuntimeError("corrupt WAL line %d in %s" % (i, path))
    if torn and repair:
        with open(path, "r+b") as f:
            f.truncate(good_len)
            durable_sync(f.fileno(), "full")
    return recs, torn


def chain_hash(prev, rec):
    body = dict(rec)
    body.pop("h", None)
    return sha(prev + canon(body))[:16]


class WAL:
    """Append-only, hash-chained, durably flushed log."""

    def __init__(self, path, sync="full"):
        self.path, self.sync = path, sync
        self.records, self.torn = read_wal(path, repair=True)
        self.fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        self.prev = self.records[-1]["h"] if self.records else "0" * 16

    def append(self, rec):
        rec = dict(rec)
        rec["seq"] = len(self.records)
        rec["prev"] = self.prev
        rec["h"] = chain_hash(self.prev, rec)
        os.write(self.fd, (canon(rec) + "\n").encode())
        durable_sync(self.fd, self.sync)
        self.records.append(rec)
        self.prev = rec["h"]
        return rec


def verify_chain(recs):
    prev = "0" * 16
    for r in recs:
        if r.get("prev") != prev or chain_hash(prev, r) != r.get("h"):
            return False, r.get("seq")
        prev = r["h"]
    return True, None


def atomic_write_json(path, obj, sync="full"):
    tmp = path + ".tmp.%d" % os.getpid()
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, (json.dumps(obj, sort_keys=True, indent=1) + "\n").encode())
    durable_sync(fd, sync)
    os.close(fd)
    os.rename(tmp, path)


def load_json(path, default=None):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def append_jsonl(path, obj):
    with open(path, "a") as f:
        f.write(canon(obj) + "\n")


def read_jsonl(path):
    out = []
    if not os.path.exists(path):
        return out
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                try:
                    out.append(json.loads(line))
                except ValueError:
                    pass
    return out


# ---- grants -----------------------------------------------------------------------------------------------------

GRANT_FIELDS = ("gid", "rid", "pool", "p", "w", "round", "mode", "task", "issued_at", "expires_at", "deadline_at")


def sign_grant(key, g):
    body = {k: g[k] for k in GRANT_FIELDS}
    return hmac.new(key, canon(body).encode(), hashlib.sha256).hexdigest()


def verify_grant(key, g):
    try:
        return hmac.compare_digest(sign_grant(key, g), g.get("sig", ""))
    except (KeyError, TypeError):
        return False


# ---- localhost RPC: one JSON line in, one JSON line out --------------------------------------------------------

def call(port, obj, timeout=10.0):
    s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
    try:
        s.sendall((canon(obj) + "\n").encode())
        f = s.makefile("rb")
        line = f.readline()
        if not line:
            raise ConnectionError("no reply")
        return json.loads(line)
    finally:
        s.close()


def send_and_drop(port, obj, timeout=5.0):
    """Send a request and close the connection without reading the reply (an interrupted client)."""
    s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
    s.sendall((canon(obj) + "\n").encode())
    s.close()


def read_port(wdir, role):
    d = load_json(os.path.join(wdir, role + ".port"))
    return d


# ---- process census helpers ---------------------------------------------------------------------------------------

def parse_cputime(t):
    days = 0
    if "-" in t:
        d, t = t.split("-", 1)
        days = int(d)
    parts = t.split(":")
    sec = float(parts[-1])
    mult = 60
    for p in reversed(parts[:-1]):
        sec += int(p) * mult
        mult *= 60
    return days * 86400 + sec


def tags_of(cmd):
    out = {}
    for tok in cmd.split():
        if tok.startswith("VEIL_") and "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


def ps_rows(with_env=True):
    """Every process of the system as ps sees it (pid, ppid, pgid, cpu seconds, rss KB, command with environment)."""
    args = ["ps", "-axww" + ("E" if with_env else ""), "-o", "pid=,ppid=,pgid=,time=,rss=,command="]
    out = subprocess.run(args, capture_output=True, text=True).stdout
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 5)
        if len(parts) < 6:
            continue
        try:
            rows.append({"pid": int(parts[0]), "ppid": int(parts[1]), "pgid": int(parts[2]),
                         "cpu": parse_cputime(parts[3]), "rss_kb": int(parts[4]), "cmd": parts[5]})
        except ValueError:
            continue
    return rows


def pool_procs(pool, rows=None):
    rows = ps_rows(True) if rows is None else rows
    me = os.getpid()
    out = []
    for r in rows:
        if r["pid"] == me:
            continue
        t = tags_of(r["cmd"])
        if t.get("VEIL_POOL") == pool:
            r = dict(r)
            r["role"] = t.get("VEIL_ROLE", "?")
            r["gid"] = t.get("VEIL_GID")
            r.pop("cmd")
            out.append(r)
    return out


def kill_pids(pids, sig):
    done = []
    for pid in pids:
        try:
            os.kill(pid, sig)
            done.append(pid)
        except (ProcessLookupError, PermissionError):
            pass
    return done


def pid_alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def crash_here(point, crash_at, counter):
    """Seeded crash: SIGKILL this process at a named point (kill -9 of itself)."""
    if crash_at and crash_at.get("point") == point:
        counter[point] = counter.get(point, 0) + 1
        if counter[point] == crash_at.get("n", 1):
            os.kill(os.getpid(), signal.SIGKILL)
            time.sleep(10)
