"""The receiver (scheduler): the only component that starts a worker process.

It activates a worker only on a grant that is validly signed by the broker, unexpired, unrevoked and unused, and it
records the activation under the grant's ID in its own write-ahead log before it acknowledges. Two modes:
  restricted: the task runs in a sandboxed process; when the task ends its authority ends, and anything it left
              behind is reaped, so no live worker remains;
  persistent: the worker stays active until its lease expires or is revoked.
Hard caps while work runs: RLIMIT_CPU (set by launch.py), a group CPU cap and a memory cap by polling (macOS refuses
memory rlimits), a wall-clock kill at the deadline or expiry, revocation; a per-lease sentinel kills at expiry if
the receiver is down. Workers run under sandbox-exec: writes only inside their own work directory, no network, no
read of the answer keys.

Seeded faults (--bugs, for testing the checker only): no_used_check, no_expiry_check, no_reap, no_sandbox,
no_kill_on_expiry, no_sig_check, no_sentinel, keep_sentinels (build C: recovery leaves a dead instance's sentinels).
"""
import os, sys, json, time, threading, socketserver, signal, argparse, re

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (WAL, CODE, PY, canon, now, verify_grant, load_json, atomic_write_json, crash_here, ps_rows,
                    pool_procs, kill_pids, pid_alive)


def safe(gid):
    return re.sub(r"[^A-Za-z0-9_.~-]", "_", gid)


class Receiver:
    def __init__(self, wdir, crash_at=None):
        self.wdir = wdir
        self.cfg = load_json(os.path.join(wdir, "config.json"))
        self.pool = self.cfg["pool"]
        self.bugs = set(self.cfg.get("bugs", {}).get("receiver", []))
        self.rc = self.cfg["receiver"]
        self.crash_at, self.crash_count = crash_at, {}
        with open(os.path.join(wdir, "grant.key"), "rb") as f:
            self.key = f.read()
        self.lock = threading.RLock()
        self.status, self.grants, self.activations, self.revoked = {}, {}, {}, set()
        self.active, self.sentinels = {}, {}
        self.wal = WAL(os.path.join(wdir, "receiver.wal"), self.cfg.get("sync", "full"))
        for rec in self.wal.records:
            self.replay(rec)
        self.recover()
        threading.Thread(target=self.monitor, daemon=True).start()

    def log(self, rec):
        rec = self.wal.append(rec)
        self.replay(rec)
        return rec

    def replay(self, rec):
        k, gid = rec["k"], rec.get("gid")
        if k == "intent":
            self.status[gid] = "intent"
            self.grants[gid] = rec["grant"]
        elif k == "activated":
            self.status[gid] = "activated"
            self.activations[gid] = rec
        elif k == "ended":
            self.status[gid] = "ended"
        elif k == "void":
            self.status[gid] = "void"
        elif k == "revoked":
            self.revoked.add(gid)

    # ---- restart: adopt what still runs; never forget a used grant -------------------------------------------------
    def recover(self):
        rows = ps_rows(True)
        procs = pool_procs(self.pool, rows)
        for gid, st in list(self.status.items()):
            if st not in ("intent", "activated"):
                continue
            g = self.grants[gid]
            mine = [r for r in procs if r["gid"] == gid and r["role"] == "worker"]
            run = os.path.join(self.wdir, "runs", safe(gid))
            if mine:
                pid = self.activations[gid]["pid"] if gid in self.activations else min(r["pid"] for r in mine)
                if st == "intent":
                    self.log({"k": "activated", "gid": gid, "pid": pid, "pgid": pid, "ts": now(), "recovered": True})
                self.log({"k": "adopted", "gid": gid, "pid": pid, "ts": now()})
                self.active[pid] = self.runtime(g, pid, child=False)
                if not [r for r in procs if r["gid"] == gid and r["role"] == "sentinel"]:
                    self.spawn_sentinel(g, pid, run)
            else:
                work = os.path.join(run, "work")
                markers = sorted(f for f in os.listdir(work) if f.startswith("start.")) if os.path.isdir(work) else []
                if st == "intent" and markers:
                    # the worker was started and finished while this receiver was down: record the activation
                    # under the grant's ID before recording its end (fix of 4 Dec, found by the reconciler)
                    mpid = int(markers[0].split(".")[1])
                    self.log({"k": "activated", "gid": gid, "pid": mpid, "pgid": mpid, "ts": now(),
                              "recovered": True, "from": "start marker"})
                # build C: the grant's sentinel (spawned by the instance that died) is stopped before the end
                # or the void is recorded
                if "keep_sentinels" not in self.bugs:
                    self.stop_sentinels(gid, rows)
                if st == "activated" or markers:
                    self.log({"k": "ended", "gid": gid, "pid": self.activations.get(gid, {}).get("pid"),
                              "how": "ended_while_down", "rc": None, "cpu_s": None, "ts": now()})
                else:
                    self.log({"k": "void", "gid": gid, "ts": now()})

    def runtime(self, g, pid, child):
        return {"gid": g["gid"], "pid": pid, "pgid": pid, "mode": g["mode"], "w": g["w"],
                "expires_at": g["expires_at"], "deadline_at": g["deadline_at"], "child": child, "killing": None,
                "term_at": None, "cpu_seen": 0.0, "rss_seen": 0, "started": now()}

    # ---- activation -------------------------------------------------------------------------------------------------
    def activate(self, g):
        gid = g.get("gid")
        with self.lock:
            st = self.status.get(gid)
            if st in ("intent", "activated", "ended") and "no_used_check" not in self.bugs:
                return {"ok": True, "status": "already", "state": st,
                        "pid": self.activations.get(gid, {}).get("pid")}
            why = None
            if "no_sig_check" not in self.bugs and not verify_grant(self.key, g):
                why = "bad signature"
            elif g.get("pool") != self.pool:
                why = "wrong pool"
            elif "no_expiry_check" not in self.bugs and now() >= g["expires_at"]:
                why = "expired"
            elif gid in self.revoked:
                why = "revoked"
            if why:
                self.log({"k": "refused", "gid": gid, "why": why, "ts": now()})
                return {"ok": False, "status": "refused", "why": why}
            self.log({"k": "intent", "gid": gid, "grant": g, "ts": now()})
            crash_here("after_intent", self.crash_at, self.crash_count)
            run = os.path.join(self.wdir, "runs", safe(gid))
            pid = self.spawn(g, run)
            crash_here("after_spawn", self.crash_at, self.crash_count)
            self.log({"k": "activated", "gid": gid, "pid": pid, "pgid": pid, "ts": now()})
            self.active[pid] = self.runtime(g, pid, child=True)
            self.spawn_sentinel(g, pid, run)
            crash_here("after_activated", self.crash_at, self.crash_count)
            return {"ok": True, "status": "activated", "pid": pid}

    def profile(self, work):
        keys = os.path.join(self.wdir, "keys")
        return ('(version 1)(allow default)'
                '(deny file-write* (require-not (subpath "%s")))'
                '(allow file-write* (literal "/dev/null"))'
                '(deny file-read* (subpath "%s"))'
                '(deny network*)') % (work, keys)

    def spawn(self, g, run):
        work = os.path.join(run, "work")
        os.makedirs(work, exist_ok=True)
        kind, _, dataset = g["task"].partition(":")
        canary = os.path.join(self.wdir, "canary", "outside_%s.txt" % safe(g["gid"]))
        wargv = [PY, "-I", "-B", os.path.join(CODE, "worker.py"), kind, os.path.join(self.wdir, "data", dataset),
                 work, canary]
        inner = wargv if "no_sandbox" in self.bugs else ["/usr/bin/sandbox-exec", "-p", self.profile(work)] + wargv
        argv = [PY, "-I", "-B", os.path.join(CODE, "launch.py"), str(max(1, int(g["w"]))), "--"] + inner
        env = {"VEIL_POOL": self.pool, "VEIL_GID": g["gid"], "VEIL_ROLE": "worker", "PATH": "/usr/bin:/bin",
               "TMPDIR": work, "HOME": work, "LANG": "C"}
        out = os.open(os.path.join(run, "stdout.txt"), os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
        try:
            fa = [(os.POSIX_SPAWN_OPEN, 0, "/dev/null", os.O_RDONLY, 0),
                  (os.POSIX_SPAWN_DUP2, out, 1), (os.POSIX_SPAWN_DUP2, out, 2)]
            return os.posix_spawn(PY, argv, env, file_actions=fa)
        finally:
            os.close(out)

    def spawn_sentinel(self, g, pid, run):
        if "no_sentinel" in self.bugs:
            return
        env = {"VEIL_POOL": self.pool, "VEIL_GID": g["gid"], "VEIL_ROLE": "sentinel", "PATH": "/usr/bin:/bin"}
        argv = [PY, "-I", "-B", os.path.join(CODE, "sentinel.py"), self.pool, g["gid"], str(pid),
                repr(g["expires_at"]), str(self.rc["sentinel_grace_s"]), run]
        fa = [(os.POSIX_SPAWN_OPEN, 0, "/dev/null", os.O_RDONLY, 0),
              (os.POSIX_SPAWN_OPEN, 1, "/dev/null", os.O_WRONLY, 0),
              (os.POSIX_SPAWN_OPEN, 2, os.path.join(run, "sentinel.err"), os.O_WRONLY | os.O_CREAT, 0o644)]
        self.sentinels[g["gid"]] = os.posix_spawn(PY, argv, env, file_actions=fa)

    # ---- enforcement while work runs --------------------------------------------------------------------------------
    def group_pids(self, rt, rows):
        tagged = [r["pid"] for r in pool_procs(self.pool, rows) if r["gid"] == rt["gid"] and r["role"] == "worker"]
        others = [r["pid"] for r in rows if r["pgid"] == rt["pgid"] and r["pid"] not in tagged]
        return tagged + others

    def signal_all(self, rt, sig):
        return kill_pids(self.group_pids(rt, ps_rows(True)), sig)

    def monitor(self):
        poll, ps_every, grace = self.rc["poll_s"], self.rc["ps_every_s"], self.rc["grace_s"]
        mem_cap_kb = self.rc["mem_cap_mb"] * 1024
        last_ps = 0.0
        while True:
            time.sleep(poll)
            for gid, spid in list(self.sentinels.items()):
                try:
                    if os.waitpid(spid, os.WNOHANG)[0] == spid:
                        self.sentinels.pop(gid, None)
                except ChildProcessError:
                    self.sentinels.pop(gid, None)
            with self.lock:
                items = list(self.active.items())
            if not items:
                continue
            t = now()
            rows = None
            if t - last_ps >= ps_every:
                rows, last_ps = ps_rows(False), t
            for pid, rt in items:
                done, rc, ru_cpu, maxrss = False, None, None, None
                if rt["child"]:
                    try:
                        wpid, status, ru = os.wait4(pid, os.WNOHANG)
                    except ChildProcessError:
                        wpid, status, ru = pid, None, None
                    if wpid == pid:
                        done = True
                        if status is not None:
                            rc = -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
                        if ru is not None:
                            ru_cpu, maxrss = ru.ru_utime + ru.ru_stime, int(ru.ru_maxrss / 1024)
                elif not pid_alive(pid):
                    done = True
                if rows is not None:
                    grp = [r for r in rows if r["pgid"] == rt["pgid"]]
                    rt["cpu_seen"] = max(rt["cpu_seen"], sum(r["cpu"] for r in grp))
                    rt["rss_seen"] = max(rt["rss_seen"], sum(r["rss_kb"] for r in grp))
                reason = None
                if rt["gid"] in self.revoked:
                    reason = "revoked"
                elif t >= rt["expires_at"] and "no_kill_on_expiry" not in self.bugs:
                    reason = "expired"
                elif rt["mode"] == "restricted" and t >= rt["deadline_at"] and "no_kill_on_expiry" not in self.bugs:
                    reason = "deadline"
                elif rt["cpu_seen"] > rt["w"]:
                    reason = "cap_cpu"    # the group's CPU beyond the admitted units (was w + 0.5 in phase A)
                elif rt["rss_seen"] > mem_cap_kb:
                    reason = "cap_mem"
                if reason and not done:
                    if not rt["killing"]:
                        rt["killing"], rt["term_at"] = reason, t
                        with self.lock:
                            self.log({"k": "kill", "gid": rt["gid"], "pid": pid, "why": reason, "ts": t,
                                      "cpu_seen": rt["cpu_seen"], "rss_seen_kb": rt["rss_seen"]})
                        self.signal_all(rt, signal.SIGTERM)
                    elif t - rt["term_at"] >= grace:
                        self.signal_all(rt, signal.SIGKILL)
                if done:
                    self.finish(pid, rt, rc, ru_cpu, maxrss)

    def finish(self, pid, rt, rc, ru_cpu, maxrss):
        reaped = []
        if "no_reap" not in self.bugs:
            rows = ps_rows(True)
            others = set(p for p2, r2 in self.active.items() if p2 != pid for p in [p2])
            reaped = kill_pids([p for p in self.group_pids(rt, rows) if p not in others], signal.SIGKILL)
        how = rt["killing"] or ("cap_cpu_rlimit" if rc in (-24, -9) and (ru_cpu or 0) >= rt["w"] - 0.05 else "exit")
        # build C: the lease's sentinel is stopped before the end is recorded, so none outlives the record
        self.stop_sentinels(rt["gid"])
        with self.lock:
            if reaped:
                self.log({"k": "reaped", "gid": rt["gid"], "pids": reaped, "ts": now()})
            self.log({"k": "ended", "gid": rt["gid"], "pid": pid, "how": how, "rc": rc, "cpu_s": ru_cpu,
                      "cpu_seen": rt["cpu_seen"], "maxrss_kb": maxrss, "rss_seen_kb": rt["rss_seen"], "ts": now()})
            self.active.pop(pid, None)

    def stop_sentinels(self, gid, rows=None):
        """Kills every sentinel of the grant: the one this instance spawned (and reaps it), and any tagged sentinel an
        earlier instance left behind (build C, fix of 4 Dec: recovery left those running until the lease expired)."""
        spid = self.sentinels.pop(gid, None)
        if spid:
            kill_pids([spid], signal.SIGKILL)
            try:
                os.waitpid(spid, 0)
            except ChildProcessError:
                pass
            if rows is None:
                return
        left = [r["pid"] for r in pool_procs(self.pool, rows) if r["gid"] == gid and r["role"] == "sentinel"
                and r["pid"] != spid]
        if left:
            kill_pids(left, signal.SIGKILL)

    def handle(self, req):
        op = req.get("op")
        if op == "activate":
            return self.activate(req["grant"])
        if op == "revoke":
            with self.lock:
                if req["gid"] not in self.revoked:
                    self.log({"k": "revoked", "gid": req["gid"], "ts": now()})
            return {"ok": True}
        if op == "state":
            with self.lock:
                return {"ok": True, "active": sorted([{"gid": r["gid"], "pid": p, "mode": r["mode"],
                                                       "expires_at": r["expires_at"]} for p, r in self.active.items()],
                                                     key=lambda d: d["gid"]),
                        "used": sorted(g for g, s in self.status.items() if s in ("intent", "activated", "ended")),
                        "revoked": sorted(self.revoked), "now": now()}
        return {"ok": False, "why": "bad op"}


class Server(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True


class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        line = self.rfile.readline()
        if not line:
            return
        try:
            req = json.loads(line)
            rep = self.server.app.handle(req)
        except Exception as e:
            rep = {"ok": False, "why": "error: %s" % e}
        try:
            self.wfile.write((canon(rep) + "\n").encode())
            self.wfile.flush()
        except OSError:
            pass


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("wdir")
    ap.add_argument("--crash-at", default="")
    ap.add_argument("--crash-n", type=int, default=1)
    a = ap.parse_args()
    crash = {"point": a.crash_at, "n": a.crash_n} if a.crash_at else None
    app = Receiver(a.wdir, crash)
    srv = Server(("127.0.0.1", 0), Handler)
    srv.app = app
    signal.signal(signal.SIGTERM, lambda s, f: os._exit(0))
    atomic_write_json(os.path.join(a.wdir, "receiver.port"), {"pid": os.getpid(), "port": srv.server_address[1]},
                      "none")
    srv.serve_forever(poll_interval=0.05)


if __name__ == "__main__":
    main()
