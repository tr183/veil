"""One cross-host test: the broker and the client on m41, the receiver (and so every worker) on m42, reached only
through an SSH local forward bound to 127.0.0.1 on both ends. Same scenario each run: duplicate delivery across
hosts, a revocation pushed from m41's broker to m42's receiver, and a kill -9 of m42's receiver after activation and
before its acknowledgment, then a retry with the same ID. m42's logs and censuses are copied back and reconciled on
m41. Clock offset between the hosts is measured each run."""
import os, sys, json, time, socket, signal, subprocess, threading, tarfile, io

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT, now, call, load_json, atomic_write_json, append_jsonl, read_wal
import pilot
from pilot import World, grant_of, run_many

RHOST = "m42"
RROOT = "veil_pilot_2026-12-04"   # relative to m42's home


def ssh(cmd, timeout=60):
    return subprocess.run(["ssh", "-o", "BatchMode=yes", RHOST, cmd], capture_output=True, text=True, timeout=timeout)


class RemoteProc:
    def __init__(self, pid):
        self.pid = pid
        self.done = False

    def poll(self):
        if self.done:
            return 0
        r = ssh("kill -0 %d 2>/dev/null && echo alive || echo gone" % self.pid)
        if "gone" in r.stdout:
            self.done = True
            return 0
        return None

    def wait(self, timeout=None):
        end = now() + (timeout or 30)
        while self.poll() is None and now() < end:
            time.sleep(0.1)
        return 0


class XWorld(World):
    def __init__(self, *a, **k):
        World.__init__(self, *a, **k)
        self.rdir = os.path.join(RROOT, os.path.relpath(self.dir, ROOT))
        self.tunnel = None
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as tf:
            for name in ("config.json", "grant.key", "data", "keys"):
                tf.add(os.path.join(self.dir, name), arcname=name)
        subprocess.run(["ssh", "-o", "BatchMode=yes", RHOST,
                        "rm -rf ~/%s && mkdir -p ~/%s/runs ~/%s/canary ~/%s/census && tar xf - -C ~/%s" % (
                            (self.rdir,) * 5)], input=buf.getvalue(), check=True, timeout=60)

    def start(self, role, crash_at="", crash_n=1):
        if role != "receiver":
            return World.start(self, role, crash_at, crash_n)
        if self.tunnel:
            self.tunnel.kill(); self.tunnel.wait()
        args = (" --crash-at %s --crash-n %d" % (crash_at, crash_n)) if crash_at else ""
        cmd = ("cd ~/{r} && rm -f receiver.port && (VEIL_POOL={pool} VEIL_ROLE=receiver PATH=/usr/bin:/bin LANG=C "
               "nohup nice -n 10 /usr/bin/python3 -I -B ~/{root}/code/receiver.py ~/{r}{a} >> receiver.out 2>&1 &); "
               "for i in $(seq 200); do [ -f receiver.port ] && cat receiver.port && exit 0; sleep 0.05; done; exit 1"
               ).format(r=self.rdir, pool=self.pool, root=RROOT, a=args)
        out = ssh(cmd)
        d = json.loads(out.stdout)
        s = socket.socket(); s.bind(("127.0.0.1", 0)); lp = s.getsockname()[1]; s.close()
        self.tunnel = subprocess.Popen(["ssh", "-N", "-o", "BatchMode=yes", "-o", "ExitOnForwardFailure=yes", "-L",
                                        "127.0.0.1:%d:127.0.0.1:%d" % (lp, d["port"]), RHOST],
                                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        end = now() + 15
        while now() < end:
            try:
                r = call(lp, {"op": "state"}, timeout=2)
                if r.get("ok"):
                    break
            except OSError:
                time.sleep(0.05)
        atomic_write_json(os.path.join(self.dir, "receiver.port"), {"pid": d["pid"], "port": lp}, "none")
        self.procs["receiver"], self.ports["receiver"] = RemoteProc(d["pid"]), lp
        return d["pid"]

    def kill9(self, role):
        if role != "receiver":
            return World.kill9(self, role)
        ssh("kill -9 %d 2>/dev/null; true" % self.procs["receiver"].pid)
        self.procs["receiver"].wait()

    def census(self, label):
        World.census(self, "m41_" + label)
        ssh("cd ~/%s && nice -n 10 /usr/bin/python3 -I -B ~/%s/code/reconciler.py census ~/%s m42_%s" % (
            RROOT, RROOT, self.rdir, label))

    def offset(self):
        t0 = now(); r = call(self.ports["receiver"], {"op": "state"}); t1 = now()
        return r["now"] - (t0 + t1) / 2, t1 - t0

    def finish(self, outcome="", extra=None):
        st = self.states()
        st["t"] = now()
        atomic_write_json(os.path.join(self.dir, "final_state.json"), st, "none")
        self.census("final")
        if "broker" in self.procs and not self.dead("broker"):
            os.kill(self.procs["broker"].pid, signal.SIGTERM); self.procs["broker"].wait(timeout=10)
        ssh("kill -9 %d 2>/dev/null; true" % self.procs["receiver"].pid)
        if self.tunnel:
            self.tunnel.kill(); self.tunnel.wait()
        # copy m42's receiver log, run directories and censuses back to this world
        tb = subprocess.run(["ssh", "-o", "BatchMode=yes", RHOST, "cd ~/%s && tar cf - receiver.wal receiver.out runs census canary" % self.rdir],
                            capture_output=True, timeout=60).stdout
        with tarfile.open(fileobj=io.BytesIO(tb)) as tf:
            tf.extractall(self.dir)
        subprocess.run([pilot.PY, "-I", "-B", os.path.join(pilot.CODE, "reconciler.py"), "check", self.dir],
                       capture_output=True, timeout=300)
        rec = load_json(os.path.join(self.dir, "reconcile.json"), {})
        # nothing of this pool may be left on either host
        left42 = ssh("cd ~/%s && /usr/bin/python3 -I -B -c \"import sys; sys.path.insert(0,'code'); from common import pool_procs; "
                     "import signal, os; ps=[r['pid'] for r in pool_procs('%s')]; [os.kill(p, signal.SIGKILL) for p in ps]; print(len(ps))\"" % (
                         RROOT, self.pool)).stdout.strip()
        self.cleanup()
        res = {"run": self.idx, "world": self.dir, "pool": self.pool, "outcome": outcome,
               "counts": rec.get("counts", {"reconciler_failed": 1}), "boundary": rec.get("boundary_flags", 1),
               "flags": rec.get("flags", [])[:20], "stats": rec.get("stats", {}), "left_on_m42_killed": left42,
               "conformance": {k: v for k, v in rec.get("conformance", {}).items() if k != "ledger"}}
        res.update(extra or {})
        return res


def case_xhost(i):
    w = XWorld("xhost", i, keep=(i < 3))
    w.start("broker")
    w.start("receiver", crash_at="after_activated", crash_n=2)
    w.setup((0, 1))
    off, rtt = w.offset()
    # duplicate delivery across hosts
    g = grant_of(w.rpc("broker", w.serve_req(0, 1)))
    res = []
    bar = threading.Barrier(8)

    def deliver():
        bar.wait()
        r = w.activate(g)
        res.append(r and r.get("status"))
    ths = [threading.Thread(target=deliver) for _ in range(8)]
    for t in ths: t.start()
    for t in ths: t.join()
    # a persistent lease on m42, revoked by m41's broker
    lease = grant_of(w.rpc("broker", w.serve_req(1, 2, task="outlive:t0", mode="persistent", term_s=30)))
    w.activate(lease)      # the receiver dies here, after activation and before its acknowledgment (2nd activation)
    w.procs["receiver"].wait(timeout=10)
    w.start("receiver")
    again = w.activate(lease)
    time.sleep(0.3)
    w.census("during_lease")
    t_rev = now()
    w.rpc("broker", {"op": "revoke", "id": w.newid("rv-"), "gid": lease["gid"]})
    time.sleep(1.4)
    w.census("after_revoke")
    w.wait_idle()
    return w.finish("dup: %d activated of 8; lease retry %s; offset %.4f s (rtt %.4f)" % (
        res.count("activated"), again and again.get("status"), off, rtt),
        {"variant": "xhost", "offset_s": off, "rtt_s": rtt, "dup_activated": res.count("activated")})


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    run_many("xhost", case_xhost, n, 1)
