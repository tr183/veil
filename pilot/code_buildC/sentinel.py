"""Per-lease sentinel: outlives the receiver, and at the lease's expiry (plus a grace) kills every process of the pool
that carries the lease's ID. It is the receiver's backstop for expiry when the receiver itself is down."""
import os, sys, time, json, signal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ps_rows, pool_procs, kill_pids, atomic_write_json, now

pool, gid, pid, expires_at, grace, run = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), \
    float(sys.argv[5]), sys.argv[6]
os.setsid()
while True:
    r = expires_at + grace - now()
    if r <= 0:
        break
    time.sleep(min(r, 0.2))
rows = ps_rows(True)
victims = [x["pid"] for x in pool_procs(pool, rows) if x["gid"] == gid and x["role"] == "worker"]
victims += [x["pid"] for x in rows if x["pgid"] == pid and x["pid"] not in victims and x["pid"] != os.getpid()]
killed = kill_pids(victims, signal.SIGKILL)
atomic_write_json(os.path.join(run, "sentinel.json"), {"fired_at": now(), "killed": killed}, "none")
