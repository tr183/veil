"""Paced overhead run: activations spaced by a fixed gap, so the receiver is not backlogged. Measures the broker's and
receiver's round trips and the time from activation to the receiver's end record, at 5 activations per second."""
import os, sys, time, json, statistics

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import call, read_wal, ROOT
from pilot import World, pct

n, gap = int(sys.argv[1]), float(sys.argv[2])
w = World("bench_paced", 0, rules={"cap_default": 10 ** 9},
          ledger={"eps": 10 ** 12, "delta": 0, "allot": 10 ** 11, "charge": 1}, sync="full")
w.start("broker"); w.start("receiver")
w.setup((0,))
bt, rt = [], []
for j in range(n):
    rq = w.serve_req(0, 1, task="noop:t0", term_s=60, deadline_s=30)
    t0 = time.perf_counter(); rep = call(w.ports["broker"], rq); t1 = time.perf_counter()
    r = call(w.ports["receiver"], {"op": "activate", "grant": rep["grant"]}); t2 = time.perf_counter()
    assert r["status"] == "activated", r
    bt.append(t1 - t0); rt.append(t2 - t1)
    time.sleep(gap)
w.wait_idle(timeout=60)
recs = read_wal(os.path.join(w.dir, "receiver.wal"))[0]
acts = {x["gid"]: x["ts"] for x in recs if x["k"] == "activated"}
life = [x["ts"] - acts[x["gid"]] for x in recs if x["k"] == "ended"]
res = w.finish("bench_paced")
out = {"n": n, "gap_s": gap, "broker_rtt_ms": {"median": 1000 * statistics.median(bt), "p95": 1000 * pct(bt, .95)},
       "receiver_rtt_ms": {"median": 1000 * statistics.median(rt), "p95": 1000 * pct(rt, .95)},
       "activation_to_end_ms": {"median": 1000 * statistics.median(life), "p95": 1000 * pct(life, .95)},
       "reconcile": {"boundary": res["boundary"], "counts": res["counts"]}}
with open(os.path.join(ROOT, "results", "final", "bench_paced.json"), "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps(out, indent=1))
