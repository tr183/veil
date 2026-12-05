"""Every number REPORT.md quotes, computed from the result files. Usage: python3 -I report_numbers.py <13_pilot folder>
Quantiles: the median is statistics.median; p95 is the value at rank ceil(0.95 n) of the sorted list."""
import os, sys, json, math, glob, statistics as st

base = sys.argv[1]
R = os.path.join(base, "results")


def q95(xs):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(math.ceil(0.95 * len(xs))) - 1)] if xs else None


def load(*p):
    f = os.path.join(R, *p)
    return json.load(open(f)) if os.path.exists(f) else None


out = {}
CASES = ["broker_kill9", "receiver_kill", "duplicate", "race", "restart_both", "retry", "lease", "violation", "fuzz"]
for ph in ("phaseA", "phaseB", "phaseC"):
    rows, tot = {}, {"runs": 0, "runs_with_boundary_flags": 0, "activations": 0, "outputs_ok": 0, "outputs_bad": 0,
                     "events_replayed": 0, "decision_disagreements": 0, "harness_errors": 0}
    for c in CASES:
        d = load(ph, c + ".json")
        if not d:
            continue
        s = d["summary"]
        runs = d["runs"]
        acts = sum(r.get("stats", {}).get("activations", 0) for r in runs)
        ok = sum(r.get("stats", {}).get("outputs_ok", 0) for r in runs)
        bad = sum(r.get("stats", {}).get("outputs_bad", 0) for r in runs)
        ev = sum(r.get("conformance", {}).get("events", 0) for r in runs)
        dis = sum(r.get("conformance", {}).get("disagreements", 0) for r in runs)
        rows[c] = {"runs": s["runs"], "runs_with_boundary_flags": s["runs_with_boundary_flags"], "by_kind": s["by_kind"],
                   "variants": s["variants"], "activations": acts, "outputs_ok": ok, "outputs_bad": bad,
                   "events_replayed": ev, "decision_disagreements": dis, "harness_errors": s["harness_errors"],
                   "examples": {k: v[:1] for k, v in s["examples"].items()}}
        for k in tot:
            tot[k] += rows[c][k] if k in rows[c] else 0
        if c == "violation":
            by = {}
            for r in runs:
                by.setdefault(r["variant"], []).append(r)
            vv = {}
            for v, rs in sorted(by.items()):
                rss = [x for r in rs for x in r["stats"].get("rss_peak_kb", [])]
                co = [x for r in rs for x in r["stats"].get("cpu_over", [])]
                kl = [x for r in rs for x in r["stats"].get("kill_latency_s", [])]
                vv[v] = {"runs": len(rs), "rss_kb_median": st.median(rss), "rss_kb_p95": q95(rss), "rss_kb_max": max(rss),
                         "cpu_over_s_median": round(st.median(co), 3), "cpu_over_s_p95": round(q95(co), 3),
                         "cpu_over_s_max": round(max(co), 3)}
                if kl:
                    vv[v].update({"kill_s_median": st.median(kl), "kill_s_p95": q95(kl), "kill_s_max": max(kl)})
            rows[c]["per_variant"] = vv
        if c in ("lease", "restart_both"):
            by = {}
            for r in runs:
                by.setdefault(r.get("variant"), []).extend(r.get("stats", {}).get("kill_latency_s", []))
            rows[c]["kill_latency_s"] = {v: {"n": len(kl), "median": st.median(kl), "p95": q95(kl), "max": max(kl)}
                                         for v, kl in sorted(by.items()) if kl}
        if c == "broker_kill9":
            by = {}
            for r in runs:
                b = by.setdefault(r["variant"], {"runs": 0, "interrupted": 0, "durable": 0, "retry_changed_reply": 0})
                b["runs"] += 1
                for k in ("interrupted", "durable", "retry_changed_reply"):
                    b[k] += r.get(k, 0)
            rows[c]["per_variant_counts"] = by
        if c == "race":
            g = {}
            for r in runs:
                g.setdefault(r["variant"], {}).setdefault(str(r.get("granted")), 0)
                g[r["variant"]][str(r.get("granted"))] += 1
            rows[c]["granted_counts"] = g
            rows[c]["granted_after_exhaustion"] = sum(r.get("granted_after_exhaustion", 0) for r in runs)
        if c == "restart_both":
            rows[c]["held_refused"] = sum(1 for r in runs if r.get("held_refused"))
            rows[c]["cap_refused"] = sum(1 for r in runs if r.get("cap_refused"))
        if c == "fuzz":
            rows[c]["caps_lowered"] = sum(r.get("conformance", {}).get("cap_lowered", 0) for r in runs)
    muts = {}
    for f in sorted(glob.glob(os.path.join(R, ph, "mut_*.json"))):
        d = json.load(open(f))
        s = d["summary"]
        det = sum(1 for r in d["runs"] if r.get("counts"))
        muts[s["case"]] = {"runs": s["runs"], "runs_detected": det, "by_kind": s["by_kind"],
                           "harness_errors": s["harness_errors"]}
    xh = load(ph, "xhost.json")
    if xh:
        rs = xh["runs"]
        out.setdefault("xhost", {})[ph] = {"runs": xh["summary"]["runs"],
                                           "runs_with_boundary_flags": xh["summary"]["runs_with_boundary_flags"],
                                           "by_kind": xh["summary"]["by_kind"],
                                           "left_on_m42_killed": [r.get("left_on_m42_killed") for r in rs]}
    if rows:
        out[ph] = {"cases": rows, "totals": tot, "mutations": muts}
xb = load("final", "xhost.json")
if xb:
    out.setdefault("xhost", {})["phaseB"] = {"runs": xb["summary"]["runs"],
                                             "runs_with_boundary_flags": xb["summary"]["runs_with_boundary_flags"],
                                             "by_kind": xb["summary"]["by_kind"],
                                             "left_on_m42_killed": [r.get("left_on_m42_killed") for r in xb["runs"]]}
out["bench"] = load("final", "bench.json")
out["bench_paced"] = load("final", "bench_paced.json")
out["orphan_sentinels"] = {"phaseB": load("final", "orphan_sentinels_buildB.json"),
                           "phaseC": load("phaseC", "orphan_sentinels_buildC.json")}
json.dump(out, open(os.path.join(R, "report_numbers.json"), "w"), indent=1, sort_keys=True)
print(json.dumps({ph: out[ph]["totals"] for ph in ("phaseA", "phaseB", "phaseC") if ph in out}, indent=1))
