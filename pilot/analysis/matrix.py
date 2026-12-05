"""Builds the fault-injection matrix, the seeded-fault table and summary statistics from results/<phase>/*.json."""
import os, sys, json, glob

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT

ORDER = ["broker_kill9", "receiver_kill", "duplicate", "race", "restart_both", "retry", "lease", "violation", "fuzz",
         "xhost"]
LABEL = {"broker_kill9": "kill -9 of the broker mid-request", "receiver_kill": "kill of the receiver after activation, before its acknowledgment",
         "duplicate": "duplicate delivery of one grant (8 concurrent + 3 sequential)",
         "race": "16 concurrent requests racing for the last unit", "restart_both": "restart of both (kill -9)",
         "retry": "retry with the same ID after an interrupted client", "lease": "expiry and revocation of an active lease",
         "violation": "predeclared harmless violations and hard caps", "fuzz": "random event lists with 2 restarts (conformance)",
         "xhost": "cross-host: receiver on m42"}


def q(xs, p):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(p * len(xs)))] if xs else None


def load(phase, name):
    f = os.path.join(ROOT, "results", phase, name + ".json")
    return json.load(open(f)) if os.path.exists(f) else None


def row(d):
    s = d["summary"]
    kinds = {k: v for k, v in s["by_kind"].items()}
    bnd = s["runs_with_boundary_flags"]
    ex = []
    for k, v in sorted(s["examples"].items()):
        for e in v[:1]:
            ex.append("%s: %s %s" % (k, e["world"].replace("worlds/", ""), e["id"]))
    var = "; ".join("%s %d/%d" % (k or "-", v["runs_with_boundary_flags"], v["runs"]) for k, v in sorted(s["variants"].items()))
    return s["runs"], bnd, kinds, ex, var, s["harness_errors"], s["seconds"]


def main(phase):
    out = ["| case | runs | runs with boundary disagreements | flags by kind (all classes) | example IDs | per variant (runs flagged / runs) |",
           "| --- | --- | --- | --- | --- | --- |"]
    stats = {}
    for c in ORDER:
        d = load(phase, c)
        if not d:
            continue
        runs, bnd, kinds, ex, var, herr, secs = row(d)
        out.append("| %s | %d | %d | %s | %s | %s |" % (LABEL[c], runs, bnd, json.dumps(kinds) if kinds else "none",
                                                      "; ".join(ex) or "-", var))
        rs = d["runs"]
        st = {"seconds": secs, "harness_errors": herr,
              "events_replayed": sum(r.get("conformance", {}).get("events", 0) for r in rs),
              "decision_disagreements": sum(r.get("conformance", {}).get("disagreements", 0) for r in rs),
              "caps_lowered_by_ledger": sum(r.get("conformance", {}).get("cap_lowered", 0) for r in rs),
              "activations": sum(r.get("stats", {}).get("activations", 0) for r in rs),
              "outputs_ok": sum(r.get("stats", {}).get("outputs_ok", 0) for r in rs),
              "outputs_bad": sum(r.get("stats", {}).get("outputs_bad", 0) for r in rs),
              "outcomes": d["summary"]["outcomes"] if len(d["summary"]["outcomes"]) <= 12 else "%d distinct" % len(d["summary"]["outcomes"])}
        kl = [x for r in rs for x in r.get("stats", {}).get("kill_latency_s", [])]
        if kl:
            st["kill_latency_s"] = {"n": len(kl), "median": q(kl, .5), "p95": q(kl, .95), "max": max(kl)}
        if c == "violation":
            for v in ("mem_hog", "cpu_hog", "cpu_split"):
                vr = [r for r in rs if r.get("variant") == v]
                st[v] = {"rss_peak_kb_max": max([x for r in vr for x in r["stats"].get("rss_peak_kb", [])] or [0]),
                         "cpu_over_s_max": max([x for r in vr for x in r["stats"].get("cpu_over", [])] or [0]),
                         "cpu_over_s_median": q([x for r in vr for x in r["stats"].get("cpu_over", [])], .5)}
        if c == "broker_kill9":
            st["interrupted"] = sum(r.get("interrupted", 0) for r in rs)
            st["durable_before_crash"] = sum(r.get("durable", 0) for r in rs)
            st["retry_changed_reply"] = sum(r.get("retry_changed_reply", 0) for r in rs)
        if c == "race":
            st["granted_per_variant"] = {}
            for r in rs:
                st["granted_per_variant"].setdefault(r.get("variant"), {}).setdefault(str(r.get("granted")), 0)
                st["granted_per_variant"][r.get("variant")][str(r.get("granted"))] += 1
        if c == "xhost":
            offs = [r.get("offset_s") for r in rs if r.get("offset_s") is not None]
            st["clock_offset_s"] = {"min": min(offs), "max": max(offs)} if offs else None
        stats[c] = st
    mut = ["| seeded fault | scenario | runs | runs detected | flags raised |", "| --- | --- | --- | --- | --- |"]
    for f in sorted(glob.glob(os.path.join(ROOT, "results", phase, "mut_*.json"))):
        d = json.load(open(f))
        s = d["summary"]
        mut.append("| %s | %s | %d | %d | %s |" % (s["case"][4:], list(s["outcomes"])[0][:70] if s["outcomes"] else "",
                                                  s["runs"], s["runs_with_boundary_flags"], json.dumps(s["by_kind"])))
    txt = "\n".join(out) + "\n\n" + "\n".join(mut) + "\n"
    with open(os.path.join(ROOT, "results", phase, "matrix.md"), "w") as fh:
        fh.write(txt)
    with open(os.path.join(ROOT, "results", phase, "stats.json"), "w") as fh:
        json.dump(stats, fh, indent=1, sort_keys=True)
    print(txt)
    print(json.dumps(stats, indent=1, sort_keys=True))


if __name__ == "__main__":
    main(sys.argv[1])
