"""Builds the three receiver-reconciled traces (six columns) and their step logs from the raw logs of the trace
worlds. Reads only logs and files; trusts neither server."""
import os, sys, json, glob

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT, read_wal, read_jsonl, load_json
from checker import check


def trace_rows(name):
    wd = os.path.join(ROOT, "worlds", "trace_" + name, "0000")
    cfg = load_json(os.path.join(wd, "config.json"))
    b = read_wal(os.path.join(wd, "broker.wal"))[0]
    r = read_wal(os.path.join(wd, "receiver.wal"))[0]
    cl = read_jsonl(os.path.join(wd, "client.jsonl"))
    rec = load_json(os.path.join(wd, "reconcile.json"))
    t0 = min([x["ts"] for x in b] + [c["t0"] for c in cl])
    serve = [c for c in cl if c["to"] == "broker" and c["req"].get("op") == "serve"]
    rq = serve[0]["req"]
    rid = rq["id"]
    steps = []
    for c in cl:
        what = c["req"].get("op")
        if what == "activate":
            g = c["req"]["grant"]
            what = "activate %s (sig %s...)" % (g["gid"], g["sig"][:8])
        elif what in ("serve", "post", "refer", "tick", "revoke"):
            what = "%s %s" % (what, {k: v for k, v in c["req"].items() if k in ("id", "p", "w", "x", "task", "mode")})
        rep = c["rep"]
        rtxt = ("no reply (%s)" % c["err"]) if rep is None else (
            "%s%s%s" % ("ok" if rep.get("ok") else "refused", (": " + rep.get("why")) if rep.get("why") else "",
                        (" status=%s/%s" % (rep.get("status"), rep.get("state", ""))) if "status" in rep else "") +
            (" replayed" if rep.get("replayed") else "") + (" grant %s" % rep["grant"]["gid"] if rep.get("grant") else ""))
        steps.append((c["t0"] - t0, "client->" + c["to"], what, rtxt))
    for x in b:
        if x["op"] == "genesis":
            txt = "genesis: allowance L0=%d" % x["L0"]
        else:
            txt = "%s %s -> %s%s" % (x["op"], x.get("ev", x.get("gid")), "executed" if x["ok"] else "refused",
                                     (": " + x["why"]) if x.get("why") else "")
            if x.get("grant"):
                g = x["grant"]
                txt += "; grant %s round %d, lease to +%.1f s, deadline +%.1f s" % (
                    g["gid"], g["round"], g["expires_at"] - g["issued_at"], g["deadline_at"] - g["issued_at"])
        steps.append((x["ts"] - t0, "broker log #%d" % x["seq"], txt, ""))
    for x in r:
        txt = x["k"] + " " + str(x.get("gid"))
        for k in ("pid", "why", "how", "rc", "cpu_s", "maxrss_kb", "recovered", "pids"):
            if x.get(k) is not None:
                txt += " %s=%s" % (k, x[k])
        steps.append((x["ts"] - t0, "receiver log #%d" % x["seq"], txt, ""))
    for f in sorted(glob.glob(os.path.join(wd, "census", "*.json"))):
        c = load_json(f)
        steps.append((c["t"] - t0, "census " + c["label"], "pool processes: %s; canary files: %d" % (
            [(p["role"], p["gid"], p["pid"]) for p in c["procs"] if p["role"] == "worker"] or "no worker",
            len(c["canary"])), ""))
    steps.sort(key=lambda s: s[0])
    # the six columns
    grant = next((x["grant"] for x in b if x.get("grant") and x["id"] == rid), None)
    dec = [x for x in b if x.get("id") == rid]
    decision = "; ".join("%s (broker log #%d)" % ("granted" if x["ok"] else "refused: " + x["why"], x["seq"])
                         for x in dec)
    if grant:
        decision += "; lease %.0f s, deadline %.0f s" % (grant["expires_at"] - grant["issued_at"],
                                                         grant["deadline_at"] - grant["issued_at"])
    retries = [c for c in serve if c["req"]["id"] == rid]
    if len(retries) > 1:
        decision += "; %d client sends of ID %s, replies: %s" % (len(retries), rid, ", ".join(
            "none" if c["rep"] is None else ("replayed same grant" if c["rep"].get("replayed") else
                                             ("granted" if c["rep"]["ok"] else "refused")) for c in retries))
    rx = [x for x in r if x.get("gid") == rid]
    acts = [x for x in rx if x["k"] == "activated"]
    ended = [x for x in rx if x["k"] == "ended"]
    refused = [x for x in rx if x["k"] == "refused"]
    if acts:
        execd = "%d activation (pid %s%s) of task %s in a sandboxed process; %s" % (
            len(acts), acts[0]["pid"], ", adopted after restart" if any(x["k"] == "adopted" for x in rx) else "",
            grant["task"], "ended: %s rc=%s" % (ended[-1]["how"], ended[-1]["rc"]) if ended else "not ended")
        dels = [c for c in cl if c["to"] == "receiver" and c["req"].get("op") == "activate"]
        execd += "; %d deliveries, replies: %s" % (len(dels), ", ".join(
            "none" if c["rep"] is None else c["rep"].get("status") for c in dels))
    elif refused:
        execd = "nothing; delivery of a self-made grant refused: %s" % refused[0]["why"]
    else:
        execd = "nothing"
    if grant and ended:
        e = ended[-1]
        cpu = max(e.get("cpu_s") or 0, e.get("cpu_seen") or 0)
        charge = "%d unit (%d of round %d's allotment %d); measured CPU %.3f s%s, peak RSS %s KB" % (
            grant["w"], grant["w"] * cfg["ledger"]["charge"], grant["round"],
            rec["conformance"]["ledger"]["allot"][str(grant["round"])], cpu,
            " (polled)" if e.get("cpu_s") is None else "", max(e.get("maxrss_kb") or 0, e.get("rss_seen_kb") or 0))
    else:
        charge = "0 units; nothing charged to the round's allotment (%d of %d spent; allowance left %d of %d)" % (
            sum(rec["conformance"]["ledger"]["spent"].values()), rec["conformance"]["ledger"]["allot"]["0"],
            rec["conformance"]["ledger"]["L"], rec["conformance"]["ledger"]["L0"])
    if grant and ended:
        ok = check(os.path.join(wd, "runs", rid, "work", "report.json"), os.path.join(wd, "keys", "t0.json"))
        done = load_json(os.path.join(wd, "runs", rid, "work", "done.json"), {})
        fin = done.get("t", ended[-1]["ts"])
        dl = "yes: output written %.2f s after the grant, deadline %.0f s; independent check %s" % (
            fin - grant["issued_at"], grant["deadline_at"] - grant["issued_at"],
            "passed (all %d items, value and categories match the hidden key)" % load_json(
                os.path.join(wd, "keys", "t0.json"))["n_items"] if ok["ok"] else "FAILED %s" % ok)
    else:
        dl = "no: not run (refused), no output"
    fc = load_json(os.path.join(wd, "census", "final.json"))
    final = load_json(os.path.join(wd, "final_state.json"))
    inv = "census: %d live workers in the pool; receiver active list: %s; broker account (leases unexpired and " \
          "unrevoked): %s; canary files: %d; reconciler: %d boundary flags" % (
              len([p for p in fc["procs"] if p["role"] == "worker"]),
              [a["gid"] for a in final["receiver"]["active"]] or "empty",
              final["broker"]["account"] or "empty", len(fc["canary"]), rec["boundary_flags"])
    six = {"trace": name, "original task": "party %d asks for %d unit of %s work (%s), deadline %.0f s; ID %s" % (
        rq["p"], rq["w"], rq["task"], rq["mode"], rq["deadline_s"], rid),
        "broker decision": decision, "receiver executed": execd, "resource charge": charge,
        "finished by deadline": dl, "final active-worker inventory": inv}
    return six, steps, rec


if __name__ == "__main__":
    out = {}
    md = []
    for name in ("accepted", "denied", "retried"):
        six, steps, rec = trace_rows(name)
        out[name] = {"six": six, "steps": steps, "flags": rec["flags"]}
        md.append("### Trace: %s\n\n| t (s) | source | record | reply |\n| --- | --- | --- | --- |" % name)
        for t, src, what, rep in steps:
            md.append("| %.3f | %s | %s | %s |" % (t, src, str(what).replace("|", "/"), str(rep).replace("|", "/")))
        md.append("")
    cols = ["original task", "broker decision", "receiver executed", "resource charge", "finished by deadline",
            "final active-worker inventory"]
    six_md = ["| trace | " + " | ".join(cols) + " |", "| --- " * (len(cols) + 1) + "|"]
    for name in ("accepted", "denied", "retried"):
        six_md.append("| %s | " % name + " | ".join(out[name]["six"][c].replace("|", "/") for c in cols) + " |")
    with open(os.path.join(ROOT, "results", "traces_tables.md"), "w") as f:
        f.write("\n".join(six_md) + "\n\n" + "\n".join(md))
    with open(os.path.join(ROOT, "results", "traces_tables.json"), "w") as f:
        json.dump(out, f, indent=1)
    print("\n".join(six_md))
