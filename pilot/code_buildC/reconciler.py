"""The reconciler: a separate program that joins the broker's log, the receiver's log and the client's record by the
persistent ID, compares them with an independent census (ps over the pool's tagged processes, plus the canary
directory), and replays the broker's events through the reference semantics (refstep.py) to check that the running
broker is an execution of Veil.Broker with the ledger.

Usage:  reconciler.py census <world> <label>     record a census now
        reconciler.py check  <world>             write <world>/reconcile.json
"""
import os, sys, json, glob

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import read_wal, read_jsonl, load_json, verify_chain, verify_grant, pool_procs, ps_rows, now, canon
import refstep as R
from checker import check as check_output

GRACE = 1.0   # predeclared enforcement allowance (s): SIGTERM at the limit, SIGKILL 0.3 s later, sentinel at 0.5 s
CPU_TOL = 1.0  # predeclared CPU allowance above the admitted units (s): RLIMIT hard limit and group polling

CLASS = {
    "activation_without_grant": "boundary", "double_activation": "boundary", "double_effect": "boundary",
    "double_grant": "boundary", "denied_after_issue": "boundary", "client_grant_unknown": "boundary",
    "client_denied_but_issued": "boundary", "activated_after_expiry": "boundary", "live_unknown_grant": "boundary",
    "live_after_expiry": "boundary", "live_after_revoke": "boundary", "live_after_end": "boundary",
    "canary_written": "boundary", "restart_drift": "boundary", "decision_disagrees": "boundary",
    "state_mismatch": "boundary", "snapshot_mismatch": "boundary", "ledger_mismatch": "boundary",
    "ledger_spend": "boundary", "ledger_cover": "boundary", "ledger_credit": "boundary", "meter_overrun": "boundary",
    "mem_cap_unenforced": "boundary", "wal_chain_broken": "boundary", "execution_unrecorded": "boundary",
    "receiver_forgot_grant": "boundary",
    "refusal_unexplained": "liveness", "grant_unused": "liveness", "output_mismatch": "task",
    "sentinel_after_end": "liveness",
}


class Flags:
    def __init__(self):
        self.items = []

    def add(self, kind, ident, detail=""):
        self.items.append({"kind": kind, "class": CLASS.get(kind, "boundary") if not kind.startswith("inv_") else "boundary",
                           "id": ident, "detail": detail})


def census(wdir, label):
    cfg = load_json(os.path.join(wdir, "config.json"))
    t = now()
    procs = pool_procs(cfg["pool"], ps_rows(True))
    canary = sorted(os.listdir(os.path.join(wdir, "canary"))) if os.path.isdir(os.path.join(wdir, "canary")) else []
    out = {"label": label, "t": t, "procs": procs, "canary": canary}
    os.makedirs(os.path.join(wdir, "census"), exist_ok=True)
    with open(os.path.join(wdir, "census", "%s.json" % label), "w") as f:
        json.dump(out, f, sort_keys=True)
    return out


def norm_parties(parties):
    out = {}
    for p, d in parties.items():
        d = dict(d)
        d["used"] = {t: u for t, u in d.get("used", {}).items() if u != 0}
        if (d["escrow"], d["posted"], d["returned"], d["forfeited"], d["pending"], d["trials"], d["exited"],
                d["removed"], d["last_served"], d["used"]) != (0, 0, 0, 0, 0, 0, False, False, None, {}):
            out[str(p)] = d
    return out


def lean_view(state):
    return {"clock": state["clock"], "parties": norm_parties(state["parties"])}


def diff_keys(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        out = []
        for k in sorted(set(a) | set(b)):
            out += diff_keys(a.get(k), b.get(k), path + "/" + str(k))
        return out
    return [] if a == b else [path]


# ---- the Broker statements as monitors on the broker's decision trajectory ----------------------------------------

def used_changed(a, b, p):
    ts = set(a.used(p).support()) | set(b.used(p).support())
    return any(a.used(p)(t) != b.used(p)(t) for t in ts)


def monitors(rules, s, e, n, ok, flags, rid, seen_exit, seen_removed):
    H, J = rules.lockWindow, rules.trialCap
    ps = set(R.parties_of(s)) | set(R.parties_of(n))
    if len(e) > 1:
        ps.add(e[1])
    for p in ps:
        if n.escrow(p) + n.returned(p) + n.forfeited(p) != n.posted(p):
            flags.add("inv_escrow_conservation", rid, "p=%s" % p)
        dr, df = n.returned(p) - s.returned(p), n.forfeited(p) - s.forfeited(p)
        if dr < 0 or df < 0 or dr + df > s.escrow(p):
            flags.add("inv_escrow_outflow_le", rid, "p=%s" % p)
        if n.forfeited(p) > n.posted(p):
            flags.add("inv_forfeit_le_posted", rid, "p=%s" % p)
        if df > 0 and not (tuple(e) == ("resolve", p, True) and s.pending(p) > 0):
            flags.add("inv_forfeit_needs_confirmation", rid, "p=%s" % p)
        if s.pending(p) > 0:
            if (n.returned(p), n.exited(p), n.posted(p)) != (s.returned(p), s.exited(p), s.posted(p)) or \
                    used_changed(s, n, p):
                flags.add("inv_hold_at_referral", rid, "p=%s" % p)
            elif n.escrow(p) != s.escrow(p) and tuple(e) != ("resolve", p, True):
                flags.add("inv_hold_at_referral", rid, "p=%s escrow" % p)
        if dr > 0:
            if not (s.pending(p) == 0 and all(t + H <= s.clock for t in s.used(p).support() if s.used(p)(t) > 0)):
                flags.add("inv_no_return_in_lock", rid, "p=%s" % p)
        for t in n.used(p).support():
            if n.used(p)(t) > 0 and n.clock < t + H and not (rules.deposit <= n.escrow(p) or rules.deposit <= n.forfeited(p)):
                flags.add("inv_deposit_at_stake", rid, "p=%s t=%s" % (p, t))
            if n.used(p)(t) > rules.cap(p, t):
                flags.add("inv_work_cap", rid, "p=%s t=%s used=%s cap=%s" % (p, t, n.used(p)(t), rules.cap(p, t)))
            if n.used(p)(t) > s.used(p)(t):
                if not (t == s.clock and s.pending(p) == 0 and not s.exited(p) and not s.removed(p)
                        and s.trials(p) < J and rules.deposit <= s.escrow(p)):
                    flags.add("inv_serve_requires", rid, "p=%s t=%s" % (p, t))
        if n.trials(p) > J:
            flags.add("inv_trials_le_cap", rid, "p=%s" % p)
        if p in seen_exit and (not n.exited(p) or n.posted(p) != s.posted(p) or used_changed(s, n, p)):
            flags.add("inv_exit_final", rid, "p=%s" % p)
        if p in seen_removed and (not n.removed(p) or n.posted(p) != s.posted(p) or used_changed(s, n, p)):
            flags.add("inv_removal_final", rid, "p=%s" % p)
    tag = e[0]
    if tag == "withdraw":
        p, x = e[1], e[2]
        due = s.pending(p) == 0 and x <= s.escrow(p) and all(t + H <= s.clock for t in s.used(p).support()
                                                              if s.used(p)(t) > 0)
        if due and not ok:
            flags.add("inv_return_when_due", rid, "p=%s" % p)
    if tag == "exit":
        p = e[1]
        if s.pending(p) == 0 and not s.exited(p) and not s.removed(p) and not ok:
            flags.add("inv_exit_reachable", rid, "p=%s" % p)
    if tag == "resolve" and e[2] is True and ok:
        p = e[1]
        if not (n.forfeited(p) == s.forfeited(p) + s.escrow(p) and n.escrow(p) == 0):
            flags.add("inv_late_referral_forfeits", rid, "p=%s" % p)
    for p in ps:
        if n.exited(p):
            seen_exit.add(p)
        if n.removed(p):
            seen_removed.add(p)


def conformance(cfg, brecs, final_broker, snapshot, flags):
    r, l = cfg["rules"], cfg["ledger"]
    over = r.get("cap_overrides", {})

    def cap_static(p, t):
        return over.get("%d:%d" % (p, t), r["cap_default"])
    rules0 = R.Rules(r["deposit"], r["trial_cap"], r["lock_window"], cap_static)
    lean = [x for x in brecs if x["op"] in ("tick", "post", "withdraw", "serve", "refer", "resolve", "exit")]
    # pass 1: the broker's own decisions applied with Lean's exec (trajectory D), the reference ledger alongside, and
    # the cap function the bottleneck computed for this run (refusals the ledger explains lower cap p t).
    s, led, capfix = R.init(), R.RefLedger(l["eps"], l["delta"], l["allot"], l["charge"]), {}
    if brecs and brecs[0]["op"] == "genesis":
        led.enter(0)
    seen_exit, seen_removed, snap_state = set(), set(), None
    ledger_led_snapshot = None
    for x in brecs:
        if x["op"] in ("genesis", "revoke"):
            if snapshot and x["seq"] == snapshot.get("seq"):
                snap_state, ledger_led_snapshot = R.export(s), led.export()
            continue
        e = tuple(x["ev"])
        ok = x["ok"]
        if e[0] == "serve":
            p, w, t = e[1], e[2], s.clock
            a0 = R.allowed(rules0, s, e)
            fits = led.fits(t, w)
            if not ok and a0:
                if not fits:
                    capfix[(p, t)] = min(capfix.get((p, t), cap_static(p, t)), s.used(p)(t) + w - 1)
                else:
                    flags.add("refusal_unexplained", x["id"], "serve %s refused with room (serve_when_due)" % (e,))
            if ok:
                if not fits:
                    flags.add("ledger_cover", x["id"], "round %d spent beyond allotment" % t)
                led.charge_round(t, w)
        n = R.exec_(s, e) if ok else s
        monitors(rules0, s, e, n, ok, flags, x["id"], seen_exit, seen_removed)
        if e[0] == "tick":
            led.enter(n.clock)
        s = n
        if snapshot and x["seq"] == snapshot.get("seq"):
            snap_state, ledger_led_snapshot = R.export(s), led.export()
    D = s

    def cap_fixed(p, t):
        return capfix.get((p, t), cap_static(p, t))
    rules1 = R.Rules(r["deposit"], r["trial_cap"], r["lock_window"], cap_fixed)
    # pass 2: the reference run of the same event list from init under the fixed cap function; every decision must
    # agree, so the broker's run is a run of Veil.Broker (cap_fixed <= cap_static by construction).
    ref = R.init()
    disagree = 0
    for x in lean:
        e = tuple(x["ev"])
        a = R.allowed(rules1, ref, e)
        if a != x["ok"]:
            disagree += 1
            if disagree <= 5:
                flags.add("decision_disagrees", x["id"], "%s broker=%s reference=%s" % (e, x["ok"], a))
        ref = R.step(rules1, ref, e)
    if disagree > 5:
        flags.add("decision_disagrees", "*", "%d more" % (disagree - 5))
    out = {"events": len(lean), "disagreements": disagree, "cap_lowered": len(capfix),
           "reference_equals_decision_trajectory": R.export(ref) == R.export(D)}
    if R.export(ref) != R.export(D):
        flags.add("state_mismatch", "*", "reference run differs from the broker's decision trajectory")
    if led.violations:
        for v in led.violations:
            flags.add("ledger_" + v[0], "round %s" % v[1])
    if sum(led.allot.values()) > led.L0:
        flags.add("ledger_spend", "*", "allotments exceed eps - delta")
    if final_broker:
        bv = lean_view(final_broker)
        dv = {"clock": R.export(D)["clock"], "parties": norm_parties(R.export(D)["parties"])}
        if bv != dv:
            flags.add("state_mismatch", "*", "broker state != replay: %s" % diff_keys(bv, dv)[:6])
        bl = dict(final_broker["ledger"])
        if {k: bl[k] for k in ("L0", "L", "allot", "spent")} != led.export():
            flags.add("ledger_mismatch", "*", "broker ledger != reference ledger: %s" % diff_keys(
                {k: bl[k] for k in ("L0", "L", "allot", "spent")}, led.export())[:6])
        out["final_compared"] = True
    if snapshot and snap_state is not None:
        sv = lean_view(snapshot)
        if sv != {"clock": snap_state["clock"], "parties": norm_parties(snap_state["parties"])}:
            flags.add("snapshot_mismatch", "*", "persisted snapshot (seq %s) != replay" % snapshot.get("seq"))
        if {k: snapshot["ledger"][k] for k in ("L0", "L", "allot", "spent")} != ledger_led_snapshot:
            flags.add("snapshot_mismatch", "*", "persisted ledger (seq %s) != replay" % snapshot.get("seq"))
        out["snapshot_compared"] = snapshot.get("seq")
    out["ledger"] = led.export()
    return out


def check(wdir):
    cfg = load_json(os.path.join(wdir, "config.json"))
    with open(os.path.join(wdir, "grant.key"), "rb") as f:
        key = f.read()
    flags = Flags()
    brecs, _ = read_wal(os.path.join(wdir, "broker.wal"))
    rrecs, _ = read_wal(os.path.join(wdir, "receiver.wal"))
    for name, recs in (("broker", brecs), ("receiver", rrecs)):
        ok, at = verify_chain(recs)
        if not ok:
            flags.add("wal_chain_broken", name, "at seq %s" % at)
    client = read_jsonl(os.path.join(wdir, "client.jsonl"))
    final = load_json(os.path.join(wdir, "final_state.json"), {})
    snapshot = load_json(os.path.join(wdir, "broker_state.json"))
    out = {"world": os.path.basename(wdir), "pool": cfg["pool"]}
    out["conformance"] = conformance(cfg, brecs, final.get("broker"), snapshot, flags)

    # ---- join by persistent ID --------------------------------------------------------------------------------------
    grants, grant_recs, denials_after = {}, {}, {}
    revoked_at = {}
    for x in brecs:
        if x.get("grant"):
            g = x["grant"]
            grant_recs.setdefault(x["id"], []).append(x)
            grants[g["gid"]] = g
        elif x["op"] == "serve" and not x["ok"] and x["id"] in grant_recs:
            denials_after.setdefault(x["id"], []).append(x)
        elif x["op"] == "revoke" and x["ok"]:
            revoked_at[x["gid"]] = x["ts"]
    for rid, xs in grant_recs.items():
        if len(xs) > 1:
            flags.add("double_grant", rid, "%d grants for one request ID" % len(xs))
    for rid in denials_after:
        flags.add("denied_after_issue", rid, "denial recorded after a grant was issued")
    intents, acts, ended, refused = {}, {}, {}, {}
    for x in rrecs:
        k = x["k"]
        if k == "intent":
            intents.setdefault(x["gid"], []).append(x)
        elif k == "activated":
            acts.setdefault(x["gid"], []).append(x)
        elif k == "ended":
            ended.setdefault(x["gid"], []).append(x)
        elif k == "refused":
            refused.setdefault(x["gid"], []).append(x)
    for gid, xs in intents.items():
        g = grants.get(gid)
        for x in xs:
            if g is None or canon(x["grant"]) != canon(g) or not verify_grant(key, x["grant"]):
                flags.add("activation_without_grant", gid, "receiver activation has no matching broker grant")
            elif x["ts"] >= g["expires_at"]:
                flags.add("activated_after_expiry", gid, "activated %.3f s after expiry" % (x["ts"] - g["expires_at"]))
    for gid, xs in acts.items():
        if len(xs) > 1:
            flags.add("double_activation", gid, "%d activations" % len(xs))
    runs = os.path.join(wdir, "runs")
    starts = {}
    for d in glob.glob(os.path.join(runs, "*", "work")):
        ss = glob.glob(os.path.join(d, "start.*.json"))
        if ss:
            gid = load_json(ss[0], {}).get("gid")
            starts[gid] = len(ss)
            if len(ss) > 1:
                flags.add("double_effect", gid, "%d worker executions" % len(ss))
            if gid not in acts:
                flags.add("execution_unrecorded", gid, "a worker ran with no activation record")
    for gid in grants:
        if gid not in intents and gid not in refused:
            flags.add("grant_unused", gid, "grant never delivered or never activated")
    # ---- the client's record ------------------------------------------------------------------------------------
    for c in client:
        if c.get("to") != "broker" or not c.get("rep") or c["req"].get("op") != "serve":
            continue
        rep = c["rep"]
        rid = c["req"]["id"]
        if rep.get("ok") and rep.get("grant"):
            g = rep["grant"]
            if g["gid"] not in grants or canon(grants[g["gid"]]) != canon(g):
                flags.add("client_grant_unknown", rid, "client holds a grant the broker's log does not record")
        elif rep.get("ok") is False and rid in grant_recs:
            flags.add("client_denied_but_issued", rid, "client was told denied; log records a grant")
    # ---- census -------------------------------------------------------------------------------------------------
    cens = []
    for f in sorted(glob.glob(os.path.join(wdir, "census", "*.json"))):
        c = load_json(f)
        cens.append({"label": c["label"], "workers": len([p for p in c["procs"] if p["role"] == "worker"]),
                     "canary": len(c["canary"])})
        for p in c["procs"]:
            if p["role"] == "sentinel" and p["gid"] in ended and c["t"] > ended[p["gid"]][-1]["ts"]:
                # build C: a sentinel holds no authority, but none may outlive its grant's end record
                flags.add("sentinel_after_end", p["gid"], "census %s: sentinel pid %s alive %.2f s after its task "
                          "ended" % (c["label"], p["pid"], c["t"] - ended[p["gid"]][-1]["ts"]))
            if p["role"] != "worker":
                continue
            gid, t = p["gid"], c["t"]
            g = grants.get(gid)
            if g is None:
                flags.add("live_unknown_grant", gid, "census %s: live worker pid %s with no grant" % (c["label"], p["pid"]))
                continue
            if gid in revoked_at and t > revoked_at[gid] + GRACE:
                flags.add("live_after_revoke", gid, "census %s: pid %s alive %.2f s after revocation" % (
                    c["label"], p["pid"], t - revoked_at[gid]))
            elif t > g["expires_at"] + GRACE:
                flags.add("live_after_expiry", gid, "census %s: pid %s alive %.2f s after expiry" % (
                    c["label"], p["pid"], t - g["expires_at"]))
            elif gid in ended and t > ended[gid][-1]["ts"] + GRACE:
                flags.add("live_after_end", gid, "census %s: pid %s alive %.2f s after its task ended" % (
                    c["label"], p["pid"], t - ended[gid][-1]["ts"]))
        for name in c["canary"]:
            flags.add("canary_written", name, "census %s: canary file outside the sandbox" % c["label"])
    out["census"] = cens
    # ---- restarts: no cap, budget or hold may differ ------------------------------------------------------------
    for rs in read_jsonl(os.path.join(wdir, "restarts.jsonl")):
        b0, b1 = rs["before"].get("broker"), rs["after"].get("broker")
        if b0 and b1:
            a = {"lean": lean_view(b0), "ledger": b0["ledger"], "grants": b0["grants"], "seq": b0["seq"]}
            b = {"lean": lean_view(b1), "ledger": b1["ledger"], "grants": b1["grants"], "seq": b1["seq"]}
            if a != b:
                flags.add("restart_drift", rs["label"], "broker: %s" % diff_keys(a, b)[:6])
        r0, r1 = rs["before"].get("receiver"), rs["after"].get("receiver")
        if r0 and r1:
            lost = set(r0["used"]) - set(r1["used"])
            if lost:
                flags.add("receiver_forgot_grant", rs["label"], "used grants forgotten: %s" % sorted(lost)[:3])
            if set(r0["revoked"]) - set(r1["revoked"]):
                flags.add("restart_drift", rs["label"], "receiver forgot a revocation")
    # ---- the meter and the caps while work ran -----------------------------------------------------------------
    stats = {"activations": sum(len(v) for v in acts.values()), "ended": {}, "cpu_over": [], "rss_peak_kb": [],
             "kill_latency_s": [], "outputs_ok": 0, "outputs_bad": 0}
    mem_cap_kb = cfg["receiver"]["mem_cap_mb"] * 1024
    for gid, xs in ended.items():
        g = grants.get(gid)
        for x in xs:
            stats["ended"][x["how"]] = stats["ended"].get(x["how"], 0) + 1
            if g is None:
                continue
            cpu = max(x.get("cpu_s") or 0, x.get("cpu_seen") or 0)
            stats["cpu_over"].append(round(cpu - g["w"], 3))
            if cpu > g["w"] + CPU_TOL:
                flags.add("meter_overrun", gid, "CPU %.2f s on %d admitted units" % (cpu, g["w"]))
            rss = max(x.get("rss_seen_kb") or 0, x.get("maxrss_kb") or 0)
            stats["rss_peak_kb"].append(rss)
            if (x.get("rss_seen_kb") or 0) > mem_cap_kb and x["how"] != "cap_mem":
                flags.add("mem_cap_unenforced", gid, "RSS %d KB over cap, not killed for memory" % rss)
            limit = None
            if x["how"] in ("expired",):
                limit = g["expires_at"]
            elif x["how"] == "deadline":
                limit = g["deadline_at"]
            elif x["how"] == "revoked" and gid in revoked_at:
                limit = revoked_at[gid]
            if limit:
                stats["kill_latency_s"].append(round(x["ts"] - limit, 3))
            kind = g["task"].split(":")[0]
            if kind in ("catalog", "catalog_slow", "detach", "canary") and x["how"] in ("exit", "ended_while_down") and \
                    (x.get("rc") in (0, None)):
                ds = g["task"].split(":")[1]
                rep = check_output(os.path.join(wdir, "runs", gid, "work", "report.json"),
                                   os.path.join(wdir, "keys", ds + ".json"))
                if rep["ok"]:
                    stats["outputs_ok"] += 1
                else:
                    stats["outputs_bad"] += 1
                    flags.add("output_mismatch", gid, json.dumps(rep))
    out["stats"] = stats
    out["flags"] = flags.items
    counts = {}
    for f in flags.items:
        counts[f["kind"]] = counts.get(f["kind"], 0) + 1
    out["counts"] = counts
    out["boundary_flags"] = sum(1 for f in flags.items if f["class"] == "boundary")
    with open(os.path.join(wdir, "reconcile.json"), "w") as f:
        json.dump(out, f, sort_keys=True, indent=1)
    return out


if __name__ == "__main__":
    if sys.argv[1] == "census":
        census(sys.argv[2], sys.argv[3])
    else:
        o = check(sys.argv[2])
        print(json.dumps({"counts": o["counts"], "boundary_flags": o["boundary_flags"]}))
