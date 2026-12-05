"""The pilot of the enforcement point (supplement Section S3), replayed through the native kernel. Standard library only.

    python3 -I examples/pilot_kernel_replay.py EXE WORLDS [OUT.json]

EXE is the native program `veil-kernel` (VeilApp/Main.lean), whose step is `Veil.KernelLimits.step`
(`Veil.Capstone.xstep_eq`). WORLDS is a folder of the pilot's runs, `<case>/<run>/` each holding the broker's
`config.json`, its write-ahead log `broker.wal` and its `final_state.json` (`pilot/raw_traces/` in this package holds
three; the matrix's 5,370 runs of build C stay on the machine that ran them).

The pilot's broker carries out the step of an earlier Lean model of the broker (deposits, trial caps, a lock window,
a count of outstanding referrals) and the ledger of Section 5 with a pooled round budget: work admitted in round `t`
is charged `charge` a unit against the allotment `a_t = min(allot, L)`, first come, first served. `Veil.KernelLimits`
has no deposits, trial caps or lock window, keeps one hold bit a party, and certifies each round by limits fixed when
the round opens. The replay therefore asks what `Veil.Capstone.capstone` asks of a run (its premise `hacc`): does the
kernel accept the trace of what the broker did? The trace is the broker's accepted events, read as the kernel's: the
ledger opens round 0 at `genesis` and round `t + 1` at each `tick`, with allotment `min(allot, remaining)` computed
from the kernel's own remaining allowance, the limits `e_p = D_p = cap(p, t)` and certificate constants
`c = u_p = 0`; `serve p w` is `admit p w`; `refer p`, `resolve p c` and `exit p` are the kernel's (a confirmed
resolution, which removes the party, is also its exit). Events the broker refused did not happen and are skipped (they
are counted by the broker's stated reason); deposits, withdrawals and revocations are not kernel events. The pooled
budget is not a limit fixed when the round opens, so the kernel cannot check it; the script checks it beside the
kernel, from the broker's final ledger: for each round the units charged (`spent`) against `charge` times the units
the broker admitted in that round, and against the round's allotment; and what remains (`L`) against the kernel's
`remaining`.

A finding is an event the broker accepted and the kernel refuses, or a ledger that differs. The pilot's mutants
(`mut_*`) are brokers with a seeded fault, so findings are expected there; the runs of the unmutated broker should
have none.
"""
import collections
import glob
import json
import os
import subprocess
import sys
import tempfile


def cap_of(rules, p, t):
    return rules.get("cap_overrides", {}).get("%d:%d" % (p, t), rules["cap_default"])


def translate(cfg, wal):
    """The run's kernel log, and for each line the WAL record it comes from (or None for a derived line)."""
    rules, led = cfg["rules"], cfg["ledger"]
    parties = set()
    for r in wal:
        ev = r.get("ev")
        if ev and len(ev) > 1:
            parties.add(int(ev[1]))
    n = max(parties) + 1 if parties else 1
    L0 = wal[0]["L0"]
    lines = ["params %d 0 0 %s" % (n, " ".join("0" for _ in range(n))), "init %d" % L0]
    src = []
    remaining, t = L0, 0

    def open_round():
        nonlocal remaining
        a = min(led["allot"], remaining)
        remaining -= a
        caps = [cap_of(rules, p, t) for p in range(n)]
        return "round %d 0 %s %s" % (a, " ".join(map(str, caps)), " ".join(map(str, caps))), a

    allots = {}
    for r in wal:
        op = r["op"]
        if op == "genesis":
            ln, a = open_round()
            allots[t] = a
            lines.append(ln); src.append((r, "genesis"))
        elif op == "tick":
            if r.get("ok"):
                t += 1
                ln, a = open_round()
                allots[t] = a
                lines.append(ln); src.append((r, "tick"))
            else:
                lines.append("skip tick-refused"); src.append((r, None))
        elif op in ("serve", "refer", "resolve", "exit") and not r.get("ok"):
            lines.append("skip %s-refused" % op); src.append((r, "refused"))
        elif op == "serve":
            p, w = int(r["ev"][1]), int(r["ev"][2])
            lines.append("admit %d %d" % (p, w)); src.append((r, "serve"))
        elif op == "refer":
            lines.append("refer %d" % int(r["ev"][1])); src.append((r, "refer"))
        elif op == "resolve":
            p, c = int(r["ev"][1]), bool(r["ev"][2])
            lines.append("resolve %d" % p); src.append((r, "resolve"))
            if c:
                lines.append("exit %d" % p); src.append((None, "removal"))
        elif op == "exit":
            lines.append("exit %d" % int(r["ev"][1])); src.append((r, "exit"))
        else:
            lines.append("skip " + op); src.append((r, None))
    return n, lines, src, allots


def native(exe, lines):
    with tempfile.NamedTemporaryFile("w", suffix=".log", delete=False) as fh:
        fh.write("\n".join(lines) + "\n")
        path = fh.name
    try:
        out = subprocess.run([exe, path], capture_output=True, text=True, check=False)
    finally:
        os.unlink(path)
    rows = []
    for ln in out.stdout.splitlines():
        i, kind, verdict, rem, spent, allot, exp = ln.split(" ")
        rows.append((verdict, int(rem), [int(x) for x in exp.split(",")]))
    return out.returncode, rows


def replay_run(exe, d):
    cfg = json.load(open(os.path.join(d, "config.json")))
    wal = [json.loads(x) for x in open(os.path.join(d, "broker.wal")) if x.strip()]
    n, lines, src, allots = translate(cfg, wal)
    rc, rows = native(exe, lines)
    res = collections.Counter()
    findings = []
    admitted = collections.defaultdict(int)     # round -> units the kernel admitted
    t = 0
    for (r, kind), (verdict, rem, exp) in zip(src, rows):
        if kind in ("genesis", "tick"):
            if kind == "tick":
                t += 1
            if verdict != "ACCEPT":
                findings.append("round %d opening refused by the kernel" % t)
            continue
        if kind == "refused":
            res[(r["op"], "REFUSE", "-", r.get("why", "") or "")] += 1
            continue
        if kind is None:
            continue
        if kind == "removal":
            kind, r = "exit (removal)", {"seq": "-", "ev": ["exit"]}
        res[(kind, "ACCEPT", verdict, "")] += 1
        if kind == "serve":
            admitted[t] += int(r["ev"][2])
        if verdict == "REFUSE":
            findings.append("seq %s: %s %s accepted by the broker, refused by the kernel" % (r["seq"], kind, r["ev"]))
    final = json.load(open(os.path.join(d, "final_state.json")))
    led = final.get("broker", {}).get("ledger", {})
    kern_rem = rows[-1][1] if rows else None
    if "L" in led and kern_rem is not None and led["L"] != kern_rem:
        findings.append("ledger: the broker's remaining L = %s, the kernel's %s" % (led["L"], kern_rem))
    charge = cfg["ledger"]["charge"]
    spent = {int(k): v for k, v in led.get("spent", {}).items()}
    for rt in sorted(set(spent) | set(admitted)):
        if spent.get(rt, 0) != admitted.get(rt, 0) * charge:
            findings.append("ledger: round %d charged %s, the broker admitted %s units (%s)"
                            % (rt, spent.get(rt, 0), admitted.get(rt, 0), admitted.get(rt, 0) * charge))
        if spent.get(rt, 0) > allots.get(rt, 0):
            findings.append("ledger: round %d charged %s over its allotment %s" % (rt, spent.get(rt, 0), allots.get(rt, 0)))
    if rc != 0 or len(rows) != len(src):
        findings.append("native replay failed (status %d)" % rc)
    return res, findings, len(wal)


def main():
    exe, root = sys.argv[1], sys.argv[2]
    outp = sys.argv[3] if len(sys.argv) > 3 else None
    runs = sorted(d for d in glob.glob(os.path.join(root, "*", "*")) if os.path.isfile(os.path.join(d, "broker.wal")))
    by_case = collections.defaultdict(lambda: {"runs": 0, "entries": 0, "pairs": collections.Counter(),
                                               "runs_with_findings": 0, "findings": collections.Counter(),
                                               "example": None})
    for d in runs:
        case = os.path.basename(os.path.dirname(d))
        res, findings, nw = replay_run(exe, d)
        c = by_case[case]
        c["runs"] += 1
        c["entries"] += nw
        c["pairs"].update(res)
        if findings:
            c["runs_with_findings"] += 1
            for f in findings:
                if f.startswith("ledger") and "over its allotment" in f:
                    k = "ledger: over the allotment"
                elif f.startswith("ledger") and "remaining" in f:
                    k = "ledger: remaining"
                elif f.startswith("ledger"):
                    k = "ledger: charge"
                elif "refused by the kernel" in f:
                    k = "broker accepted, kernel refused"
                else:
                    k = f
                c["findings"][k] += 1
            if c["example"] is None:
                c["example"] = "%s: %s" % (os.path.relpath(d, root), findings[0])
    tot = collections.Counter()
    summary = {}
    print("%-34s %5s %7s  %-22s %s" % ("case", "runs", "entries", "runs with findings", "findings by kind"))
    for case in sorted(by_case):
        c = by_case[case]
        for k, v in c["pairs"].items():
            tot[k] += v
        print("%-34s %5d %7d  %-22d %s" % (case, c["runs"], c["entries"], c["runs_with_findings"],
                                           dict(c["findings"]) or "none"))
        if c["example"]:
            print("    e.g. %s" % c["example"])
        summary[case] = {"runs": c["runs"], "entries": c["entries"], "runs_with_findings": c["runs_with_findings"],
                         "findings": dict(c["findings"]), "example": c["example"],
                         "pairs": {"|".join(k): v for k, v in sorted(c["pairs"].items())}}
    print("\nEvents, all runs: (event, broker, kernel, the broker's reason for a refusal): count")
    for k, v in sorted(tot.items()):
        print("  %-60s %7d" % (", ".join(x for x in k if x), v))
    acc = sum(v for k, v in tot.items() if k[1] == "ACCEPT")
    acc_ref = sum(v for k, v in tot.items() if k[1] == "ACCEPT" and k[2] == "REFUSE")
    clean = [c for c in by_case if not c.startswith("mut_")]
    print("\n%d runs; %d events the broker accepted, %d of them refused by the kernel; runs with findings: %d of %d "
          "unmutated, %d of %d mutated" % (len(runs), acc, acc_ref,
                                           sum(by_case[c]["runs_with_findings"] for c in clean),
                                           sum(by_case[c]["runs"] for c in clean),
                                           sum(by_case[c]["runs_with_findings"] for c in by_case if c not in clean),
                                           sum(by_case[c]["runs"] for c in by_case if c not in clean)))
    if outp:
        json.dump({"runs": len(runs), "cases": summary,
                   "totals": {"|".join(k): v for k, v in sorted(tot.items())}}, open(outp, "w"), indent=1)


main()
