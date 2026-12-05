"""Appendix B's log and its seven seeded faults, replayed entry by entry through the native kernel and compared with the
Python transcriptions. Standard library only.

    python3 -I examples/kernel_replay_compare.py EXE DIR

EXE is the native program `veil-kernel` (`lake build veil-kernel`; VeilApp/Main.lean), whose step `Veil.KernelExec.xstep`
is `Veil.KernelLimits.step` by `Veil.Capstone.xstep_eq`. DIR holds what `examples/worked_installation_export.py --export
DIR` writes: for each case a log in the program's line format and, for each entry, the state the log records and the
verdicts and states of the script's two transcriptions of the step (the seats' `step` and the auditor's `audit_step`).
For each entry the comparison asks: do the native kernel and both transcriptions give the same verdict (accept,
refuse, or not a kernel event), and the same state after it (remaining, allotted in all, the round's allotment, the
admitted exposures); and, where the log records a state, does the native replay reach it. Prints one block per case and
a summary; exits 0 only if the three implementations agree on every entry of every case.
"""
import json
import os
import subprocess
import sys


def native(exe, path):
    out = subprocess.run([exe, path], capture_output=True, text=True, check=False)
    rows = []
    for ln in out.stdout.splitlines():
        i, kind, verdict, rem, spent, allot, exp = ln.split(" ")
        rows.append([verdict, int(rem), int(spent), int(allot), [int(x) for x in exp.split(",")]])
    return out.returncode, rows


def main():
    exe, d = sys.argv[1], sys.argv[2]
    cases = ["log"] + ["fault%d" % k for k in range(1, 8)]
    all_agree = True
    summary = []
    for name in cases:
        data = json.load(open(os.path.join(d, name + ".json")))
        rc, nat = native(exe, os.path.join(d, name + ".log"))
        ents = data["entries"]
        disagree, refused, logged_off = [], [], []
        nk = 0
        for i, (e, nrow) in enumerate(zip(ents, nat)):
            if nrow[0] != "SKIP":
                nk += 1
            if nrow != e["seats"] or nrow != e["auditor"]:
                disagree.append(i)
            if nrow[0] == "REFUSE":
                refused.append(i)
            lr, ls = e["logged"]
            if lr is not None and nrow[0] == "ACCEPT" and (lr, ls) != (nrow[1], nrow[2]):
                logged_off.append(i)
        ok = rc == 0 and len(nat) == len(ents) and not disagree
        all_agree &= ok
        summary.append(dict(case=name, entries=len(ents), kernel_events=nk, agree=ok, refused=refused,
                            logged_state_differs=logged_off, disagreements=disagree))
        print("%s: %d entries, %d kernel events; native = seats' step = auditor's step on every entry: %s"
              % (name, len(ents), nk, "yes" if ok else "NO (entries %s)" % disagree))
        print("  refused by the kernel: %s" % (", ".join("entry %d (%s)" % (i, ents[i]["kind"]) for i in refused)
                                             or "none"))
        print("  logged state differs from the native replay: %s"
              % (", ".join("entry %d: logged %s, replay %s" % (i, ents[i]["logged"][0], nat[i][1]) for i in logged_off)
                 or "none"))
        kinds = sorted({ents[i]["kind"] for i in range(len(ents)) if nat[i][0] == "SKIP"})
        print("  entries that are not kernel events: %s" % ", ".join(kinds))
    final = {name: (s["refused"], s["logged_state_differs"]) for name, s in zip(cases, summary)}
    print("summary: the three implementations agree on every entry of every case: %s" % ("yes" if all_agree else "NO"))
    caught = [s["case"] for s in summary if s["refused"] or s["logged_state_differs"]]
    print("cases in which the native replay finds a refusal or a logged state it does not reach: %s"
          % (", ".join(caught) or "none"))
    sys.exit(0 if all_agree else 1)


main()
