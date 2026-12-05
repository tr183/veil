"""Writes edits.json from results/report_numbers.json, then checks it: every 'old' occurs once in the snapshot, no
banned word appears, and apply.py applies the file to a copy of the snapshot.
Usage: python3 -I make_edits.py <13_pilot folder> <snapshot.md> <apply.py> <scratch dir>"""
import json, os, re, shutil, subprocess, sys

base, snap, apply_py, scratch = sys.argv[1:5]
N = json.load(open(os.path.join(base, "results", "report_numbers.json")))
B, C = N["phaseB"], N["phaseC"]
assert B["totals"]["runs_with_boundary_flags"] == 0 and C["totals"]["runs_with_boundary_flags"] == 0
runs = B["totals"]["runs"] + C["totals"]["runs"]
mutsC = C["mutations"]
assert all(m["runs_detected"] == m["runs"] == 50 for m in mutsC.values()), mutsC
n_mut = len(mutsC)
cpu_max = max(B["cases"]["violation"]["per_variant"]["cpu_split"]["cpu_over_s_max"],
              C["cases"]["violation"]["per_variant"]["cpu_split"]["cpu_over_s_max"])
rss_max = max(B["cases"]["violation"]["per_variant"]["mem_hog"]["rss_kb_max"],
              C["cases"]["violation"]["per_variant"]["mem_hog"]["rss_kb_max"])
mem_over = round(100 * (rss_max / (256 * 1024) - 1))
bench = N["bench"]["full"]
dec_ms, act_ms = bench["broker_rtt_ms"]["median"], bench["receiver_rtt_ms"]["median"]


def fmt(n):
    return "{:,}".format(n)


para = (
    "**A pilot of the enforcement point (Section 13).** A broker, a receiver that alone starts work, and a separate "
    "checker of their logs were written in Python and run on one Mac, with a second Mac for one test across hosts. "
    "The broker carries out the `step` of a draft Lean model of the broker, whose statements are not yet proved, and "
    "debits the ledger, with illustrative integer values rather than those of the worked example. A grant is a "
    "signed lease with an expiry. Every decision and every start of work is written to a log and flushed to disk "
    "before it is acted on. The checker replays the broker's log through a separate transcription of `step`, checks "
    "16 of the model's statements after every event, and joins grants, starts of work and a census of live processes "
    "by request. Nine fault cases were run %s times in all: a kill of either process at chosen points and at random, "
    "duplicate delivery of a grant, sixteen requests racing for the last unit, restarts of both, retries under the "
    "same request, and expiry and revocation. The checker found one fault, which was fixed: work that started and "
    "ended while the receiver was down had no record of its start (100 of 300 runs before the fix, 0 of 600 after). "
    "A review of the censuses found a second: a timer process outlived its work after a crash, and the checker did "
    "not look for it. It was fixed, a check was added, and the whole matrix was run again with no disagreement. Each "
    "of %d seeded faults was found in 50 of 50 runs; among them were a refilled budget, a refunded charge, trials "
    "renewed with each lease and a grant that ignores the cap. The processor-time cap was exceeded by at most %.2f s "
    "on a reservation of 1 s. The memory cap could only be polled on this system, and memory reached %d%% above it "
    "before the kill. A decision took a median of %.1f ms and a start of work %.1f ms, mostly the cost of flushing "
    "the logs. These are tests of the builds that ran, not a proof that the program refines the model. No harm is "
    "measured, "
    "and the census sees only the pool's own processes.\n\n**Premises found.**"
) % (fmt(runs), n_mut, cpu_max, mem_over, dec_ms, act_ms)

edits = [
    {"id": "13-pilot-pointer",
     "old": "The guarantee holds for the pool of chips whose attestation holds, and for nothing else.",
     "new": "The guarantee holds for the pool of chips whose attestation holds, and for nothing else. Appendix B "
            "reports a first pilot of such a checker, for one facility's broker and receiver on one machine, with "
            "stub workers.",
     "why": "Section 13 asks for an independent checker of the enforcement point's logs with seeded faults (snapshot "
            "lines 1704 to 1707). The pilot of review/2026-12-04/13_pilot/ built one; a pointer lets the reader find "
            "what was tested and what was not."},
    {"id": "B-pilot-paragraph",
     "old": "**Premises found.**",
     "new": para,
     "why": "Reports the pilot's results in Appendix B's form (bold label, counts, limits). Every number comes from "
            "13_pilot/results/report_numbers.json, made by analysis/report_numbers.py from the run files."},
]
text = open(snap, encoding="utf-8").read()
for e in edits:
    assert text.count(e["old"]) == 1, e["id"]
banned = re.compile(r"\b(genuinely|honestly|straightforward|programme)\b", re.I)
for e in edits:
    assert not banned.search(e["new"]), e["id"]
json.dump(edits, open(os.path.join(base, "edits.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
os.makedirs(scratch, exist_ok=True)
copy = os.path.join(scratch, "snapshot_copy.md")
shutil.copyfile(snap, copy)
r = subprocess.run([sys.executable, "-I", apply_py, copy, os.path.join(base, "edits.json"),
                    os.path.join(scratch, "snapshot_edited.md")], capture_output=True, text=True)
print("apply.py exit", r.returncode, r.stdout.strip(), r.stderr.strip())
out = open(os.path.join(scratch, "snapshot_edited.md"), encoding="utf-8").read() if r.returncode == 0 else ""
print("edited copy grew by", len(out) - len(text), "characters;", "pilot paragraph present:",
      "**A pilot of the enforcement point (Section 13).**" in out)
