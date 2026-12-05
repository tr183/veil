"""Replaces Section 1 of REPORT.md with the findings ranked by importance, numbers from results/report_numbers.json.
Usage: python3 -I write_section1.py <13_pilot folder>"""
import json, os, sys

base = sys.argv[1]
R = os.path.join(base, "REPORT.md")
N = json.load(open(os.path.join(base, "results", "report_numbers.json")))
A, B, C = N["phaseA"], N["phaseB"], N["phaseC"]
f = lambda n: "{:,}".format(n)
ev = B["totals"]["events_replayed"] + C["totals"]["events_replayed"]
runs = B["totals"]["runs"] + C["totals"]["runs"]
acts = B["totals"]["activations"] + C["totals"]["activations"]
outs = B["totals"]["outputs_ok"] + C["totals"]["outputs_ok"]
vb, vc = B["cases"]["violation"]["per_variant"], C["cases"]["violation"]["per_variant"]
rss_max = max(vb["mem_hog"]["rss_kb_max"], vc["mem_hog"]["rss_kb_max"])
cpu_max = max(vb["cpu_split"]["cpu_over_s_max"], vc["cpu_split"]["cpu_over_s_max"])
xc = N["xhost"]["phaseC"]
bench = N["bench"]["full"]
nmutC = len(C["mutations"])
sec = """## 1. Findings, ranked by importance

1. **The broker conforms to the Lean `step`, and the logs reconcile under every injected fault (Sections 3, 4 and 7).**
   - **The runs.** Builds B and C ran %s fault runs in all. They made %s activations, and %s worker outputs passed
     the hidden-key check, with none failing. A separate transcription of `step` replayed %s broker events and agreed
     with every decision. In every run it ended in the broker's live state and in its persisted snapshot.
   - **The joins.** After the phase A fix, no run had an activation without a grant, a double activation, a denial
     after issue, an activation after expiry, a live worker outside the broker's account, or drift across a restart.
     That holds in build B (%s runs) and in build C (%s runs).
   - **The three traces** have 0 boundary flags.
   - **Evidence.** `results/phaseB/`, `results/phaseC/`, `raw_traces/`.
2. **The checker finds faults when they are there (Section 4.4).**
   - In build C, each of %d seeded faults was found in 50 of 50 runs. Four of them are Section 13's named faults
     (snapshot lines 1704 to 1707). The fifth, "an allotment released early", was not seeded.
   - Eleven of the 16 Broker-statement monitors never fired in any run, seeded faults included, so their power is
     untested.
   - **Fix.** Seed one fault per statement.
3. **A real fault: an activation the receiver's log never recorded (Section 5, item 1).**
   - **What.** A receiver killed between the spawn and its `activated` record left a worker that ran and ended with no
     activation record. It happened in 100 of 300 phase A runs, and was 0 of 600 in build B and 0 of 600 in build C.
   - **Fix.** Recovery writes `activated` from the worker's start marker.
   - **What a proof needs.** The model must count the start marker as part of the log, or must allow "activated,
     unrecorded" (Section 10, item 3).
4. **The meter is authentic for CPU only, and only up to polling (Section 5, items 3, 5 and 6).**
   - **CPU.** RLIMIT_CPU held a single process to within 0.05 s. A group of processes overshot its 1 s reservation by
     up to %.2f s, so `c/r` in Proposition 13.1 (line 1710) was up to %.2f here.
   - **Memory.** macOS refuses memory rlimits. RSS polling let a process reach %s KB, %d%% above the 262,144 KB cap,
     before the kill.
   - **Lost readings.** The meter is lost for a task that ends while the receiver is down.
   - **Fix.** Kernel limits (cgroups, a virtual machine), which need privileges this pilot did not have.
5. **The final inventory had a blind spot: orphaned sentinels (Section 5, item 4).**
   - **What.** After a receiver crash, a lease's sentinel outlived the end of its work. This happened in 200 of 600
     build B `receiver_kill` runs and 18 of 20 cross-host runs. The reconciler did not look at sentinels.
   - **Fix.** Build C fixes the leak and adds the check `sentinel_after_end` and the seeded fault `keep_sentinels`. In
     build C: 0 flags in the matrix, 0 boundary flags in %d cross-host runs, and the fault found in 50 of 50 runs.
6. **The census covers only tagged processes (Section 5, item 8).**
   - **What.** This is the pilot's form of "the pool of chips whose attestation holds" (line 1707). A worker that
     drops the pool's environment tags would be outside it. That was not tested.
   - **Fix.** A per-pool user ID or a container.
7. **Overhead is dominated by flushing the logs (Section 6).**
   - **The figures.** A decision has a median of %.2f ms and an activation %.2f ms, with F_FULLFSYNC.
   - **Under a burst.** The receiver falls behind: activation to end took a median of %.1f s over 1,000 back-to-back
     activations, against 0.11 s when paced.
   - **Fix.** Event-driven reaping and one timer for all leases.
8. **These are tests, not a proof (Sections 9 and 10).**
   - The Lean model stops at admission (Broker.md line 72), and its statements are still `sorry`.
   - A refinement proof needs a model with leases, execution and crashes, an abstraction function with stutter steps,
     stated platform assumptions, and verified code or a model-checked design.

""" % (f(runs), f(acts), f(outs), f(ev), f(B["totals"]["runs"]), f(C["totals"]["runs"]), nmutC, cpu_max, 1 + cpu_max,
       f(rss_max), round(100 * (rss_max / 262144 - 1)), xc["runs"], bench["broker_rtt_ms"]["median"],
       bench["receiver_rtt_ms"]["median"], bench["activation_to_end_ms"]["median"] / 1000)
s = open(R).read()
i, j = s.index("## 1. "), s.index("## 2. What was built")
s = s[:i] + sec + s[j:]
open(R, "w").write(s)
print("section 1 written")
