"""Fills the build C matrix and the seeded-fault table into REPORT.md from results/phaseC/matrix.md and
results/report_numbers.json. Usage: python3 -I fill_report.py <13_pilot folder>"""
import json, os, sys

base = sys.argv[1]
R = os.path.join(base, "REPORT.md")
N = json.load(open(os.path.join(base, "results", "report_numbers.json")))
s = open(R).read()

mC = open(os.path.join(base, "results", "phaseC", "matrix.md")).read().split("\n\n")[0].strip()
C, B = N["phaseC"], N["phaseB"]
t = C["totals"]
xc = N["xhost"].get("phaseC", {})
cpu = C["cases"]["violation"]["per_variant"]
lk = C["cases"]["lease"]["kill_latency_s"]
orph = (N.get("orphan_sentinels") or {}).get("phaseC") or {}
lines = [mC, "",
         "**Totals (build C):**",
         "- %s runs and %s activations." % ("{:,}".format(t["runs"]), "{:,}".format(t["activations"])),
         "- %s outputs passed the check and %d failed." % ("{:,}".format(t["outputs_ok"]), t["outputs_bad"]),
         "- %s events replayed, with %d decision disagreements." % ("{:,}".format(t["events_replayed"]),
                                                                 t["decision_disagreements"]),
         "- %d harness errors." % t["harness_errors"],
         "",
         "**Caps and kills (build C):**",
         "- `cpu_split` was over by %.2f s at the median and %.2f s at the max. `cpu_hog` was over by %.3f s at the max."
         % (cpu["cpu_split"]["cpu_over_s_median"], cpu["cpu_split"]["cpu_over_s_max"], cpu["cpu_hog"]["cpu_over_s_max"]),
         "- `mem_hog` peak RSS was %s KB at the median and %s KB at the max, against the 262,144 KB cap."
         % ("{:,}".format(int(cpu["mem_hog"]["rss_kb_median"])), "{:,}".format(cpu["mem_hog"]["rss_kb_max"])),
         "- Lease kill latency, median / max:"]
lines += ["  - %s: %.3f / %.3f s" % (v.replace("_", ", "), x["median"], x["max"]) for v, x in sorted(lk.items())]
lines += [""]
if xc:
    left = xc["left_on_m42_killed"]
    lines.append("**Cross-host (build C):** %d runs, %d with boundary flags, flags by kind %s. Leftover processes "
                 "killed on m42 by the cleanup, per run: %s." % (
                     xc["runs"], xc["runs_with_boundary_flags"], json.dumps(xc["by_kind"]) if xc["by_kind"] else "none",
                     ", ".join(str(x) for x in left)))
    lines.append("")
if orph:
    lines.append("**The orphan scan of build C's worlds** (`results/phaseC/orphan_sentinels_buildC.json`): %d worlds "
                 "scanned. Cases with a sentinel alive after its grant's end record: %s." % (
                     orph["runs_scanned"], json.dumps({k: v["runs_with_orphan_any"]
                                                       for k, v in orph["cases_with_orphans"].items()})
                     if orph["cases_with_orphans"] else "none"))
s = s.replace("<!-- C_MATRIX -->", "\n".join(lines).strip())

scen = {}
for row in open(os.path.join(base, "results", "phaseB", "matrix.md")).read().split("\n"):
    if row.startswith("| ") and not row.startswith("| case") and not row.startswith("| seeded"):
        cells = [c.strip() for c in row.strip("|").split("|")]
        if len(cells) == 5:
            scen[cells[0]] = cells[1]
mt = ["| seeded fault | scenario (build B) | build B: runs detected / runs | build B: flags | build C: runs detected / runs | build C: flags |",
      "| --- | --- | --- | --- | --- | --- |"]
names = sorted(set(k[4:] for k in list(B["mutations"]) + list(C["mutations"])))
for n in names:
    b, c = B["mutations"].get("mut_" + n), C["mutations"].get("mut_" + n)
    mt.append("| `%s` | %s | %s | %s | %s | %s |" % (
        n, scen.get(n, "receiver killed after `activated`; the grant ended while it was down" if n == "keep_sentinels" else ""),
        "%d / %d" % (b["runs_detected"], b["runs"]) if b else "not in build B",
        json.dumps(b["by_kind"]) if b else "-",
        "%d / %d" % (c["runs_detected"], c["runs"]) if c else "-",
        json.dumps(c["by_kind"]) if c else "-"))
s = s.replace("<!-- MUT_TABLE -->", "\n".join(mt))
open(R, "w").write(s)
print("filled")
