"""Counts, in every world of a case, sentinel processes that a final census saw alive after the receiver had recorded
the end of their grant's task (orphaned sentinels), at two margins: any time after the end record, and more than the
reconciler's GRACE (1.0 s) after it. Reads only census files and receiver logs.
Usage: python3 -I -B scan_sentinels.py [worlds dir]"""
import os, sys, json, glob

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT, read_wal, load_json

GRACE = 1.0
base = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "worlds")
out = {}
for case_dir in sorted(glob.glob(os.path.join(base, "*"))):
    case = os.path.basename(case_dir)
    row = {"runs": 0, "runs_with_orphan_any": 0, "runs_with_orphan_past_grace": 0, "example": None}
    for wd in sorted(glob.glob(os.path.join(case_dir, "*"))):
        row["runs"] += 1
        ended = {}
        for x in read_wal(os.path.join(wd, "receiver.wal"))[0]:
            if x["k"] == "ended":
                ended[x["gid"]] = x["ts"]
        anyhit = late = 0
        for f in glob.glob(os.path.join(wd, "census", "*final.json")):
            c = load_json(f)
            for p in c["procs"]:
                if p["role"] == "sentinel" and p["gid"] in ended and c["t"] > ended[p["gid"]]:
                    anyhit += 1
                    if c["t"] > ended[p["gid"]] + GRACE:
                        late += 1
                    if row["example"] is None:
                        row["example"] = "%s %s pid %s, %.2f s after end" % (
                            os.path.relpath(wd, base), p["gid"], p["pid"], c["t"] - ended[p["gid"]])
        row["runs_with_orphan_any"] += 1 if anyhit else 0
        row["runs_with_orphan_past_grace"] += 1 if late else 0
    out[case] = row
print(json.dumps({"cases_scanned": len(out), "runs_scanned": sum(v["runs"] for v in out.values()),
                  "cases_with_orphans": {k: v for k, v in out.items() if v["runs_with_orphan_any"]}}, indent=1))
