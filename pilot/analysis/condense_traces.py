"""Writes the trace step logs without the client's 'state' polling rows. Reads results/final/traces_tables.json.
Usage: python3 -I condense_traces.py <13_pilot folder>"""
import json, sys, os
base = sys.argv[1]
d = json.load(open(os.path.join(base, "results", "final", "traces_tables.json")))
out = []
for name in ("accepted", "denied", "retried"):
    steps = d[name]["steps"]
    kept = [s for s in steps if not (s[1].startswith("client->") and s[2] == "state")]
    out.append("#### Steps: %s (%d of %d rows; the client's state polls left out)\n" % (name, len(kept), len(steps)))
    out.append("| t (s) | source | record | reply |\n| --- | --- | --- | --- |")
    for t, src, rec, rep in kept:
        out.append("| %.3f | %s | %s | %s |" % (t, src, str(rec).replace("|", "/"), rep))
    out.append("")
open(os.path.join(base, "results", "final", "traces_steps_condensed.md"), "w").write("\n".join(out) + "\n")
