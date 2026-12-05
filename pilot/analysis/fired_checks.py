"""Lists every reconciler flag kind that fired in any result file, and where. Usage: python3 -I fired_checks.py <13_pilot>"""
import json, glob, os, sys

base = sys.argv[1]
fired = {}
for f in sorted(glob.glob(os.path.join(base, "results", "*", "*.json"))):
    try:
        d = json.load(open(f))
    except ValueError:
        continue
    if not isinstance(d, dict) or "summary" not in d:
        continue
    ph = os.path.basename(os.path.dirname(f))
    for k in d["summary"].get("by_kind", {}):
        fired.setdefault(k, set()).add(ph + ":" + d["summary"]["case"])
out = {k: sorted(v) for k, v in sorted(fired.items())}
json.dump(out, open(os.path.join(base, "results", "fired_checks.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
