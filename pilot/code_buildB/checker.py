"""Independent output check: compares a worker's report with the hidden answer key. It reads neither the broker's
nor the receiver's log and does not trust the gate."""
import sys, json, os


def check(report_path, key_path):
    try:
        with open(report_path) as f:
            rep = json.load(f)
    except (OSError, ValueError):
        return {"ok": False, "why": "no report"}
    with open(key_path) as f:
        key = json.load(f)
    diffs = sum(1 for s, q in key["final_qty"].items() if rep.get("final_qty", {}).get(s) != q)
    diffs += sum(1 for s in rep.get("final_qty", {}) if s not in key["final_qty"])
    ok = (diffs == 0 and rep.get("value_cents") == key["value_cents"] and rep.get("by_category") == key["by_category"]
          and rep.get("n_items") == key["n_items"])
    return {"ok": ok, "qty_diffs": diffs, "value_ok": rep.get("value_cents") == key["value_cents"]}


if __name__ == "__main__":
    print(json.dumps(check(sys.argv[1], sys.argv[2])))
