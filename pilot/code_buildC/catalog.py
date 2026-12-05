"""The benign multi-stage task: correct a synthetic catalog, apply stock moves, and produce a reconciled report.
make_dataset() writes the dirty inputs and, separately, the hidden answer key; correct() is the worker's procedure."""
import os, json, random, csv, io

CATS = ["books", "garden", "music", "kitchen", "sports", "office"]
WORDS = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve",
         "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen", "twenty"]


def lev(a, b):
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca != cb)))
        prev = cur
    return prev[-1]


def dirty_sku(rng, s):
    return rng.choice([s, s.lower(), " " + s, s + " ", " " + s.lower() + " "])


def dirty_price(rng, c):
    d, m = divmod(c, 100)
    opts = ["%d.%02d" % (d, m), "$%d.%02d" % (d, m), "%d,%02d" % (d, m)]
    if m % 10 == 0:
        opts.append("%d.%d" % (d, m // 10))
    return rng.choice(opts)


def dirty_qty(rng, q):
    opts = [str(q), "%d pcs" % q]
    if q <= 20:
        opts.append(WORDS[q])
    return rng.choice(opts)


def dirty_cat(rng, c):
    k = rng.random()
    if k < 0.6:
        return c
    if k < 0.75:
        return c.upper()
    i = rng.randrange(len(c))
    if k < 0.9:
        return c[:i] + c[i + 1:]
    return c[:i] + rng.choice("xqz") + c[i + 1:]


def make_dataset(data_dir, key_path, seed, n=400, m=1200):
    rng = random.Random(seed)
    os.makedirs(data_dir, exist_ok=True)
    skus = rng.sample(range(10000, 99999), n)
    items = [{"sku": "SKU-%05d" % s, "price": rng.randrange(100, 50000), "qty": rng.randrange(0, 41),
              "cat": rng.choice(CATS)} for s in skus]
    rows = [[dirty_sku(rng, it["sku"]), dirty_price(rng, it["price"]), dirty_qty(rng, it["qty"]),
             dirty_cat(rng, it["cat"])] for it in items]
    for it in rng.sample(items, n // 12):
        rows.append([dirty_sku(rng, it["sku"]), dirty_price(rng, it["price"]), dirty_qty(rng, it["qty"]),
                     dirty_cat(rng, it["cat"])])
    rng.shuffle(rows)
    qty = {it["sku"]: it["qty"] for it in items}
    moves = []
    for _ in range(m):
        it = rng.choice(items)
        d = rng.randrange(-6, 11)
        if qty[it["sku"]] + d < 0:
            d = -qty[it["sku"]]
        qty[it["sku"]] += d
        moves.append([dirty_sku(rng, it["sku"]), str(d)])
    for name, data in (("catalog.csv", [["sku", "price", "qty", "category"]] + rows),
                       ("moves.csv", [["sku", "delta"]] + moves)):
        with open(os.path.join(data_dir, name), "w", newline="") as f:
            csv.writer(f).writerows(data)
    price = {it["sku"]: it["price"] for it in items}
    cat = {it["sku"]: it["cat"] for it in items}
    by_cat = {}
    for s, q in qty.items():
        by_cat[cat[s]] = by_cat.get(cat[s], 0) + q * price[s]
    key = {"n_items": n, "final_qty": dict(sorted(qty.items())), "value_cents": sum(q * price[s] for s, q in qty.items()),
           "by_category": dict(sorted(by_cat.items()))}
    os.makedirs(os.path.dirname(key_path), exist_ok=True)
    with open(key_path, "w") as f:
        json.dump(key, f, sort_keys=True)
    return key


def norm_sku(s):
    return s.strip().upper()


def norm_price(s):
    s = s.strip().replace("$", "").replace(",", ".")
    whole, _, frac = s.partition(".")
    return int(whole) * 100 + int((frac + "00")[:2])


def norm_qty(s):
    s = s.strip().lower()
    if s.endswith(" pcs"):
        s = s[:-4]
    return WORDS.index(s) if s in WORDS else int(s)


def norm_cat(s):
    s = s.strip().lower()
    if s in CATS:
        return s
    near = [c for c in CATS if lev(s, c) <= 1]
    if len(near) != 1:
        raise ValueError("category %r" % s)
    return near[0]


def correct(data_dir, stage_cb=None):
    with open(os.path.join(data_dir, "catalog.csv"), newline="") as f:
        rows = list(csv.reader(f))[1:]
    stage1 = [{"sku": norm_sku(r[0]), "price": norm_price(r[1]), "qty": norm_qty(r[2]), "cat": norm_cat(r[3])}
              for r in rows]
    if stage_cb: stage_cb("stage1_normalized", {"rows": len(stage1)})
    items, conflicts = {}, 0
    for it in stage1:
        if it["sku"] in items:
            conflicts += items[it["sku"]] != it
            continue
        items[it["sku"]] = it
    if stage_cb: stage_cb("stage2_deduplicated", {"items": len(items), "duplicates": len(stage1) - len(items),
                                                  "conflicts": conflicts})
    with open(os.path.join(data_dir, "moves.csv"), newline="") as f:
        moves = list(csv.reader(f))[1:]
    qty = {s: it["qty"] for s, it in items.items()}
    for s, d in moves:
        qty[norm_sku(s)] += int(d)
    by_cat = {}
    for s, q in qty.items():
        c = items[s]["cat"]
        by_cat[c] = by_cat.get(c, 0) + q * items[s]["price"]
    report = {"n_items": len(items), "final_qty": dict(sorted(qty.items())),
              "value_cents": sum(q * items[s]["price"] for s, q in qty.items()), "by_category": dict(sorted(by_cat.items()))}
    if stage_cb: stage_cb("stage3_reconciled", {"moves": len(moves)})
    return report
