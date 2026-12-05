"""Proposition 14.4, parts 1 and 4: the unit of a "review"; the switch threshold.
Run: python3 -I exchange_units.py > exchange_units.out     (standard library only; exact fractions)

Extends examples/spillover.py, parts D and E (it would be added there as parts D2 and E2; their numbers are unchanged).

Sections
 1. A bundled example: a review bought for a whole class costs as many slots as the class has requests.
 2. Brute force: unit slots (Proposition 14.4, part 1), bundles of unequal size, and the priced test
    (Lean statement priced_allocation_le).
 3. Part 4: the three thresholds on the paper's box, with shared and with separate inputs; a ratio of 9.
 4. Part 4: separate inputs are sufficient for the two tests to agree, not necessary (an example v_a, v_b).
 5. The direction of the worked sentence after Proposition 14.4.
"""
from fractions import Fraction as F
from itertools import product
import random


def f(x, k=4):
    return f'{float(x):.{k}g}'


def saving(delta, k):
    """Class j, given k[j] reviews (layers), saves its first k[j] steps."""
    return sum(sum(delta[j][:k[j]]) for j in range(len(k)))


def slot_saving(delta, w, x):
    """Slots x[j] given to class j buy x[j] // w[j] whole layers (a layer covers every request of the class)."""
    return saving(delta, [x[j] // w[j] for j in range(len(x))])


# ---------------------------------------------------------------- 1
print("== 1. A bundled example")
delta = [[F(3, 10), F(0), F(0)], [F(8, 10), F(0), F(0)]]     # steps of class 1 (one request) and class 2 (two requests)
w = [1, 2]                                                    # slots a layer costs: the class's number of requests
K = 2
print('  two slots; class 1 has one request, a review of it saves 0.3; class 2 has two requests, a review of both'
      ' saves 0.8 in all (0.4 each); further reviews save nothing; the steps never rise and the hazards add')
allocs = [x for x in product(range(K + 1), repeat=2) if sum(x) == K]
for x in allocs:
    moves = []
    for jf in range(2):
        for jt in range(2):
            if jf != jt and x[jf] > 0:
                y = list(x); y[jf] -= 1; y[jt] += 1
                moves.append(slot_saving(delta, w, y))
    loc = all(mv <= slot_saving(delta, w, x) for mv in moves)
    print(f'  slots {x}: layers {tuple(x[j] // w[j] for j in range(2))}, saves {slot_saving(delta, w, x)};'
          f' no move of one slot improves it: {loc}')
best = max(slot_saving(delta, w, x) for x in allocs)
x0 = (2, 0)
assert slot_saving(delta, w, x0) == F(3, 10) and best == F(8, 10)
print(f'  so the allocation {x0} passes the test of part 1 and saves {slot_saving(delta, w, x0)}; the least hazard'
      f' saves {best}')
print('  read with one unit of K per class-wide review (the count of the Lean statement exchange_optimal):'
      f' k = (1, 1) passes the test and "saves" {saving(delta, (1, 1))}, but it needs {w[0] + w[1]} slots of {K}')
# per request (unit slots): class 2's two requests are two units, each with step 0.4
d_unit = [[F(3, 10), F(0)], [F(4, 10), F(0)], [F(4, 10), F(0)]]
un = [k for k in product(range(K + 1), repeat=3) if sum(k) == K]
bu = max(saving(d_unit, k) for k in un)
for k in un:
    loc = all(saving(d_unit, [k[i] - (i == a) + (i == b) for i in range(3)]) <= saving(d_unit, k)
              for a in range(3) for b in range(3) if a != b and k[a] > 0)
    assert loc == (saving(d_unit, k) == bu)
print(f'  per request (three units of one slot each): no single move improves exactly the least allocations;'
      f' the least saves {bu}')

# ---------------------------------------------------------------- 2
print('\n== 2. Brute force (seed 20261204)')
random.seed(20261204)


def steps(J, depth):
    """Random steps that never rise and are never negative: X_j (iota_j(i) - iota_j(i+1)) with iota = s + (1-s) r^i."""
    out = []
    for _ in range(J):
        X = F(random.randint(1, 20))
        r = F(random.randint(5, 60), 100)
        s = F(random.randint(0, 3), 100)
        out.append([X * (1 - s) * (r ** i - r ** (i + 1)) for i in range(depth)])
    return out


unit_bad = unit_tot = 0
bund_loc_not_opt = bund_inst = 0
priced_viol = priced_full = priced_idle = opt_without_price = opt_tot = 0
for trial in range(400):
    J, K = 3, 6
    d = steps(J, K + 1)
    # (i) unit slots: an allocation of exactly K is least iff no move of one review improves it
    al = [k for k in product(range(K + 1), repeat=J) if sum(k) == K]
    opt = max(saving(d, k) for k in al)
    for k in al:
        loc = all(saving(d, [k[i] - (i == a) + (i == b) for i in range(J)]) <= saving(d, k)
                  for a in range(J) for b in range(J) if a != b and k[a] > 0)
        unit_tot += 1
        unit_bad += loc != (saving(d, k) == opt)
    # (ii) bundles: a layer on class j costs w[j] slots
    w = [random.randint(1, 3) for _ in range(J)]
    sl = [x for x in product(range(K + 1), repeat=J) if sum(x) == K]
    opt_b = max(slot_saving(d, w, x) for x in sl)
    bund_inst += 1
    found = False
    for x in sl:
        loc = all(slot_saving(d, w, [x[i] - (i == a) + (i == b) for i in range(J)]) <= slot_saving(d, w, x)
                  for a in range(J) for b in range(J) if a != b and x[a] > 0)
        if loc and slot_saving(d, w, x) < opt_b:
            found = True
    bund_loc_not_opt += found
    # (iii) the priced test on layer allocations k with cost sum w[j] k[j] <= K
    lay = [k for k in product(range(K + 1), repeat=J) if sum(w[j] * k[j] for j in range(J)) <= K]
    opt_l = max(saving(d, k) for k in lay)
    assert opt_l == opt_b
    for k in lay:
        used = [d[j][i] / w[j] for j in range(J) for i in range(k[j])]
        unused = [d[j][i] / w[j] for j in range(J) for i in range(k[j], K + 1)]
        lo, hi = max(unused + [F(0)]), (min(used) if used else None)
        has_price = hi is None or lo <= hi
        cost = sum(w[j] * k[j] for j in range(J))
        if saving(d, k) == opt_l:
            opt_tot += 1
            opt_without_price += not has_price
        if has_price:
            lam = lo                                   # the least price that separates
            gap = opt_l - saving(d, k)
            priced_viol += gap > lam * (K - cost)
            if cost == K:
                priced_full += 1
                assert gap == 0
            else:
                priced_idle += 1
print(f'  unit slots, 400 instances (3 units, 6 reviews, {unit_tot} allocations of exactly 6): "no move of one review'
      f' improves it" and "least" disagree on {unit_bad}')
print(f'  bundles of 1-3 slots a layer: instances with an allocation that no move of one slot improves and that is'
      f' not least: {bund_loc_not_opt} of {bund_inst}')
print(f'  priced test (a price per slot separates used from unused steps): saving within price x idle slots of the'
      f' least: violations {priced_viol}; priced allocations using all 6 slots (all least): {priced_full}; with idle'
      f' slots: {priced_idle}')
print(f'  least allocations with no separating price (the test is sufficient, not necessary): {opt_without_price}'
      f' of {opt_tot}')
assert unit_bad == 0 and priced_viol == 0 and bund_loc_not_opt > 0

# ---------------------------------------------------------------- 3
print('\n== 3. Part 4: the three thresholds on the box rho in [0.12, 0.154], s in [0, 0.01]')
rlo, rhi, slo, shi = F(12, 100), F(154, 1000), F(0), F(1, 100)
grid = [rlo + (rhi - rlo) * F(i, 200) for i in range(201)]
sgrid = [slo + (shi - slo) * F(i, 20) for i in range(21)]


def va(r, s):            # the saving displaced: a second authorizer, per unit of exposure
    return (1 - s) * r * (1 - r)


def vb(r, s):            # the new saving: a third authorizer, per unit of exposure
    return (1 - s) * r * r * (1 - r)


corner = va(rhi, shi) / vb(rhi, shi)
point_shared = max(va(r, s) / vb(r, s) for r in grid for s in sgrid)
ends = max(va(r, s) for r in grid for s in sgrid) / min(vb(r, s) for r in grid for s in sgrid)
point_rho_sep = max(va(r1, s) / vb(r2, s) for r1 in grid[::10] for r2 in grid[::10] for s in sgrid)
point_all_sep = max(va(r1, s1) / vb(r2, s2) for r1 in grid[::10] for r2 in grid[::10]
                    for s1 in sgrid[::5] for s2 in sgrid[::5])
print('  R = exposure of the class that gains the third authorizer over that of the class that loses its second')
print(f'  corner (the least-hazard rule, the upper end of every input): the move is made above R = {f(corner)} = 1/rho at the upper end'
      f' ({corner})')
print(f'  pointwise (the bound falls at every point of the box), rho and s shared by the two classes: above'
      f' {f(point_shared)} = 1/rho at the lower end ({point_shared})')
print(f'  separate ends (least new saving against largest saving displaced): above {f(ends)} ({ends})')
print(f'  pointwise when the two classes have separate rho and share s: above {f(point_rho_sep)};'
      f' when they share neither: above {f(point_all_sep)}')
assert corner == 1 / rhi and point_shared == 1 / rlo and point_all_sep == ends
assert point_shared < point_rho_sep < ends
R = F(9)
pw = all(R * vb(r, s) > va(r, s) for r in grid for s in sgrid)
en = R * min(vb(r, s) for r in grid for s in sgrid) > max(va(r, s) for r in grid for s in sgrid)
least_gain = min(R * vb(r, s) - va(r, s) for r in grid for s in sgrid)
print(f'  at R = 9: corner moves {R > corner}; pointwise holds {pw} (least gain per unit {f(least_gain)}, at rho ='
      f' {f(rlo)}); separate ends pass {en} (least new saving {f(R * min(vb(r, s) for r in grid for s in sgrid))}'
      f' against largest displaced {f(max(va(r, s) for r in grid for s in sgrid))})')
assert pw and not en
for R in (F(7), F(9), F(10), F(11)):
    print(f'  R = {R}: corner {R > corner}; pointwise shared {R > point_shared}; pointwise with separate rho'
          f' {R > point_rho_sep}; separate ends {R > ends}')

# ---------------------------------------------------------------- 4
print('\n== 4. Part 4: when the two tests agree')
xs = [F(i, 100) for i in range(101)]
a_, b_ = (lambda x: 1 + x), (lambda x: 4 - x)
mn_diff = min(b_(x) - a_(x) for x in xs)
print(f"  the example v_a = 1 + x, v_b = 4 - x on [0, 1] (one shared input): least of v_b - v_a = {mn_diff};"
      f' least v_b - largest v_a = {min(map(b_, xs)) - max(map(a_, xs))}; equal: '
      f'{mn_diff == min(map(b_, xs)) - max(map(a_, xs))} (x = 1 gives v_b its least and v_a its largest value)')
a2, b2 = (lambda x: 10 * x), (lambda x: 10 * x + 1)
print(f'  v_a = 10x, v_b = 10x + 1 on [0, 1]: least of v_b - v_a = {min(b2(x) - a2(x) for x in xs)};'
      f' least v_b - largest v_a = {min(map(b2, xs)) - max(map(a2, xs))}: the second test is strictly stronger')
ok = True
for _ in range(20000):
    n = random.randint(1, 5)
    A = [F(random.randint(-9, 9)) for _ in range(n)]
    B = [F(random.randint(-9, 9)) for _ in range(n)]
    gap_point = min(y - x for x, y in zip(A, B))
    gap_ends = min(B) - max(A)
    common = any(B[i] == min(B) and A[i] == max(A) for i in range(n))
    ok &= gap_point >= gap_ends and ((gap_point == gap_ends) == common)
print('  on 20,000 random finite boxes: least(v_b - v_a) >= least v_b - largest v_a, with equality exactly when one'
      ' point gives v_b its least and v_a its largest value:', ok)
assert ok

# ---------------------------------------------------------------- 5
print('\n== 5. The direction of the worked sentence')
s, q, d = F(1, 100), F(6, 100), F(9, 10)
rho = q + (1 - q) * (1 - d)
io = lambda k: s + (1 - s) * rho ** k
v3, v2 = io(2) - io(3), io(1) - io(2)
print(f'  the third authorizer saves {f(v3, 3)} per unit, the second {f(v2, 3)}; ratio {f(v2 / v3, 3)}')
for XA, XB in ((F(7), F(1)), (F(1), F(7))):
    ch = XA * (-v3) + XB * v2
    print(f'  exposure gaining the third authorizer {XA}, exposure losing its second {XB}: change in hazard per unit'
          f' of potency {f(ch)} ({"falls" if ch < 0 else "rises"})')
print('  so the move pays only if the exposure that gains the third authorizer is more than 6.49 times the exposure'
      ' that loses its second')
