"""The box of inputs is a choice of ambiguity set (Section 10, "Ambiguity takes the upper ends", the least-hazard rule).

Run: python3 -I examples/box.py > examples/box.out     (standard library only; exact fractions)

Extends examples/risk.py (the corner result) and examples/installation.py (the worked round). Four parts.
 A. Two joint worlds that are not a box: the plan least in the worst of the two, against the plan of the box's corner.
 B. The box is safe and its price is never negative: random sets of worlds inside a box.
 C. Sets with a greatest world (inputs that rise together) cost nothing; the price needs inputs that trade off.
 D. The worked round with coupled alternatives.

A world is a vector of inputs theta; H(e, theta) is Proposition 10.7's worst-case total hazard, which rises with every
input. For a set S of worlds: V(S) = min over plans of the largest H(e, theta) over S (the plan least in the worst
case over S). The box of S has the corner theta_bar (each input's largest value over S); the least-hazard rule serves the least plan
x_bar at theta_bar and certifies H*(theta_bar) = H(x_bar, theta_bar).
"""
from fractions import Fraction as F
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from instlib import H as H_inst, least as least_inst, fl  # noqa: E402

rng = random.Random(20261204)


def one(e, g, ib, lam, u=F(0), uo=F(0)):
    """Proposition 10.7 with one party, unit demand, m = 1."""
    return g * (ib * e + lam * (1 - e)) + u * e + lam * uo * (1 - e)


def minimax_one(worlds, g=F(1)):
    """Exact least over e in [0, 1] of the largest one-party hazard over the worlds (each affine in e): the least is
    at 0, at 1, or where two of the lines cross."""
    cands = {F(0), F(1)}
    for (i1, l1, u1, o1), (i2, l2, u2, o2) in itertools.combinations(worlds, 2):
        # one(e) = a + b e with a = g lam + lam uo, b = g (ib - lam) + u - lam uo
        a1, b1 = g * l1 + l1 * o1, g * (i1 - l1) + u1 - l1 * o1
        a2, b2 = g * l2 + l2 * o2, g * (i2 - l2) + u2 - l2 * o2
        if b1 != b2:
            e = (a2 - a1) / (b1 - b2)
            if 0 < e < 1:
                cands.add(e)
    return min((max(one(e, g, i, l, u, o) for i, l, u, o in worlds), e) for e in cands)


# ---------------------------------------------------------------------------------------------- A
print('== A. Two joint worlds: (iota, lam) = (4/5, 1/10) or (1/10, 9/10); one party, unit demand, gamma = 1, no own hazard')
S = [(F(4, 5), F(1, 10), F(0), F(0)), (F(1, 10), F(9, 10), F(0), F(0))]
V, e_star = minimax_one(S)
assert (e_star, V) == (F(8, 15), F(71, 150))
assert one(e_star, F(1), *S[0][:2]) == one(e_star, F(1), *S[1][:2]) == F(71, 150)
for e in [F(i, 60) for i in range(61)]:
    assert max(one(e, F(1), i, l) for i, l, _, _ in S) >= V
print(f' the plan least in the worst of the two worlds serves e = {e_star}: hazard {V} = {float(V):.4f} in both '
      f'(every e on a grid of sixtieths does no better)')
corner = (max(w[0] for w in S), max(w[1] for w in S))
vals = {e: one(e, F(1), *corner) for e in (F(0), F(1))}
x_bar = min(vals, key=vals.get)
assert corner == (F(4, 5), F(9, 10)) and x_bar == 1 and vals[x_bar] == F(4, 5)
worst_bar = max(one(x_bar, F(1), i, l) for i, l, _, _ in S)
print(f' the box\'s corner is {corner[0]}, {corner[1]}, a world neither measurement set contains: there the hazard is '
      f'9/10 - e/10, least at e = {x_bar}, certified {vals[x_bar]}')
print(f' the corner\'s plan on the two worlds: worst hazard {worst_bar} = {float(worst_bar)} (within its certificate '
      f'{vals[x_bar]}), against {V} for the plan least over the two: the price of the box is {worst_bar - V} = '
      f'{float(worst_bar - V):.4f}')
assert worst_bar == F(4, 5) and worst_bar - V == F(49, 150)
# the general two-world form: iota1 > iota2, lam1 < lam2, iota1 > lam1, iota2 < lam2
i1, l1, i2, l2 = F(4, 5), F(1, 10), F(1, 10), F(9, 10)
assert e_star == (l2 - l1) / ((i1 - i2) + (l2 - l1)) and V == (i1 * l2 - i2 * l1) / ((i1 - i2) + (l2 - l1))
print(' closed form: e* = (lam2 - lam1)/((iota1 - iota2) + (lam2 - lam1)), V = (iota1 lam2 - iota2 lam1)/(the same '
      'denominator), per unit of potency')

# ---------------------------------------------------------------------------------------------- B
print('\n== B. The box is safe, and its price is never negative')
cnt, priced, largest = 0, 0, F(0)
for trial in range(4000):
    g = F(rng.randint(1, 8), 8)
    S = [(F(rng.randint(0, 8), 8), F(rng.randint(0, 8), 8), F(rng.randint(0, 4), 16), F(rng.randint(0, 4), 16))
         for _ in range(rng.randint(1, 4))]
    corner = tuple(max(w[j] for w in S) for j in range(4))
    hb, eb = least_inst([F(1)], 1, g, corner[0], [corner[1]], [corner[2]], [corner[3]])
    xb = eb[0]
    assert hb == one(xb, g, *corner)
    worst = max(one(xb, g, *w) for w in S)
    V, _ = minimax_one(S, g)
    assert V <= worst <= hb, trial                   # safe: the corner's plan never exceeds its certificate on S
    cnt += 1
    if worst > V:
        priced += 1
        largest = max(largest, worst - V)
    if corner in S:
        assert V == hb == worst                      # a set that contains its corner costs nothing
print(f' {cnt} random sets of one to four worlds (one party): V(S) <= worst hazard of the corner\'s plan on S <= its '
      f'certificate H*(corner) in every one; the price (the first gap) is positive in {priced}, at most {largest}; it is '
      f'zero whenever the set contains its corner')
# several parties: the same two inequalities, V(S) bounded above by a grid search
cnt = 0
for trial in range(600):
    n = rng.randint(2, 3)
    m = rng.randint(1, n)
    g = F(rng.randint(1, 8), 8)
    D = [F(rng.randint(1, 3)) for _ in range(n)]
    S = []
    for _ in range(rng.randint(1, 3)):
        S.append((F(rng.randint(0, 8), 8), [F(rng.randint(0, 8), 8) for _ in range(n)],
                  [F(rng.randint(0, 4), 16) for _ in range(n)], [F(rng.randint(0, 4), 16) for _ in range(n)]))
    cib = max(w[0] for w in S)
    clam = [max(w[1][p] for w in S) for p in range(n)]
    cu = [max(w[2][p] for w in S) for p in range(n)]
    cuo = [max(w[3][p] for w in S) for p in range(n)]
    hb, xb = least_inst(D, m, g, cib, clam, cu, cuo)
    worst = max(H_inst(xb, D, m, g, w[0], w[1], w[2], w[3]) for w in S)
    assert worst <= hb, trial                        # hence V(S) <= worst <= H*(corner): the plan is one of the plans
    # every plan's worst case over S is at most its hazard at the corner (the hazard rises with every input)
    for _ in range(5):
        e = [d * F(rng.randint(0, 8), 8) for d in D]
        assert max(H_inst(e, D, m, g, w[0], w[1], w[2], w[3]) for w in S) <= H_inst(e, D, m, g, cib, clam, cu, cuo)
    cnt += 1
print(f' {cnt} random sets with two or three parties (per-party lam, u, u°, any demands): the corner\'s plan stays within '
      f'its certificate on every world of the set, and so does every plan within its own hazard at the corner')

# ---------------------------------------------------------------------------------------------- C
print('\n== C. Inputs that rise together cost nothing')
cnt = 0
for trial in range(2000):
    g = F(rng.randint(1, 8), 8)
    base = [F(rng.randint(0, 8), 8), F(rng.randint(0, 8), 8), F(rng.randint(0, 4), 16), F(rng.randint(0, 4), 16)]
    S = []
    for _ in range(rng.randint(1, 4)):               # a chain: each world at or below the one before, input by input
        base = [x * F(rng.randint(0, 4), 4) for x in base]
        S.append(tuple(base))
    top = tuple(max(w[j] for w in S) for j in range(4))
    assert top in S
    V, _ = minimax_one(S, g)
    hb, _ = least_inst([F(1)], 1, g, top[0], [top[1]], [top[2]], [top[3]])
    assert V == hb
    cnt += 1
print(f' {cnt} random chains of worlds (each input at or below the previous world\'s): V(S) = H*(corner) in every one. '
      f'The box costs something only when a larger value of one input comes with a smaller value of another.')

# ---------------------------------------------------------------------------------------------- D
print('\n== D. The worked round (n = 100, m = 6, gamma = 1/1000, 90 records at 1e-7, 10 at 1e-5, unit demands, u° = u)')
gamma, s, rho, m, n = F(1, 1000), F(1, 100), F(77, 500), 6, 100
ug, ub = F(1, 10**7), F(1, 10**5)
iota2 = s + (1 - s) * rho ** 2
iota_noseat = s + (1 - s) * F(1, 10) ** 2            # two honest authorizers who each miss one in ten: no captured seat
u_full = [ug] * 90 + [ub] * 10
D_full = [F(1)] * n


def Hw(x, y, ib, lam):
    """Hazard of the plan that serves the 90 good records x and the 10 poor ones y, in the world (ib, lam)."""
    v = max(lam + (ib - lam) * x, lam + (ib - lam) * y)
    return m * gamma * v + 90 * (ug * x + lam * ug * (1 - x)) + 10 * (ub * y + lam * ub * (1 - y))


for _ in range(20):                                  # the reduced form is examples/instlib.py's H on the full plan
    x, y, ib, lam = (F(rng.randint(0, 10), 10) for _ in range(4))
    assert Hw(x, y, ib, lam) == H_inst([x] * 90 + [y] * 10, D_full, m, gamma, ib, [lam] * n, u_full, u_full)


def minimax_two_class(worlds):
    """Exact least over (x, y) in [0, 1]^2 of the largest Hw over the worlds. The largest of convex functions that do
    not change when parties with equal records are exchanged has a least plan that treats equal records alike, so two
    numbers suffice. Linear program in (x, y, z): z >= each affine piece; vertices by solving three constraints."""
    # pieces: z >= a + b x + c y
    cons = []
    for ib, lam in worlds:
        own0 = 90 * lam * ug + 10 * lam * ub
        ox, oy = 90 * (ug - lam * ug), 10 * (ub - lam * ub)
        base = m * gamma * lam
        sl = m * gamma * (ib - lam)
        cons.append((base + own0, sl + ox, oy))       # the 6 largest are among the 90
        cons.append((base + own0, ox, sl + oy))       # the 6 largest are among the 10
    # as rows A (x, y, z) <= b:  a + b x + c y - z <= 0 ; -x <= 0 ; x <= 1 ; -y <= 0 ; y <= 1
    rows = [((b, c, F(-1)), -a) for a, b, c in cons]
    rows += [((F(-1), F(0), F(0)), F(0)), ((F(1), F(0), F(0)), F(1)), ((F(0), F(-1), F(0)), F(0)),
             ((F(0), F(1), F(0)), F(1))]
    best = None
    for tri in itertools.combinations(rows, 3):
        A = [list(r[0]) + [r[1]] for r in tri]
        # Gaussian elimination, exact
        ok = True
        for col in range(3):
            piv = next((r for r in range(col, 3) if A[r][col] != 0), None)
            if piv is None:
                ok = False
                break
            A[col], A[piv] = A[piv], A[col]
            A[col] = [v / A[col][col] for v in A[col]]
            for r in range(3):
                if r != col and A[r][col] != 0:
                    A[r] = [vr - A[r][col] * vc for vr, vc in zip(A[r], A[col])]
        if not ok:
            continue
        x, y, z = A[0][3], A[1][3], A[2][3]
        if all(r[0][0] * x + r[0][1] * y + r[0][2] * z <= r[1] for r in rows):
            if best is None or z < best[0]:
                best = (z, x, y)
    z, x, y = best
    assert z == max(Hw(x, y, ib, lam) for ib, lam in worlds)
    return z, x, y


box_plan = {}
print(f' iota at the certified upper end (k = 2): {fl(iota2, 5)}; with no captured seat: {fl(iota_noseat, 5)}')
rows = [('checks weak and outside covered to 2%  |  checks sound and outside open',
         [(iota2, F(2, 100)), (iota_noseat, F(1))]),
        ('checks weak and outside covered to 2%  |  checks sound and outside at 8%',
         [(iota2, F(2, 100)), (iota_noseat, F(8, 100))]),
        ('checks weak and outside covered to 4%  |  checks sound and outside at 6%',
         [(iota2, F(4, 100)), (iota_noseat, F(6, 100))]),
        ('checks weak and outside closed        |  checks sound and outside at 10%',
         [(iota2, F(0)), (iota_noseat, F(1, 10))])]
for name, S in rows:
    cib, clam = max(w[0] for w in S), max(w[1] for w in S)
    hb, xb = least_inst(D_full, m, gamma, cib, [clam] * n, u_full, u_full)
    worst = max(H_inst(xb, D_full, m, gamma, ib, [lam] * n, u_full, u_full) for ib, lam in S)
    z, x, y = minimax_two_class(S)
    served = sum(xb)
    assert z <= worst <= hb
    # a grid of plans (x, y) does no better than the exact least
    assert all(max(Hw(F(i, 20), F(j, 20), ib, lam) for ib, lam in S) >= z for i in range(21) for j in range(21))
    print(f' {name}:')
    print(f'    box corner ({fl(cib, 4)}, {fl(clam, 3)}): plan serves {served} of 100, certified {fl(hb)}, worst on the '
          f'two worlds {fl(worst)}')
    print(f'    least in the worst of the two: serves the good records {fl(x, 4)}, the poor {fl(y, 4)}; worst {fl(z)}; '
          f'price of the box {fl(worst - z, 3)} ({fl((worst - z) / z * 100, 3)}% of the least)')
