"""The least-hazard rule at ties: which plan of least hazard the round serves (Section 10, steps 3-4 and "The round").

Run: python3 -I examples/least_hazard_ties.py > examples/least_hazard_ties.out     (standard library only; exact fractions)

Extends examples/instlib.py (`least`, `d7_round`) and examples/installation.py, section 8. It replaces the rule
"a party past entry is not served where Proposition 10.7(c) allows it" by the rule the objective's order gives:

    the round serves, among the plans that attain the least of H_lambda, the one with the largest floor F and, at
    that floor, the most total work; the allotment is the inside hazard of the plan served.

The worst-case total hazard of a plan 0 <= e <= D is Proposition 10.7's
    H(e) = Top_m( g*(ib*e + lamA o (D - e)) ) + sum_p [ u_p e_p + lamH_p uo_p (D_p - e_p) ].

How the set of least plans is computed (exact). For m <= n, Top_m(v) = min over theta of m*theta + sum_p (v_p - theta)^+,
so H(e) = min over theta of L(e, theta), and L separates by party. Write psi(theta) = min_e L(e, theta) and
A_p(theta) for the set of e_p in [0, D_p] at which party p's part is least (an interval). Then
    {plans of least hazard} = union over theta in argmin psi of the boxes  prod_p A_p(theta),
because a least plan e, with theta_e attaining min_theta L(e, theta), has L(e, theta_e) = H* <= psi(theta_e), and the
converse is H(e) <= L(e, theta). In each box the floor and the total are largest at the top corner x(theta), with
x_p(theta) = max A_p(theta). psi is convex and piecewise linear with breakpoints among the parties' adversarial harms at
e_p = 0 and e_p = D_p; between breakpoints each x_p(theta) is 0, D_p or the point where p's harm equals theta, which is
affine and strictly monotone in theta. So the lexicographic best of (floor, total) over the union is attained at a
breakpoint or where two such points cross, and trying those is exact.

Checks: (1) the plan selected has H equal to the exact least of examples/instlib.py; (2) no plan of least hazard on a
grid, and none drawn at random from the boxes, beats it; (3) the strict form of Proposition 10.7(c); (4) the cases of
equality and of saturation; (5) the paper's own examples under the new rule.
"""
from fractions import Fraction as F
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from instlib import H as H_inst, least as least_inst, inside, topm, fl  # noqa: E402

rng = random.Random(20261204)


# ---------------------------------------------------------------------------------------------- the rule
def harm(p, x, D, g, ib, lamA):
    """Party p's adversarial harm at exposure x: g*(ib*x + lamA_p*(D_p - x))."""
    return g * (ib * x + lamA[p] * (D[p] - x))


def own(p, x, D, lamH, u, uo):
    return u[p] * x + lamH[p] * uo[p] * (D[p] - x)


def part(p, th, D, g, ib, lamA, lamH, u, uo):
    """Party p's part of L(e, theta): its least value and the interval [lo, hi] of exposures that attain it."""
    cands = {F(0), D[p]}
    sl = g * (ib - lamA[p])
    if sl != 0:
        k = (th - g * lamA[p] * D[p]) / sl
        if 0 < k < D[p]:
            cands.add(k)
    vals = {x: max(harm(p, x, D, g, ib, lamA) - th, F(0)) + own(p, x, D, lamH, u, uo) for x in cands}
    best = min(vals.values())
    arg = [x for x in cands if vals[x] == best]
    return best, min(arg), max(arg)


def floor_of(e, D):
    """F(e) = max{phi : e_p >= min(D_p, phi) for every p}, capped at the largest demand (all served in full)."""
    short = [e[p] for p in range(len(D)) if e[p] < D[p]]
    return min(short) if short else max(D)


def least_set(D, m, g, ib, lamA, u, uo, lamH=None):
    """The exact least of H and the description of the set of least plans: a list of (theta, lo, hi), one box per
    candidate theta in argmin psi (breakpoints and crossings). Requires m <= n."""
    n = len(D)
    assert m <= n
    lamH = lamA if lamH is None else lamH
    bps = sorted({harm(p, x, D, g, ib, lamA) for p in range(n) for x in (F(0), D[p])})

    def psi(th):
        return m * th + sum(part(p, th, D, g, ib, lamA, lamH, u, uo)[0] for p in range(n))
    vals = [psi(th) for th in bps]
    Hs = min(vals)
    argm = [th for th, v in zip(bps, vals) if v == Hs]
    tlo, thi = min(argm), max(argm)
    cands = {th for th in bps if tlo <= th <= thi}
    # crossings of two parties' kink points inside (tlo, thi)
    idx = [p for p in range(n) if g * (ib - lamA[p]) != 0 and D[p] > 0]
    for p, q in itertools.combinations(idx, 2):
        sp, sq = g * (ib - lamA[p]), g * (ib - lamA[q])
        # (th - g lam_p D_p)/sp = (th - g lam_q D_q)/sq
        if sp != sq:
            th = (g * lamA[p] * D[p] * sq - g * lamA[q] * D[q] * sp) / (sq - sp)
            if tlo < th < thi:
                cands.add(th)
    # midpoints between consecutive candidates: not needed for the optimum (see the docstring); kept so that the
    # description of the set is complete enough for the random check below
    cs = sorted(cands)
    mids = [(a + b) / 2 for a, b in zip(cs, cs[1:])]
    boxes = []
    for th in sorted(set(cs) | set(mids)):
        ps = [part(p, th, D, g, ib, lamA, lamH, u, uo) for p in range(n)]
        boxes.append((th, [x[1] for x in ps], [x[2] for x in ps], th in cands))
    return Hs, boxes


RESIDUAL = []      # one entry for each pair of candidate plans equal in floor and work; True if their charges differ


def d7_select(D, m, g, ib, lamA, u, uo, lamH=None, forced_out=()):
    """The least-hazard rule with the objective's order applied among the plans of least hazard: the largest floor, then the
    most total work, then the least inside hazard. Returns (least hazard, plan, inside hazard of the plan = the allotment, single), where `single`
    says whether the least plan is unique. `forced_out` sets listed parties to 0 (the rule as it was first worded)."""
    Hs, boxes = least_set(D, m, g, ib, lamA, u, uo, lamH)
    best = None
    for th, lo, hi, is_cand in boxes:
        if not is_cand:
            continue
        x = [F(0) if p in forced_out else hi[p] for p in range(len(D))]
        # the order: the largest floor, then the most total work, then the least inside hazard (the least charge)
        key = (floor_of(x, D), sum(x), -inside(x, m, g, ib, u))
        if best is not None and key[:2] == best[0][:2] and x != best[1] and not forced_out:
            RESIDUAL.append((key[2] != best[0][2]))
        if best is None or key > best[0]:
            best = (key, x)
    single = all(lo == hi for _, lo, hi, _ in boxes) and len({tuple(hi) for _, _, hi, _ in boxes}) == 1
    x = best[1]
    return Hs, x, inside(x, m, g, ib, u), single


def weak_excluded(D, g, ib, lamA, u, uo, lamH=None):
    """Parties that the earlier wording excludes: lam_p <= iota and u_p >= lam_p uo_p (Proposition 10.7(c))."""
    lamH = lamA if lamH is None else lamH
    return {p for p in range(len(D)) if lamA[p] <= ib and u[p] >= lamH[p] * uo[p]}


def strict_excluded(D, g, ib, lamA, u, uo, lamH=None):
    lamH = lamA if lamH is None else lamH
    return {p for p in range(len(D)) if lamA[p] <= ib and u[p] > lamH[p] * uo[p]}


def Hx(e, D, m, g, ib, lamA, u, uo, lamH=None):
    return H_inst(e, D, m, g, ib, lamA, u, uo, lamH)


def show(x):
    return '[' + ', '.join(str(v) for v in x) + ']'


# ---------------------------------------------------------------------------------------------- 1
print('== 1. Equality: one established party, unit demand, m = 1, gamma = 1/10, lam = iota = 1/5, u = 1/100, u° = 1/20')
D, m, g, ib = [F(1)], 1, F(1, 10), F(1, 5)
lam, u, uo = [F(1, 5)], [F(1, 100)], [F(1, 20)]
vals = {e: Hx([e], D, m, g, ib, lam, u, uo) for e in (F(0), F(1, 4), F(8, 15), F(1))}
assert set(vals.values()) == {F(3, 100)}
print(f' H_lambda(e) = {vals[F(0)]} at e = 0, 1/4, 8/15 and 1 (it is affine in e, so it is {vals[F(0)]} on all of [0, 1])')
assert weak_excluded(D, g, ib, lam, u, uo) == {0} and strict_excluded(D, g, ib, lam, u, uo) == set()
print(' Proposition 10.7(c)\'s premises hold with equality (lam <= iota, lam*u° <= u); the strict form\'s do not')
Hs, x_new, a_new, single = d7_select(D, m, g, ib, lam, u, uo)
_, x_old, a_old, _ = d7_select(D, m, g, ib, lam, u, uo, forced_out=weak_excluded(D, g, ib, lam, u, uo))
assert Hs == F(3, 100) and x_new == [F(1)] and x_old == [F(0)] and not single
assert Hx(x_new, D, m, g, ib, lam, u, uo) == Hx(x_old, D, m, g, ib, lam, u, uo) == Hs
print(f' the earlier wording (exclude where (c) allows): plan {show(x_old)}, hazard {Hs}, floor {floor_of(x_old, D)}, '
      f'work {sum(x_old)}, inside hazard charged {a_old}')
print(f' the objective\'s order among least plans:           plan {show(x_new)}, hazard {Hs}, floor {floor_of(x_new, D)}, '
      f'work {sum(x_new)}, inside hazard charged {a_new}')
print(' same certified hazard; the second position (the floor) is 1 against 0. The tie moves hazard from the outside '
      f'route ({Hs} uncharged) to the ledger ({a_new} charged).')

# ---------------------------------------------------------------------------------------------- 2
print('\n== 2. Saturation: the worst case does not count the party, so a strict lam < iota still leaves a tie')
# two parties, m = 1; party 0 large (demand 4), party 1 small (demand 1) with lam_1 < iota and u_1 = lam_1 uo_1
D, m, g, ib = [F(4), F(1)], 1, F(1, 10), F(1, 5)
lam, u, uo = [F(1), F(1, 10)], [F(1, 100), F(1, 200)], [F(1, 100), F(1, 20)]
assert weak_excluded(D, g, ib, lam, u, uo) == {1} and strict_excluded(D, g, ib, lam, u, uo) == set()
Hs, x_new, a_new, single = d7_select(D, m, g, ib, lam, u, uo)
_, x_old, a_old, _ = d7_select(D, m, g, ib, lam, u, uo, forced_out={1})
assert Hx(x_new, D, m, g, ib, lam, u, uo) == Hx(x_old, D, m, g, ib, lam, u, uo) == Hs
assert x_new == [F(4), F(1)] and x_old == [F(4), F(0)] and not single
print(f' n = 2, m = 1, D = (4, 1), gamma = 1/10, iota = 1/5, lam = (1, 1/10), u = (1/100, 1/200), u° = (1/100, 1/20)')
print(f' party 2 has lam < iota strictly and lam*u° = u; its harm is at most gamma*iota*D = {g * ib * D[1]}, below party 1\'s '
      f'{harm(0, x_new[0], D, g, ib, lam)}, so Top_1 never counts it')
print(f' exclude where (c) allows: plan {show(x_old)}, hazard {Hs}, floor {floor_of(x_old, D)}, work {sum(x_old)}, inside {a_old}')
print(f' order among least plans:  plan {show(x_new)}, hazard {Hs}, floor {floor_of(x_new, D)}, work {sum(x_new)}, inside {a_new}')

# further saturated shapes: m = 0, m = n, a party with no demand, iota = lam for all, ties inside Top_m
shapes = {
    'm = 0 (no party counted), u = lam u° for all': dict(D=[F(1), F(2)], m=0, g=F(1, 10), ib=F(1, 5), lam=[F(1, 10)] * 2,
                                                        u=[F(1, 100), F(1, 50)], uo=[F(1, 10), F(1, 5)]),
    'm = n = 2, lam = iota, u = lam u°': dict(D=[F(1), F(2)], m=2, g=F(1, 10), ib=F(1, 5), lam=[F(1, 5)] * 2,
                                              u=[F(1, 100), F(1, 50)], uo=[F(1, 20), F(1, 10)]),
    'a party with no demand': dict(D=[F(0), F(1)], m=1, g=F(1, 10), ib=F(1, 5), lam=[F(1, 5)] * 2,
                                   u=[F(1, 100)] * 2, uo=[F(1, 20)] * 2),
    'three parties, D = (1, 1, 3/2), m = 1, lam < iota, u = lam u°': dict(D=[F(1), F(1), F(3, 2)], m=1, g=F(1, 10),
                                                                         ib=F(1, 5), lam=[F(1, 10)] * 3,
                                                                         u=[F(1, 100)] * 3, uo=[F(1, 10)] * 3),
}
for name, s in shapes.items():
    Hs, x_new, a_new, single = d7_select(s['D'], s['m'], s['g'], s['ib'], s['lam'], s['u'], s['uo'])
    we = weak_excluded(s['D'], s['g'], s['ib'], s['lam'], s['u'], s['uo'])
    _, x_old, a_old, _ = d7_select(s['D'], s['m'], s['g'], s['ib'], s['lam'], s['u'], s['uo'], forced_out=we)
    v_inst, _ = least_inst(s['D'], s['m'], s['g'], s['ib'], s['lam'], s['u'], s['uo'])
    assert Hx(x_new, s['D'], s['m'], s['g'], s['ib'], s['lam'], s['u'], s['uo']) == Hs == v_inst
    assert Hx(x_old, s['D'], s['m'], s['g'], s['ib'], s['lam'], s['u'], s['uo']) == Hs
    print(f' {name}: least {Hs}; excluded where (c) allows {show(x_old)} (floor {floor_of(x_old, s["D"])}, inside {a_old}); '
          f'order among least plans {show(x_new)} (floor {floor_of(x_new, s["D"])}, inside {a_new})')
print(' in the last shape the third party is counted (its refused harm gamma*lam*D = 3/200 is the largest), so serving it'
      ' raises Top_1 and it is refused; the other two are served to 1/2, where their harm meets 3/200: beyond it Top_1'
      ' would rise, so the tie ends there')

# ---------------------------------------------------------------------------------------------- 3
print('\n== 3. Random instances: the plan selected is a least plan, nothing found beats it, strict exclusion follows')


def rnd(lo_, hi_, den):
    return F(rng.randint(lo_, hi_), den)


cnt = dict(cases=0, ties=0, old_differs=0, grid=0, grid_ties=0, samples=0, strict=0, strict_in=0, floor_gain=0,
           charge_up=0, lp_floor=0, lp_work=0)
ETA = F(1, 10**9)
for trial in range(3000):
    n = rng.randint(1, 4)
    m = rng.randint(0, n)
    g, ib = rnd(1, 4, 4), rnd(0, 4, 4)
    D = [F(rng.randint(0, 3)) for _ in range(n)]
    lamA = [rnd(0, 4, 4) for _ in range(n)]
    lamH = lamA if trial % 3 else [rnd(0, 4, 4) for _ in range(n)]
    uo = [rnd(0, 4, 8) for _ in range(n)]
    # own hazards chosen so that equalities u = lamH*uo are common
    u = [lamH[p] * uo[p] + rng.choice([F(0), F(0), F(1, 8), F(-1, 8)]) for p in range(n)]
    u = [max(x, F(0)) for x in u]
    Hs, x, a, single = d7_select(D, m, g, ib, lamA, u, uo, lamH)
    v_inst, _ = least_inst(D, m, g, ib, lamA, u, uo, lamH=lamH)
    assert Hs == v_inst == Hx(x, D, m, g, ib, lamA, u, uo, lamH), trial          # (1) a least plan
    assert all(0 <= x[p] <= D[p] for p in range(n))
    key = (floor_of(x, D), sum(x))
    cnt['cases'] += 1
    cnt['ties'] += not single
    # (2a) grid of quarters: every grid plan of least hazard is no better
    axes = [[d * F(i, 4) for i in range(5)] if d > 0 else [F(0)] for d in D]
    found_other = False
    for e in itertools.product(*axes):
        e = list(e)
        he = Hx(e, D, m, g, ib, lamA, u, uo, lamH)
        assert he >= Hs
        if he == Hs:
            assert (floor_of(e, D), sum(e)) <= key, (trial, e, x)
            found_other |= e != x
            cnt['grid'] += 1
    cnt['grid_ties'] += found_other
    assert single <= (not found_other), trial                                    # a unique least plan has no rival
    # (2b) random points of the boxes (and of segments between them) are least plans and no better
    _, boxes = least_set(D, m, g, ib, lamA, u, uo, lamH)
    for th, lo, hi, _ in boxes:
        for _ in range(3):
            e = [lo[p] + (hi[p] - lo[p]) * rnd(0, 8, 8) for p in range(n)]
            assert Hx(e, D, m, g, ib, lamA, u, uo, lamH) == Hs, (trial, th, e)
            assert (floor_of(e, D), sum(e)) <= key
            cnt['samples'] += 1
    # (2c) the floor, by the author's exact least with a lower bound on service: a floor of F* keeps the least, and a
    # floor a thousandth higher does not (service floors are nested, so this brackets the largest floor)
    Fs = key[0]
    lo_F = [min(D[p], Fs) for p in range(n)]
    assert least_inst(D, m, g, ib, lamA, u, uo, lo=lo_F, lamH=lamH)[0] == Hs, trial
    if Fs < max(D):
        lo_up = [min(D[p], Fs + F(1, 1000)) for p in range(n)]
        assert least_inst(D, m, g, ib, lamA, u, uo, lo=lo_up, lamH=lamH)[0] > Hs, trial
    cnt['lp_floor'] += 1
    # (2d) the work at that floor: H(e) - eta*sum(e) is H with every u_p lowered by eta, so its exact least over
    # plans with the floor is H* - eta*(most work among least plans with the floor), for eta small
    v_eta = least_inst(D, m, g, ib, lamA, [x_ - ETA for x_ in u], uo, lo=lo_F, lamH=lamH)[0]
    assert v_eta == Hs - ETA * key[1], (trial, v_eta, Hs, key)
    cnt['lp_work'] += 1
    # (3) strict form of Proposition 10.7(c): refused in every least plan / served in full in every least plan
    for p in strict_excluded(D, g, ib, lamA, u, uo, lamH):
        assert all(hi[p] == 0 for _, _, hi, _ in boxes), trial
        cnt['strict'] += 1
    for p in range(n):
        if lamA[p] >= ib and u[p] < lamH[p] * uo[p]:
            assert all(lo[p] == D[p] for _, lo, _, _ in boxes), trial
            cnt['strict_in'] += 1
    # the earlier wording against the order among least plans
    we = weak_excluded(D, g, ib, lamA, u, uo, lamH)
    _, x_old, a_old, _ = d7_select(D, m, g, ib, lamA, u, uo, lamH, forced_out=we)
    assert Hx(x_old, D, m, g, ib, lamA, u, uo, lamH) == Hs                       # (c): the exclusion never raises H
    key_old = (floor_of(x_old, D), sum(x_old))
    assert key_old <= key
    if key_old < key:
        cnt['old_differs'] += 1
        cnt['floor_gain'] += key_old[0] < key[0]
        cnt['charge_up'] += a > a_old
print(f' {cnt["cases"]} random instances (n <= 4, per-party lam_A and lam_H, demands 0..3, equalities u = lam_H u° common):')
print(f'  the plan selected attains the exact least of examples/instlib.py in every one;')
print(f'  the least plan is not unique in {cnt["ties"]} of them; {cnt["grid"]} least plans on a grid of quarters and '
      f'{cnt["samples"]} drawn from the boxes: none has a larger floor, or the same floor and more work;')
print(f'  independent check with the exact least of examples/instlib.py under a service floor: the floor selected keeps '
      f'the least and a floor 1/1000 higher loses it ({cnt["lp_floor"]} of {cnt["cases"]}); the work selected is the most '
      f'at that floor, by the least of H - eta*work with eta = 1e-9 ({cnt["lp_work"]} of {cnt["cases"]});')
print(f'  strict exclusion (lam_A <= iota and u > lam_H u°): the party is at 0 in every least plan, {cnt["strict"]} parties; '
      f'strict inclusion (lam_A >= iota and u < lam_H u°): at D in every least plan, {cnt["strict_in"]} parties;')
print(f'  excluding wherever (c) allows gives the same hazard and a worse (floor, work) in {cnt["old_differs"]} instances, '
      f'a strictly lower floor in {cnt["floor_gain"]} of them; in {cnt["charge_up"]} of them the plan served charges '
      f'more to the ledger (the same hazard, moved inside).')

# ---------------------------------------------------------------------------------------------- 4
print(f'  plans equal in floor and work after the first two keys: {len(RESIDUAL)} pairs met among the candidates, '
      f'{sum(RESIDUAL)} with different inside hazards (the third key, the least charge, decides those).')
print('\n== 4. The paper\'s examples under the rule')
# (a) the six-party example of the least-hazard rule (examples/installation.py, section 8)
nn, mm, g = 6, 2, F(1, 1000)
uu = [F(1, 10**7)] * 5 + [F(9, 10**5)]
DD = [F(1)] * nn
for name, (ib, lam) in {'V': (F(6, 100), F(1, 10)), 'C': (F(5, 100), F(1))}.items():
    Hs, x, a, single = d7_select(DD, mm, g, ib, [lam] * nn, uu, uu)
    print(f' six parties, design {name} (iota {fl(ib)}, lam {fl(lam)}): least {fl(Hs)}, plan {[int(v) for v in x]}, '
          f'allotment {fl(a)}, unique: {single}')
    if name == 'V':
        assert single and x == [F(1)] * 5 + [F(0)] and Hs == F(1695, 10**7) and a == F(1205, 10**7)
# (b) the worked round (n = 100, m = 6), the designs of installation.py's tables
gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
D = [F(1)] * n
iota = {k: s + (1 - s) * rho ** k for k in range(1, 9)}
tot, uniq, same = 0, 0, 0
kinds = {}
ref_is_c, ref_more = 0, 0
for fout in (F(0), F(1)):
    uo_ = [up + gamma * fout for up in u]
    lams = ([F(1), F(1, 10), F(5, 100), F(4, 100), F(3, 100), F(28, 1000), F(2, 100), F(1, 100), F(1, 1000)]
            if fout == 0 else
            [F(1), F(1, 100), F(3, 1000), F(25, 10000), F(2, 1000), F(18, 10000), F(16, 10000), F(15, 10000),
             F(1, 1000), F(1, 10000)])
    for k in (2, 3, 4):
        for lam in lams:
            Hs, x, a, single = d7_select(D, m, gamma, iota[k], [lam] * n, u, uo_)
            we = weak_excluded(D, gamma, iota[k], [lam] * n, u, uo_)
            se = strict_excluded(D, gamma, iota[k], [lam] * n, u, uo_)
            _, x_old, a_old, _ = d7_select(D, m, gamma, iota[k], [lam] * n, u, uo_, forced_out=we)
            v_inst, e_inst = least_inst(D, m, gamma, iota[k], [lam] * n, u, uo_)
            assert Hs == v_inst
            tot += 1
            uniq += single
            same += (x == x_old and a == a_old == inside(e_inst, m, gamma, iota[k], u))
            served = sum(x)
            kind = 'serve all' if served == n else 'refuse all' if served == 0 else f'serve {served}'
            kinds[kind] = kinds.get(kind, 0) + 1
            assert we == se                      # no equality u = lam u° in the worked round
            refused = {p for p in range(n) if x[p] == 0}
            assert se <= refused                 # the strict form: every party it names is refused
            ref_is_c += (refused == se)
            ref_more += (refused != se)
print(f' the worked round (k = 2, 3, 4; both readings of the outside; {tot} designs): the least plan is unique in '
      f'{uniq}; the plan and the allotment are those of the earlier wording and of examples/instlib.py in {same}; '
      f'plans: {kinds}')
print(f' the parties refused are exactly those the strict form of Proposition 10.7(c) names in {ref_is_c} designs; in '
      f'{ref_more} the least plan refuses more (the adversarial term decides where the two comparisons differ)')
print(' so no number of the paper changes: the rule differs from the earlier wording only at ties')
