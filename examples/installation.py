"""Which protections change what a facility must build: the installation choice in veil's model
(Section 10, "Which installation"; Propositions 10.9 and 10.10).

Run: python3 -I installation.py   (standard library only; exact fractions except where a log is needed)

The worst-case total hazard of a plan 0 <= e <= D is Section 10's (Proposition 10.7)
    H(e) = Top_m( gamma*(iota*e + lam o (D - e)) ) + sum_p [ u_p e_p + lam_p uo_p (D_p - e_p) ],
and each design (installation) optimizes its own round: its least hazard is H* = min_e H(e).
Serve all: A = H(D).  Refuse all: R = H(0).
Inputs of the worked example: Section 10's round (examples/round.py, examples/risk.py): n = 100, m = 6, gamma = 1/1000,
s = 1/100, rho_A = 77/500, 90 parties at u = 1e-7 and 10 at 1e-5, demand 1, uo = u.
"""
from fractions import Fraction as F
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from instlib import (fl, topm, botm, H, least, grid_least, closed_unit, A_sym, R_sym, switch, inside,  # noqa: E402
                     d7_round)

rng = random.Random(20261204)


def rnd(lo_, hi_, den=20):
    return F(rng.randint(lo_, hi_), den)


# ======================================================================== 1
print('== 1. Proposition I.1: the least hazard in closed form (unit demands, common outside shares)')
# (a) equal records: H* = min(A, R), and the averaging bound H(e) >= R + (A - R) E/n for every plan;
# the adversary's outside share lamA and the honest parties' lamH may differ.
cnt_eq, cnt_avg = 0, 0
for trial in range(400):
    n = rng.randint(1, 7)
    m = rng.randint(0, n)
    g, ib, lam, lamH = rnd(0, 20), rnd(0, 20), rnd(0, 20), rnd(0, 20)
    u, uo = rnd(0, 20), rnd(0, 20)
    D = [F(1)] * n
    LA, LH, UU, UO = [lam] * n, [lamH] * n, [u] * n, [uo] * n
    A, R = H(D, D, m, g, ib, LA, UU, UO, LH), H([F(0)] * n, D, m, g, ib, LA, UU, UO, LH)
    assert A == A_sym(m, g, ib, n, u) and R == R_sym(m, g, lam, n, uo, lamH)
    v, _ = least(D, m, g, ib, LA, UU, UO, lamH=LH)
    assert v == min(A, R), (trial, v, A, R)
    cnt_eq += 1
    for _ in range(20):
        e = [rnd(-20, 40) for _ in range(n)]          # the bound needs no box
        E = sum(e)
        assert n * H(e, D, m, g, ib, LA, UU, UO, LH) >= (n - E) * R + E * A
        cnt_avg += 1
    x = rnd(0, 20)
    assert H([x] * n, D, m, g, ib, LA, UU, UO, LH) == (1 - x) * R + x * A      # equality on constant plans
print(f' equal records (lam_A and lam_H free): least == min(A, R) exactly in {cnt_eq} of {cnt_eq} random cases; the '
      f'averaging bound n H(e) >= (n - E) R + E A held on {cnt_avg} random plans (entries in [-1, 2]), with equality on '
      f'constant plans')

# (b) any records: closed form == exact least; exact least never above a grid optimum on small cases
cnt_cf, cnt_grid = 0, 0
for trial in range(800):
    n = rng.randint(1, 7)
    m = rng.randint(0, n)
    g, ib, lam = rnd(0, 20), rnd(0, 20), rnd(0, 20)
    lamH = lam if trial % 2 == 0 else rnd(0, 20)
    u = [rnd(0, 20) for _ in range(n)]
    uo = [rnd(0, 20) for _ in range(n)]
    D = [F(1)] * n
    v, e = least(D, m, g, ib, [lam] * n, u, uo, lamH=[lamH] * n)
    cf = closed_unit(m, g, ib, lam, u, uo, lamH=lamH)
    assert v == cf, (trial, v, cf)
    cnt_cf += 1
    if n <= 4:
        gv = grid_least(D, m, g, ib, [lam] * n, u, uo, lamH=[lamH] * n)
        assert v <= gv
        cnt_grid += 1
print(f' any records: the closed form equals the exact least in {cnt_cf} of {cnt_cf} random cases (half with '
      f'lam_H != lam_A); the exact least is never above a grid of quarters ({cnt_grid} small cases)')

# ======================================================================== 2
print('\n== 2. Proposition I.2: which installation (equal records, unit demands)')
wins = {'V': 0, 'C': 0, 'tie': 0}
for trial in range(3000):
    n = rng.randint(1, 8)
    m = rng.randint(1, n)
    g = rnd(1, 20)
    u, uo = rnd(0, 20, 100), rnd(0, 20, 100)
    ibC, ibV = sorted([rnd(0, 20), rnd(0, 20)])        # C bought more checks: ibC <= ibV
    lAV, lAC = sorted([rnd(0, 20), rnd(0, 20)])        # V bought the veto: both outside shares lower
    lHV, lHC = sorted([rnd(0, 20), rnd(0, 20)])
    AV, AC = A_sym(m, g, ibV, n, u), A_sym(m, g, ibC, n, u)
    RV, RC = R_sym(m, g, lAV, n, uo, lHV), R_sym(m, g, lAC, n, uo, lHC)
    HV, HC = min(AV, RV), min(AC, RC)
    assert (HV < HC) == (RV < AC and RV < RC)
    assert (HC < HV) == (AC < RV and AC < AV)
    if ibC < ibV and RV < RC and lAV == lHV and m * g + n * uo > 0:
        ls = switch(m, g, ibC, n * u, n * uo)
        assert (HV < HC) == (lAV < ls) and (HC < HV) == (lAV > ls)
    wins['V' if HV < HC else 'C' if HC < HV else 'tie'] += 1
print(f' 3000 random pairs: V strictly better exactly when R_V < A_C and R_V < R_C; C exactly when A_C < R_V and '
      f'A_C < A_V; with strict gains on both and one common outside share, V exactly when lam_V < lam*(iota_C). '
      f'Outcomes: {wins}')

# no split: over a monotone budget frontier the least is at a pure end (equal records)
cnt_ns = 0
for trial in range(300):
    n = rng.randint(2, 8)
    m = rng.randint(1, n)
    g = rnd(1, 20)
    u, uo = rnd(0, 20, 1000), rnd(0, 20, 1000)
    ib_path = sorted([rnd(0, 20) for _ in range(11)], reverse=True)   # all on checks at the right end
    lam_path = sorted([rnd(0, 20) for _ in range(11)])                # all on the veto at the left end
    vals = [min(A_sym(m, g, ib_path[i], n, u), R_sym(m, g, lam_path[i], n, uo)) for i in range(11)]
    assert min(vals) == min(vals[0], vals[-1])
    cnt_ns += 1
print(f' no split: on {cnt_ns} random monotone budget frontiers (11 splits each) the least was at a pure end every time')

# ======================================================================== 3
print('\n== 3. The worked example (Section 10\'s round), under two readings of the outside')
gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
D = [F(1)] * n
iota = {k: s + (1 - s) * rho ** k for k in range(1, 9)}
READINGS = {
    'f_out = 0 (uo = u: refused work runs outside on a model no worse than its own; Proposition 10.7)': F(0),
    'f_out = 1 (uo = u + gamma: the outside model may itself be misaligned; Section 10\'s upper end)': F(1),
}


def Aex(ib):
    return m * gamma * ib + U


def Rex(lamA, lamH, Uo):
    return m * gamma * lamA + lamH * Uo


def iota_equiv(lamA, lamH, Uo):
    """The escape chance at which serving under the checks has the hazard of refusing behind the veto."""
    return (m * gamma * lamA + lamH * Uo - U) / (m * gamma)


def k_matching(lamA, lamH, Uo):
    """Least number of authorizers whose serving hazard is at most the veto's refusing hazard: Proposition 7.1 at the
    target iota_equiv; None when iota_equiv <= s (no number of authorizers matches the veto)."""
    t = iota_equiv(lamA, lamH, Uo)
    if t <= s:
        return None
    if t >= 1:
        return 0
    return math.ceil(math.log(float((t - s) / (1 - s))) / math.log(float(rho)) - 1e-12)


EX = {}
for label, fout in READINGS.items():
    uo = [up + gamma * fout for up in u]
    Uo = sum(uo)
    print(f' Reading {label}: U = {fl(U)}, U° = {fl(Uo)}, m*gamma = {fl(m * gamma)}')
    cnt, mixed = 0, []
    for ib in [F(i, 1000) for i in (0, 5, 10, 13, 20, 33, 50, 100, 1000)]:
        for lam in [F(i, 10000) for i in (0, 10, 15, 16, 20, 29, 30, 31, 50, 100, 277, 300, 312, 400, 507, 600, 1000,
                                          5000, 10000)]:
            for lamH in (lam, F(0), F(1)):
                v = closed_unit(m, gamma, ib, lam, u, uo, lamH=lamH)
                corner = min(Aex(ib), Rex(lam, lamH, Uo))
                assert v <= corner
                if v < corner:
                    mixed.append((ib, lam, lamH, v, corner))
                cnt += 1
        for lam in (F(0), F(1, 1000), F(3, 100), F(1)):
            v, _ = least(D, m, gamma, ib, [lam] * n, u, uo)
            assert v == closed_unit(m, gamma, ib, lam, u, uo)
    if not mixed:
        print(f'  the least plan is all or nothing: H* = min(A, R) at all {cnt} grid points (iota, lam_A, lam_H)')
    else:
        worst = max(mixed, key=lambda r: (r[4] - r[3]) / r[4])
        print(f'  the least plan is mixed (below min(A, R)) at {len(mixed)} of {cnt} grid points; largest gap '
              f'{fl((worst[4] - worst[3]) / worst[4] * 100, 3)}% at iota = {fl(worst[0])}, lam_A = {fl(worst[1])}, '
              f'lam_H = {fl(worst[2])}: there the good records are safer inside than on the outside model, the poor '
              f'ones refused')
    for k in (1, 2, 3, 4, 5, 6):
        print(f'  k = {k}: iota = {fl(iota[k], 6)}; serve all A = {fl(Aex(iota[k]))}; switch, one common share: '
              f'lam* = {fl(switch(m, gamma, iota[k], U, Uo), 5)}; lam_H alone (lam_A = 0): '
              f'{fl(Aex(iota[k]) / Uo, 5)}; lam_A alone (lam_H = 1): '
              f'{fl((Aex(iota[k]) - Uo) / (m * gamma), 5) if Aex(iota[k]) > Uo else "none (refusal never wins)"}')
    print(f'  every authorizer (iota -> s): A -> {fl(Aex(s))}; lam*(s) = {fl(switch(m, gamma, s, U, Uo), 5)}; '
          f'lam_H alone: {fl(Aex(s) / Uo, 5)}')
    EX[fout] = (uo, Uo)
    grid = ([F(1), F(1, 10), F(5, 100), F(4, 100), F(3, 100), F(28, 1000), F(2, 100), F(1, 100), F(1, 1000)]
            if fout == 0 else
            [F(1), F(1, 100), F(3, 1000), F(25, 10000), F(2, 1000), F(18, 10000), F(16, 10000), F(15, 10000),
             F(1, 1000), F(1, 10000)])
    print('  the veto against authorizers (the veto design keeps k0 = 2; both outside shares fall to lam_V; H_V is the '
          'exact least, mixed plans included):')
    for lam in grid:
        HV = closed_unit(m, gamma, iota[2], lam, u, uo)
        _, eV = least(D, m, gamma, iota[2], [lam] * n, u, uo)
        served = sum(eV)
        plan = ('refuse all' if served == 0 else 'serve all' if served == n else f'serve {fl(served, 3)} units')
        t_eq = (HV - U) / (m * gamma)           # the escape chance at which serving matches the veto design
        if t_eq <= s:
            worth = 'no number of authorizers matches it'
        else:
            kv = 0 if t_eq >= 1 else math.ceil(math.log(float((t_eq - s) / (1 - s))) / math.log(float(rho)) - 1e-12)
            worth = f'k = {kv} authorizers match or beat it' if kv > 2 else 'worthless against k0 = 2'
        print(f'   lam_V = {fl(lam, 4):>7}: H_V = {fl(HV)} ({plan}); iota_equiv = {fl(t_eq, 5)}; {worth}')

print(' Thresholds on the veto (k0 = 2 kept; both outside shares fall to lam_V; exact least, by bisection on lam_V,')
print(' since the least hazard never falls as lam_V rises):')
for fout in (F(0), F(1)):
    uo, Uo = EX[fout]
    for label, target in (('lowers the least hazard at all (beats k0 = 2 with no veto)', Aex(iota[2])),
                          ('beats one more authorizer (k = 3)', Aex(iota[3])),
                          ('beats two more (k = 4)', Aex(iota[4])),
                          ('beats every number of authorizers (iota -> s)', Aex(s))):
        lo_, hi_ = F(0), F(1)
        for _ in range(60):
            mid = (lo_ + hi_) / 2
            if closed_unit(m, gamma, iota[2], mid, u, uo) < target:
                lo_ = mid
            else:
                hi_ = mid
        print(f'  f_out = {fout}: the veto {label} exactly when lam_V < {fl(hi_, 5)}')
    # where the least plan switches from refusing all to serving some (bisection on the served amount)
    if fout == 0:
        continue
    lo_, hi_ = F(0), F(1, 100)
    for _ in range(60):
        mid = (lo_ + hi_) / 2
        if sum(least(D, m, gamma, iota[2], [mid] * n, u, uo)[1]) == 0:
            lo_ = mid
        else:
            hi_ = mid
    print(f'  f_out = {fout}: the least plan refuses all exactly below lam_V = {fl(hi_, 5)} '
          f'(serves {fl(sum(least(D, m, gamma, iota[2], [hi_] * n, u, uo)[1]), 3)} units just above)')

uo0, Uo0 = EX[F(0)]
uo1, Uo1 = EX[F(1)]
HC3, HC4, HCs = Aex(iota[3]), Aex(iota[4]), Aex(s)
HV03 = closed_unit(m, gamma, iota[2], F(3, 100), u, uo0)
assert HV03 == min(Aex(iota[2]), Rex(F(3, 100), F(3, 100), Uo0))
HV0015 = closed_unit(m, gamma, iota[2], F(15, 10000), u, uo1)
print(f' Designs used in the text: C3 (k = 3, no veto) {fl(HC3)}; C4 {fl(HC4)}; every authorizer {fl(HCs)}; '
      f'V (k = 2, lam_V = 3/100, f_out = 0) {fl(HV03)}; V (k = 2, lam_V = 15/10000, f_out = 1) {fl(HV0015)}')
# custody alone: lam_H = 1 and f_out = 1 -> refusing never beats serving, whatever lam_A
assert all(Rex(F(0), F(1), Uo1) > Aex(iota[k]) for k in iota) and Rex(F(0), F(1), Uo1) > Aex(F(1))
print(f'  custody alone (lam_A = 0, lam_H = 1, f_out = 1): refuse all = {fl(Rex(F(0), F(1), Uo1))} against serve all '
      f'{fl(Aex(iota[1]))} at k = 1: no installation on lam_A alone makes refusal the least plan')

# ======================================================================== 4
print('\n== 4. Partial vetoes (mimicry): coverage that leaves m or more parties uncovered')
cnt = 0
for trial in range(400):
    nn = rng.randint(2, 8)
    mm = rng.randint(1, nn)
    g = rnd(1, 20)
    ib, lam0, lamV = rnd(0, 20), rnd(0, 20), rnd(0, 20)
    DD = [F(rng.randint(1, 8), 4) for _ in range(nn)]
    cov = set(rng.sample(range(nn), rng.randint(0, nn - mm)))            # at least mm parties stay uncovered
    lamv = [lamV if p in cov else lam0 for p in range(nn)]
    unc = [DD[p] for p in range(nn) if p not in cov]
    floor_adv = g * min(ib, lam0) * topm(unc, mm)
    for _ in range(15):
        e = [DD[p] * rnd(0, 20) for p in range(nn)]
        adv = topm([g * (ib * e[p] + lamv[p] * (DD[p] - e[p])) for p in range(nn)], mm)
        assert adv >= floor_adv
        cnt += 1
print(f' with at least m parties uncovered, every plan\'s deliberate term was at least '
      f'gamma*min(iota, lam0)*Top_m(D over the uncovered) ({cnt} random plans)')
for fout, (uo, Uo) in ((F(0), EX[F(0)]), (F(1), EX[F(1)])):
    nov = min(Aex(iota[2]), Rex(F(1), F(1), Uo))
    vp, ep = least(D, m, gamma, iota[2], [F(0)] * 90 + [F(1)] * 10, u, uo)
    vp2, ep2 = least(D, m, gamma, iota[2], [F(0)] * 95 + [F(1)] * 5, u, uo)
    vf, _ = least(D, m, gamma, iota[2], [F(0)] * 100, u, uo)
    print(f' f_out = {fout}, k = 2, lam = 1 outside the veto: no veto H* = {fl(nov)}; a veto (lam = 0) over the routes of '
          f'the 90 good records H* = {fl(vp)} (served {fl(sum(ep), 3)}); of 95 (5 uncovered < m) H* = {fl(vp2)} '
          f'(served {fl(sum(ep2), 3)}); of all 100 H* = {fl(vf)}')
print(f'  deliberate floor with 10 uncovered: m*gamma*min(iota, 1) = {fl(m * gamma * iota[2])}; with 5 uncovered: '
      f'5*gamma*iota = {fl(5 * gamma * iota[2])}; the 90 covered parties\' own hazard 90e-7 = {fl(90 * F(1, 10**7))}')

# ======================================================================== 5
print('\n== 5. A service floor as a hard constraint (veil has none; shown for what a floor would change)')
cnt = 0
for trial in range(300):
    nn = rng.randint(1, 6)
    mm = rng.randint(1, nn)
    g = rnd(1, 20)
    ib, lam = rnd(0, 20), rnd(0, 20)
    uu = [rnd(0, 20) for _ in range(nn)]
    uoo = [rnd(0, 20) for _ in range(nn)]
    DD = [F(rng.randint(1, 8), 4) for _ in range(nn)]
    phi = rnd(0, 20)
    v, e = least(DD, mm, g, ib, [lam] * nn, uu, uoo, lo=[phi * d for d in DD])
    assert v >= phi * H(DD, DD, mm, g, ib, [lam] * nn, uu, uoo)
    cnt += 1
cnt2 = 0
for trial in range(300):
    nn = rng.randint(1, 6)
    mm = rng.randint(1, nn)
    g = rnd(1, 20)
    ib, lam, uu, uoo, phi = rnd(0, 20), rnd(0, 20), rnd(0, 20), rnd(0, 20), rnd(0, 20)
    v, _ = least([F(1)] * nn, mm, g, ib, [lam] * nn, [uu] * nn, [uoo] * nn, lo=[phi] * nn)
    Aval, Rval = A_sym(mm, g, ib, nn, uu), R_sym(mm, g, lam, nn, uoo)
    assert v == min(Aval, (1 - phi) * Rval + phi * Aval)
    cnt2 += 1
print(f' every plan serving at least phi*D has hazard at least phi*A ({cnt} random cases, any records and demands); '
      f'with equal records H*_phi = min(A, (1-phi)R + phi A) exactly ({cnt2} cases)')
for fout, lams in ((F(0), (F(3, 100), F(2, 100), F(1, 100), F(1, 1000), F(0))),
                   (F(1), (F(15, 10000), F(1, 1000), F(1, 10000), F(0)))):
    uo, Uo = EX[fout]
    for lamV in lams:
        AV, AC, RV = Aex(iota[2]), Aex(iota[3]), Rex(lamV, lamV, Uo)
        phis = (AC - RV) / (AV - RV)
        for dphi in (F(-1, 10**6), F(1, 10**6)):
            ph = phis + dphi
            if 0 <= ph <= 1:
                HVp, _ = least(D, m, gamma, iota[2], [lamV] * n, u, uo, lo=[ph] * n)
                HCp, _ = least(D, m, gamma, iota[3], [F(1)] * n, u, uo, lo=[ph] * n)
                assert (HVp < HCp) == (dphi < 0), (lamV, ph, HVp, HCp)
        print(f'  f_out = {fout}, lam_V = {fl(lamV)}: the veto (k = 2) beats one more authorizer (k = 3) exactly when '
              f'the required service share phi < phi* = {fl(phis, 5)} (checked against the exact least on both sides)')

# ======================================================================== 6
print('\n== 6. The stakes threshold (Section 10, risk aversion: (1 - P)(V + B))')
for label, HV in (('lam_V = 3/100, f_out = 0', HV03), ('lam_V = 15/10000, f_out = 1', HV0015)):
    for T in (1, 100):
        P_V, P_C = T * HV, T * HC3               # union-bound chances over a report of T rounds
        B_V, B_C = F(0), F(100 * T)              # work served (units of exposure)
        assert P_V < P_C
        Vstar = (1 - P_V) * (B_C - B_V) / (P_C - P_V) - B_C
        val = lambda P, B, W: (1 - P) * (W + B)
        assert val(P_V, B_V, Vstar) == val(P_C, B_C, Vstar)
        assert val(P_V, B_V, Vstar + 1) > val(P_C, B_C, Vstar + 1)
        print(f'  veto ({label}, refuses all) against one more authorizer (k = 3, serves all 100), report of {T} '
              f'round(s): the veto is preferred exactly when a surviving world is worth more than V* = {fl(Vstar)} units '
              f'of work ({fl(Vstar / (100 * T))} times the work the report serves)')
print('  under the premise a surviving world is worth everything that would ever exist, so V > V* always')

# ======================================================================== 7
print('\n== 7. Heterogeneous records: a mixed least plan and a split budget')
# A mixed regime needs lam > iota and fewer than m parties with net own hazard a_p >= gamma(lam - iota).
nn, mm, g = 10, 3, F(1, 1000)
uu = [F(1, 10**7)] * 8 + [F(4, 10**5)] * 2
uoo = list(uu)
DD = [F(1)] * nn
ib, lam = F(2, 100), F(5, 100)
v, e = least(DD, mm, g, ib, [lam] * nn, uu, uoo)
print(f'  10 parties, m = 3, two with u = 4e-5: iota = 0.02, lam = 0.05: least {fl(v)} serves {[int(x) for x in e]}; '
      f'serve all {fl(H(DD, DD, mm, g, ib, [lam] * nn, uu, uoo))}, refuse all '
      f'{fl(H([F(0)] * nn, DD, mm, g, ib, [lam] * nn, uu, uoo))}')
b = sum(1 for x in e if x == 0)
eps = F(1, 10**9)
d_iota = (closed_unit(mm, g, ib + eps, lam, uu, uoo) - v) / eps
d_lam = (closed_unit(mm, g, ib, lam + eps, uu, uoo) - v) / eps
assert d_iota == g * (mm - b) and d_lam == g * b + sum(uoo[p] for p in range(nn) if e[p] == 0)
print(f'  marginal values (exact difference quotients): dH*/d iota = {fl(d_iota)} = gamma*(m - b); '
      f'dH*/d lam = {fl(d_lam)} = gamma*b + the refused parties\' uo (b = {b} refused)')
# a split that strictly beats both pure designs: n = 6, m = 3, one party at u = 9e-5;
# frontier iota(x) = 0.01 + 0.03 e^(-2x) (x on checks), lam = 0.2 e^(-0.75 (2 - x)) (2 - x on the veto)
nn, mm = 6, 3
uu = [F(1, 10**7)] * 5 + [F(9, 10**5)]
uoo = list(uu)
rows = []
for i in range(0, 41):
    x = F(i, 20)
    ibx = F(1, 100) + F(3, 100) * F(math.exp(-2 * i / 20)).limit_denominator(10**9)
    lmx = F(2, 10) * F(math.exp(-0.75 * (2 - i / 20))).limit_denominator(10**9)
    rows.append((x, ibx, lmx, closed_unit(mm, g, ibx, lmx, uu, uoo)))
best = min(rows, key=lambda r: r[3])
ends = min(rows[0][3], rows[-1][3])
_, eb = least([F(1)] * nn, mm, g, best[1], [best[2]] * nn, uu, uoo)
print('  a budget of 2 units split between checks (x) and the veto (2 - x), iota(x) = 0.01 + 0.03 e^(-2x), '
      'lam = 0.2 e^(-0.75(2-x)), n = 6, m = 3, one party at u = 9e-5:')
for r in rows[::8]:
    print(f'    x = {float(r[0]):.1f}: iota = {float(r[1]):.5f}, lam = {float(r[2]):.5f}, H* = {fl(r[3])}')
print(f'  best split x = {float(best[0])} (iota {fl(best[1])}, lam {fl(best[2])}) with H* = {fl(best[3])}, plan '
      f'{[int(x) for x in eb]}; best pure design {fl(ends)}; the split is lower by {fl((ends - best[3]) / ends * 100, 3)}%')
assert best[3] < ends

# ======================================================================== 8
print('\n== 8. The least-hazard rule\'s round can reverse the order the least hazard gives, and the weight varpi can decide it')
# n = 6, m = 2, five parties at u = 1e-7 and one at 9e-5, uo = u, demand 1. Design V: iota 0.06, lam 0.10 (a veto,
# fewer checks); design C: iota 0.05, lam = 1 (no veto, more checks).
nn, mm, g = 6, 2, F(1, 1000)
uu = [F(1, 10**7)] * 5 + [F(9, 10**5)]
uoo = list(uu)
DD = [F(1)] * nn
designs = {'V': (F(6, 100), F(1, 10)), 'C': (F(5, 100), F(1))}
res = {}
for name, (ib, lam) in designs.items():
    v, real, th = d7_round(DD, mm, g, ib, [lam] * nn, uu, uoo)
    _, e = least(DD, mm, g, ib, [lam] * nn, uu, uoo)
    res[name] = (v, real, th, e)
    print(f'  design {name} (iota {fl(ib)}, lam {fl(lam)}): least {fl(v)} with plan {[int(x) for x in e]}; the least-hazard rule\'s round: '
          f'common cap {fl(th, 5)} for all, realized worst-case total {fl(real)}')
assert res['V'][0] < res['C'][0] and res['V'][1] > res['C'][1]
print('  the least hazard prefers V; the hazard the least-hazard rule\'s round realizes prefers C: the floor reverses the build')
# the role lottery at V's allotment (Proposition 10.2): the common cap or the best-record set, whichever scores more
ib, lam = designs['V']
_, eV = least(DD, mm, g, ib, [lam] * nn, uu, uoo)
a_star = inside(eV, mm, g, ib, uu)
c = g * ib
cap = res['V'][2]
k_best = 5
level = min(F(1), a_star / (c * min(mm, k_best) + sum(sorted(uu)[:k_best])))
x_best = [level] * 5 + [F(0)]
assert inside(x_best, mm, g, ib, uu) <= a_star
real_best = H(x_best, DD, mm, g, ib, [lam] * nn, uu, uoo)
# lottery value: varpi*min + (1 - varpi)*mean; cap: cap; best set: (1 - varpi)*5*level/6. Switch weight:
w_star = 1 - cap / (F(5, 6) * level)
print(f'  role lottery at V\'s allotment a* = {fl(a_star)}: the best five records at level {fl(level)} (realized '
      f'{fl(real_best)}, the least) score more than the common cap {fl(cap, 5)} exactly when varpi < {fl(w_star, 5)}')
print(f'  so with varpi below {fl(w_star, 4)} the realized hazards order V ({fl(real_best)}) before C '
      f'({fl(res["C"][1])}), and above it C before V ({fl(res["V"][1])}): varpi decides the build under the least-hazard rule as written')
# every pair of random designs: how often does the least-hazard rule's round reverse the order of the least hazards?
flips, total = 0, 0
for trial in range(400):
    nn2 = rng.randint(3, 8)
    mm2 = rng.randint(2, nn2)
    nb = rng.randint(1, mm2 - 1)
    ub = F(rng.randint(10, 100), 10**6)
    uu2 = [F(1, 10**7)] * (nn2 - nb) + [ub] * nb
    ibV, lamV = F(rng.randint(10, 60), 1000), F(rng.randint(10, 200), 1000)
    ibC, lamC = F(rng.randint(10, int(ibV * 1000)), 1000), F(rng.randint(int(lamV * 1000), 1000), 1000)
    rV = d7_round([F(1)] * nn2, mm2, g, ibV, [lamV] * nn2, uu2, uu2, iters=60)
    rC = d7_round([F(1)] * nn2, mm2, g, ibC, [lamC] * nn2, uu2, uu2, iters=60)
    if rV[0] != rC[0]:
        total += 1
        if (rV[0] < rC[0]) != (rV[1] < rC[1]):
            flips += 1
print(f'  random pairs (one to {"m - 1"} parties with poor records): the least-hazard rule\'s round reversed the order of the least hazards '
      f'in {flips} of {total} pairs')
# the switch weight from Proposition 10.2's closed form, varpi* = 1 - n/((cm + U) R*), R* = max_k k/(c min(m, k) + U_(k))
cV = g * designs['V'][0]
Rstar = max(F(k) / (cV * min(mm, k) + sum(sorted(uu)[:k])) for k in range(1, nn + 1))
w_closed = 1 - F(nn) / ((cV * mm + sum(uu)) * Rstar)
cap_exact = a_star / (cV * mm + sum(uu))          # every party at one level below its demand
assert abs(cap_exact - cap) < F(1, 10**40)
assert w_closed == 1 - cap_exact / (F(5, 6) * level)
print(f'  the same weight from Proposition 10.2: varpi* = 1 - n/((cm + U) R*) = {w_closed} = {fl(w_closed, 6)}')
# the worked example: does the least-hazard rule's round realize the least for the designs in the tables of section 3?
worst_gap, cnt7 = F(0), 0
for fout in (F(0), F(1)):
    uo_, _ = EX[fout]
    lams = ([F(1), F(5, 100), F(3, 100), F(2, 100), F(1, 100), F(1, 1000)] if fout == 0 else
            [F(1), F(3, 1000), F(25, 10000), F(2, 1000), F(15, 10000), F(1, 10000)])
    for k in (2, 3, 4):
        for lam in lams:
            v, real, th = d7_round(D, m, gamma, iota[k], [lam] * n, u, uo_, iters=80)
            assert real >= v
            worst_gap = max(worst_gap, (real - v) / v)
            cnt7 += 1
print(f'  the worked example (n = 100, k = 2, 3, 4, both readings, {cnt7} designs from the tables): the least-hazard rule\'s round realizes '
      f'the least within a relative {fl(worst_gap, 3)} in every one; there the least plans are all or nothing, or '
      f'refuse exactly the parties Proposition 10.7(c) excludes, so the flip needs a poor record that (c) does not '
      f'exclude (lam above iota)')

# ======================================================================== 9
print('\n== 9. Proposition I.6(d): serving all is least when every own margin covers the deliberate gain')
# if lamH_p uo_p - u_p >= gamma (iota - lamA_p)^+ for every p, serving all minimizes H (any demands, any records)
cnt9 = 0
for trial in range(600):
    n9 = rng.randint(1, 8)
    m9 = rng.randint(0, n9)
    g9, ib9 = rnd(0, 20), rnd(0, 20)
    lamA9 = [rnd(0, 20) for _ in range(n9)]
    lamH9 = [rnd(0, 20) for _ in range(n9)]
    u9 = [rnd(0, 20, 100) for _ in range(n9)]
    D9 = [F(rng.randint(1, 12), 4) for _ in range(n9)]
    uo9 = []
    for p in range(n9):
        need = g9 * max(F(0), ib9 - lamA9[p]) + u9[p]          # lamH uo >= u + g (ib - lamA)^+
        if lamH9[p] == 0:
            lamH9[p] = F(1, 20)
        uo9.append(need / lamH9[p] + rnd(0, 5, 100))
    v9, _ = least(D9, m9, g9, ib9, lamA9, u9, uo9, lamH=lamH9)
    assert v9 == H(D9, D9, m9, g9, ib9, lamA9, u9, uo9, lamH9), trial
    cnt9 += 1
print(f' serving all was least in {cnt9} of {cnt9} random cases (unequal demands, per-party lam_A and lam_H) meeting '
      f'the margin condition')
# at f_out = 1 and lam_H = 1 the condition holds for every lam_A: the worked example at k = 1..6 and lam_A in a grid
uo1w = [up + gamma for up in u]
for k in range(1, 7):
    for lamA in (F(0), F(1, 1000), F(1, 100), F(1, 10), F(1)):
        v, _ = least(D, m, gamma, iota[k], [lamA] * n, u, uo1w, lamH=[F(1)] * n)
        assert v == Aex(iota[k])
print(' worked example, f_out = 1, lam_H = 1: serving all is least at k = 1..6 for lam_A in {0, 0.001, 0.01, 0.1, 1}: '
      'custody alone never makes refusal the least plan')
