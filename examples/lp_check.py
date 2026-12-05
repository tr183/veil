"""Independent LP checks for the installation scripts (Section 10, Proposition 10.9). Run: python3 -I lp_check.py
(needs numpy and scipy; scipy's HiGHS; floats). Checks (1) the exact least of the worst-case total hazard
(instlib.least) against an LP on random instances with unequal demands and per-party lam, with and without a service floor; (2) the role lottery at
design V's allotment in section 8 of installation.py, solved as an LP for several weights varpi."""
import os
import random
import sys
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from instlib import least, H, inside  # noqa: E402

rng = random.Random(4122026)


def lp_least(D, m, g, ib, lam, u, uo, lo=None):
    """min over lo <= e <= D of m*theta + sum z + sum (u - lam uo) e + sum lam uo D,
    z_p >= g(ib - lam_p) e_p + g lam_p D_p - theta, z >= 0. Variables [e (n), z (n), theta]."""
    n = len(D)
    lo = lo or [0.0] * n
    cost = np.concatenate([[u[p] - lam[p] * uo[p] for p in range(n)], np.ones(n), [m]])
    A, b = [], []
    for p in range(n):
        row = np.zeros(2 * n + 1)
        row[p] = g * (ib - lam[p])
        row[n + p] = -1.0
        row[2 * n] = -1.0
        A.append(row)
        b.append(-g * lam[p] * D[p])
    bounds = [(lo[p], D[p]) for p in range(n)] + [(0, None)] * n + [(None, None)]
    r = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds, method='highs')
    assert r.status == 0
    return r.fun + sum(lam[p] * uo[p] * D[p] for p in range(n))


worst = 0.0
cases = 0
for trial in range(500):
    n = rng.randint(1, 9)
    m = rng.randint(0, n)
    g = F(rng.randint(0, 20), 20)
    ib = F(rng.randint(0, 20), 20)
    lam = [F(rng.randint(0, 20), 20) for _ in range(n)]
    u = [F(rng.randint(0, 20), 20) for _ in range(n)]
    uo = [F(rng.randint(0, 20), 20) for _ in range(n)]
    D = [F(rng.randint(1, 12), 4) for _ in range(n)]
    floor = rng.random() < 0.3
    phi = F(rng.randint(0, 10), 10) if floor else F(0)
    lo = [phi * d for d in D] if floor else None
    v, e = least(D, m, g, ib, lam, u, uo, lo=lo)
    lpv = lp_least([float(x) for x in D], m, float(g), float(ib), [float(x) for x in lam], [float(x) for x in u],
                   [float(x) for x in uo], lo=[float(x) for x in lo] if lo else None)
    rel = abs(float(v) - lpv) / max(1.0, abs(lpv))
    worst = max(worst, rel)
    cases += 1
print(f'(1) exact least against the LP: {cases} random instances (unequal demands, per-party lam, 30% with a service '
      f'floor): largest relative difference {worst:.2e}')
assert worst < 1e-8

# (2) the role lottery at design V's allotment (installation.py, section 8)
nn, mm, g = 6, 2, F(1, 1000)
uu = [F(1, 10**7)] * 5 + [F(9, 10**5)]
DD = [F(1)] * nn
ib, lam = F(6, 100), F(1, 10)
_, eV = least(DD, mm, g, ib, [lam] * nn, uu, uu)
a_star = float(inside(eV, mm, g, ib, uu))
c = float(g * ib)
uf = [float(x) for x in uu]
print(f'(2) role lottery at V\'s allotment a* = {a_star:.6g}: maximize varpi*min(e) + (1 - varpi)*mean(e) subject to '
      f'c Top_m(e) + sum u e <= a*')
for varpi in (0.0, 0.2, 0.3, 0.31, 0.32, 0.4, 0.7, 1.0):
    # variables [e (6), z (6), theta, phi]; Top_m(e) <= m theta + sum z, z >= e - theta
    nv = 2 * nn + 2
    cost = np.zeros(nv)
    cost[:nn] = -(1 - varpi) / nn
    cost[-1] = -varpi
    A, b = [], []
    row = np.zeros(nv)
    row[:nn] = uf
    row[nn:2 * nn] = c
    row[2 * nn] = c * mm
    A.append(row)
    b.append(a_star)
    for p in range(nn):
        r1 = np.zeros(nv)
        r1[p] = 1.0
        r1[nn + p] = -1.0
        r1[2 * nn] = -1.0
        A.append(r1)
        b.append(0.0)
        r2 = np.zeros(nv)
        r2[-1] = 1.0
        r2[p] = -1.0
        A.append(r2)
        b.append(0.0)
    bounds = [(0, 1)] * nn + [(0, None)] * nn + [(None, None), (None, None)]
    r = linprog(cost, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds, method='highs')
    assert r.status == 0
    e = [F(x).limit_denominator(10**9) for x in r.x[:nn]]
    real = H(e, DD, mm, g, ib, [lam] * nn, uu, uu)
    print(f'   varpi = {varpi:.2f}: allocation {[round(float(x), 4) for x in e]}, realized worst-case total '
          f'{float(real):.6g}')
