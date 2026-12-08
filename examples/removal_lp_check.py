"""LP checks of the round's program with removal (Proposition 10.5: R7 is its highest common level, R9 the comparison
with the ledger-only program), against HiGHS. Run: python3 -I removal_lp_check.py (needs numpy and scipy)
Positions: established parties in the removal-backed class R (capped at theta_R by the one-time charge), parties in
the per-round class F (the unit of unlinked names, parties past their trial caps), and N newcomers. Per-round
hazard: c*Top_min(m, nF)(e_F) + sum_p u_p e_p + N (c + u0) x_room. Claims checked:
  R7  the largest floor is min(theta_R, a/(c min(m, nF) + U + N (c + u0))) when demand does not bind, and the
      allocation at that floor is the common level (total = positions * floor) when the per-round budget binds;
  R9  with the same per-round allotment, the removal program's floor is at least the ledger-only program's floor
      (which charges c Top_m over all established parties), as long as theta_R is at least the latter.
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261203)


def program(c, m, u_R, u_F, N, u0, a, thetaR, removal=True, floor=None):
    """Variables: e_R (nR), e_F (nF), x_room (N, one per newcomer), t >= 0, z (n_top), phi.
    If floor is None: maximize phi. Else: maximize total exposure with every position >= floor."""
    nR, nF = len(u_R), len(u_F)
    if not removal:                       # ledger only: the whole established population is in Top_m
        top_idx = list(range(nR + nF))
    else:
        top_idx = list(range(nR, nR + nF))
    nT = len(top_idx)
    nv = nR + nF + N + 1 + nT + 1
    iE, iX, it, iz, iphi = 0, nR + nF, nR + nF + N, nR + nF + N + 1, nv - 1
    A, b = [], []
    # budget: c (m' t + sum z) + sum u e + (c + u0) sum x <= a, m' = min(m, nT)
    row = np.zeros(nv)
    mm = min(m, nT)
    if nT > 0:
        row[it] = c * mm
        row[iz:iz + nT] = c
    row[iE:iE + nR] = u_R
    row[iE + nR:iE + nR + nF] = u_F
    row[iX:iX + N] = c + u0
    A.append(row / a); b.append(1.0)          # scaled for the solver's tolerances
    # z_q >= e_q - t
    for jj, q in enumerate(top_idx):
        row = np.zeros(nv); row[iE + q] = 1; row[it] = -1; row[iz + jj] = -1
        A.append(row); b.append(0)
    # positions >= phi (or >= floor)
    for p in range(nR + nF + N):
        row = np.zeros(nv); row[p] = -1
        if floor is None:
            row[iphi] = 1; A.append(row); b.append(0)
        else:
            A.append(row); b.append(-floor)
    bounds = [(0, None)] * nv
    if removal:
        for p in range(nR):
            bounds[p] = (0, thetaR)
    bounds[iphi] = (None, None)
    obj = np.zeros(nv)
    if floor is None:
        obj[iphi] = -1
    else:
        obj[:nR + nF + N] = -1
    res = linprog(obj, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds, method='highs')
    assert res.status == 0, res.message
    return res.x, -res.fun


ok_r7 = ok_tot = ok_r9 = 0
n_tot = n_r9 = 0                      # instances in which the check is not vacuous
cases = 400
for it in range(cases):
    n = int(rng.integers(3, 30))
    nF = int(rng.integers(0, min(n, 12) + 1))
    nR = n - nF
    m = int(rng.integers(1, 9))
    c = float(rng.uniform(1e-5, 1e-3))
    u = rng.uniform(1e-8, 1e-5, n)
    u_R, u_F = u[:nR], u[nR:]
    N = int(rng.integers(0, 6))
    u0 = float(u.max() * rng.uniform(1, 3))
    a = float(rng.uniform(1e-5, 1e-3))
    U = u.sum()
    lvl = a / (c * min(m, nF) + U + N * (c + u0))
    thetaR = float(lvl * rng.choice([0.5, 1.5, 1e6]))
    x, phi = program(c, m, u_R, u_F, N, u0, a, thetaR)
    pred = min(thetaR, lvl) if nR > 0 else lvl   # with no removal-backed party the cap binds no one
    ok_r7 += abs(phi - pred) <= 1e-7 * max(1.0, pred)
    if thetaR >= lvl or nR == 0:          # the per-round budget binds: the common level is the only allocation
        x2, tot = program(c, m, u_R, u_F, N, u0, a, thetaR, floor=phi * (1 - 1e-12))
        ok_tot += abs(tot - (n + N) * phi) <= 1e-5 * (n + N) * phi
        n_tot += 1
    else:
        ok_tot += 1
    # R9: ledger-only floor with the same allotment
    _, phi0 = program(c, m, u_R, u_F, N, u0, a, thetaR, removal=False)
    pred0 = a / (c * min(m, n) + U + N * (c + u0))
    if thetaR >= phi0:
        ok_r9 += phi >= phi0 * (1 - 1e-9) and abs(phi0 - pred0) <= 1e-7 * pred0
        n_r9 += 1
    else:
        ok_r9 += 1
print(f'R7 largest floor = min(theta_R, a/(c min(m, nF) + U + N(c + u0))): {ok_r7}/{cases}')
print(f'R7 at that floor, total work = (positions) x floor (the common level is the only allocation): {ok_tot}/{cases}')
print(f'  of which the per-round budget binds (theta_R at least the per-round level, or no removal-backed party), '
      f'so the check is not vacuous: {n_tot}')
print(f'R9 removal floor >= ledger-only floor at the same allotment: {ok_r9}/{cases}')
print(f'  of which theta_R is at least the ledger-only level, so the check is not vacuous: {n_r9}')
