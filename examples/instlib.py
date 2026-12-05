"""Library for the installation scripts (Section 10, "Which installation"). Exact fractions. Imported by installation.py,
horizon_install.py and lp_check.py; it prints nothing."""
from fractions import Fraction as F
import itertools


def fl(x, k=4):
    return f'{float(x):.{k}g}'


def topm(v, m):
    return sum(sorted(v, reverse=True)[:m])


def botm(v, m):
    return sum(sorted(v)[:m])


def H(e, D, m, g, ib, lam, u, uo, lamH=None):
    """Worst-case total hazard (Proposition 10.7). lam, u, uo are per-party lists. lam is the adversary's outside share
    (lam_A of Section 10); lamH, the honest parties' (lam_H), defaults to lam."""
    lamH = lam if lamH is None else lamH
    adv = topm([g * (ib * ep + lp * (dp - ep)) for ep, dp, lp in zip(e, D, lam)], m)
    own = sum(up * ep + lh * uop * (dp - ep) for ep, dp, lh, up, uop in zip(e, D, lamH, u, uo))
    return adv + own


def least(D, m, g, ib, lam, u, uo, lo=None, lamH=None):
    """Exact least of H over lo <= e <= D (lo = 0 by default; a service floor sets lo = phi*D).
    Top_m(v) = min over theta of m*theta + sum_p (v_p - theta)^+, so for each theta the problem separates by party; each
    party's part is convex and piecewise linear in e_p, least at lo_p, D_p or where its adversarial harm equals theta.
    The outer function of theta is convex and piecewise linear with breakpoints among the adversarial harms at lo_p and
    D_p, so trying those (and 0) is exact. Returns (H(e), e) for the plan found; H(e) is evaluated directly."""
    n = len(D)
    lo = lo or [F(0)] * n
    lamH = lam if lamH is None else lamH

    def part(p, th):
        a0 = g * (ib * lo[p] + lam[p] * (D[p] - lo[p]))
        sl = g * (ib - lam[p])
        own0 = u[p] * lo[p] + lamH[p] * uo[p] * (D[p] - lo[p])
        osl = u[p] - lamH[p] * uo[p]
        cands = {lo[p], D[p]}
        if sl != 0:
            x = lo[p] + (th - a0) / sl
            if lo[p] < x < D[p]:
                cands.add(x)
        best = None
        for x in cands:
            val = max(a0 + sl * (x - lo[p]) - th, 0) + own0 + osl * (x - lo[p])
            if best is None or val < best[0]:
                best = (val, x)
        return best

    ths = {F(0)}
    for p in range(n):
        ths.add(g * (ib * lo[p] + lam[p] * (D[p] - lo[p])))
        ths.add(g * ib * D[p])
    best = None
    for th in sorted(ths):
        parts = [part(p, th) for p in range(n)]
        tot = m * th + sum(x[0] for x in parts)
        if best is None or tot < best[0]:
            best = (tot, [x[1] for x in parts])
    e = best[1]
    return H(e, D, m, g, ib, lam, u, uo, lamH), e


def grid_least(D, m, g, ib, lam, u, uo, steps=4, lamH=None):
    """Brute force over a grid (an independent check on small cases)."""
    axes = [[d * F(i, steps) for i in range(steps + 1)] for d in D]
    return min(H(list(x), D, m, g, ib, lam, u, uo, lamH) for x in itertools.product(*axes))


def closed_unit(m, g, ib, lam, u, uo, lamH=None):
    """Proposition I.1: unit demands, a common lam (the adversary's) and a common lamH (the honest parties', default
    lam), any records. Returns the least worst-case total hazard."""
    n = len(u)
    lamH = lam if lamH is None else lamH
    a = [up - lamH * uop for up, uop in zip(u, uo)]
    Uo = sum(uo)
    if lam <= ib:                      # (i): Proposition 10.6 with c = g(ib - lam), h_p = lam*uo_p, D = 1
        c = g * (ib - lam)
        full = [p for p in range(n) if a[p] + c < 0]
        band = [p for p in range(n) if -c <= a[p] < 0]
        v0 = c * min(m, len(full)) + sum(a[p] for p in full)
        v1 = c * min(m, len(full) + len(band)) + sum(a[p] for p in full + band)
        return m * g * lam + lamH * Uo + min(v0, v1)
    gg = g * (lam - ib)                # (ii)
    b = sum(1 for x in a if x >= gg)
    S = gg * (m - b) - sum(x for x in a if 0 < x < gg)
    return m * g * lam + lamH * Uo + sum(x for x in a if x <= 0) - max(F(0), S)


def A_sym(m, g, ib, n, u):              # serve all, equal records, unit demands
    return m * g * ib + n * u


def R_sym(m, g, lam, n, uo, lamH=None):  # refuse all
    lamH = lam if lamH is None else lamH
    return m * g * lam + lamH * n * uo


def switch(m, g, ib, U, Uo):            # Proposition 10.7(d): lam* (iota)
    return (m * g * ib + U) / (m * g + Uo)




def inside(x, m, g, ib, u):
    """Section 10's certified inside hazard C(e) = c Top_m(e) + sum u_p e_p, with c = g*ib."""
    return g * ib * topm(x, m) + sum(up * xp for up, xp in zip(u, x))


def d7_round(D, m, g, ib, lam, u, uo, iters=200):
    """The least-hazard rule as written: allotment a* = inside hazard of the least plan; the round serves the common cap at a* to every
    party not excluded by Proposition 10.7(c) (lam_p <= iota and u_p >= lam_p uo_p). Returns (least, realized, cap)."""
    v, e = least(D, m, g, ib, lam, u, uo)
    a_star = inside(e, m, g, ib, u)
    inc = [not (lam[p] <= ib and u[p] >= lam[p] * uo[p]) for p in range(len(D))]

    def alloc(th):
        return [min(D[p], th) if inc[p] else F(0) for p in range(len(D))]
    if inside(alloc(max(D)), m, g, ib, u) <= a_star:
        th = max(D)
    else:
        lo_, hi_ = F(0), max(D)
        for _ in range(iters):
            mid = (lo_ + hi_) / 2
            if inside(alloc(mid), m, g, ib, u) <= a_star:
                lo_ = mid
            else:
                hi_ = mid
        th = lo_
    x = alloc(th)
    return v, H(x, D, m, g, ib, lam, u, uo), th
