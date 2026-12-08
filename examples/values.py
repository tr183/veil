"""Worked examples of Section 10, "Where the tolerance comes from" (Propositions 10.6 and 10.7). Run: python3 -I examples/values.py
Exact arithmetic. Inputs: Section 10's round (n = 100, m = 6, gamma = 1/1000, s = 1/100, rho_A = 77/500, two
authorizers; 90 parties at u = 1e-7 and 10 at u = 1e-5, demand 1), and outside hazards h per unit of unserved demand
from Section 9.2's illustration (5e-6) downward. Numbers are examples, not recommendations."""
from fractions import Fraction as F
from math import comb


def topm(e, m):
    return sum(sorted(e, reverse=True)[:m])


def inside(c, m, u, e):
    return c * topm(e, m) + sum(up * ep for up, ep in zip(u, e))


def total(c, m, u, D, h, e):
    """Certified inside hazard plus h per unit of demand left unserved (the adversary's outside harm, a constant,
    left out)."""
    return inside(c, m, u, e) + h * sum(d - x for d, x in zip(D, e))


def tier(up, d, nu, c, h):
    if up >= h:
        return F(0)
    if up + c >= h:
        return min(nu, d)
    return d


def phi(c, m, u, D, h, nu):
    """c*m*nu plus each party's least value of c*(x - nu)^+ + (u_p - h)*x over 0 <= x <= D_p."""
    v = c * m * nu
    for up, d in zip(u, D):
        x = tier(up, d, nu, c, h)
        v += c * max(x - nu, 0) + (up - h) * x
    return v


def least_harm(c, m, u, D, h):
    """Phi is linear between the breakpoints 0 and D_p and rises with slope c*m beyond the largest, so its least value
    over nu >= 0 is at a breakpoint; ties go to the largest nu (more work, a higher floor)."""
    pts = sorted(set([F(0)] + list(D)))
    best = min(phi(c, m, u, D, h, p) for p in pts)
    nu = max(p for p in pts if phi(c, m, u, D, h, p) == best)
    x = [tier(up, d, nu, c, h) for up, d in zip(u, D)]
    return nu, x


def brute(c, m, u, D, h, grid):
    """Independent check on small cases: every allocation on a grid that contains the breakpoints."""
    import itertools
    best = None
    for e in itertools.product(*[[g for g in grid if g <= d] for d in D]):
        v = total(c, m, u, D, h, list(e))
        if best is None or v < best:
            best = v
    return best


def f(x, k=4):
    return f'{float(x):.{k}g}'


gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
iota = s + (1 - s) * rho ** 2
c, m, n = gamma * iota, 6, 100
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
D = [F(1)] * n
print('Section 10 round: iota =', iota, '~', f(iota), '; c =', f(c), '; c*m =', f(c * m))

# The regime of Section 10 at its allotment a_t = 9/100000: common cap 1125000/3873413 for every party.
theta = F(1125000, 3873413)
e10 = [theta] * n
print('Section 10 at a_t = 9e-5: inside', f(inside(c, m, u, e10)), '; work', f(sum(e10)))

print('\nThe least-harm allocation (Proposition 10.6) against the outside hazard h:')
for h in (F(5, 10**6), F(3, 10**6), F(5, 2 * 10**6), F(2, 10**6), F(1, 10**6)):
    nu, x = least_harm(c, m, u, D, h)
    served = sum(x)
    a = inside(c, m, u, x)
    tot = total(c, m, u, D, h, x)
    tot10 = total(c, m, u, D, h, e10)
    excl = sum(1 for xp in x if xp == 0)
    kappa = c / (h - u[0]) if h > u[0] else None
    print(f' h = {f(h)}: cap nu* = {f(nu)}, served {f(served)}, excluded {excl}; inside a* = {f(a)};'
          f' total {f(tot)} (Section 10 at 9e-5: {f(tot10)}); kappa = c/(h - u) = {f(kappa) if kappa else "-"}')
thr = c * m / 90 + F(1, 10**7)
print(' the ninety are served in full exactly when 90(h - u) > c*m, i.e. h >', f(thr))

def cap_rule_least(c, m, u, D, h):
    """Section 10's cap rule at the allotment of least total hazard: H(a) is linear between the allotments at which
    the cap reaches a demand, so the least value is at a = 0 or one of those."""
    best = None
    for th in sorted(set([F(0)] + list(D))):
        e = [min(d, th) for d in D]
        v = total(c, m, u, D, h, e)
        if best is None or v < best[0] or (v == best[0] and th > best[1]):
            best = (v, th, e)
    return best


print('\nThe adopted rule (exclusion of records at or above h, then the cap rule) against the cap rule for all:')
for h in (F(5, 10**6), F(3, 10**6), F(2, 10**6)):
    v_all, th_all, _ = cap_rule_least(c, m, u, D, h)
    keep = [i for i in range(n) if u[i] < h]
    ex = [i for i in range(n) if u[i] >= h]
    v_k, th_k, e_k = cap_rule_least(c, m, [u[i] for i in keep], [D[i] for i in keep], h)
    v_adopt = v_k + h * sum(D[i] for i in ex)
    nu, x = least_harm(c, m, u, D, h)
    v_bench = total(c, m, u, D, h, x)
    print(f' h = {f(h)}: cap rule for all: cap {f(th_all)}, total {f(v_all)}; adopted: cap {f(th_k)} for {len(keep)},'
          f' total {f(v_adopt)}; benchmark {f(v_bench)}')
thr_all = (c * m + sum(u)) / n
print(' the cap rule for all serves anyone only if h > (c*m + U)/n =', f(thr_all))


print('\nSpread demands: 90 parties at u = 1e-7 with D_p = 2p/90 (p = 1..90), h = 3e-6:')
u2, D2 = [F(1, 10**7)] * 90, [F(2 * p, 90) for p in range(1, 91)]
h = F(3, 10**6)
nu, x = least_harm(c, m, u2, D2, h)
capped = sum(1 for xp, d in zip(x, D2) if xp < d)
print(f' nu* = {nu} ~ {f(nu)}; parties held at the cap: {capped}; served in full: {90 - capped};'
      f' c*m/(h - u) = {f(c * m / (h - u2[0]))}; inside a* = {f(inside(c, m, u2, x))}')

print('\nAgainst exhaustive search on small cases (grid of quarters, demands in quarters):')
import random
rng = random.Random(20261204)
grid = [F(i, 4) for i in range(0, 9)]
worst = 0
for trial in range(300):
    k = rng.randint(2, 5)
    mm = rng.randint(1, k)
    cc = F(rng.randint(1, 8), 10)
    uu = [F(rng.randint(0, 12), 10) for _ in range(k)]
    DD = [F(rng.randint(1, 8), 4) for _ in range(k)]
    hh = F(rng.randint(0, 15), 10)
    nu, x = least_harm(cc, mm, uu, DD, hh)
    v = total(cc, mm, uu, DD, hh, x)
    b = brute(cc, mm, uu, DD, hh, grid)
    assert v <= b, (trial, v, b)
    worst = max(worst, v - b)
print(' 300 cases: the rule was never worse than the best grid allocation (largest excess', worst, ')')

print('\nComposites (Proposition 13.14, a coalition with 6 of 20 units): the chance falls by')
P = [F(comb(6, k), comb(20, k)) for k in range(0, 7)]
for k in range(2, 6):
    print(f' k = {k} -> {k + 1}: {f(P[k] - P[k + 1])}  (P(k) = {f(P[k])})')
print(' add an authorizer while gamma_C * x_C * (P(k) - P(k+1)) exceeds omega_C / r (rule in the text)')

print('\nThe learning check: value of information per deployed round, VOI = min(pi(dV - C), (1 - pi)C) if dV > C:')
for pi in (F(1, 4), F(1, 2), F(3, 4)):
    dV, C = F(529, 10), F(10)
    voi = min(pi * (dV - C), (1 - pi) * C) if dV > C else F(0)
    print(f' pi = {pi}: dV = 52.9 (Section 9.3), C = 10 work units: VOI = {f(voi)} a round; zero while nothing is deployed')
