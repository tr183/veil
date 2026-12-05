"""Exact checks of Top_m and the caps of Section 6 (Propositions 6.1 and 6.2; Figure 6). Run: python3 -I topm_check.py
Brute force over subsets with exact fractions: Top_m, its LP form, subadditivity, homogeneity, convexity,
monotonicity, averaging, the cap, the cap rule's safety, the largest safe cap, and the proportional rule's lack of a
guarantee."""
from fractions import Fraction as F
from itertools import combinations
import random

random.seed(20261204)

def top(m, e):
    n = len(e)
    if m > n:
        return F(0)
    return max(sum((e[i] for i in A), F(0)) for A in combinations(range(n), m))

def lp(m, e, th):
    return m * th + sum(max(x - th, F(0)) for x in e)

def rnd(lo=-20, hi=20, den=7):
    return F(random.randint(lo * den, hi * den), den)

fails = 0
cases = 0
for trial in range(3000):
    n = random.randint(1, 7)
    e = [rnd() for _ in range(n)]
    e2 = [rnd() for _ in range(n)]
    for m in range(0, n + 1):
        cases += 1
        t = top(m, e)
        # LP upper bound at random thetas and at every breakpoint
        for th in [rnd() for _ in range(5)] + e:
            fails += lp(m, e, th) < t
        # attained: at the m-th largest (m >= 1), at max(e) for m = 0
        s = sorted(e, reverse=True)
        th_star = s[m - 1] if m >= 1 else s[0]
        fails += lp(m, e, th_star) != t
        # subadditive, homogeneous, convex, monotone
        fails += top(m, [a + b for a, b in zip(e, e2)]) > t + top(m, e2)
        c = F(random.randint(0, 30), 7)
        fails += top(m, [c * a for a in e]) != c * t
        tt = F(random.randint(0, 10), 10)
        fails += top(m, [tt * a + (1 - tt) * b for a, b in zip(e, e2)]) > tt * t + (1 - tt) * top(m, e2)
        eh = [a + abs(rnd()) for a in e]
        fails += top(m, eh) < t
        # averaging
        fails += m * sum(e) > n * t
        # cap and constant
        th = max(e)
        fails += t > m * th
        fails += top(m, [th] * n) != m * th
print(f"Top_m identities: {cases} (n, m) cases, failures {fails}")

# The cap rule is safe, and the largest safe common cap is at least K/m.
def largest_safe_cap(m, K, D):
    """The largest theta >= 0 with top(m, min(D, theta)) <= K, or None if every theta is safe (exact: the map is
    piecewise linear and nondecreasing in theta, with breakpoints at the demands)."""
    g = lambda th: top(m, [min(d, th) for d in D])
    if g(max(D)) <= K:
        return None
    pts = sorted(set([F(0)] + D))
    for a, b in zip(pts, pts[1:]):
        if g(b) > K >= g(a):
            # on [a, b] the slope is the number of the top m with demand above a, constant
            slope = (g(b) - g(a)) / (b - a)
            return a + (K - g(a)) / slope
    raise AssertionError

fails2 = 0
for trial in range(3000):
    n = random.randint(1, 7)
    m = random.randint(1, n)
    K = F(random.randint(0, 60), 7)
    D = [F(random.randint(0, 80), 7) for _ in range(n)]
    cap = [min(d, K / m) for d in D]
    fails2 += top(m, cap) > K
    th = largest_safe_cap(m, K, D)
    if th is not None:
        fails2 += th < K / m
        fails2 += top(m, [min(d, th) for d in D]) != K
print(f"cap rule safe and largest safe cap >= K/m: 3000 profiles, failures {fails2}")

# The all-equal profile: an anonymous rule gives everyone the same amount c, and m*c <= K.
# The proportional rule e = lam * D with lam = K / top_m(D): a party demanding d = 1, the others demanding M.
print("proportional rule, n = 3, m = 1, K = 1, party demands 1, the other two demand M:")
for M in [F(1), F(10), F(100), F(1000)]:
    D = [F(1), M, M]
    lam = F(1) / top(1, D)
    print(f"  M = {M}: proportional gives {lam * D[0]}, the cap rule gives {min(D[0], F(1))}")
print("proportional rule, n = 5, m = 2, K = 2, party demands 1, the other four demand M:")
for M in [F(1), F(10), F(100), F(1000)]:
    D = [F(1)] + [M] * 4
    lam = F(2) / top(2, D)
    print(f"  M = {M}: proportional gives {lam * D[0]}, the cap rule gives {min(D[0], F(1))}")
# The example in the note: D = (10, 3, 3), m = 2, K = 6.
D = [F(10), F(3), F(3)]
lam = F(6) / top(2, D)
prop = [lam * d for d in D]
th = largest_safe_cap(2, F(6), D)
capd = [min(d, th) for d in D]
print(f"D = (10, 3, 3), m = 2, K = 6: proportional {[str(x) for x in prop]} total {sum(prop)}, "
      f"least share {min(a / d for a, d in zip(prop, D))}; tight cap theta = {th}, allocation "
      f"{[str(x) for x in capd]} total {sum(capd)}, least share {min(a / d for a, d in zip(capd, D))}")
print("ALL PASS" if fails == 0 and fails2 == 0 else "FAILURES")
