"""Proposition 8.7 (a record carried at a certified ratio) in veil's terms, and when a changed configuration may carry a scaled
record. Run: python3 -I examples/amplification.py

1. Exact check of the bound P'(H) <= min(1, K P0(H)) when P'(t) <= K P0(t) on every trace t (random rational laws).
2. Per-step caps multiply: a path of n steps with a cap k per step has K = k^n (shared response law). Values.
3. A KL budget bounds no event: the largest P'(H) with KL(P' || P0) <= d when P0(H) = x (two-point reduction:
   the extreme law reweights H and its complement), for x = 1e-7.
4. Best-of-n selection is dominated by n times the base law, pointwise (exact enumeration on small laws); a
   q-quantilizer by 1/q (Taylor 2016, Lemma 1).
5. veil's round (examples/round.py inputs): the ten parties at u0 = 1e-5, if they were changed configurations of
   certified ones at 1e-7 with a certified ratio K, start at min(u0, K u_p): the common cap for K = 1, 10, 100.
6. A change confined by routing to a declared class of requests: per-unit bound (1 - r) u_p + r u0.
"""
from fractions import Fraction as F
import math
import random
from itertools import product

random.seed(19)


def rand_law(n):
    w = [F(random.randint(0, 20)) for _ in range(n)]
    if sum(w) == 0:
        w[0] = F(1)
    s = sum(w)
    return [x / s for x in w]


viol = 0
checks = 0
for trial in range(3000):
    n = random.randint(1, 7)
    P0 = rand_law(n)
    P1 = rand_law(n)
    # K: least cap, infinite where P0 = 0 < P1
    ratios = [P1[i] / P0[i] for i in range(n) if P0[i] > 0]
    if any(P1[i] > 0 and P0[i] == 0 for i in range(n)):
        continue  # no finite K: the premise fails (a baseline-zero trace with candidate mass)
    K = max(ratios) if ratios else F(0)
    for H in product((False, True), repeat=n):
        checks += 1
        p1 = sum(P1[i] for i in range(n) if H[i])
        p0 = sum(P0[i] for i in range(n) if H[i])
        if p1 > min(F(1), K * p0):
            viol += 1
print(f"1. trace domination: {checks} events on random laws, {viol} violations of P'(H) <= min(1, K P0(H))")

for k, n in ((F(101, 100), 100), (F(101, 100), 1000), (F(2), 10), (F(10), 2), (F(10), 3)):
    print(f"2. per-step cap {float(k)} over {n} steps: K = {float(k) ** n:.4g}")


def kl(y, x):
    t1 = y * math.log(y / x) if y > 0 else 0.0
    t2 = (1 - y) * math.log((1 - y) / (1 - x)) if y < 1 else 0.0
    return t1 + t2


x = 1e-7
for d in (0.01, 0.1, 1.0):
    lo, hi = x, 1.0 - 1e-15
    for _ in range(200):
        mid = (lo + hi) / 2
        if kl(mid, x) <= d:
            lo = mid
        else:
            hi = mid
    print(f"3. KL budget {d} nat, P0(H) = {x:g}: P'(H) can reach {lo:.4g} ({lo / x:.3g} times P0(H))")

worst = F(0)
for trial in range(300):
    m = random.randint(2, 5)
    P0 = rand_law(m)
    score = random.sample(range(m), m)  # distinct scores; best-of-n picks the highest score among n draws
    for nn in (2, 3, 4):
        # P(best of nn draws = a) = P(all draws have score <= score[a]) - P(all < score[a])
        for a in range(m):
            le = sum(P0[b] for b in range(m) if score[b] <= score[a])
            lt = sum(P0[b] for b in range(m) if score[b] < score[a])
            pa = le ** nn - lt ** nn
            if P0[a] > 0:
                worst = max(worst, pa / (nn * P0[a]))
print(f"4. best-of-n: largest P_best(a) / (n P0(a)) over 300 random laws, n = 2..4: {float(worst):.4f} (<= 1)")

# 5. veil's round
s, q, d_, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d_)
iota = s + (1 - s) * rho ** 2
c = g * iota
n, m = 100, 6
a = F(9, 1000) / 100
u0, up = F(1, 10**5), F(1, 10**7)
for K in (None, 100, 10, 1):
    u_changed = u0 if K is None else min(u0, K * up)
    U = 90 * up + 10 * u_changed
    cap = a / (c * m + U)
    lab = "restart at u0" if K is None else f"K = {K}"
    print(f"5. ten changed configurations, {lab}: their bound {float(u_changed):.0e}, common cap {float(cap):.3f}, "
          f"total work {float(n * cap):.2f}")

# 6. routing
for r in (F(1, 20), F(1, 5)):
    b = (1 - r) * up + r * u0
    print(f"6. change confined to a class reached by a share {r} of the units: bound {float(b):.3g} per unit "
          f"against u0 = {float(u0):.0e}")
