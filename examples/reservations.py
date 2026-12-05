"""Reservations beside new grants (Section 10, the round, step 5). Exact rationals, standard library.
Run: python3 -I reservations.py

A decision of an earlier round reserves exposure e'' that is served beside the round's new exposure e'. On the new
exposure alone, C(e') <= a_t with demands (D_p - e''_p)^+, Proposition 10.1 applies as stated. This script shows that
on each party's total service, under the joint constraint C(e'' + e') <= a_t + C(e''), raising every total to one
common level is not always leximin-optimal: committed exposure above that level leaves room the level does not use.
C(e) = c * Top_m(e) + sum_p u_p e_p."""
from fractions import Fraction as F
from itertools import product

m, c = 1, F(1)
u = (F(0), F(0), F(1))
e2 = (F(1), F(0), F(0))            # committed exposure e''
D = (F(1), F(1), F(1))
a = F(1, 2)

def C(e):
    return c * sum(sorted(e, reverse=True)[:m]) + sum(up * ep for up, ep in zip(u, e))

budget = a + C(e2)
print("C(e'') =", C(e2), "; joint budget a_t + C(e'') =", budget)

# the common level: e_p = max(e''_p, min(D_p, theta)), the largest theta that fits
def common(theta):
    return tuple(max(x, min(d, theta)) for x, d in zip(e2, D))
grid = [F(k, 100) for k in range(101)]
theta = max(t for t in grid if C(common(t)) <= budget)
ec = common(theta)
print("common level theta =", theta, "; totals", [str(x) for x in ec], "; cost", C(ec))

# every feasible total on the grid (each total at least its commitment, at most its demand), leximin order
feas = [e for e in product(*[[x for x in grid if lo <= x <= d] for lo, d in zip(e2, D)]) if C(e) <= budget]
best = max(feas, key=lambda e: sorted(e))
print("leximin-best total on a grid of 1/100:", [str(x) for x in best], "; cost", C(best))
print("sorted totals: common", [str(x) for x in sorted(ec)], " best", [str(x) for x in sorted(best)])
print("the common level is leximin-optimal:", sorted(ec) == sorted(best))
