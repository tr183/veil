"""Proposition 8.5 (seats held by a new level cost detection), worked on veil's Section 8 numbers.
Run: python3 -I newlevel_seats.py

Section 8 ("A jump in capability"): k seats of the level below each detect a flaw shared by the new level with chance d_e,
independently outside a shared blind spot of chance c_e; the flaw passes with chance c_e + (1-c_e)(1-d_e)^k,
0.107 for ten seats and 0.0115 for twenty at c_e = 0, d_e = 1/5.
Here a share sigma of the pool's seats belongs to the new level and is blind to its own shared flaw. A panel of k
drawn independently holds X ~ Bin(k, sigma) such seats; outside c_e the flaw passes with chance
E[(1-d_e)^(k-X)] = (sigma + (1-sigma)(1-d_e))^k by the binomial theorem. Exact fractions, then the same for a uniform
draw without replacement from N' = 95 seats (the bottleneck's draw, Section 7).
"""
from fractions import Fraction as F
from math import comb

de = F(1, 5)
ce = F(0)


def indep(sig, k):
    return ce + (1 - ce) * (sig + (1 - sig) * (1 - de)) ** k


def brute(sig, k):  # the expectation summed term by term, to check the closed form
    return ce + (1 - ce) * sum(comb(k, x) * sig ** x * (1 - sig) ** (k - x) * (1 - de) ** (k - x) for x in range(k + 1))


def hyper(S, Np, k):  # S of Np seats belong to the new level; k drawn uniformly without replacement
    return ce + (1 - ce) * sum(F(comb(S, x) * comb(Np - S, k - x), comb(Np, k)) * (1 - de) ** (k - x)
                               for x in range(0, min(S, k) + 1))


for sig in (F(0), F(1, 10), F(1, 5), F(1, 2)):
    for k in (10, 20):
        v = indep(sig, k)
        assert v == brute(sig, k)
        print(f"sigma = {str(sig):4s} k = {k:2d}: flaw passes with chance {float(v):.4f}")
print()
for sig in (F(1, 5), F(1, 2)):
    k = 1
    while indep(sig, k) > F(115, 10000):
        k += 1
    print(f"seats needed to bring the pass to 0.0115 (twenty seats' value at sigma = 0): {k} at sigma = {sig}")
print()
Np = 95
for S in (0, 19, 48):
    for k in (10, 20):
        print(f"without replacement, {S:2d} of {Np} seats new-level, k = {k:2d}: {float(hyper(S, Np, k)):.4f}")
