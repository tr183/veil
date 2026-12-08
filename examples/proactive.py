"""Lever 182 (refresh seats before they show a fault) in veil's terms. Run: python3 -I examples/proactive.py

veil's function: N = 100 seats, quorum 67, harmful level z = 34 (Proposition 12.6). Illustrative
premise: each seat is compromised in a round with chance p, independently of other seats and rounds, and a compromise
persists until the seat is rebuilt from a clean source with fresh keys. Without refresh, after t rounds a seat is
compromised with chance 1 - (1 - p)^t. With staggered refresh, each seat rebuilt at least every W rounds, a seat is
compromised at any time with chance at most 1 - (1 - p)^W, and the chance that some round of T has z or more
compromised seats is at most T times the binomial tail (union bound). Independence is the premise a shared defect
(one source, one implementation) breaks: refresh from a defective source restores the defect.
"""
from math import comb


def tail(N, pr, z):
    return sum(comb(N, j) * pr ** j * (1 - pr) ** (N - j) for j in range(z, N + 1))


N, z, T = 100, 34, 1000
for p in (1e-4, 1e-3):
    no_refresh = tail(N, 1 - (1 - p) ** T, z)
    line = f"p = {p:g} per seat per round, T = {T}: without refresh P(>= {z} compromised at round T) = {no_refresh:.3g}"
    for W in (10, 50, 100):
        line += f"; refresh every {W}: <= {min(1.0, T * tail(N, 1 - (1 - p) ** W, z)):.3g}"
    print(line)
    q = 1 - (1 - p) ** T
    lower = sum(comb(N, j) * q ** j * (1 - q) ** (N - j) for j in range(z))
    print(f"  without refresh, P(fewer than {z} compromised at round T) = {lower:.3g}")
