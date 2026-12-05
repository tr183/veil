"""Proposition 8.6 (a level's slice of the one allowance), worked on veil's example. Run: python3 -I levels.py

Inputs are veil's (examples/worked.py, examples/round.py, Section 7): gamma = 1/1000, m/n = 6/100,
L = 9/1000, the round's work W = 29.04 (100 parties at the common cap 0.2904), delta_s = delta/6 = 1/6000.
A new level of capability is a new class of attempt: plants of its strength must exist before the certified
escape of that class can fall below 1 (Section 7: a lineage more capable than every maker of plants is charged
at iota = 1). With N independent draws of the class, none passed, no valid bound is below 1 - delta_s^(1/N)
(Proposition 8.3(a)); the certified deliberate term of a round is at least gamma * iota * (m/n) * W.
"""
import math
from fractions import Fraction as F

gamma, mn, L = 1e-3, 6 / 100, 9e-3
dstat = 1 / 6000
a = math.log(1 / dstat)
# the round's work at the common cap of Section 10 (examples/round.py): 100 * 1125000/3873413
W = 100 * float(F(1125000, 3873413))


def beta(N):
    """least valid certified escape of a class after N independent draws, none passed (1 with no draws)"""
    return 1.0 if N == 0 else 1 - dstat ** (1 / N)


base = gamma * mn * W
print(f"a = ln(1/delta_s) = {a:.4f};  W = {W:.4f};  gamma*(m/n)*W = {base:.4e};  L = {L}")
print()
print("First-round cost of a new level, kept at work W, by plants ready when it starts (P):")
for P in (0, 10, 100, 866, 3066, 10000):
    s1 = base * beta(P)
    print(f"  P = {P:6d}: certified escape >= {beta(P):.6f}; first round >= {s1:.4e} "
          f"= {s1 / L:.4f} of L; levels L buys at most {math.floor(L / s1)}")
print()
# A level held tau rounds, B draws of its class a round, starting from P.
print("Slice of L spent on one level held tau rounds at work W, B = 9 draws a round:")
B = 9
for P in (0, 866):
    for tau in (1, 10, 100, 1000):
        tot = sum(base * beta(P + B * t) for t in range(tau))
        print(f"  P = {P:4d}, tau = {tau:5d}: >= {tot:.4e} = {tot / L:.4f} of L; levels at most {math.floor(L / tot)}")
print()
# What the round's program does instead on a level with no plants: serve at the cap with c = gamma * 1.
U = 90 * 1e-7 + 10 * 1e-5
at = 9e-5
print(f"cap on a level with no plants of its strength (c = gamma): a_t/(gamma*m + U) = {at / (gamma * 6 + U):.5f} per party")
print()
# Levels without end: the sum over levels of the first-round bound a/(P_i + a) must be finite.
print("Sum over levels i = 1..K of a/(P_i + a), plants ready growing as P_i:")
for name, Pf in (("P_i = 866 (constant)", lambda i: 866),
                 ("P_i = 866 i (linear)", lambda i: 866 * i),
                 ("P_i = 866 i^2", lambda i: 866 * i * i)):
    for K in (10, 1000, 100000):
        ssum = sum(a / (Pf(i) + a) for i in range(1, K + 1))
        print(f"  {name:22s} K = {K:6d}: {ssum:.5f}  (times gamma*(m/n)*W: {ssum * base:.4e})")
