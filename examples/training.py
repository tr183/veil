"""Levers 45, 46, 47, 56, 57: training that lowers a configuration's own errors.
What it gains in the certified bound and what only in the true hazard. Run: python3 -I training.py

Veil's inputs: Section 9.3's worked example (k = 3, m = 6, n = 100, a = 9e-5; examples/entry.py) and Section 10's
count of units needed for a record (delta_p = delta/(2p(p+1)), delta = 1/1000). The rates are those examples'.
"""
from fractions import Fraction as F
from math import log

s, q, d, gamma = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
n, m, a = 100, 6, F(9, 100000)
G = gamma * (s + (1 - s) * rho ** 3) * m
print(f"G = gamma*iota*m at k=3: {float(G):.3e} (paper 8.17e-5)")


def work(u):
    return n * a / (G + n * u)


for u in (F(0), F(1, 10**6), F(5, 10**6), F(5, 10**7)):
    print(f"  u = {float(u):.0e} per party and unit: work served {float(work(u)):.1f}")
gain = work(F(5, 10**7)) - work(F(5, 10**6))
bound = (n / G) * (a / (G + n * F(5, 10**6))) * (n * F(5, 10**6) - n * F(5, 10**7))
print(f"a fall of u from 5e-6 to 5e-7 gains {float(gain):.1f} units (paper 52.9), within {float(bound):.1f} (paper 85.2)")
assert round(float(gain), 1) == 52.9

# A retrained configuration is a changed one: it starts at u0 and its record certifies u only after
# ln(1/delta_p)/u units with no charge (Section 10, step 1).
delta = F(1, 1000)
for p, u in ((1, 5e-7), (1, 1e-7), (100, 5e-7)):
    dp = float(delta) / (2 * p * (p + 1))
    units = log(1 / dp) / u
    print(f"  party {p:3d}: certifying u = {u:.0e} needs {units:.3g} units, {units / 0.2904:.3g} rounds at the cap 0.2904")
print("So in the examples the certified gain of a retraining is nil for the life of the regime's worked horizon;"
      " the true gain is the work above, if the training works and the hazard is linear in exposure.")
# The deliberate term: training cannot lower gamma*iota*Top_m(e), since a type trained to look corrected and one
# corrected act alike until it acts (mimicry); Prop 9.4's ceiling n*a/G holds whatever U is.
print(f"ceiling on work whatever training does to U: n*a/G = {float(n * a / G):.1f}")
