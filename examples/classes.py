"""Lever 29 (check what is checkable first) and lever 31 (methods that miss apart): the certificate takes the
largest escape bound over classes (Section 7, Section 11 "Removal selects"), so moving a class from judgment to the
deterministic checker removes it from the maximum. Run: python3 -I classes.py

Veil's inputs as examples/round.py. The second class's plant pass chance and the checker's fault chance are
ILLUSTRATIVE.
"""
from fractions import Fraction as F

s, q, d, gamma = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
n, m = 100, 6
U = sum([F(1, 10**7)] * 90 + [F(1, 10**5)] * 10)
a = F(9, 1000) / 100


def iota_of(d_class, k=2, s_=s):
    rho = q + (1 - q) * (1 - d_class)
    return s_ + (1 - s_) * rho ** k


def cap(iota):
    return a / (gamma * iota * m + U)


i_judged = iota_of(d)                  # the worked example's class: honest detection 9/10
i_hard = iota_of(F(6, 10))            # a class of matters of record that authorizers detect less well (illustrative)
print(f"class judged as in the worked example: iota = {float(i_judged):.5f}, cap {float(cap(i_judged)):.4f}")
print(f"a second class judged at detection 0.6: iota = {float(i_hard):.5f}")
worst = max(i_judged, i_hard)
print(f"certificate takes the largest: iota = {float(worst):.5f}, cap {float(cap(worst)):.4f},"
      f" work {float(n * cap(worst)):.2f}")
for fault in (F(1, 1000), F(1, 100)):
    w = max(i_judged, fault)
    print(f"second class moved to the checker, fault chance {float(fault)} (seeded-fault tested):"
          f" largest iota = {float(w):.5f}, cap {float(cap(w)):.4f}, work {float(n * cap(w)):.2f}")

# Lever 31: methods that miss apart lower the joint floor s; two methods each with a floor of 1/100 that fail
# together only through a common cause of 1/1000 (illustrative) give s = 1/1000 at most, if certified by joint plants.
for s_ in (F(1, 100), F(1, 1000)):
    i = iota_of(d, 2, s_)
    print(f"floor s = {float(s_)}: iota(k=2) = {float(i):.5f}, cap {float(cap(i)):.4f}, work {float(n * cap(i)):.2f}")
