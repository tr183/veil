"""Section 11, "Potency": the round's cap when each unit of exposure that escapes is a severe harm (gamma = 1 a unit).
The last line is for an attempt that is a severe harm if it escapes, whatever its size. Exact fractions.
Run: python3 -I capable_cap.py
Inputs of worked.py at two authorizers (escape iota_2), m = 6 adversarial parties, allotment a = 9/100000; the
common cap 0.290 of Section 10's round is the cap at gamma = 1/1000 with the parties' own hazard included.
"""
from fractions import Fraction as F
s, q, d, m = F(1, 100), F(6, 100), F(9, 10), 6
a = (F(1, 100) - F(1, 1000)) / 100
rho = q + (1 - q) * (1 - d)
iota = s + (1 - s) * rho ** 2
print('iota_2 =', float(iota))
print('cap at gamma = 1, deliberate term only: a/(iota m) =', float(a / (iota * m)))
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)           # the records of Section 10's round
print('cap at gamma = 1 with the records U =', float(U), ': a/(iota m + U) =', float(a / (iota * m + U)))
e = F(29, 100)
union = m * iota * e
exact = 1 - (1 - iota * e) ** m
print(f'six parties at exposure 0.290, gamma = 1: union bound {float(union):.4f}; independent attempts {float(exact):.4f}')
print(f'six parties, each attempt that escapes a severe harm whatever its size: union bound {float(m * iota):.4f}; independent attempts {float(1 - (1 - iota) ** m):.4f}')
