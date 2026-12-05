"""Draws and certification (paper Section 7). Exact fractions. Run: python3 -I draws.py
1. A pool of 100 seats: 20 captured units of one seat each, 16 honest units of five. A panel of 13 finds by majority.
   Chance of a captured majority: drawing 13 distinct units and one seat from each; independent draws at the
   captured share 1/5; uniform draws of 13 seats without replacement.
2. What plants certify in the worked example: qbar = 6/100, honest miss 1/10, adversarial authorizers catching every
   plant.
3. Plants needed to certify a joint pass chance x at level delta_s = 1/6000 with no joint pass observed: the least n
   with (1 - x)^n <= delta_s."""
from fractions import Fraction as F
from math import comb, log, ceil

maj = range(7, 14)
units = sum(F(comb(20, j) * comb(16, 13 - j), comb(36, 13)) for j in maj)
indep = sum(comb(13, j) * F(1, 5)**j * F(4, 5)**(13 - j) for j in maj)
seats = sum(F(comb(20, j) * comb(80, 13 - j), comb(100, 13)) for j in maj)
print(f"captured majority: distinct units {float(units):.4f}, independent {float(indep):.4f}, "
      f"uniform seats {float(seats):.4f}")

qbar, miss = F(6, 100), F(1, 10)
pi1 = (1 - qbar) * miss
print("pi_1 =", pi1, "=", float(pi1), "; qbar + pi_1 =", qbar + pi1, "=", float(qbar + pi1))

delta_s = F(1, 6000)
for x in (F(1, 100), F(1, 10**6)):
    n = ceil(log(1 / delta_s) / -log(1 - x))
    assert (1 - float(x))**n <= float(delta_s) < (1 - float(x))**(n - 1)
    print(f"joint pass chance {float(x):g}: {n} plants with no joint pass")
