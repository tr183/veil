"""Worked examples of Section 9 (deposit; incentives). Run: python3 -I examples/entry.py
Inputs: Section 7's (n = 100, gamma = 1/1000, s = 1/100, rho_A = 77/500), allotment a = 9/100000, demand 1, xi = 0,
U = 0, the adversary's capital beta = 1 as the unit."""
from fractions import Fraction as F
import math

s, rho, g, a, dem = F(1, 100), F(77, 500), F(1, 1000), F(9, 100000), F(1)
for k in range(1, 7):
    iota = s + (1 - s) * rho ** k
    A = a / (g * iota)
    c = 1
    if A / dem < c:
        print('k =', k, ': A ~', round(float(A), 3), '< c: no deposit gives full service')
        continue
    J = math.floor(A / dem - c)
    print('k =', k, ': iota ~', round(float(iota), 6), '; A ~', round(float(A), 3),
          '; least deposit for full service: b > beta /', J + 1)
# incentives (k = 3, m = 6)
iota3 = s + (1 - s) * rho ** 3
G = g * iota3 * 6
n = 100
def work(U):
    return n * a / (G + U)
print('G ~', float(G))
for uu in (0, F(1, 10**6), F(5, 10**6)):
    print('u =', float(uu), ': work at the cap ~', round(float(work(n * uu)), 1))
U, U2 = n * F(5, 10**6), n * F(5, 10**7)
gain = work(U2) - work(U)
bound = (n / G) * (a / (G + U)) * (U - U2)
print('stake lowering u 5e-6 -> 5e-7: gain ~', round(float(gain), 1), '; bound ~', round(float(bound), 1),
      '; ceiling n a/G ~', round(float(n * a / G), 1))
