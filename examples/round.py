"""Worked example of Section 10 (the round's program), exact where possible. Run: python3 -I examples/round.py
Inputs: Section 7's (n = 100, m = 6, gamma = 1/1000, s = 1/100, q = 6/100, d = 9/10) with k = 2 authorizers,
allotment a = (9/1000)/100, records: 90 parties at u = 1e-7, 10 at u = 1e-5, demand 1."""
from fractions import Fraction as F

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
k = 2
iota = s + (1 - s) * rho ** k
c = g * iota
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
a = F(9, 1000) / 100
print('rho_A =', rho, '; iota =', iota, '=', float(iota))
cap0 = a / (c * m)
cap = a / (c * m + U)
assert cap <= 1  # the cap binds at demand 1
print('cap with no records =', cap0, '~', round(float(cap0), 4))
print('cap with records theta* =', cap, '~', round(float(cap), 4), '; total work ~', round(float(n * cap), 2))
us = sorted(u)
R, kst = max((F(j) / (c * min(m, j) + sum(us[:j])), j) for j in range(1, n + 1))
w = 1 - F(n) / ((c * m + U) * R)
lvl = a / (c * min(m, kst) + sum(us[:kst]))
assert lvl <= 1
print('R* ~', round(float(R)), 'at k* =', kst, '; varpi* =', w, '~', round(float(w), 4))
print('below varpi*: best', kst, 'served at', lvl, '~', round(float(lvl), 4), '; total ~', round(float(kst * lvl), 2))
for M in (10, 1000):
    D = [F(M)] * n
    D[0] = F(1)
    C = c * sum(sorted(D, reverse=True)[:m]) + sum(ui * Di for ui, Di in zip(u, D))
    print('proportional rule, others state', M, ': party demanding 1 gets ~', round(float(min(F(1), a / C)), 5))
u0, N = F(1, 10**5), 10
ell = a / (c * m + U + N * (c + u0))
print('room: 10 newcomers at u0 = 1e-5: every position ~', round(float(ell), 4),
      '; displacement per unit of room ~', round(float(n * (c + u0) / (c * m + U)), 2))

# Lineages (Proposition 6.3): one of L lineages may be adversarial, work routed evenly among them.
mL = 1
for L in (5, 20, 100):
    capL = a / (c * (1 - F(mL, L)) * m + U + c * F(mL, L) * n)
    print('lineages: m_L =', mL, 'of L =', L, ': common cap ~', round(float(capL), 4),
          '; total work ~', round(float(n * capL), 2))
