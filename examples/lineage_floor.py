"""The generational floor with lineages (Section 8 with Proposition 6.3). Run: python3 -I lineage_floor.py

Proposition 6.3: whatever the routing, an adversary holding m parties and m_L of n_L lineages controls work at least
(1 - m_L/n_L) Top_m(E) + (m_L/n_L) sum(E); and Top_m(E) >= (m/n) sum(E). So the certified deliberate term of a round with
work W is at least gamma * s * ((1 - m_L/n_L)(m/n) + m_L/n_L) * W, and the floor per unit of work is
phi = gamma * s * (m/n + (m_L/n_L)(1 - m/n)).
Veil's example (Section 8, examples/worked.py): gamma = 1/1000, s = 1/100, m/n = 6/100, L = 9/1000, full service 100 a round;
without lineages phi = 3/5,000,000 and full service lasts L/(100 phi) = 150 rounds.
"""
from fractions import Fraction as F

gamma, s, mn, L, W = F(1, 1000), F(1, 100), F(6, 100), F(9, 1000), F(100)
phi0 = gamma * s * mn
print(f"no lineage term: phi = {phi0} = {float(phi0):.3e}; full service lasts {float(L / (W * phi0)):.1f} rounds")
mL = 1
for nL in (2, 5, 20, 100, 1000):
    phi = gamma * s * (mn + F(mL, nL) * (1 - mn))
    print(f"m_L = 1 of n_L = {nL:4d}: phi = {float(phi):.3e} ({float(phi / phi0):.2f} times); "
          f"full service lasts {float(L / (W * phi)):.1f} rounds")
print()
# Lineages founded at a constant rate: n_L(t) = n0 + r t. The lineage term's sum over T rounds grows like ln T.
n0, r = 5, F(1, 10)
for T in (10**2, 10**4, 10**6):
    tot = sum(1.0 / (n0 + float(r) * t) for t in range(T))
    print(f"n_L = 5 + t/10: sum over {T:>8d} rounds of m_L/n_L(t) = {tot:.3f}")
