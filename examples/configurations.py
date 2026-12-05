"""Proposition 6.4 (the least potent configuration that does the work), on veil's round of Section 10.
Run: python3 -I configurations.py

Two configurations can serve a party's request: the main one, with certified c = gamma * iota and the parties' records
u_p; and a less potent one F, with c_F = gamma_F * iota_F and its own records u_F,p. An adversary holding m parties holds
their exposure on both, so the deliberate term is at most c Top_m(e^P) + c_F Top_m(e^F) <= m (c theta_P + c_F theta_F)
for caps theta_P, theta_F (Top_m is subadditive and bounded by m times a common cap). Inputs as examples/round.py:
n = 100, m = 6, gamma = 1/1000, k = 2 on the main configuration (iota = 0.0335), a_t = 9e-5, records 90 at 1e-7 and
10 at 1e-5. Illustrative inputs for F (not from veil): gamma_F = gamma/10, three authorizers (iota_F = 0.013616).
"""
from fractions import Fraction as F

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
iota2 = s + (1 - s) * rho ** 2
iota3 = s + (1 - s) * rho ** 3
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
at = F(9, 1000) / 100
c = g * iota2
print(f"main: c = gamma*iota(k=2) = {float(c):.4e}; cap a_t/(c m + U) = {float(at / (c * m + U)):.4f}")
for gF_div, name in ((10, "gamma/10"), (100, "gamma/100")):
    cF = g / gF_div * iota3
    for label, UF in (("same records", U), ("no record (u_0 = 1e-5 each)", n * F(1, 10**5))):
        capF = at / (cF * m + UF)
        print(f"F at {name}, k=3: c_F = {float(cF):.4e}; {label}: cap a_t/(c_F m + U_F) = {float(capF):.4f}"
              f"  (served min(1, cap) = {float(min(1, capF)):.4f})")
print()
# Mixed demand: a share psi of each party's unit demand can be done on F (decided by a checkable completion test),
# the rest needs the main configuration. Serve F's part first, the rest from what is left of the allotment.
cF = g / 10 * iota3
for psi in (F(1, 2), F(8, 10), F(95, 100)):
    costF = psi * (cF * m + U)          # every party at its F demand psi, same records on F
    if costF <= at:
        aP = at - costF
        thP = min(1 - psi, aP / (c * m + U))
        print(f"psi = {psi}: F part served in full at cost {float(costF):.3e}; main cap {float(aP / (c * m + U)):.4f}; "
              f"each party served {float(psi + thP):.4f} of 1 (main alone: {float(at / (c * m + U)):.4f})")
    else:
        thF = at / (cF * m + U)
        print(f"psi = {psi}: F part not served in full; every party served {float(thF):.4f} on F and none on main "
              f"(main alone: {float(at / (c * m + U)):.4f})")
