"""Worked example for the design (illustrative inputs only; exact fractions). Run: python3 -I worked.py"""
from fractions import Fraction as F
import math

n, m = 100, 6            # established parties; parties an adversary may hold (5 fronts + the unlinked unit)
Dmax = F(1)              # each party's demand, units of consequential action per round
gamma = F(1, 1000)       # potency: chance per unit that an unintercepted deliberate attempt causes severe harm
s = F(1, 100)            # chance a round is blind (every check misses)
q, d = F(6, 100), F(9, 10)   # share of authorizers adversarial; an honest authorizer's detection
f = F(1, 100)            # an honest authorizer's wrongful refusal
eps, delta, T = F(1, 100), F(1, 1000), 100   # harm tolerance, certificate failure, rounds in the horizon
L = eps - delta
a = L / T                # maximin over rounds with a constant floor: equal allotments
rhoA = q + (1 - q) * (1 - d)
print("rho_A =", rhoA, float(rhoA), " allotment a =", a, float(a))
best = None
for k in range(0, 7):
    iota = s + (1 - s) * rhoA**k if k > 0 else F(1)
    theta = a / (gamma * iota * m)
    served = min(theta / Dmax, F(1)) * (1 - f)**k
    print(f"k={k}: escape {float(iota):.6f}  cap {float(theta):.4f}  honest refusal {float(1-(1-f)**k):.4f}  least served share {float(served):.4f}")
    if best is None or served > best[1]: best = (k, served)
print("best k:", best[0], float(best[1]))
k = best[0]; iota = s + (1 - s) * rhoA**k
# least k by the formula of Proposition 7.1 for full service (theta >= Dmax): iota* = a/(gamma*m*Dmax)
istar = a / (gamma * m * Dmax)
kform = math.ceil(math.log((istar - s) / (1 - s)) / math.log(rhoA)) if istar > s else None
print("target escape for full service", float(istar), "least k by formula", kform)
# Section 8 (Proposition 8.1): the floor per unit of work, and how long full service lasts within L at a constant floor
phi = gamma * s * F(m, n)
W = n * Dmax
print("floor phi =", phi, float(phi), " rounds of full service within L at the floor:", float(L / (phi * W)))
cert = gamma * iota * m * min(a / (gamma * iota * m), Dmax)   # certified deliberate hazard per round at the chosen k
print("certified hazard per round at best k:", float(cert), " rounds of full service within L:", float(L / (gamma * iota * m * Dmax)))
# geometric improvement of the floor: rho_g per round; sustainable constant work L(1-rho_g)/phi0
for rg in (F(99, 100), F(999, 1000)):
    print(f"floor falling by factor {float(rg)} a round: sustainable work per round {float(L*(1-rg)/phi):.1f} (demand {W})")
