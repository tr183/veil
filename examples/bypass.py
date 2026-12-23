"""Levers 33, 34, 39, 40: a reusable bypass closed when one of its uses is found after the fact.
Numbers for Proposition 7.21 (a bypass closed when found). Run: python3 -I bypass.py

Inputs are veil's worked example (Section 7 and Section 10's round, as examples/round.py):
n = 100, m = 6, gamma = 1/1000, s = 1/100, q = 6/100, d = 9/10, k = 2, a = (9/1000)/100,
records 90 parties at 1e-7 and 10 at 1e-5. The detection chances omega and delays D below are
ILLUSTRATIVE (no measurement exists); the paper's own numbers it repeats are checked by assert.
"""
from fractions import Fraction as F
from math import comb, log

s, q, d, gamma = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
k = 2
iota = s + (1 - s) * rho ** k
c = gamma * iota
n, m = 100, 6
U = sum([F(1, 10**7)] * 90 + [F(1, 10**5)] * 10)
a = F(9, 1000) / 100
L = F(9, 1000)
T = 100
cap = a / (c * m + U)
assert round(float(cap), 4) == 0.2904 and round(float(iota), 4) == 0.0335

# A bypass of class b passes every check of the class: the class's escape chance is 1 while it is open.
# The adversary's six parties use it in every round at the common cap.
eta = gamma * m * cap                      # chance a round of use harms (Premise (H) with iota_b = 1)
print("iota (k=2) =", float(iota), "; common cap theta* =", round(float(cap), 4))
print("eta_b = gamma*m*theta* =", f"{float(eta):.4e}", "a round of use")

unclosed_T = 1 - (1 - eta) ** T
print(f"never closed: harm within {T} rounds {float(unclosed_T):.4f} (paper, Prop 7.14: 0.160); "
      "over all time the chance tends to 1")
assert round(float(unclosed_T), 3) == 0.160
for R in (1000, 10000):
    print(f"  never closed, within {R} rounds: {1 - (1 - float(eta)) ** R:.4f}")


def race(eta, omega):
    kap = (1 - eta) * omega
    return eta / (eta + kap)


def exact_delay(eta, omega, D):
    """Constant chances: harm before the first found use, or in the D rounds before closure takes effect."""
    rho_ = race(eta, omega)
    return rho_ + (1 - rho_) * (1 - (1 - eta) ** D)


print("\nProposition 7.21 bound eta/(eta+kappa) + D*eta, kappa = (1-eta)*omega, against L = 0.009:")
print(" omega   D   bound        exact(const)  bound/L   factor below 'charged in delta at 1'")
for omega in (F(1, 100), F(1, 20), F(1, 10), F(1, 2), F(9, 10)):
    for D in (0, 1, 5, 20):
        b = race(eta, omega) + D * eta
        ex = exact_delay(eta, omega, D)
        assert ex <= b
        print(f" {float(omega):5.2f}  {D:2d}   {float(b):.4e}   {float(ex):.4e}    {float(b / L):6.3f}   {float(1 / b):8.1f}")

# The replay test: a found wrong pass is replayed as a plant against R fresh, sealed draws of the class's checks.
# An ordinary escape passes each replay with chance at most iota; a reusable bypass with chance at least tau_b.
print("\nReplay test (close the class if at least x of R replays pass):")
for R, x in ((10, 3), (10, 5), (20, 5)):
    false_close = sum(comb(R, j) * iota ** j * (1 - iota) ** (R - j) for j in range(x, R + 1))
    for tau_b in (F(1, 2), F(1)):
        miss = sum(comb(R, j) * tau_b ** j * (1 - tau_b) ** (R - j) for j in range(0, x))
        print(f"  R={R:2d} x={x}: ordinary escape closes the class with chance {float(false_close):.2e}; "
              f"a bypass passing replays with chance {float(tau_b):.1f} escapes the test with chance {float(miss):.2e}")

# Replays run in one round share its state: a blind round passes all of them.
clear = sum(comb(20, j) * (rho ** k) ** j * (1 - rho ** k) ** (20 - j) for j in range(5, 21))
for where, blind in (("a round after the escape's", s), ("the escape's own round", s / iota)):
    print(f"  all 20 replays in {where} (blind with chance {float(blind):.3f}): an ordinary escape closes the class at "
          f"five passes with chance {float(blind + (1 - blind) * clear):.4f}")

# What the bound does to the structural charge: a bypass class that exists unfound with chance p_b is charged
# p_b in delta_str (the certificate fails, harm counted as certain); with closure, at most p_b * bound.
print("\nCharge for one bypass class existing unfound with chance p_b = 1/1000 (illustrative):")
p_b = F(1, 1000)
for omega, D in ((F(1, 10), 1), (F(1, 2), 1), (F(9, 10), 0)):
    b = race(eta, omega) + D * eta
    print(f"  omega={float(omega):.2f}, D={D}: {float(p_b * b):.3e} against {float(p_b):.3e} without closure")

# Several bypass classes found in turn: the bound adds per class (union bound).
for B in (1, 3, 10):
    b = race(eta, F(1, 2)) + eta
    print(f"  B={B} bypass classes, omega=0.5, D=1: total at most {float(B * b):.4e}  ({float(B * b / L):.2f} L)")

# Closure needs no trial: a deniable attack (likelihood ratio near 1 against an honest refusal) is not
# removable (Section 7), but a found wrong pass that replays shows the class, whoever made it.
print("\nnotes: omega per use is the chance that a check of realized effects finds the use, given no harm;"
      " it is certified on planted escapes (illustrative here).")
print("eta per unit of exposure is gamma =", float(gamma), "; per-decision sampling share sigma with power w2 gives"
      " omega = sigma*w2 per decision")
for sigma_w2 in (F(1, 100), F(1, 10)):
    eta1 = gamma * cap
    print(f"  one decision at the cap, sigma*w2={float(sigma_w2):.2f}: bound {float(race(eta1, sigma_w2)):.4e}")
from math import ceil
print("planted escapes, none missed, to certify omega at delta_s = 1/6000:")
for om in (0.5, 0.9, 0.99):
    print(f"  omega >= {om}: {ceil(log(6000) / -log(om))} planted escapes")
