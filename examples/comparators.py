"""Levers 131, 139, 145, 158, 159, 163, 164 on veil's worked inputs.

Inputs: the worked example of Sections 7 and 10 (examples/worked.py, examples/round.py): n = 100, m = 6,
gamma = 1/1000, s = 1/100, qbar = 6/100, d = 9/10, k = 2, a_t = 9e-5, records 90 at 1e-7 and 10 at 1e-5, u0 = 1e-5.
Removal example (end of Section 7, examples/removal.py): w = 1.376e-4 a trial, kappa = 0.70, eta = 3.35e-5.
Horizon example (Section 7, after Proposition 7.22): refusal 0.0199 a round. Flood example (Section 13,
Proposition 13.1): Y0 = 50, Y1 = 16, Omega = 20, T = 1. Gamble example (Section 9.4, Propositions 9.8 and 9.9).
Run: python3 -I comparators.py
"""
from fractions import Fraction as F
import math

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
n, m = 100, 6
a = F(9, 100000)
u_good, u_bad, u0 = F(1, 10**7), F(1, 10**5), F(1, 10**5)
U = 90 * u_good + 10 * u_bad

def iota(k):
    return s + (1 - s) * rho ** k

def cap_lineage(c, mL, L, Uv=U):
    """Common cap with even routing among L lineages, mL adversarial (Proposition 6.3; examples/round.py)."""
    return a / (c * (1 - F(mL, L)) * m + Uv + c * F(mL, L) * n)

def hazard_lineage(theta, c, mL, L, Uv=U):
    return theta * (c * (1 - F(mL, L)) * m + Uv + c * F(mL, L) * n)

c2 = g * iota(2)
print("== Lever 164: a discount by depth of derivation (comparator)")
L = 20
cap_true = cap_lineage(c2, 1, L)
print(f"  one adversarial lineage of {L}, counted by origin record (veil's rule): cap {float(cap_true):.4f}")
for j in (5, 20, 80):
    cap_counted = cap_lineage(c2, 1, L + j)          # j derived configurations counted as lineages of their own
    true = hazard_lineage(cap_counted, c2, 1 + j, L + j)
    print(f"  it derives {j} configurations counted as new lineages: regime counts 1 of {L+j}, cap {float(cap_counted):.4f};"
          f" true share {1+j}/{L+j}: hazard {float(true/a):.2f} times the allotment")
for lam, depth in ((F(8, 10), 5), (F(8, 10), 20), (F(1, 2), 10)):
    print(f"  charge lambda^d of the origin's term, lambda = {lam}, d = {depth}: hazard understated by the factor"
          f" {float(1/lam**depth):,.1f}")

print("\n== Lever 158: removing a whole lineage on a finding against one party that runs it (comparator)")
w = F(1376, 10**7)
for label, r in (("every refusal referred", F(199, 10000)), ("referral reads evidence", F(199, 10000) / 100)):
    for NL in (1, 20, 100):
        rate = float(w * r * NL)
        t1 = math.log(0.99) / math.log(1 - rate)
        print(f"  {label}, {NL:>3} parties run the lineage: an honest member's rate of wrongful loss {rate:.2e} a round;"
              f" 1% after {t1:,.0f} rounds")
print("  framing: one forfeited life (one priced front running the lineage, caught once) removes every honest party")
print("  that runs it; with N_L honest users that is N_L removals per life against 1 under veil's rule.")
for L in (5, 20, 100):
    print(f"  the defensible gain: a confirmed finding that the act is the lineage's lowers m_L from 1 to 0 among {L}:"
          f" cap {float(cap_lineage(c2, 1, L)):.4f} -> {float(cap_lineage(c2, 0, L)):.4f}")

print("\n== Lever 159: a co-signer chosen by the requester (comparator)")
for k in (2, 3):
    drawn = iota(k)
    chosen = s + (1 - s) * rho ** (k - 1)            # the chosen seat is the adversary's own front: it passes
    print(f"  k = {k}: all seats drawn {float(drawn):.6f}; one seat chosen by the requester {float(chosen):.6f}"
          f" ({float(chosen/drawn):.2f} times)")
print("  a party with no partner is served nothing: the floor F(e) of position 2 is 0")

print("\n== Lever 163: a mandatory finite lifetime (comparator)")
def cap_share(x):
    """share x of the 100 parties at u0 (replaced, no record), the rest at 1e-7."""
    Ux = n * (x * u0 + (1 - x) * u_good)
    return a / (c2 * m + Ux)
for x in (F(1, 10), F(1, 4), F(1, 2), F(1)):
    print(f"  share {float(x):.2f} of parties without a record (u0): common cap {float(cap_share(x)):.4f}")
for A in (100, 1000):
    N = F(n, A)                                       # replacements a round enter through the room
    ell = a / (c2 * m + U + N * (c2 + u0))
    print(f"  lifetime {A} rounds: {float(N):.2f} newcomers a round through the room; every position {float(ell):.4f}"
          f" (0.2904 without)")
Psi, pc, b, v = F(3), F(1, 5), F(5), F(1)
nstar = (Psi / pc - b) / v
for A in (100, 1000):
    print(f"  gamble region of Proposition 9.8 ({float(nstar):.0f} last rounds): share {float(nstar/A):.3f} of each life of"
          f" {A} rounds without the floor rule of Proposition 9.9; 0 with it")

print("\n== Lever 131: random audits of admitted work as a second removal channel")
eta, kap = F(335, 10**7), F(7, 10)
for alpha in (F(1, 10), F(1)):
    for ga in (F(72, 100),):
        add = iota(2) * (1 - g) * alpha * ga               # escaped, harmless (theta = 1), audited and found
        r0 = eta / (eta + kap)
        r1 = eta / (eta + kap + add)
        print(f"  audit share {float(alpha):.1f}, power {float(ga):.2f}: kappa {float(kap):.3f} -> {float(kap+add):.4f};"
              f" one life's chance {float(r0):.3e} -> {float(r1):.3e} ({float(1 - r1/r0):.1%} lower)")

print("\n== Lever 145: an urgent class taken first against a reserve (Proposition 13.1, network calculus)")
Y0, Y1, Om, T = F(50), F(16), F(20), F(1)
Y0u, Y1u = F(10), F(2)                                # an urgent part of the arrivals, inside Y0, Y1
print(f"  all work first in, first out: wait <= {float(T + Y0/Om):.2f} rounds")
print(f"  urgent first (strict priority): urgent wait <= T + Y0u/Omega = {float(T + Y0u/Om):.2f};"
      f" the rest <= (Omega T + Y0)/(Omega - Y1u) = {float((Om*T + Y0)/(Om - Y1u)):.2f}")
for Omr in (F(5), F(10)):
    if Y1 - Y1u <= Om - Omr:                          # Proposition 13.1 asks that the rest arrive no faster than served
        rest = f"the rest <= T + (Y0-Y0u)/(Omega-Omega_r) = {float(T + (Y0-Y0u)/(Om-Omr)):.2f}"
    else:
        rest = (f"the rest have no bound (they may arrive at {float(Y1-Y1u):.0f} a round"
                f" and {float(Om-Omr):.0f} a round are left)")
    print(f"  reserve of rate {float(Omr):.0f} for urgent work: urgent wait <= T + Y0u/Omega_r = {float(T + Y0u/Omr):.2f};"
          f" {rest}")

print("\n== Lever 139: spreading the fall over factors whose stock buys a reciprocal cut (Proposition 8.4)")
for cut in (10, 100, 10**4):
    for Fn in (1, 2, 3):
        print(f"  cut the floor {cut:>6}-fold with {Fn} factor(s): each stock grows {cut ** (1/Fn):,.2f}-fold"
              f" (total spending {Fn * cut ** (1/Fn):,.2f} times one stock's start)")
eps = 0.1
for Fn in (1, 2, 3):
    print(f"  a summable floor (falls as t^-(1+{eps})): each stock grows as t^{(1+eps)/Fn:.3f}")
