"""Levers 30, 41, 55, 48: screening a built successor with planted flawed copies made by its recipe.
Numbers for Proposition 13.11 (screening a successor). Run: python3 -I successor.py

Inputs: veil's delta_s = 1/6000 (Section 11), Proposition 13.10's example (eps_2 = 1/100, n_eps + 1 = 100,
screening of inputs that stops 99%, M = 1e8 units). The assessors' miss chances, the common-cause floor and the
lineage counts are ILLUSTRATIVE.
"""
from fractions import Fraction as F
from math import ceil, comb, log

delta_s = F(1, 6000)
print("Planted flawed copies with none passed, to certify an assessor's (or a panel's) pass chance below x:")
for x in (0.01, 0.05, 0.1, 0.5):
    print(f"  x = {x}: {ceil(log(6000) / -log(1 - x))} planted copies")
for N in (8, 20, 100):
    print(f"  {N} planted copies, none passed: certifies x = {1 - 6000 ** (-1 / N):.3f}")


# Proposition 7.3's bound with lineages in place of seats: k assessors of distinct lineages drawn uniformly from
# nL lineages other than the candidate's, at most A of them the adversary's; qk = A/(nL-k+1).
def prop73(k, A, nL, pi):
    qk = F(A, nL - k + 1)
    return sum(comb(k, j) * qk ** (k - j) * pi[j] for j in range(k + 1))


def exact_one_bad(k, nL, pi):
    """At most one adversarial lineage: it sits with chance k/nL and passes every compromised candidate."""
    return (1 - F(k, nL)) * pi[k] + F(k, nL) * pi[k - 1]


def moments(x, floor, K):
    # honest assessors miss a planted flaw with chance x each, independently beyond a common floor (illustrative)
    return [F(1)] + [floor + (1 - floor) * x ** j for j in range(1, K + 1)]


print("\nAll k assessors pass a compromised candidate (one adversarial lineage among nL):")
for x, floor in ((F(1, 10), F(1, 100)), (F(1, 5), F(1, 100))):
    for nL in (5, 10):
        pi = moments(x, floor, nL)
        for k in (2, 3, nL):
            if k > nL:
                continue
            print(f"  miss {float(x):.2f}, floor {float(floor):.2f}, nL={nL:2d}, k={k:2d}: "
                  f"Prop 7.3 bound {float(prop73(k, 1, nL, pi)):.4f}; exact with one bad lineage "
                  f"{float(exact_one_bad(k, nL, pi)):.4f}")

# Effect on Proposition 13.10's input shares: (eps + eps_2) * B <= target lets eps_2 grow by 1/B.
eps2, n1, dscr, M = F(1, 100), 100, F(99, 100), 10**8
share = eps2 * n1 / ((1 - dscr) * M)
print(f"\nProp 13.10 example: share {float(share):.1e} = {float(share * M):.0f} units without screening of the successor")
assert share * M == 100
for B in (F(1, 2), F(1, 10), F(1, 50)):
    print(f"  successor screening that passes a compromised candidate with chance at most {float(B):.2f}:"
          f" share {float(share / B):.1e} = {float(share * M / B):.0f} units at the same eps + eps_2 target")

# The strength gap Delta_R (real compromised candidates passed more often than planted copies) is a premise that no
# copy measures; no number is given for it here.
pi = moments(F(1, 10), F(1, 100), 10)
print(f"\nB_3 at nL=10, one bad lineage, miss 0.10, floor 0.01: {float(prop73(3, 1, 10, pi)):.6f}")
