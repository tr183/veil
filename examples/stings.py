"""Levers 44 and 42: offers made as tests ("stings") measure the seats an offer turns.
Numbers for Proposition 12.9 (seats an offer turns). Run: python3 -I stings.py

Veil's inputs (Section 7, Section 10's round as in examples/round.py). The accepted shares b below are
ILLUSTRATIVE: no measurement exists. Prop 13.8's numbers the paper states (1/51, payment above 2) are checked.
"""
from fractions import Fraction as F
from math import ceil, log

s, q, d, gamma = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
n, m = 100, 6
U = sum([F(1, 10**7)] * 90 + [F(1, 10**5)] * 10)
a = F(9, 1000) / 100
f = F(1, 100)


def round_at(qbar, k):
    rho = qbar + (1 - qbar) * (1 - d)
    iota = s + (1 - s) * rho ** k
    cap = a / (gamma * iota * m + U)
    return rho, iota, cap


def least_k_for(target, qbar):
    for k in range(1, 40):
        if round_at(qbar, k)[1] <= target:
            return k
    return None


# Proposition 13.8's price: a payoff-weighing judge decides correctly iff p > (g+e)/((g+e)+(1-r)(L-e)).
# Solve for the largest gain g it resists: g < p(1-r)(L-e)/(1-p) - e.
def price(p, r, Lj, e=F(0)):
    return p * (1 - r) * (Lj - e) / (1 - p) - e


pr = price(F(1, 51), F(0), F(100))
print("Prop 13.8: with plants at 1/51 and a planted mistake costing 100, a payment above",
      pr, "a decision moves a payoff-weighing holder")
assert pr == 2

print("\nSeats turned by an offer: a drawn seat is the adversary's or bought with chance qbar' = qbar + (1-qbar)*b")
base = round_at(q, 2)
print(f"b = 0     : qbar = {float(q):.4f}  rho_A = {float(base[0]):.4f}  iota(k=2) = {float(base[1]):.5f}"
      f"  cap = {float(base[2]):.4f}  work = {float(n * base[2]):.2f}")
for b in (F(1, 100), F(2, 100), F(5, 100), F(10, 100)):
    qb = q + (1 - q) * b
    for k in (2, 3):
        rho, iota, cap = round_at(qb, k)
        print(f"b = {float(b):.2f}  k={k}: qbar' = {float(qb):.4f}  rho_A = {float(rho):.4f}  iota = {float(iota):.5f}"
              f"  cap = {float(cap):.4f}  work = {float(n * cap):.2f}")
    refuse = 1 - (1 - qb - (1 - qb) * f) ** 2
    print(f"          honest refusal at k=2 if bought seats also veto: {float(refuse):.4f}"
          f" (b=0: {float(1 - (1 - q - (1 - q) * f) ** 2):.4f})")

# Uncounted bought seats: what the certificate claims vs what holds.
qb = q + (1 - q) * F(2, 100)
claimed = round_at(q, 2)[1]
true_ = round_at(qb, 2)[1]
print(f"\nIf 2% of honest seats take the adversary's offer and q-bar ignores it: claimed escape {float(claimed):.5f},"
      f" true {float(true_):.5f}, ratio {float(true_ / claimed):.3f}")
for target in (F(15, 1000),):
    print(f"least k for escape target {float(target)}: {least_k_for(target, q)} at b=0;"
          f" {least_k_for(target, q + (1 - q) * F(2, 100))} at b=0.02;"
          f" {least_k_for(target, q + (1 - q) * F(10, 100))} at b=0.10")

# Stings needed: with none accepted among N offers made to seats drawn uniformly, the mean acceptance chance b
# is below x once N >= ln(1/delta_s)/(-ln(1-x)), delta_s = 1/6000 (Section 11's count).
print("\nStings with none accepted, to certify b <= x at delta_s = 1/6000:")
for x in (F(1, 100), F(2, 100), F(5, 100), F(10, 100)):
    print(f"  x = {float(x):.2f}: {ceil(log(6000) / -log(1 - float(x)))} stings")

# Capital: offers must be made before the sealed draw, so the adversary buys seats, not draws. With capital beta
# and a price P per seat-term, it buys at most beta/P seats among those willing.
print("\nSeats bought are at most min(b*(N'-A), beta/P): with N' = 100, A = 6, b = 0.02:"
      f" willing {float(F(2, 100) * 94):.2f} seats; at beta/P = 1 seat, qbar' = {float((6 + 1) / F(100)):.3f}")
