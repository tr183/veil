"""Levers 100-103 (rapid succession, forks, mergers). Exact fractions where cheap. Run: python3 -I succession.py

(1) What a fork on a split deposit would do: if each of the five priced fronts could back a second party with half
    its deposit, the adversary holds m = 11 units where the regime counts 6. Certified hazard at the round's cap.
(2) Successors' shares of delta_S (Section 10, "Prices that follow"): the i-th successor is given delta_S/(i(i+1)), which sums to
    less than delta_S however many there are and however fast they come. What the share asks of screening, by
    Proposition 13.10 (Section 13): (m q + psi) <= eps2 (n_eps + 1)/((1 - d) M). Inputs as the paper's example:
    n_eps + 1 = 100, M = 1e8 units of input, coalition and newcomers' share m q + psi = 1e-6; illustrative
    delta_S = 1e-3, half of each successor's share given to eps2. Solve for the screening miss (1 - d) allowed.
(3) Churn: a party that renews its configuration every round is charged the no-record bound u0 (Section 8,
    "A jump in capability"; Section 10, the round, step 1). Round of Section 10: what churn by some good-record parties
    does to everyone's cap."""
from fractions import Fraction as F

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
iota = s + (1 - s) * rho ** 2
c = g * iota
n, m = 100, 6
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)
a = F(9, 100000)
theta = a / (c * m + U)

print("(1) fork on a split deposit")
for mp in (6, 11):
    print(f"    adversary's units {mp}: certified hazard at theta* = {float((c * mp + U) * theta / a):.3f} x allotment")

print("(2) successors' shares of delta_S = 1e-3")
dS = F(1, 1000)
tot = sum(dS / (i * (i + 1)) for i in range(1, 10001))
print(f"    sum over the first 10,000 successors = {float(tot):.6e} < delta_S = {float(dS):.0e}")
share, neps1, Min = F(1, 10**6), 100, 10**8
for i in (1, 10, 100, 1000, 10000):
    eps2 = dS / (2 * i * (i + 1))
    miss = eps2 * neps1 / (share * Min)
    print(f"    successor {i:>5}: eps2 = {float(eps2):.3e}; screening may miss at most {float(miss):.3e} of bad units")
print("    a lineage that makes ten successors a round reaches the 1,000th in 100 rounds; one every ten rounds, in")
print("    10,000 rounds: the same index, the same screening, whatever the pace.")

print("(3) churn")
u0, urec = F(1, 10**5), F(1, 10**7)
for churn in (0, 1, 10, 45, 90):
    Uc = U + churn * (u0 - urec)
    th = a / (c * m + Uc)
    print(f"    {churn:>2} of the 90 good-record parties churning: U = {float(Uc):.3e}, cap = {float(th):.4f} "
          f"({float(th / theta):.3f} of {float(theta):.4f})")

print("(4) one count of successors for the whole regime, or one for each lineage")
print("    an adversarial lineage makes 1,000 successors before an honest lineage, the 5th to enter, makes its 2nd")
glob_i = 1002
eps_glob = dS / (2 * glob_i * (glob_i + 1))
lin, i = 5, 2
eps_lin = dS / (lin * (lin + 1)) / (2 * i * (i + 1))
for label, e in (("one count for all (index 1,002)", eps_glob), ("by lineage (5th lineage, 2nd successor)", eps_lin)):
    print(f"    {label}: eps2 = {float(e):.3e}, screening may miss at most {float(e * neps1 / (share * Min)):.3e}")
tot2 = sum(dS / (l * (l + 1)) / (j * (j + 1)) for l in range(1, 201) for j in range(1, 201))
print(f"    by lineage, the shares still sum below delta_S: first 200 lineages x 200 successors = {float(tot2):.6e}")
