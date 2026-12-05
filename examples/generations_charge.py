"""Proposition 8.1(c): what a falling floor allows, and what a falling charge sustains.

Exact fractions throughout. Extends the Section 8 lines of examples/worked.py (the floor, 150 rounds, 150 and 15
a round); it replaces none of them. Inputs are those of examples/worked.py and Section 10's round
(examples/hold.py for the records). Run: python3 -I examples/generations_charge.py > examples/generations_charge.out
"""
from fractions import Fraction as F
import random

random.seed(20261204)


def geo_partial(first, rho, T):
    """sum_{t<T} first * rho^t, exactly."""
    return sum(first * rho ** t for t in range(T))


print("== A. A counterexample to 8.1(c) as first stated")
L, phi0, rho = F(1, 10), F(1, 20), F(1, 2)
W = L * (1 - rho) / phi0
print(f"L = {L}, phi_0 = {phi0}, rho = {rho}: claimed sustainable work W = L(1-rho)/phi_0 = {W}")
phi = lambda t: phi0 * rho ** t
h = lambda t: 2 * phi(t) * W                      # a certified charge twice the floor
assert all(phi(t) >= 0 for t in range(200))        # premise: phi_t >= 0
assert all(h(t) >= phi(t) * W for t in range(200))  # premise: h_t >= phi_t W_t, with W_t = W
assert all(geo_partial(phi0 * W, rho, T) <= L for T in range(200))   # the displayed inequality of (c) holds
two = h(0) + h(1)
print(f"floors: sum_(t<T) phi_t W <= L for every T checked (T < 200); at T = 2 it is {geo_partial(phi0 * W, rho, 2)}")
print(f"charges h_t = 2 phi_t W: h_0 + h_1 = {h(0)} + {h(1)} = {two} > L = {L}: {two > L}")
print("Every premise of Proposition 8.1 holds, and the allowance is overspent in the second round.")

print("\n== B. Repaired (c), part 1: the floor caps constant work (necessary)")
# For L >= 0: (for all T, sum_(t<T) phi_0 rho^t W <= L)  <=>  W <= L(1-rho)/phi_0.
# Partial sums are run forward exactly for N_B rounds. A work above the cap must cross L at some T: if it has not
# within N_B rounds (rho near 1 and W barely above the cap), the limit phi_0 W/(1-rho) > L is checked instead.
N_B = 150
bad = by_limit = 0
for _ in range(400):
    p0 = F(random.randint(1, 50), random.randint(1, 50))
    r = F(random.randint(0, 9), 10)
    Lr = F(random.randint(0, 40), random.randint(1, 40))
    cap = Lr * (1 - r) / p0
    for Wr in (cap, cap * F(999, 1000), cap * F(1001, 1000) + F(1, 10**6), F(0), -F(1, 3)):
        tot, term, holds_all = F(0), p0 * Wr, True
        for T in range(N_B + 1):                    # tot is the partial sum over t < T
            if tot > Lr:
                holds_all = False
                break
            tot += term
            term *= r
        if holds_all != (Wr <= cap):
            if Wr > cap and p0 * Wr / (1 - r) > Lr:
                by_limit += 1
            else:
                bad += 1
print(f"400 random instances x 5 works, {N_B} rounds: the equivalence failed {bad} times;")
print(f"  {by_limit} works above the cap had not crossed L within {N_B} rounds and were settled by the limit")

print("\n== C. Repaired (c), part 2: an upper bound on the charge sustains work (sufficient)")
# charge h_t <= kappa_0 rho^t W, other charges c_t with partial sums <= C <= L, W <= (L-C)(1-rho)/kappa_0
bad = 0
for _ in range(1000):
    k0 = F(random.randint(1, 50), random.randint(1, 50))
    r = F(random.randint(0, 9), 10)
    Lr = F(random.randint(1, 40), random.randint(1, 40))
    C = Lr * F(random.randint(0, 10), 10)
    Wr = (Lr - C) * (1 - r) / k0 * F(random.randint(0, 10), 10)
    tot, up, c = F(0), k0 * Wr, C / 2              # other charges C/2, C/4, ...: partial sums below C
    for t in range(60):
        tot += up * F(random.randint(0, 10), 10) + c   # any charge at or below the upper bound kappa_0 rho^t W
        up *= r
        c /= 2
        if tot > Lr:
            bad += 1
            break
print(f"1,000 random instances, 60 rounds each: the allowance was overspent {bad} times")
# the same counterexample under the repaired claim: the charge is 2 phi_t W, so kappa_0 = 2 phi_0
k0 = 2 * phi0
W2 = L * (1 - rho) / k0
tot = [geo_partial(k0 * W2, rho, T) for T in range(200)]
assert all(x <= L for x in tot)
print(f"the same case with the charge as the upper certificate: kappa_0 = {k0}, W = L(1-rho)/kappa_0 = {W2};")
print(f"  sum of charges over 2 rounds {tot[2]}, over 199 rounds {float(tot[199]):.12f} <= L = {L}")

print("\n== D. The worked example (Section 8; Section 10's round)")
n, m = 100, 6
gamma, s = F(1, 1000), F(1, 100)
rhoA = F(77, 500)
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)            # records of Section 10's round
Lw = F(9, 1000)
phi_w = gamma * s * F(m, n)
print(f"floor per unit of work phi = gamma s m/n = {phi_w} = {float(phi_w):.3e}")
print(f"full service (W = {n}) at the floor lasts L/(phi W) = {Lw / (phi_w * n)} rounds")
for rg in (F(99, 100), F(999, 1000)):
    print(f"  floor falling by the factor {float(rg)}: the floor allows at most L(1-rho)/phi = {Lw * (1 - rg) / phi_w} a round")


def kappa(k, with_records=True):
    """Certified charge per unit of work of the common cap (equal exposures): gamma*iota_k*m/n + U/n."""
    iota = s + (1 - s) * rhoA ** k
    return gamma * iota * F(m, n) + (U / n if with_records else 0)


print("the charge the ledger debits for the common cap, per unit of work: kappa = gamma iota_k m/n + U/n")
for k in (2, 3, 4, 6):
    kp = kappa(k)
    print(f"  k = {k}: iota = {float(s + (1 - s) * rhoA ** k):.6f}, kappa = {float(kp):.6e} = {float(kp / phi_w):.2f} x floor;"
          f" full service lasts L/(kappa W) = {float(Lw / (kp * n)):.2f} rounds;"
          f" kappa falling by 0.99 sustains {float(Lw * F(1, 100) / kp):.2f} a round, by 0.999 {float(Lw * F(1, 1000) / kp):.3f}")
k_inf = phi_w + U / n
print(f"  k -> infinity (iota -> s): kappa -> phi + U/n = {float(k_inf):.6e} = {float(k_inf / phi_w):.2f} x floor;"
      f" full service {float(Lw / (k_inf * n)):.2f} rounds; sustains {float(Lw * F(1, 100) / k_inf):.2f} (0.99), {float(Lw * F(1, 1000) / k_inf):.3f} (0.999)")
print(f"  k -> infinity and U = 0: kappa = phi: {Lw * F(1, 100) / phi_w} (0.99), {Lw * F(1, 1000) / phi_w} (0.999): equality at the floor")
k2 = kappa(2)
assert k2 == F(1, 1000) * (F(1, 100) + F(99, 100) * F(77, 500) ** 2) * F(6, 100) + F(109, 10**8)
print(f"  exact kappa at k = 2: {k2}; L(1-0.99)/kappa = {Lw * F(1, 100) / k2} = {float(Lw * F(1, 100) / k2):.4f}")
# the work the floor allows, 150 a round, charged at kappa_2 falling by 0.99 a round
tot, T = F(0), 0
while True:
    tot += 150 * k2 * F(99, 100) ** T
    T += 1
    if tot > Lw:
        break
before = geo_partial(150 * k2, F(99, 100), T - 1)
print(f"the work 150 a round, charged at kappa (k = 2) falling by 0.99 a round: total {float(before):.6f} after {T - 1} rounds,"
      f" {float(tot):.6f} > L = {float(Lw)} after {T}: the allowance is overspent in round {T}")
print(f"  (its total over all time would be 150 kappa/(1-0.99) = {float(150 * k2 * 100):.5f} = {float(150 * k2 * 100 / Lw):.2f} L)")

print("\n== E. When the charge equals the floor")
print("kappa - phi = gamma (iota - s) m/n + U/n >= 0, with equality exactly when iota = s and U = 0.")
for k in (1, 2, 3, 5, 10, 20):
    print(f"  k = {k:>2}: iota - s = (1-s) rho_A^k = {float((1 - s) * rhoA ** k):.3e}")
print("  iota = s needs (1-s) rho_A^k = 0: no finite number of authorizers reaches it while rho_A > 0 and s < 1.")
