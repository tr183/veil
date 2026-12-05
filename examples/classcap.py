"""Levers 106 and 108 (coordinated activation beyond the counted coalition): charge the gravest classes at m = n.
Exact fractions. Run: python3 -I classcap.py

Round of Section 10's worked example: n = 100, m = 6, gamma = 1/1000, s = 1/100, q = 6/100, d = 9/10, k = 2,
a = 9e-5, records 90 at 1e-7 and 10 at 1e-5, demand above the cap.
(1) Many live grants activated at once: Top_m of the sum of live grants is at most the sum of their Top_m charges
    (subadditivity, Lean-checked topSum_add_le); a random check, and a case of equality.
(2) The common cap at the counted m, and the certified hazard at that cap if the true coalition is m' > m
    (Section 11, "The size of the adversary": twice the capital, ten fronts, 1.5x; ten times, 50 fronts, 5.9x).
(3) A class charged at m = n (every party may be adversarial): its deliberate term is c times the class's total,
    which bounds Top_{m'} for every m', so its guarantee rests on no count. The work it buys per unit of hazard."""
from fractions import Fraction as F
import random

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
iota = s + (1 - s) * rho ** 2
c = g * iota
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
a = F(9, 100000)


def top(v, mm):
    return sum(sorted(v, reverse=True)[:mm])


print("(1) live grants: Top_m(sum) <= sum of Top_m")
random.seed(7)
worst = 0.0
for _ in range(2000):
    r = random.randint(2, 6)
    grants = [[random.random() * random.choice((0, 1)) for _ in range(12)] for _ in range(r)]
    tot = [sum(col) for col in zip(*grants)]
    lhs, rhs = top(tot, 3), sum(top(gr, 3) for gr in grants)
    assert lhs <= rhs + 1e-12
    worst = max(worst, lhs / rhs if rhs else 0)
print(f"    2000 random cases (12 parties, m = 3, 2-6 grants): holds; largest ratio {worst:.4f}")
eq = [[3, 3, 3, 1, 0], [2, 2, 2, 0, 1]]
print(f"    equality when the same m parties hold the largest exposure under every grant: "
      f"Top_3(sum) = {top([5, 5, 5, 1, 1], 3)}, sum of Top_3 = {top(eq[0], 3) + top(eq[1], 3)}")

theta = a / (c * m + U)
print(f"(2) common cap at m = {m}: theta* = {float(theta):.4f}, work {float(n * theta):.2f}")
for mp in (6, 11, 51):
    hz = (c * mp + U) * theta
    print(f"    true coalition m' = {mp}: certified hazard at that cap = {float(hz / a):.2f} x the allotment")

ell = a / (c * n + U)
print(f"(3) class charged at m = n: level {float(ell):.4f}, work {float(n * ell):.2f} "
      f"= {float(ell / theta):.3f} of the common cap's; its hazard is within the allotment for every m'")
for share in (F(1, 100), F(5, 100), F(1, 10)):
    # the gravest class takes the share 'share' of every party's demand; allotment split so that the class is
    # charged at m = n and the rest at m: how much of the round's work is lost if the class must be served in full
    # at the common level theta*? Allotment needed for the class at m = n: (c n + U) * share * theta.
    need = (c * n + U) * share * theta
    rest = (c * m + U) * (1 - share) * theta
    print(f"    class = {float(share):.2f} of demand, served at the common level: allotment {float((need + rest) / a):.3f} x a "
          f"(the class's part {float(need / a):.3f} x a)")
