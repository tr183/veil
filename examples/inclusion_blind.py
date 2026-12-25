"""Section S10, "Inclusion" (s_bar <= pi_A) against Proposition 7.3(b). Exact fractions.
Run: python3 -I inclusion_blind.py

1. The paper's pool (Section 7, "The draw"): ten seats, nine honest, one adversarial.
   Every round is blind: every honest seat passes every plant and every attempt. The adversarial seat catches every
   plant and passes its side's attempts. Panels (and batteries) of two distinct seats, drawn uniformly.
2. Brute force over small pools: for every pool size N <= 8, number of adversarial seats, battery size A, and every
   chance s of a blind round on a grid, with honest seats passing a plant with chance theta outside blind rounds
   (independently) and adversarial seats catching every plant: pi_A against s, and Proposition 7.3(b)'s bound
   s <= pi_A / (1 - qbar_A)^A with qbar_A = (adversary's seats)/(N - A + 1).
3. The worked numbers after Proposition 7.3 (large pool, qbar = 6/100, s = 1/100, honest miss 1/10).
4. The same battery when it is known to be honest (the case examples/sample_sizes.py simulates).
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def pi_plants(N, adv, A, s, theta):
    """Chance that A distinct seats drawn uniformly from N all pass a plant. Seats 0..adv-1 are adversarial and catch
    every plant; honest seats pass every plant in a blind round (chance s) and pass independently with chance theta
    otherwise."""
    tot = F(0)
    for S in combinations(range(N), A):
        if any(i < adv for i in S):
            continue                      # an adversarial seat on the battery catches the plant
        tot += s + (1 - s) * theta ** A
    return tot / comb(N, A)


print('1. Ten seats, one adversarial, every round blind, batteries of two distinct seats')
pi2 = pi_plants(10, 1, 2, F(1), F(0))
print(f'   chance that both seats pass a plant, pi_2 = {pi2} = {float(pi2)}; chance of a blind round s = 1')
print(f'   Section S10, item 1 claims s <= pi_A: 1 <= {pi2} is {F(1) <= pi2}')
qb = F(1, 10 - 2 + 1)
bound = pi2 / (1 - qb) ** 2
print(f'   Proposition 7.3(b): qbar_2 = 1/(10 - 2 + 1) = {qb}; pi_2/(1 - qbar_2)^2 = {bound} = {float(bound):.4f} >= 1: '
      f'{bound >= 1}')
print('   the gap does not close with more plants: pi_2 is the chance itself, not an estimate of it')

print('\n2. Brute force: adversarial seats catch every plant')
viol_claim, viol_73b, cases, worst = 0, 0, 0, F(0)
for N in range(2, 9):
    for adv in range(0, N):
        for A in range(1, N + 1):
            if N - A + 1 <= adv:
                continue                  # qbar_A >= 1: Proposition 7.3(b) does not apply
            qbA = F(adv, N - A + 1)
            for s in (F(0), F(1, 100), F(1, 10), F(1, 2), F(1)):
                for theta in (F(0), F(1, 10), F(1, 2)):
                    cases += 1
                    piA = pi_plants(N, adv, A, s, theta)
                    if s > piA:
                        viol_claim += 1
                        worst = max(worst, s - piA)
                    if s > piA / (1 - qbA) ** A:
                        viol_73b += 1
print(f'   {cases} cases: s <= pi_A fails in {viol_claim} (largest gap s - pi_A = {worst});'
      f' s <= pi_A/(1 - qbar_A)^A fails in {viol_73b}')
viol0 = sum(1 for N in range(2, 9) for A in range(1, N + 1) for s in (F(0), F(1, 100), F(1, 2), F(1))
            for theta in (F(0), F(1, 10), F(1, 2)) if s > pi_plants(N, 0, A, s, theta))
print(f'   with no adversarial seat in the pool, s <= pi_A fails in {viol0} cases')

print('\n3. The worked numbers after Proposition 7.3 (large pool: qbar_k = qbar = 6/100; s = 1/100; honest miss 1/10)')
q, s, miss = F(6, 100), F(1, 100), F(1, 10)
for k in (2, 3, 4):
    pik = (1 - q) ** k * (s + (1 - s) * miss ** k)
    print(f'   pi_{k} = {float(pik):.6f} ({"below" if pik < s else "not below"} s = 0.01);'
          f' pi_{k}/(1 - qbar)^{k} = {float(pik / (1 - q) ** k):.6f} >= s: {pik / (1 - q) ** k >= s}')

print('\n4. A battery of four in the worked pool (N\' = 100 seats, 6 adversarial), every seat answering every plant')
N, adv, A = 100, 6, 4
no_adv = F(comb(N - adv, A), comb(N, A))
honest4 = s + (1 - s) * miss ** A
pi4 = no_adv * honest4
qb4 = F(adv, N - A + 1)
print(f'   chance the battery holds no adversarial seat: {float(no_adv):.6f}; (1 - qbar_4)^4 = {float((1 - qb4) ** 4):.6f}'
      f' with qbar_4 = 6/97')
print(f'   all four pass a plant: {float(honest4):.6f} for a battery known to be honest;'
      f' {float(pi4):.6f} for a battery drawn by the rule when adversarial seats catch plants')
print(f'   the second is below s = 0.01: {pi4 < s}; divided by (1 - qbar_4)^4 it is {float(pi4 / (1 - qb4) ** 4):.6f} >= s:'
      f' {pi4 / (1 - qb4) ** 4 >= s}')

print('\n5. Section 7, "Configurations re-drawn by batch": 100 rounds with none blind, as plants see it')
# A blind round is seen by the controller only through a plant that is passed jointly. A plant's panel of k passes it in
# a blind round when the panel holds no adversarial seat (adversarial seats may catch every plant): chance at least
# (1 - qbar_k)^k (Proposition 7.3(b)). With P plants a round on panels drawn apart, a blind round shows at least one
# joint pass with chance at least d = 1 - (1 - (1 - qbar_k)^k)^P, and "no joint pass in N rounds" bounds s_bar by
# (1 - delta_s^(1/N))/d instead of 1 - delta_s^(1/N).
import math
delta_s = F(1, 6000)
base = 1 - math.exp(math.log(float(delta_s)) / 100)
print(f'   no blind round in 100 rounds known not blind: bound 1 - delta_s^(1/100) = {base:.4f} (the paper: 0.0833)')
for k in (2, 3):
    clean = (1 - q) ** k
    for P in (1, 2, 3, 10):
        d = 1 - (1 - clean) ** P
        print(f'   panels of {k}, {P:>2} plants a round: a blind round is seen with chance at least {float(d):.4f};'
              f' no joint pass in 100 rounds bounds s_bar by {base / float(d):.4f}')
