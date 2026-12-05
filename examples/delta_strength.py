"""Section 7, "Strength": the worked example's gap between real attempts and plants. Exact fractions.
Run: python3 -I delta_strength.py
s = 1/100, qbar = 6/100, two authorizers; honest miss 1/10 on plants, 2/10 on real attempts.
"""
from fractions import Fraction as F
s, q, k = F(1, 100), F(6, 100), 2
def iota(x, qq=q):            # escape: blind round, or every drawn authorizer passes (adversarial seat or honest miss)
    return s + (1 - s) * (qq + (1 - qq) * x) ** k
x_plant, x_real = F(1, 10), F(2, 10)
Delta = x_real - x_plant                      # the honest authorizers' gap, as the text defines it
pi1 = (1 - q) * x_plant                       # plants passed by one drawn seat when adversarial seats catch plants
print('Delta (honest gap) =', Delta)
print('rise in a drawn authorizer\'s pass chance = (1 - qbar) Delta =', (1 - q) * Delta, '=', float((1 - q) * Delta))
print('escape at the plants\' miss =', float(iota(x_plant)), '; at the real miss =', float(iota(x_real)),
      '; ratio =', float(iota(x_real) / iota(x_plant)))
print('bound with qbar + Delta in place of qbar, from pi_1 =', pi1, ':', float(s + (1 - s) * (q + Delta + pi1) ** k))
