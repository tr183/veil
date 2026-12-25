"""Section S10, item 4 (the betting test's null) and Proposition S10.4 (selection and transport).
Exact fractions. Run: python3 -I betting_null.py

The wealth is M_n = prod_{i <= n} (1 + lam_i (x0 - X_i)), 0 <= lam_i <= 1/(1 - x0), lam_i fixed before X_i is seen;
the test certifies "below x0" when M_n >= 1/delta.
1. A marginal null that fails: every X_i is one fair bit, x0 = 1/2, lam = 2. Each X_i has mean 1/2 >= x0.
2. The same failure in the paper's model: rounds are blind independently with chance s; a blind round passes every
   plant jointly, another round none; the chance that a plant is passed jointly is s = x0. P plants of each round are
   entered one by one with the largest bet.
3. The repaired null (every X_i has mean at least x0 given everything recorded before it): exhaustive check on random
   trees with random bets that the chance of ever reaching 1/delta is at most delta; and one observation a round.
4. Selection by the number of answers: seats that would pass answer less often.
5. Transport inside a band of load: two loads.
6. The repaired Proposition S10.4 on the same data.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import random


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


print('1. One fair bit repeated: X_1 = X_2 = ... = B, P(B = 1) = 1/2; x0 = 1/2; bet 2 = 1/(1 - x0)')
x0, lam = F(1, 2), F(2)
for delta in (F(1, 20), F(1, 6000)):
    n, M0 = 0, F(1)
    while M0 < 1 / delta:
        M0 *= 1 + lam * (x0 - 0)
        n += 1
    M1 = 1 + lam * (x0 - 1)
    print(f'   delta = {delta}: on B = 0 the wealth is {M0} after {n} observations (>= {1 / delta});'
          f' on B = 1 it is {M1} from the first. Certifies "mean below 1/2" with chance 1/2; nominal {delta}')
print('   each X_i has mean 1/2 >= x0; given X_1 = 0 the mean of X_2 is 0 < x0: the null given the past fails')

print('\n2. The paper\'s model: a round is blind with chance s = 1/100 (independently); x0 = 1/100; delta_s = 1/6000')
s, x0, ds = F(1, 100), F(1, 100), F(1, 6000)
lam = 1 / (1 - x0)
n0, M = 0, F(1)
while M < 1 / ds:
    M *= 1 + lam * x0
    n0 += 1
print(f'   with no joint pass and the largest bet the wealth reaches 1/delta_s after {n0} plants;'
      f' one joint pass sets it to {1 + lam * (x0 - 1)}')
print('   the chance that a plant is passed jointly is exactly x0, so "below x0" is false')
for P in (1, 10, 100, 866):
    rounds = ceil_frac(F(n0, P))
    pr = (1 - s) ** rounds
    print(f'   {P:>3} plants a round entered one by one: certifies after {rounds} rounds with none blind,'
          f' chance {float(pr):.6f} ({"<=" if pr <= ds else ">"} delta_s = {float(ds):.6f})')
print(f'   one observation a round (the round\'s plants averaged): {n0} rounds, chance {float((1 - s) ** n0):.6f}'
      f' <= delta_s: {(1 - s) ** n0 <= ds}')

print('\n3. The null given the past: exhaustive check on random trees (depth 6, outcomes X in {0, 1/2, 1})')
rnd = random.Random(20261204)
vals = (F(0), F(1, 2), F(1))
worst = F(0)
trials = 300
for _ in range(trials):
    x0 = F(rnd.randint(1, 9), 10)
    delta = F(1, rnd.choice((2, 3, 5, 10)))
    depth = 6
    law, bet = {}, {}

    def get(h):
        if h not in law:
            # a law on {0, 1/2, 1} with mean >= x0 (the null given the past), by rejection
            while True:
                w = [rnd.randint(0, 6) for _ in range(3)]
                if sum(w) and F(w[1], 2 * sum(w)) + F(w[2], sum(w)) >= x0:
                    break
            law[h] = [F(v, sum(w)) for v in w]
            bet[h] = F(rnd.randint(0, 10), 10) / (1 - x0)       # any bet in [0, 1/(1 - x0)]
        return law[h], bet[h]

    def cross(h, M):
        """Chance of ever reaching 1/delta from history h with wealth M."""
        if M >= 1 / delta:
            return F(1)
        if len(h) == depth:
            return F(0)
        pr, b = get(h)
        return sum(pr[j] * cross(h + (j,), M * (1 + b * (x0 - vals[j]))) for j in range(3) if pr[j])

    c = cross((), F(1))
    assert c <= delta, (c, delta)
    worst = max(worst, c / delta)
print(f'   {trials} random trees and bets: the chance of ever reaching 1/delta never exceeds delta'
      f' (largest ratio {float(worst):.4f})')

print('\n4. Selection by the number of answers (Proposition S10.4 selects plants with "at least k answers")')
p, r, k = F(1, 2), F(1, 2), 2
# two seats drawn; each would pass with chance p, independently; a seat that would pass answers with chance r,
# a seat that would refuse always answers. Selected: both seats answered.
sel = F(0)
est = F(0)
truth = p ** 2
for v in product((0, 1), repeat=2):               # would pass?
    for a in product((0, 1), repeat=2):           # answered?
        pr = F(1)
        for vi, ai in zip(v, a):
            pr *= (p if vi else 1 - p)
            pr *= ((r if ai else 1 - r) if vi else (F(1) if ai else F(0)))
        if pr == 0:
            continue
        n_ans = sum(a)
        if n_ans >= k:
            y = sum(vi for vi, ai in zip(v, a) if ai)
            sel += pr
            est += pr * F(comb(y, k), comb(n_ans, k))
print(f'   two seats drawn, each would pass with chance {p}; a seat that would pass answers with chance {r},'
      f' one that would refuse always')
print(f'   the rule\'s chance that both pass: {truth}; mean of C(y,2)/C(n,2) over plants with two answers: {est / sel}'
      f' (selected with chance {sel})')
# repaired: select on the seats drawn (always 2 here); a seat that does not answer is counted as passing
est2 = F(0)
for v in product((0, 1), repeat=2):
    for a in product((0, 1), repeat=2):
        pr = F(1)
        for vi, ai in zip(v, a):
            pr *= (p if vi else 1 - p)
            pr *= ((r if ai else 1 - r) if vi else (F(1) if ai else F(0)))
        y = sum(1 for vi, ai in zip(v, a) if vi or not ai)
        est2 += pr * F(comb(y, k), comb(2, k))
print(f'   selected by seats drawn, a seat without an answer counted as passing: mean {est2} >= {truth}: {est2 >= truth}')
# the other direction: seats that would refuse answer less often; counted-as-pass stays conservative
est3 = F(0)
for v in product((0, 1), repeat=2):
    for a in product((0, 1), repeat=2):
        pr = F(1)
        for vi, ai in zip(v, a):
            pr *= (p if vi else 1 - p)
            pr *= ((F(1) if ai else F(0)) if vi else (r if ai else 1 - r))
        y = sum(1 for vi, ai in zip(v, a) if vi or not ai)
        est3 += pr * F(comb(y, k), comb(2, k))
print(f'   (if instead seats that would refuse answer with chance {r}: mean {est3} >= {truth}: {est3 >= truth})')

print('\n5. Transport inside a band: loads lo and hi both in the band; all k pass with chance 0 at lo and 1 at hi')
hist_hi = F(1, 100)
hist_mean = hist_hi * 1 + (1 - hist_hi) * 0
print(f'   recorded plants: {hist_hi} of them at hi; mean of the selected plants\' chances {hist_mean};'
      f' the change runs every round at hi: chance 1')
# the fixed-n exact test of Section 7 at n = 3,065 (power_minima.py): certify below 2/100 when y <= 35
n, ymax, x0 = 3065, 35, F(2, 100)
tot = F(0)
term = (1 - hist_mean) ** n
for i in range(ymax + 1):
    tot += term
    term = term * (n - i) / (i + 1) * hist_mean / (1 - hist_mean)
print(f'   the records certify "below {x0}" with chance {float(tot):.4f} at n = {n:,} selected plants'
      f' (y <= {ymax}); the chance under the change is 1, so the certificate is wrong whenever it issues')
print('   every recorded field is right, and each plant\'s estimate is unbiased for its own round')

print('\n6. The repaired selection: plants at loads at or above the load the change induces (here: at hi only)')
lam = 1 / (1 - x0)
print(f'   every selected plant passes jointly: each factor is 1 + lam (x0 - 1) <= 1 for every bet'
      f' (at the largest bet: {1 + lam * (x0 - 1)}); the wealth never rises above 1 and nothing is certified')
K = 10
print(f'   with K candidate changes or bands tried, each at delta_s, the chance that some false certificate issues is at'
      f' most K delta_s (Boole); for K = {K} tests on independent records, each wrong with chance delta_s, it is'
      f' {float(1 - (1 - ds) ** K):.6f} = {float((1 - (1 - ds) ** K) / ds):.3f} delta_s: delta_s is split over them')
