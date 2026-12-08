"""Lever 175 (a checker certified against bounded poisoning) and lever 179 (auditors' pay from a pool) in
veil's terms. Run: python3 -I examples/checks_inputs.py

175. Deep Partition Aggregation (Levine and Feizi 2021, Theorem 1) certifies, for one input, that its predicted class
is unchanged for any training set within symmetric difference rho of the one used (an altered record counts as one
deletion and one insertion). If X bad records reach the checker's training (X counted as Proposition 13.10 counts
units reaching a successor), every decision certified at radius at least r is unchanged unless X >= r + 1, which has
chance at most E[X]/(r + 1) by Markov's inequality. Illustrative E[X] = 5; radii from the paper's abstract: "over 500"
insertions on MNIST, "nine" on CIFAR-10 (for at least half of the test images).

179. Proposition 13.8 (plants for judges): a judge that weighs payoffs decides correctly on a case it does not recognize
as planted exactly when p > (g + e) / ((g + e) + (1 - r)(L - e)). A party that pays its own judge and can withhold
the next contract adds that leverage to g. Inputs of veil's example (g = 1, L = 100, e = 0, r = 0) and an
illustrative leverage of 10 a decision.
"""
from fractions import Fraction as F

EX = F(5)
for r in (9, 100, 500):
    print(f"175. E[X] = {EX}, certified radius {r}: P(some certified decision changed) <= {EX / (r + 1)} "
          f"= {float(EX / (r + 1)):.4f}")


def p_needed(g, e, r, L):
    return (g + e) / ((g + e) + (1 - r) * (L - e))


for lev in (0, 10):
    p = p_needed(F(1 + lev), F(0), F(0), F(100))
    print(f"179. leverage {lev} added to the gain g = 1: plants must exceed {p} = {float(p):.4f} of cases")
