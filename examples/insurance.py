"""Insured deposits (Section 11, "The size of the adversary"). Run: python3 -I insurance.py

Section 9.1 counts the adversary's fronts as floor(beta/b): it must fund each deposit b from its
capital beta. If deposits can be insured (or lent against) in a pool whose insurer cannot tell the adversary's fronts
from honest parties (mimicry), the adversary pays the premium, not the deposit. A break-even insurer charges the pooled
forfeit rate: honest parties forfeit at most eps_W over a lifetime (wrongful findings), the adversary's fronts at most
one each (every front is caught). Inputs: beta = 1 (the adversary's capital as the unit), deposits b = 51/100 and 17/100
(Section 9.1's worked example: two authorizers need a deposit above half the adversary's capital, three above a sixth),
eps_W = 1/100, and H honest insured parties. The fixed point F = beta / (b * pi(F)), pi(F) = (H eps_W + F) / (H + F), is solved
as a quadratic in floating point; fronts are counted as whole numbers.
"""
from fractions import Fraction as F_
import math

beta, eps = F_(1), F_(1, 100)
for b in (F_(51, 100), F_(17, 100)):
    print(f"deposit b = {b} of the adversary's capital: uninsured fronts floor(beta/b) = {math.floor(beta / b)}")
    for H in (10, 94, 1000):
        # F * b * (H eps + F) = beta * (H + F)  ->  b F^2 + (b H eps - beta) F - beta H = 0
        A, B, C = float(b), float(b * H * eps - beta), float(-beta * H)
        Fx = (-B + math.sqrt(B * B - 4 * A * C)) / (2 * A)
        pi = (H * float(eps) + Fx) / (H + Fx)
        print(f"   H = {H:>4} honest insured: premium {pi:.4f} of the deposit; fronts {math.floor(Fx)}"
              f" (check F*b*pi = {Fx * float(b) * pi:.6f} = beta)")
