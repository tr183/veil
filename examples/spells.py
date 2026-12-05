"""Blind rounds that persist (paper Section 2). Every round carries an attempt; outside blind rounds the checks stop
it, in a blind round it escapes. Over T rounds with blind share sigma: one spell (all T rounds blind together with
chance sigma) against independent blind rounds (each with chance sigma). Exact fractions. Run: python3 -I spells.py"""
from fractions import Fraction as F
from math import comb

T, sigma = 40, F(1, 20)

def indep_at_least(h):
    return sum(comb(T, j) * sigma**j * (1 - sigma)**(T - j) for j in range(h, T + 1))

for h in (1, 5, 8):
    print(f"at least {h} escapes in {T} rounds: one spell {float(sigma):.4f}, independent {float(indep_at_least(h)):.4f}")
