"""Worked example of Section 11 (potency and escape together), exact. Run: python3 -I examples/limits.py
Two attempt types, equally common. Type 1 is always caught (escape 0) and harmless if it escaped (potency 0);
type 2 is never caught (escape 1) and harms with chance 1. The chance of harm per attempt is the mean of the
products; the product of the means understates it."""
from fractions import Fraction as F

types = [(F(1, 2), F(0), F(0)), (F(1, 2), F(1), F(1))]  # (share, potency gamma, escape iota)
true = sum(w * g * i for w, g, i in types)
mean_g = sum(w * g for w, g, _ in types)
mean_i = sum(w * i for w, _, i in types)
print('chance of harm per attempt =', true)
print('mean potency x mean escape =', mean_g * mean_i)
print('max potency x escape of the mix =', max(g for _, g, _ in types) * mean_i, '(an upper bound)')
