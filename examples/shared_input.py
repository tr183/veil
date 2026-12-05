"""Input the adversary can reach (Section 14, shared state): the common cap of the worked round of Section 10 when a
share x of all exposure is read by runs that take input from outside the bottleneck. Such exposure carries the
deliberate charge c as the adversary's own parties' does, so the cap is a / (c (m + x n) + U): the round's cap with
m + x n in place of m (an upper count: the adversary's own m parties are counted in full besides the share x).
Inputs as in round.py. Run: python3 -I shared_input.py"""
from fractions import Fraction as F

n, m = 100, 6
gamma = F(1, 1000)
iota = F(836971, 25000000)          # escape bound at two authorizers (round.py)
c = gamma * iota
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
a = F(9, 1000) / 100

def cap(x):
    return a / (c * (m + x * n) + U)

for x in (F(0), F(1, 10), F(1, 2), F(1)):
    print("share x = %-5s cap = %.4f (%s)" % (x, float(cap(x)), cap(x)))
assert abs(float(cap(F(0))) - 0.2904) < 5e-5
