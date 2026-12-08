"""Levers 109, 110 and the approval freeze (Proposition 7.10): when a seat that weighs payoffs passes nothing.
Run: python3 -I freeze.py

The paper's model of such a seat (Section 7, before Proposition 7.10): it gains 1 when a request it passed proves sound, loses x
when one proves harmful, and expects to lose y by refusing; p0 < p1 are the chances that a sound and a harmful request
it passed are found harmful. It passes a request it believes harmful with chance th exactly when
    p0 + th (p1 - p0) < (1 + y) / (1 + x).
Inputs as in the paper: p0 = 1/100, p1 = 9/10, x = 52, y = 0.
(1) The freeze: no request passes, not even one believed sound (th = 0), exactly when p0 >= (1+y)/(1+x).
(2) A payment phi for every decision, whatever it decides, cancels: pass is worth (1-P) - xP + phi, refuse -y + phi.
(3) The doubt tolerated, th* = ((1+y)/(1+x) - p0)/(p1 - p0), as framing raises p0.
(4) What a freeze does to the first position, by Proposition 10.7(d) on the round of Section 10 (k = 2, unit demands,
    u_out = u): serving all has H = m gamma iota + U; refusing all has H = lambda (m gamma + U)."""
from fractions import Fraction as F

p0, p1, x, y = F(1, 100), F(9, 10), F(52), F(0)

def passes(p0, th, x, y):
    return p0 + th * (p1 - p0) < (1 + y) / (1 + x)

def th_star(p0, x, y):
    return ((1 + y) / (1 + x) - p0) / (p1 - p0)

print("(1) freeze threshold on the stake x at p0 = 1/100:")
for yy in (F(0), F(1, 10), F(1)):
    xf = (1 + yy) / p0 - 1
    print(f"    y = {yy}: no sound request passes once x >= (1+y)/p0 - 1 = {xf}")
print(f"    at x = 52, y = 0: freeze once p0 >= 1/53 = {float(F(1, 53)):.5f}")

print("(2) a payment phi for every decision cancels:")
for phi in (F(0), F(5), F(50)):
    P = p0  # a request believed sound
    pass_v = (1 - P) * 1 - x * P + phi
    refuse_v = -y + phi
    print(f"    phi = {phi}: pass - refuse = {pass_v - refuse_v} (independent of phi)")

print("(3) doubt tolerated as framing raises p0 (x = 52, y = 0):")
for pp in (F(1, 100), F(15, 1000), F(18, 1000), F(1, 53), F(2, 100)):
    ts = th_star(pp, x, y)
    print(f"    p0 = {float(pp):.4f}: th* = {float(ts):.4f}" + ("  (frozen)" if ts <= 0 else ""))
print("    the same seat with a cost of refusal y = 1 (Section 7, before Proposition 7.10) at p0 = 1/100: th* =",
      f"{float(th_star(F(1,100), x, F(1))):.4f}")

print("(4) the first position under a freeze (Proposition 10.7(d), round of Section 10, k = 2):")
s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
iota = s + (1 - s) * rho ** 2
m = 6
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)
serve = m * g * iota + U
switch = serve / (m * g + U)
print(f"    serve all: H = {float(serve):.4e}; refuse all: H = lambda * {float(m * g + U):.4e}; "
      f"switch at lambda = {float(switch):.4f}")
for lam in (F(1, 100), F(5, 100), F(1, 10), F(1, 2), F(1)):
    print(f"    lambda = {float(lam):.2f}: refuse all / serve all = {float(lam * (m * g + U) / serve):.3f}")
