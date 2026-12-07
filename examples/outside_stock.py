"""Proposition 11.14 (a stock fed from outside): every number in its text.

Run: python3 -I examples/outside_stock.py > examples/outside_stock.out

The stock of Proposition 11.4's worked example, x* = 1, potency bound nu = 1/10, recovery at least r = 1/20, with an
inflow from routes the gate does not see, bounded by w a round. The gate keeps the upper stock
Xbar(t) = (1 - r) Xbar(t-1) + nu e(t) + w(t). Exact fractions for parts A, B and D; part C uses floating point for
powers with a fractional exponent. Efficiency is read as in examples/efficiency.py: a halving time D of 2, 8 or 22
months, rounds of a day, a year of 365.25 days.
"""
from fractions import Fraction as F
import math

XS, NU, R = F(1), F(1, 10), F(1, 20)
DAYS = 365.25
MONTH_DAYS = DAYS / 12

print("== A. The constant request the gate admits forever, (r x* - w)/nu (Lean: steady_with_inflow, worked_inflow)")
for w in (F(0), F(1, 100), F(1, 50), F(1, 25), F(1, 20)):
    e = (R * XS - w) / NU
    print(f"  inflow bound {w}: {e} a round; the stock's response to the inflow alone over all time, w/r = {w / R}")

print("\n== B. An inflow beyond the recovery, nothing admitted, rates at their bounds, from an empty stock (outside_breaks)")
for w in (F(3, 50), F(1, 10)):
    x, t = F(0), 0
    while x <= XS:
        t += 1
        x = (1 - R) * x + w
    closed = math.log(1 - float(R * XS / w)) / math.log(float(1 - R))
    print(f"  inflow {w} a round (w/r = {w / R}): the stock first exceeds 1 in round {t}, at {float(x):.4f};"
          f" closed form: the first whole round above log(1 - r x*/w)/log(1 - r) = {closed:.2f}")

print("\n== C. An inflow bound that grows with efficiency, 1/100 at round 0 (room_iff, growing_inflow_breaks)")
w0 = F(1, 100)
print(f"  room runs out when w0 rho^t > r x* = {R * XS}, a factor {R * XS / w0} above w0: after D log2 5 rounds"
      f" (log2 5 = {math.log2(5):.4f}, between 2 and 3)")
for label, D in (('fast end', 2), ('central', 8), ('slow end', 22)):
    rho = 2 ** (1 / (D * MONTH_DAYS))
    last = math.floor(math.log(float(R * XS / w0)) / math.log(rho))
    first_out = last + 1
    # the path from empty with nothing ever admitted, rates at their bounds: Xbar(t) = (1-r) Xbar(t-1) + w0 rho^t
    x, t = 0.0, 0
    while x <= 1.0:
        t += 1
        x = (1 - float(R)) * x + float(w0) * rho ** t
    print(f"  D = {D:2d} months ({label}): rho = {rho:.6f} a day; room in rounds up to {last}, none from round"
          f" {first_out} ({first_out / DAYS:.2f} years); with nothing ever admitted, the stock at its bounds first"
          f" exceeds 1 in round {t} ({t / DAYS:.2f} years)")

print("\n== D. A gate that leaves the inflow out (control inflow_blind_gate_overshoots)")
r, nu, e, w = F(1, 2), F(1), F(1, 2), F(1, 4)
blind = (1 - r) * ((1 - r) * 0 + nu * e) + nu * e
true = (1 - r) * ((1 - r) * 0 + nu * e + w) + nu * e + w
print(f"  r = {r}, nu = {nu}, request {e}, inflow {w}: the blind upper stock after two rounds is {blind},"
      f" the stock at its bounds {true}")
