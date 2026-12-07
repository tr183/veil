"""Addendum 1, item E: algorithmic efficiency and a bottleneck on compute. Every number of the item, from its inputs.

Run: python3 -I examples/efficiency.py > examples/efficiency.out

Efficiency is read as the halving time D of the compute needed for a fixed capability: 8 months, with a 90% confidence
interval of about 2 to 22 months, for language models on WikiText and Penn Treebank, 2012-2023 (Ho et al., NeurIPS 2024,
the published version; the arXiv abstract of 2403.05812 gives a 95% interval of about 5 to 14 months). A round is a day
and a year 365.25 days, as in Appendix B and examples/harm_floor_trend.py. The Section 8 inputs are those of Section 8's
worked example and examples/generations_charge.py: L = 9/1000, the harm floor 3/5,000,000 per unit of work, the charge at
two authorizers kappa_2 = 3873413/1250000000000 per unit of work, full service 100 a round. Section 8's inputs are exact
fractions; every power with a fractional exponent, and every result built on one, is floating point.
"""
from fractions import Fraction as F
import math
from decimal import Decimal, ROUND_CEILING, localcontext

DAYS = 365.25
MONTH_DAYS = DAYS / 12
HALVINGS = {'fast end': 2, 'central': 8, 'slow end': 22}

print("== A. Outside the bottleneck: the time a cut in uncovered compute buys (A1-A3)")
print("Crossing round t* = log(K/(c E0))/log rho; dividing c by r adds log r/log rho = D log2 r (Lean: cross_iff,")
print("cross_delay, delay_in_halvings).")
for label, D in HALVINGS.items():
    row = ', '.join(f"/{r}: {D / 12 * math.log2(r):.2f} y" for r in (2, 10, 100, 1000, 10**6))
    print(f"  D = {D:2d} months ({label}): {row}")
assert 2**9 < 1000 < 2**10   # Lean: worked_thousand
print("  1000 lies between 2^9 and 2^10, so a cut by 1,000 buys between 9 and 10 halving times.")

print("\n== A7. Shared efficiency leaves the outsider's share where it was; efficiency of its own does not")
c_out, c_in = F(5, 100), F(95, 100)
for k in (0, 1, 2, 3):
    share = c_out * 2**k / (c_out * 2**k + c_in)
    print(f"  outsider with 5% of the compute and {k} halving(s) of efficiency the insiders lack: share {float(share):.4f}")

print("\n== C. A class metered in compute: potency per metered unit grows by rho a round (C1, C2)")
Lw, chi, full = F(9, 1000), F(3, 5_000_000), 100
rounds_at_floor = Lw / (full * chi)
assert rounds_at_floor == 150
# a floor falling by zeta a round sustains L(1 - zeta)/chi forever (Proposition 8.1(c)); full service needs
# L(1 - zeta)/chi >= 100, that is zeta <= 1 - 1/rounds_at_floor = 149/150
zeta_max = 1 - 1 / rounds_at_floor
lift_year = float(1 / zeta_max) ** DAYS
print(f"Section 8 at constant use: the harm floor {chi} lets full service ({full} a round) last L/(100 floor) ="
      f" {rounds_at_floor} rounds,")
print(f"  so lasting full service needs the floor to fall by {zeta_max} a day at least, {lift_year:.2f} times a year.")
for label, D in HALVINGS.items():
    rho_year = 2 ** (12 / D)
    print(f"  D = {D:2d} months: potency per unit of compute grows {rho_year:.2f} times a year; the other factors must"
          f" then fall {lift_year * rho_year:.1f} times a year")

k2 = F(3873413, 1250000000000)
print(f"\nSection 8's charge at two authorizers falling by 0.99 a round sustains L(1-0.99)/kappa_2 ="
      f" {float(Lw * F(1, 100) / k2):.2f} a round forever (no efficiency).")
for label, D in HALVINGS.items():
    rho_day = 2 ** (1 / (D * MONTH_DAYS))
    zr = 0.99 * rho_day
    if zr < 1:
        print(f"  D = {D:2d} months: rho = {rho_day:.6f} a day, zeta*rho = {zr:.6f}; sustains"
              f" L(1 - zeta*rho)/kappa_2 = {float(Lw) * (1 - zr) / float(k2):.2f} a round of compute forever")
    else:
        print(f"  D = {D:2d} months: rho = {rho_day:.6f} a day, zeta*rho = {zr:.6f} >= 1: no positive level lasts"
              f" (C2)")
    # the fall of the other factors that would keep 29.04 a round
    print(f"      to keep {float(Lw * F(1, 100) / k2):.2f} a round, the other factors must fall by 0.99/rho ="
          f" {0.99 / rho_day:.6f} a day, {(rho_day / 0.99) ** DAYS:.1f} times a year (against"
          f" {(1 / 0.99) ** DAYS:.1f} without efficiency)")

print("\n== C3. A reservation made at the first round's potency")
for label, D in HALVINGS.items():
    rho_day = 2 ** (1 / (D * MONTH_DAYS))
    for T in (30, 365):
        due = (rho_day**T - 1) / (rho_day - 1)
        print(f"  D = {D:2d} months, a term of {T} rounds: {due:.1f} rounds of round 0's charge fall due against {T}"
              f" reserved ({due / T:.2f} times); the potency of round {T} (the term's last) is {rho_day ** (T - 1):.2f} times"
              f" round 1's")

print("\n== B. Every route, once the outside has crossed")


def up4(delta, T):
    """(1 - delta)^T rounded up to four places, so that it stays an upper bound."""
    with localcontext() as ctx:
        ctx.prec = 60
        exact = (1 - Decimal(delta.numerator) / Decimal(delta.denominator)) ** T
        return exact.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)


for delta in (F(1, 10**4), F(1, 10**5)):
    for years in (1, 10, 100):
        T = round(years * DAYS)
        print(f"  outside chance at least delta = {float(delta):.0e} a day, given no harm before, from the crossing on:"
              f" no harm in {years} years with chance at most {up4(delta, T)} (rounded up)")
