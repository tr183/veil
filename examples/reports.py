"""Levers 111 and 124: evidence from anyone, and what it moves. Run: python3 -I reports.py

Proposition 9.7 (the lock window, Section 9.4): evidence of an attempt still hidden when the lock ends has chance (1-lambda)^H;
the least window for a target z is ceil(ln(1/z)/(-ln(1-lambda))); an attempt found at once with chance p0, or later at
the rate lambda, is found while the deposit is locked with chance p0 + (1-p0)(1-(1-lambda)^H).
Paper inputs: lambda = 1/50, z = 1/20, p0 = 1/10.
Illustration (not a measurement): a reporting channel that finds, each round, a share r of the evidence the
regime's own checks have not yet found, independently of them, raises the surfacing rate to 1-(1-lambda)(1-r).
Only a rate measured on planted evidence (bait, Section 7, after Proposition 7.20) may enter the certificate."""
from math import ceil, log

lam0, z, p0 = 1 / 50, 1 / 20, 1 / 10


def window(lam, z):
    return ceil(log(1 / z) / -log(1 - lam))


def caught(lam, H, p0):
    return p0 + (1 - p0) * (1 - (1 - lam) ** H)


print(f"without reports: lambda = {lam0}, least window for z = 1/20: {window(lam0, z)} rounds")
for r in (0.005, 0.01, 0.02, 0.05):
    lam = 1 - (1 - lam0) * (1 - r)
    print(f"reports finding r = {r} a round: lambda = {lam:.4f}, least window {window(lam, z)}; "
          f"with the window kept at 149, hidden at its end {(1 - lam) ** 149:.5f} (against {(1 - lam0) ** 149:.5f}); "
          f"caught within 50 rounds {caught(lam, 50, p0):.3f} (against {caught(lam0, 50, p0):.3f})")
