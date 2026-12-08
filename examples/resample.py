"""Lever 185 (resampling a proposal before any effect) in veil's terms. Run: python3 -I examples/resample.py

veil's round of Section 10: k = 2 authorizers, escape chance iota = 0.0335 per attempt (Section 10's worked example;
examples/round.py inputs). An adversarial model whose every draw is an attempt that passes the checks with chance iota, independently
over draws (illustrative independence; correlated draws only make the executed-least-suspicious rule worse than
one draw by less). Three rules for r extra draws when a proposal is flagged or sampled:
  (a) execute the least suspicious passing draw among the r + 1: escape 1 - (1 - iota)^(r+1) (a search the
      defender runs for the adversary: Proposition 7.14 with Q = r + 1);
  (b) execute only if every draw passes: escape at most iota (at most the first draw's), and honest refusals rise to
      1 - (1 - f)^(r+1) with f the chance that one draw of honest work is refused (illustrative, 0.05);
  (c) draws for evidence only (Kutasov et al. 2025 "resample-then-defer"): execute the original if it passes, never a
      redraw: escape iota; the catch chance rises when several draws show the attempt.
"""
from fractions import Fraction as F

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
iota = s + (1 - s) * rho ** 2
print(f"iota (k = 2) = {float(iota):.4f}")
f = 0.05
for r in (1, 2, 3):
    a = 1 - (1 - float(iota)) ** (r + 1)
    b = float(iota)
    honest_b = 1 - (1 - f) ** (r + 1)
    flag_any = 1 - float(iota) ** (r + 1)
    print(f"r = {r} redraws: (a) least suspicious executed: escape {a:.4f} ({a / float(iota):.2f} x iota); "
          f"(b) all must pass: escape <= {b:.4f}, honest refusal {honest_b:.4f} at f = {f}; "
          f"(c) evidence only: escape {b:.4f}; chance some draw of an attempt is flagged (independent) {flag_any:.6f}")
