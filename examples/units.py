"""Lever 104 (one seat for a unit on a panel; forks divide a unit's weight). Exact fractions. Run: python3 -I units.py

Every admitted unit holds c seats (Section 7, "The draw"). Two drawing rules for a panel of k:
  seats: k seats uniformly without replacement from the N' = U c eligible seats (the paper's rule, Prop. 7.3);
  units: k distinct units uniformly without replacement from the U eligible units, one seat from each (a sampler of
         earlier work; the paper allows it, Section 7 after Proposition 7.3).
m of the U units are adversarial (A = m c seats). Illustration as in the paper's worked example (Section 7, after
Propositions 7.2 and 7.3): honest seats miss an attempt independently with chance 1/10 outside blind rounds and refuse
an honest request with chance f = 1/100; a blind round (chance s = 1/100) passes every honest seat; adversarial seats pass every
attempt of their side and veto every honest request.
Also: the factor (m - i)/(U - i) of the unit rule never exceeds the factor (mc - i)/(Uc - i) of the seat rule."""
from fractions import Fraction as F
from math import comb

s, miss, f = F(1, 100), F(1, 10), F(1, 100)


def law(total, bad, k):
    """P(j good on a panel of k) under uniform draws without replacement."""
    good = total - bad
    return {j: F(comb(good, j) * comb(bad, k - j), comb(total, k)) for j in range(0, k + 1)}


def escape(total, bad, k):
    pj = law(total, bad, k)
    allpass = sum(p * miss ** j for j, p in pj.items())
    return s + (1 - s) * allpass


def honest_refused(total, bad, k):
    pj = law(total, bad, k)
    return 1 - pj[k] * (1 - f) ** k


def least_k(total, bad, target=F(15, 1000)):
    for k in range(1, total + 1):
        if escape(total, bad, k) <= target:
            return k
    return None


for (U, m, c) in ((19, 6, 5), (19, 1, 5), (20, 6, 5), (95, 30, 1)):
    print(f"== {U} eligible units of {c} seats, {m} adversarial (share {float(F(m, U)):.4f})")
    for k in (2, 3, 4, 6):
        es, eu = escape(U * c, m * c, k), escape(U, m, k)
        hs, hu = honest_refused(U * c, m * c, k), honest_refused(U, m, k)
        print(f"  k = {k}: escape seats {float(es):.5f}, units {float(eu):.5f} (ratio {float(eu / es):.3f}); "
              f"honest refused seats {float(hs):.4f}, units {float(hu):.4f}")
    print(f"  least k for escape 0.015: seats {least_k(U * c, m * c)}, units {least_k(U, m)}")

print("== factor check: (m-i)/(U-i) <= (mc-i)/(Uc-i) for 1 <= m <= U <= 40, c <= 6, i < m")
ok = all(F(mm - i, UU - i) <= F(mm * cc - i, UU * cc - i)
         for UU in range(2, 41) for mm in range(1, UU + 1) for cc in range(1, 7) for i in range(0, mm))
print("  holds in every case:", ok)

print("== at the least k for each rule (19 units of 5, 6 adversarial)")
for rule, tot, bad in (("seats", 95, 30), ("units", 19, 6)):
    k = least_k(tot, bad)
    print(f"  {rule}: k = {k}, escape {float(escape(tot, bad, k)):.5f}, honest refused {float(honest_refused(tot, bad, k)):.4f}")
