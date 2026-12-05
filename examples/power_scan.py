"""Data for the power scans of Veil.MeasuredIII (Section 7, "What can be certified"; examples/power_minima.py gives
the numbers). Run: python3 -I power_scan.py  (add --lean to print the lists the Lean module checks).

At each count n of plants, the exact test certifies the rate below x0 = a/b at level 1/6000 when the count y of joint
passes has P(Bin(n, x0) <= y) <= 1/6000; Yenc is 0 when no count certifies and Y + 1 for the largest certifying count Y.
The power is P(Bin(n, 1/100) <= Y). Lean's check (`powerCheckR`, `decide +kernel`) carries every binomial term rounded
down and rounded up in units of b^n / 2^700, by the recursion t_{i+1} = t_i (n - i) a / ((i + 1)(b - a)); a check that
passes on these bounds passes on the exact sums. The same integer computation is repeated here, so every count's check
is known to pass before Lean runs it.
"""
import sys

S = 2 ** 700


def exact_Y(a, b, n, dn=1, dd=6000):
    """Yenc at n, from the exact sums."""
    tot = b ** n
    term = (b - a) ** n
    acc = 0
    y = -1
    i = 0
    while True:
        acc += term
        if acc * dd <= dn * tot:
            y = i
            term = term * (n - i) * a // ((i + 1) * (b - a))
            i += 1
            if i > n:
                break
        else:
            break
    return y + 1


def cdf_lo(n, a, c, B, y):
    t = S * c ** n // B
    s = t
    for i in range(y):
        t = t * (n - i) * a // ((i + 1) * c)
        s += t
    return s


def cdf_hi(n, a, c, B, y):
    t = (S * c ** n + B - 1) // B
    s = t
    for i in range(y):
        d = (i + 1) * c
        t = (t * (n - i) * a + d - 1) // d
        s += t
    return s


def check(a, b, n, Yenc, ap=1, bp=100, dn=1, dd=6000, wn=4, wd=5):
    """(valid, good) as `powerCheckR` computes them."""
    if Yenc == 0:
        return dn * b ** n < dd * (b - a) ** n, False
    Y = Yenc - 1
    B, Bp = b ** n, bp ** n
    good = wn * S <= wd * cdf_lo(n, ap, bp - ap, Bp, Y)
    valid = (dd * cdf_hi(n, a, b - a, B, Y) <= dn * S and dn * S < dd * cdf_lo(n, a, b - a, B, Y + 1)
             and (good or wd * cdf_hi(n, ap, bp - ap, Bp, Y) < wn * S))
    return valid, good


lean = "--lean" in sys.argv
for tag, a, b, first, top in (("Two", 1, 50, 3065, 5342), ("Fifteen", 3, 200, 10010, 19257)):
    Ys = [exact_Y(a, b, n) for n in range(top + 1)]
    res = [check(a, b, n, Ys[n]) for n in range(top + 1)]
    assert all(v for v, _ in res)
    good = [g for _, g in res]
    assert not any(good[:first]) and good[first]
    bad = [n for n in range(first, top + 1) if not good[n]]
    if lean:
        print(f"powerBad{tag} = {bad}")
        print(f"ys{tag} = {Ys}")
    else:
        print(f"x0 = {a}/{b}: every count 0..{top:,} checked on the rounded bounds; power >= 0.8 first at {first:,};"
              f" below 0.8 again at {len(bad)} counts, {bad[0]:,} to {bad[-1]:,}; none past {bad[-1]:,} up to {top:,}")
