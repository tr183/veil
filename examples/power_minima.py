"""The least sample sizes 3,065 and 10,010 of Section 7 ("What can be certified") and 16,332 of Section S10, item 4
(five classes, each sized for the hardest: 5 x 16,332 = 81,660), and the counts between at which the power falls
below the target again. Exact integer arithmetic. Run: python3 -I power_minima.py

The test the paper specifies (examples/sample_sizes.py, section 2; examples/burden_math.py, section 4): n plants, y of
them passed jointly; the rate is certified below x0 when the exact (Clopper-Pearson) one-sided upper bound at level
delta is at most x0, that is, when P(Bin(n, x0) <= y) <= delta; power is the chance of that when the true rate is p.
The scripts find n by bisection to within n/1000 (n/500 in burden_math.py), so they print a sufficient n.
Power is not monotone in n (the largest certifying y jumps), so two numbers are reported:
  first   the least n with power >= the target;
  stays   the least n from which power >= the target at every larger n.
All comparisons are between integers: P(Bin(n, a/b) <= y) = sum_i C(n,i) a^i (b-a)^(n-i) / b^n.

The scan covers [n_lo, n_hi]; two bounds cover the rest, so both numbers hold over all n.
Below n_lo: any level-delta test of x0 against p has power at most that of the randomized Neyman-Pearson test of the
two simple hypotheses (reject when y < c, and with chance g when y = c, with P_x0(y < c) + g P_x0(y = c) = delta).
That ceiling cannot fall as n grows: with n + 1 plants a test may ignore one. So if the ceiling at n_lo - 1 is below
the target, no n < n_lo reaches it. With five independent classes of equal size, each tested at delta/5, the joint
power is at most the ceiling to the fifth power.
Above n_hi: for a rate a with p < a < x0, y = floor(a n) certifies, since P_x0(Y <= a n) <= exp(-n KL(a || x0)), and
fails with chance P_p(Y > a n) <= exp(-n KL(a || p)) (Chernoff). Both bounds fall as n grows, so once
n KL(a || x0) >= ln(1/delta) and n KL(a || p) >= -ln(1 - target^(1/root)), the power holds at every larger n. The scan
runs to that n.
"""
from fractions import Fraction as F
import sys
from math import ceil, log


def scan(p, x0, delta, power, n_lo, n_hi, root=1):
    """For each n in [n_lo, n_hi]: ymax(n) = largest y with P(Bin(n, x0) <= y) <= delta (or -1), and whether
    P(Bin(n, p) <= ymax) >= power^(1/root), compared as P^root >= power. Exact."""
    a0, b0 = x0.numerator, x0.denominator
    ap, bp = p.numerator, p.denominator
    dn, dd = delta.numerator, delta.denominator
    wn, wd = power.numerator, power.denominator
    out = {}
    for n in range(n_lo, n_hi + 1):
        # cdf under x0, scaled by b0^n: terms C(n,i) a0^i (b0-a0)^(n-i)
        tot0 = b0 ** n
        term = (b0 - a0) ** n
        acc = 0
        y = -1
        i = 0
        while True:
            acc += term
            if acc * dd <= dn * tot0:
                y = i
                term = term * (n - i) * a0 // ((i + 1) * (b0 - a0))      # exact: C(n,i+1) a0^(i+1) (b0-a0)^(n-i-1)
                i += 1
                if i > n:
                    break
            else:
                break
        if y < 0:
            out[n] = (y, False, None)
            continue
        totp = bp ** n
        term = (bp - ap) ** n
        acc = 0
        for i in range(y + 1):
            acc += term
            term = term * (n - i) * ap // ((i + 1) * (bp - ap))
        out[n] = (y, acc ** root * wd >= wn * totp ** root, acc / totp)
    return out


def np_ceiling(p, x0, delta, n):
    """The randomized Neyman-Pearson power at n plants for x0 against p < x0, level delta. Exact."""
    a0, b0, ap, bp = x0.numerator, x0.denominator, p.numerator, p.denominator
    t0, tp = (b0 - a0) ** n, (bp - ap) ** n          # C(n,i) a^i (b-a)^(n-i), scaled by b^n
    acc0, accp = F(0), F(0)
    for i in range(n + 1):
        f0, fp = F(t0, b0 ** n), F(tp, bp ** n)
        if acc0 + f0 > delta:
            return accp + (delta - acc0) / f0 * fp
        acc0, accp = acc0 + f0, accp + fp
        t0 = t0 * (n - i) * a0 // ((i + 1) * (b0 - a0))
        tp = tp * (n - i) * ap // ((i + 1) * (bp - ap))
    return accp


def chernoff_point(p, x0, delta, power, root, a):
    """The least n with n KL(a || x0) >= ln(1/delta) and n KL(a || p) >= -ln(1 - power^(1/root)) (floats, with a margin
    of 1e-9 relative on each side)."""
    def kl(u, v):
        return u * log(u / v) + (1 - u) * log((1 - u) / (1 - v))
    af, pf, xf = float(a), float(p), float(x0)
    assert pf < af < xf
    need0 = log(float(1 / delta)) * (1 + 1e-9) / kl(af, xf)
    needp = -log(1 - float(power) ** (1 / root)) * (1 + 1e-9) / kl(af, pf)
    return ceil(max(need0, needp))


def report(label, p, x0, delta, power, n_lo, a, root=1):
    ceil_lo = np_ceiling(p, x0, delta, n_lo - 1)
    below = ceil_lo ** root * power.denominator < power.numerator
    assert below, 'the ceiling does not exclude every n below the scan'
    n_hi = chernoff_point(p, x0, delta, power, root, a)
    res = scan(p, x0, delta, power, n_lo, n_hi, root)
    ok = [n for n in range(n_lo, n_hi + 1) if res[n][1]]
    first = ok[0]
    bad = [n for n in range(n_lo, n_hi + 1) if not res[n][1]]
    stays = bad[-1] + 1
    tgt = f'{power}' + (f'^(1/{root})' if root > 1 else '')
    print(f'{label}: truth p = {p}, certify below x0 = {x0}, delta = {delta}, power >= {tgt} = {float(power) ** (1 / root):.6f};'
          f' scan n = {n_lo:,}..{n_hi:,}')
    print(f'   below the scan: the randomized Neyman-Pearson power at n = {n_lo - 1:,} is {float(ceil_lo):.6f}'
          + (f' (to the fifth power {float(ceil_lo ** root):.6f})' if root > 1 else '')
          + f' < {float(power)}, and it cannot fall as n grows: no n < {n_lo:,} has the power')
    print(f'   above the scan: with a = {a}, y = floor(a n) certifies with power >= the target at every n >= {n_hi:,}'
          ' (Chernoff)')
    print(f'   first n with the power: {first:,} (largest certifying count y = {res[first][0]},'
          f' power {res[first][2]:.6f}; at n = {first - 1:,}: y = {res[first - 1][0]},'
          f' power {res[first - 1][2]:.6f})')
    print(f'   n from which the power holds at every larger n: {stays:,}'
          f' (at n = {stays - 1:,}: y = {res[stays - 1][0]}, power {res[stays - 1][2]:.6f})')
    fails_between = [n for n in range(first, stays) if not res[n][1]]
    print(f'   n between the first and the last of these with power below the target: {len(fails_between)}'
          + (f' (from {fails_between[0]:,} to {fails_between[-1]:,})' if fails_between else ''))
    sys.stdout.flush()
    return first, stays

DS = F(1, 6000)
report('Section 7, 2/100', F(1, 100), F(2, 100), DS, F(4, 5), 2000, F(12543, 10 ** 6))
report('Section 7, 15/1000', F(1, 100), F(15, 1000), DS, F(4, 5), 8000, F(113655, 10 ** 7))
report('Section S10 item 4, five classes (delta_s/5 each, joint power 0.8)', F(1, 100), F(15, 1000), DS / 5, F(4, 5),
       14000, F(116255, 10 ** 7), root=5)
