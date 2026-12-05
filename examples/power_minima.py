"""The sample sizes 3,066 and 10,248 of Section 7 ("What can be certified") and 16,512 of Appendix D,
item 4 (five classes, each sized for the hardest: 5 x 16,512 = 82,560), as least or only sufficient. Exact integer arithmetic. Run: python3 -I power_minima.py

The test the paper specifies (examples/sample_sizes.py, section 2; examples/burden_math.py, section 4): n plants, y of
them passed jointly; the rate is certified below x0 when the exact (Clopper-Pearson) one-sided upper bound at level
delta is at most x0, that is, when P(Bin(n, x0) <= y) <= delta; power is the chance of that when the true rate is p.
The scripts find n by bisection to within n/1000 (n/500 in burden_math.py), so they print a sufficient n.
Power is not monotone in n (the largest certifying y jumps), so three numbers are reported:
  first   the least n with power >= the target;
  stays   the least n from which power >= the target at every n' up to the scan's end;
  paper   the paper's n, its power, and whether every n' from it to the scan's end has power >= the target.
All comparisons are between integers: P(Bin(n, a/b) <= y) = sum_i C(n,i) a^i (b-a)^(n-i) / b^n.
"""
from fractions import Fraction as F
import sys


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


def report(label, p, x0, delta, power, paper_n, n_lo, n_hi, root=1):
    res = scan(p, x0, delta, power, n_lo, n_hi, root)
    ok = [n for n in range(n_lo, n_hi + 1) if res[n][1]]
    first = ok[0]
    bad = [n for n in range(n_lo, n_hi + 1) if not res[n][1]]
    stays = bad[-1] + 1
    y, good, pw = res[paper_n]
    paper_stays = all(res[n][1] for n in range(paper_n, n_hi + 1))
    tgt = f'{power}' + (f'^(1/{root})' if root > 1 else '')
    print(f'{label}: truth p = {p}, certify below x0 = {x0}, delta = {delta}, power >= {tgt} = {float(power) ** (1 / root):.6f};'
          f' scan n = {n_lo:,}..{n_hi:,}')
    print(f'   first n with the power: {first:,} (largest certifying count y = {res[first][0]},'
          f' power {res[first][2]:.6f}; at n = {first - 1:,}: y = {res[first - 1][0]},'
          f' power {res[first - 1][2]:.6f})')
    print(f'   n from which the power holds at every n\' up to {n_hi:,}: {stays:,}'
          f' (at n = {stays - 1:,}: y = {res[stays - 1][0]}, power {res[stays - 1][2]:.6f})')
    print(f'   the paper\'s n = {paper_n:,}: y = {y}, power {pw:.6f} >= target: {good};'
          f' holds at every n\' from it to {n_hi:,}: {paper_stays}')
    fails_between = [n for n in range(first, stays) if not res[n][1]]
    print(f'   n between the first and the last of these with power below the target: {len(fails_between)}'
          + (f' (from {fails_between[0]:,} to {fails_between[-1]:,})' if fails_between else ''))
    sys.stdout.flush()
    return first, stays


DS = F(1, 6000)
report('Section 7, 2/100', F(1, 100), F(2, 100), DS, F(4, 5), 3066, 2000, 4500)
report('Section 7, 15/1000', F(1, 100), F(15, 1000), DS, F(4, 5), 10248, 8000, 13000)
report('Appendix D item 4, five classes (delta_s/5 each, joint power 0.8)', F(1, 100), F(15, 1000), DS / 5, F(4, 5), 16512,
       14000, 19000, root=5)
