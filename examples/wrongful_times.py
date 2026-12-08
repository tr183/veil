#!/usr/bin/env python3
"""The quoted times: rounds to a 1% or 50% chance of a wrongful finding are "no sooner than" times.

Extends part C of examples/horizon.py and the lever-158 comparator of examples/comparators.py, which print
ln(1 - level) / ln(1 - rate) for a rate w * r that Proposition 7.22 gives only as an upper bound ("at most w given
the past"). Here: (1) with a chance of at most rho in every round given the past, the chance within t rounds is at
most 1 - (1 - rho)^t, checked on random history-dependent processes with exact fractions; (2) for each number the
earlier text quoted, the last round at which that bound is still below the level and the first at
which it reaches it, with the rates as exact fractions and the powers in 120-digit decimals.

Run: python3 -I examples/wrongful_times.py > examples/wrongful_times.out
"""
from decimal import Decimal, getcontext
from fractions import Fraction as F
import random

getcontext().prec = 120
random.seed(20261204)
checks = 0


def ok(cond, what):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(what)


# ---------------------------------------------------------------------------------------------------------------
print("== 1. An upper bound on each round's chance given the past bounds the chance within t rounds")


def harm_within(law, harm, alpha, n, h):
    if n == 0:
        return F(0)
    return sum(law(h, x) * (F(1) if harm(h, x) else harm_within(law, harm, alpha, n - 1, (x,) + h)) for x in alpha)


worst = F(0)
for trial in range(300):
    alpha = list(range(random.choice([2, 3])))
    T = random.choice([3, 4, 5])
    table, rule = {}, {}

    def law(h, x):
        if h not in table:
            ws = [random.choice([0, 1, 1, 2, 3, 5]) for _ in alpha]
            if sum(ws) == 0:
                ws[0] = 1
            table[h] = {a: F(w, sum(ws)) for a, w in zip(alpha, ws)}
        return table[h][x]

    def harm(h, x):
        if (h, x) not in rule:
            rule[(h, x)] = random.random() < 0.25
        return rule[(h, x)]

    # rho: the largest next-round chance over reachable histories with no finding so far
    level, rho = [()], F(0)
    for _ in range(T):
        nxt = []
        for h in level:
            rho = max(rho, sum(law(h, x) for x in alpha if harm(h, x)))
            nxt += [(x,) + h for x in alpha if law(h, x) > 0 and not harm(h, x)]
        level = nxt
    for t in range(T + 1):
        exact = harm_within(law, harm, alpha, t, ())
        bound = 1 - (1 - rho) ** t
        ok(exact <= bound <= rho * t, "chance within t rounds <= 1 - (1 - rho)^t <= rho t")
        if bound > 0:
            worst = max(worst, exact / bound)
print(f" 300 random history-dependent processes (t <= 5): the chance of a finding within t rounds is at most "
      f"1 - (1 - rho)^t, with rho the largest chance in a round given a past with no finding; largest ratio "
      f"{float(worst):.4f}; equality when every round has exactly that chance given the past.")

# ---------------------------------------------------------------------------------------------------------------
print("\n== 2. The quoted times, at the bound")

w = F(1376, 10 ** 7)                       # a panel's wrongful chance a trial: an upper bound (Proposition 7.22)
r_refer = F(199, 10000)                    # an honest request refused at k = 2, every refusal referred
psi_frame = 1 - ((1 - F(6, 100)) * (1 - F(1, 100))) ** 2    # adversarial authorizers refuse at will
ok(abs(float(psi_frame) - 0.134) < 5e-4, "0.134")


def last_below(rho, level):
    """The largest t with 1 - (1 - rho)^t < level: through round t the bound is below the level."""
    one_minus = Decimal(1) - Decimal(rho.numerator) / Decimal(rho.denominator)
    target = Decimal(1) - Decimal(level.numerator) / Decimal(level.denominator)
    lo, hi = 0, 1
    while one_minus ** hi > target:        # survival still above 1 - level
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if one_minus ** mid > target:
            lo = mid
        else:
            hi = mid
    # lo: survival > 1 - level, so the chance is < level; hi = lo + 1: the chance is >= level
    ok(one_minus ** lo > target and one_minus ** (lo + 1) <= target, "bracket")
    gap = abs(one_minus ** lo - target)
    ok(gap > Decimal(10) ** -60, "decided far above the working precision")
    return lo


cases = [
    ("every refusal referred, 1%", w * r_refer, F(1, 100), 3670),
    ("every refusal referred, 50%", w * r_refer, F(1, 2), 253136),
    ("adversarial authorizers refuse at will, 1%", w * psi_frame, F(1, 100), 545),
    ("referral reads evidence (pi_H = 1/100), 1%", w * r_refer / 100, F(1, 100), 367036),
    ("a lineage removed whole, 20 parties, 1%", 20 * w * r_refer, F(1, 100), 184),
]
for label, rho, level, quoted in cases:
    t = last_below(rho, level)
    ok(quoted in (t, t + 1), "the earlier text's number is the last round below the level or the first at it")
    print(f" {label}: rate at most {float(rho):.4e} a round; the bound 1 - (1 - rate)^t is below "
          f"{float(level):.0%} through round {t:,} and reaches it at round {t + 1:,}; the earlier text quoted {quoted:,}"
          f" ({'the last round below' if quoted == t else 'the first round at the level'}).")
print(" So with a rate of at most w r_H given the past, the chance stays below the level through the first round "
      "listed in each line, whatever the dependence between rounds, and reaches it no sooner than the second; at "
      "exactly that rate in every round given the past it reaches it then.")
ok(float(w * r_refer) < 2.75e-6 and float(w * r_refer) > 2.65e-6, "2.7e-6")
ok(abs(float(w * psi_frame) - 1.8e-5) < 5e-7, "1.8e-5")

print(f"\nALL PASS: {checks} checks (exact fractions; powers in {getcontext().prec}-digit decimals).")
