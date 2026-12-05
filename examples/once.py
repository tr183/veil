"""How many trials certify the paper's quantities, and what direct certification of a once-only harm costs
(Section 11, "How fast a small chance is certified" and "Harm that happens once"). Standard library only.
Run: python3 -I once.py

Definitions used throughout.
- Certify "rate < x" at level d: a procedure that, whenever the true rate is x or more, certifies with chance at most d.
- n0(x, d): least number of independent trials with no event after which the exact one-sided (Clopper-Pearson) upper
  bound is below x: the least n with (1 - x)^n <= d, i.e. ceil(ln d / ln(1 - x)). The paper's "about ln(1/d)/n".
- KL lower bound (Kaufmann, Cappe and Garivier 2016, Lemma 1, with E the event "certify"): any procedure, sequential
  or not, valid at level d against rate x and certifying with chance at least b when the true rate is p < x, uses in
  expectation at least kl(b, d) / KL(Bern(p) || Bern(x)) trials, kl the binary relative entropy.
- CP n: the least fixed n at which the one-sided Clopper-Pearson test (certify when P_x(Bin(n, x) <= y) <= d, y the
  observed count) certifies with chance at least b when the true rate is p.
"""
import math

# ---------------------------------------------------------------- basic functions
def n_zero(x, d):
    """Least n with (1 - x)^n <= d."""
    n = math.ceil(math.log(d) / math.log1p(-x))
    assert (1 - x) ** n <= d * (1 + 1e-12) and (1 - x) ** (n - 1) > d * (1 - 1e-12)
    return n

def kl_bern(p, q):
    """KL(Bern(p) || Bern(q)), 0 < q < 1, 0 <= p < 1."""
    t = 0.0 if p == 0 else p * math.log(p / q)
    return t + (1 - p) * math.log((1 - p) / (1 - q))

def kl_bin(a, b):
    """Binary relative entropy d(a, b) of Kaufmann et al."""
    return kl_bern(a, b)

def log_binom_pmf(n, k, p):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
            + k * math.log(p) + (n - k) * math.log1p(-p))

def binom_cdf(n, y, p):
    """P(Bin(n, p) <= y), summed in log space from the mode downward for stability."""
    if y < 0:
        return 0.0
    if y >= n:
        return 1.0
    logs = [log_binom_pmf(n, k, p) for k in range(0, y + 1)]
    m = max(logs)
    return min(1.0, math.exp(m) * sum(math.exp(v - m) for v in logs))

def cp_power(n, x, p, d):
    """Chance, at true rate p, that n trials certify rate < x at level d (one-sided Clopper-Pearson)."""
    # largest y with P_x(Bin(n, x) <= y) <= d
    lo, hi = -1, int(n * x) + 1       # P_x(Bin <= n x + 1) > d for the sizes used here
    while binom_cdf(n, hi, x) <= d:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if binom_cdf(n, mid, x) <= d:
            lo = mid
        else:
            hi = mid
    ystar = lo
    return binom_cdf(n, ystar, p) if ystar >= 0 else 0.0

def cp_n(x, p, d, b):
    """Least n (to within 0.5%, then checked) at which the Clopper-Pearson test has power b at rate p."""
    lo = n_zero(x, d) - 1
    hi = lo + 1
    while cp_power(hi, x, p, d) < b:
        hi *= 2
    while hi - lo > max(1, lo // 200):
        mid = (lo + hi) // 2
        if cp_power(mid, x, p, d) >= b:
            hi = mid
        else:
            lo = mid
    return hi

def kl_n(x, p, d, b):
    return kl_bin(b, d) / kl_bern(p, x)

# ---------------------------------------------------------------- the paper's levels
delta = 1 / 1000                  # Appendix B
d_s = delta / 6                   # Section 10, the round, step 1: three bottleneck bounds, one class
d_p1 = delta / (2 * 1 * 2)        # the first party to enter, delta/(2p(p+1)) (the same step)
d_p100 = delta / (2 * 100 * 101)  # the 100th party
eps = 1 / 100
b = 0.9                           # power asked of a certificate in the tables below

print("1. The paper's bound with no event (Section 7, \"What can be certified\")")
for x in (1 / 100, 1e-6):
    n = n_zero(x, d_s)
    print(f"   x = {x:g}, d = 1/6000: n0 = {n:,}; ln(1/d)/x = {math.log(1/d_s)/x:,.1f}; "
          f"exact bound after n0, 1 - d^(1/n0) = {1 - d_s**(1/n):.6g} <= ln(1/d)/n0 = {math.log(1/d_s)/n:.6g}")
# anytime validity costs nothing with no event: (1-x)^(-n) 1{no event} is a martingale at rate x; Ville's
# inequality rejects 'rate >= x' when it reaches 1/d, i.e. at the same n0.
print("   with no event, the anytime-valid test (Ville on (1-x)^(-n)) certifies at the same n0.")

print("\n2. Trials needed when the truth is below the target (level, power 0.9)")
rows = [
    ("joint pass / blind round s (Sec 7, 10)", 1 / 100, d_s),
    ("escape target of Sec 7 example, k = 3", 0.015, d_s),
    ("plant pass pi_1 (Sec 7 example)", 0.094, d_s),
    ("honest refusal f_A (Sec 7 example)", 0.0694, d_s),
    ("judge error q_J (Sec 7)", 1 / 4, d_s),
    ("judges wrong together s_J (Sec 7)", 1e-6, d_s),
]
for name, x, d in rows:
    out = [f"   {name}: target {x:g}, n0 (truth 0) = {n_zero(x, d):,}"]
    for frac in (0.5, 0.9):
        p = frac * x
        kn = kl_n(x, p, d, b)
        cn = cp_n(x, p, d, b) if x >= 1e-4 else None
        out.append(f"truth {frac:g}x: KL bound {math.floor(kn):,} (exact {kn:,.2f})" + (f", CP {cn:,}" if cn else ""))
    print("; ".join(out))
# KL bounds are lower bounds on an average count: printed rounded down, with the exact value
# the worked example's own truth at k = 3 (Section 7 worked example): escape 0.013616 against the target 0.015
p_true, x_t = 0.013616, 0.015
print(f"   escape 0.013616 (Sec 7 truth) against target 0.015: KL bound {math.floor(kl_n(x_t, p_true, d_s, b)):,} (exact {kl_n(x_t, p_true, d_s, b):,.2f}), "
      f"CP {cp_n(x_t, p_true, d_s, b):,}")

print("\n3. Classes and windows")
for C in (1, 10, 100):
    d = delta / (6 * C)
    print(f"   {C} classes: level 1/{round(1/d):,} per bound; n0 for 1/100 per class = {n_zero(0.01, d):,}; "
          f"all classes {C * n_zero(0.01, d):,}")
for w in (100, 1000):
    print(f"   window of {w} rounds (Sec 11, drift): joint plants per round to certify 1/100 = {n_zero(0.01, d_s)/w:.2f}")

print("\n4. Records: exposure needed to certify a party's own hazard u_p with no event (Sec 10 step 1)")
theta_star = 1125000 / 3873413     # Section 10 worked example
T = 100
for u in (1e-7, 1e-5):
    for name, d in (("first party, d = delta/4", d_p1), ("100th party, d = delta/20200", d_p100)):
        n = n_zero(u, d)
        print(f"   u = {u:g}, {name}: {n:,} units of exposure; the example's record over T = {T} rounds at the cap "
              f"{theta_star:.4f} is {theta_star*T:.2f} units, {n/(theta_star*T):,.0f} times short")
    best = 1 - d_p1 ** (1 / (theta_star * T))
    print(f"   best bound a record of {theta_star*T:.2f} units can certify (first party): {best:.4f} per unit")

print("\n5. Direct certification of a once-only harm (the single-shot proposition)")
# Proposition: a procedure that sees only whether the harm has happened (a harm ends everything), valid at level d
# against rate x and certifying with chance b at rate 0, lets the harm happen before it certifies, at the true rate
# p <= x, with chance at least 1 - (d/b)^r, r = ln(1-p)/ln(1-x). Checked here for mixtures of stopping points.
def harm_before_certify(p, law):
    """law: list of (prob, N) with N the number of harm-free units after which the procedure certifies."""
    tot = sum(w for w, _ in law)
    return 1 - sum(w * (1 - p) ** N for w, N in law) / tot

import random
random.seed(7)
x, d = 1 / 1000, d_s
worst = 0.0
for _ in range(2000):
    k = random.randint(1, 4)
    Ns = [random.randint(1, 40000) for _ in range(k)]
    ws = [random.random() for _ in range(k)]
    s = sum(ws); ws = [w / s for w in ws]
    val = sum(w * (1 - x) ** N for w, N in zip(ws, Ns))
    if val > d:                       # rescale onto validity by mixing with 'never certify'
        scale = d / val
        ws = [w * scale for w in ws]
    bpow = sum(ws)
    for p in (x, x / 10, x / 100):
        r = math.log1p(-p) / math.log1p(-x)
        lhs = harm_before_certify(p, list(zip(ws, Ns)))
        rhs = 1 - (d / bpow) ** r
        worst = max(worst, rhs - lhs)
print(f"   2000 random valid procedures, x = 1/1000: largest excess of the bound over the computed chance = {worst:.1e} "
      f"({'held, to rounding' if worst < 1e-9 else 'VIOLATED'})")
for name, x in (("potency gamma = 1/1000", 1e-3), ("outside hazard h = 5e-6", 5e-6), ("record u = 1e-7", 1e-7)):
    n = n_zero(x, d_s)
    out = [f"   {name}: n0 = {n:,} harm-free units"]
    for frac in (1, 0.1, 0.01, 0.001):
        p = frac * x
        out.append(f"harm during it at truth {frac:g}x: {1 - (1 - p) ** n:.4f}")
    print("; ".join(out))
K = math.log(1 / d_s) / -math.log1p(-eps)
print(f"   certified level / true rate, for any direct procedure whose run risks at most eps = 1/100 (b = 1): "
      f"at least about {K:.0f} (exact factor 1 - (1-p)^K with K = ln(1/d)/-ln(1-eps) = {K:.1f})")
for bb in (0.5,):
    K2 = math.log(bb / d_s) / -math.log1p(-eps)
    print(f"   with power b = {bb}: K = {K2:.1f}")

print("\n6. Proxies: a proxy event at r times the harm's rate cuts the trials by the factor r, if r is known")
for r in (10, 1000):
    print(f"   ratio {r}: n0 for u = 1e-7 via the proxy = {n_zero(1e-7 * r, d_p1):,} units (direct {n_zero(1e-7, d_p1):,})")

print("\n7. Cross-check against Kalra and Paddock (2016), Table 1, column (A): 1.09 fatalities per 100 million miles")
x = 1.09e-8
print(f"   row (1), no failure, 95%: n0 = {n_zero(x, 0.05):,} miles (table: 275 million)")
print(f"   row (3), 95% and power 0.8, truth 20% better: exact one-sided CP {cp_n(x, 0.8 * x, 0.05, 0.8):,} miles, "
      f"KL lower bound {kl_n(x, 0.8 * x, 0.05, 0.8):,.0f} (table, normal approximation: 11 billion)")
