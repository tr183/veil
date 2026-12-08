"""The horizon, the confidence level delta and the service level beta, derived (4 December 2026).

Illustrative inputs of examples/worked.py and examples/risk.py; exact fractions where cheap, floats for logs.
Run: python3 -I examples/horizon.py
"""
from fractions import Fraction as F
import math

gamma, m, D = F(1, 1000), 6, F(1)          # potency, parties an adversary holds, demand per party a round
s, rhoA, k = F(1, 100), F(77, 500), 2       # blind-round floor, adversarial pass chance, authorizers
n_plants = 866                              # plants that certify s <= 1/100 at delta_s = delta/6 = 1/6000
iota = s + (1 - s) * rhoA**k

print("== A. No finite horizon: what a per-round floor does to the lifetime chance")
q = gamma * s * m * D                       # least deliberate hazard a round when the adversary is served
print(f"floor q = gamma*s*m*D = {q} = {float(q):.3e} a round (serve all, every check missing together with chance s)")
for target in (F(1, 100), F(1, 10), F(1, 2)):
    t = math.ceil(math.log(1 - float(target)) / math.log(1 - float(q)))
    print(f"  worst case: P(severe harm by t) >= 1-(1-q)^t reaches {float(target)} at t = {t:,} rounds")
iota_cert = gamma * iota * m * D
print(f"certified deliberate hazard a round at k = {k}: gamma*iota*m*D = {float(iota_cert):.3e}")
print("A falling hazard keeps the lifetime chance bounded only if its sum converges.")
for L_inf in (F(1, 100), F(1, 10)):
    budget = L_inf - F(1, 1000)
    one_minus_rho = q / budget              # geometric fall h_t = q rho^(t-1): sum = q/(1-rho)
    rho = 1 - one_minus_rho
    halving = math.log(2) / -math.log(float(rho))
    # power law h_t = q t^-p: sum = q zeta(p) <= budget; zeta(p) ~ 1/(p-1) + 0.5772
    target_zeta = float(budget / q)
    p = 1 + 1 / (target_zeta - 0.5772156649)
    print(f"  lifetime budget {float(L_inf)} (delta 1/1000 kept): geometric fall by at least {float(one_minus_rho):.4%} a round"
          f" (floor halves every {halving:.0f} rounds), or a power law t^-p with p >= {p:.4f}")

print("\n== B. delta: the level that makes the certified bound least")
def s_bar(delta, n=n_plants):
    return 1 - (delta / 6) ** (1 / n)        # zero passes in n plants, level delta/6 (Section 10's split)
def bound(delta, T, n=n_plants):
    ib = s_bar(delta, n) + (1 - s_bar(delta, n)) * float(rhoA) ** k
    return T * float(gamma) * m * float(D) * ib + delta
for T in (100, 1000, 10000):
    lo, hi = 1e-12, 0.5
    for _ in range(200):                     # golden-section search on a convex function of log delta
        a = lo + (hi - lo) * 0.381966; b = lo + (hi - lo) * 0.618034
        if bound(a, T) < bound(b, T): hi = b
        else: lo = a
    d_star = (lo + hi) / 2
    G = T * float(gamma) * m * float(D) * (1 - float(rhoA) ** k)
    print(f"  T = {T:>6} rounds, {n_plants} plants: delta* = {d_star:.3e} (approximation G/n = {G / n_plants:.3e});"
          f" bound at delta* {bound(d_star, T):.4e}, at delta = 1/1000 {bound(1e-3, T):.4e}")
for n in (866, 8660, 86600):
    T = 1000
    G = T * float(gamma) * m * float(D) * (1 - float(rhoA) ** k)
    print(f"  T = 1000, n = {n:>6} plants: delta* ~ G/n = {G / n:.3e}")
print("  With an unbounded horizon the sum over rounds of g_t/n_t must converge: plants must outgrow exposure.")

print("\n== C. beta at an unbounded horizon")
w = F(1376, 10**7)                           # a panel's wrongful chance a trial (examples/risk.py, rounded)
q_frame, f_err = F(6, 100), F(1, 100)          # examples/removal.py: adversarial share of authorizers, honest error
psi_frame = 1 - ((1 - q_frame) * (1 - f_err)) ** 2   # k = 2, adversarial authorizers refuse at will: 0.134
for label, r in (("every refusal referred", F(199, 10000)), ("referral reads evidence", F(199, 10000) / 100),
                 ("every refusal referred, adversarial authorizers framing", psi_frame),
                 ("referral reads evidence, adversarial authorizers framing", psi_frame / 100)):
    J = 50
    rate = float(w * r)
    t1 = math.log(0.99) / math.log(1 - rate)
    t50 = math.log(0.5) / math.log(1 - rate)
    print(f"  {label}: referral rate {float(r):.2e} a round; expected window J/r = {float(J / r):,.0f} rounds;"
          f" wrongful-finding rate w*r = {rate:.3e} a round, whatever the cap;")
    print(f"     a person's chance of a wrongful finding stays below 1% through round {math.floor(t1):,} and below 50% "
          f"through round {math.floor(t50):,} (crossings at t = {t1:,.1f} and {t50:,.1f})")
    # chance an identity has not reached a cap of J by T rounds: Poisson approximation of the referrals
    for T in (10**4, 10**5, 10**6):
        mu = float(r) * T
        if mu > 700:
            p_under = 0.0
        else:
            term, tot = math.exp(-mu), 0.0
            for j in range(J + 1):
                tot += term; term *= mu / (j + 1)
            p_under = tot
        # exact: the referrals are Binomial(T, r), one Bernoulli(r) a round (summed in logs, exact to print precision)
        rf = float(r)
        lg = [math.lgamma(T + 1) - math.lgamma(j + 1) - math.lgamma(T - j + 1) + j * math.log(rf)
              + (T - j) * math.log1p(-rf) for j in range(J + 1)]
        mx = max(lg)
        p_exact = math.exp(mx) * sum(math.exp(x - mx) for x in lg)
        print(f"     T = {T:>9,}: chance the identity is still under the cap of {J}: {p_under:.3e} (Poisson); "
              f"{p_exact:.3e} (exact binomial)")
