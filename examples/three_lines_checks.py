"""Exact and randomized checks of Propositions 10.12-10.16 (Section 10, "Three lines of defense").
Run: python3 -I examples/three_lines_checks.py

A. Proposition 10.12 (units times per-unit chance) and 10.14 (first-attempt floor), exactly, with fractions:
   each round a new harmful unit enters with chance beta (at most one a round); every unit present attempts in every
   round, independently given the round: it harms with chance eta, is caught (and eliminated) with chance kappa,
   otherwise goes on. Exact P(harm within T) by dynamic programming over the number of units present.
   Claims: P <= eta/(eta+kappa) * (N0 + beta*T)        (10.12 with the race bound per unit)
           P >= 1 - (1 - beta*eta)^T                    (10.14, the first-attempt floor; here the entry round's attempt)
   and, for a unit that is never caught (kappa = 0), P >= 1 - (1-eta)^(T) once a unit is present.
B. Proposition 10.15(b): the threshold bound sum_t b_t P(Poisson(mu_{t+1}) >= m*-1) against the exact crossing chance
   of the chain N_{t+1} = Thin_{1-tau}(N_t) + Poisson(b_t), for random creation sequences (floats, exact chain).
C. Proposition 10.15(c): the correlated creation law B in {0, m*} meets E[B] = b and crosses with chance b/m* a round.
D. Proposition 10.13: max(gamma*s*e, gamma*lam*(D-e)) >= gamma*min(s,lam)*D/2 for e in [0, D] (exact, random).
E. Proposition 10.16: P(all fail) under the beta-factor form lies between the Frechet bounds, random instances.
"""
from fractions import Fraction as F
from math import comb, exp, factorial
import random

rng = random.Random(20261204)

def binom_trinomial_step(nn, eta, kap):
    """Law of (any harm, number left) when nn units each harm with eta, are caught with kap, else stay.
    Returns (p_no_harm_and_left[j] for j in 0..nn)."""
    out = [0.0 if isinstance(eta, float) else F(0)] * (nn + 1)
    rest = 1 - eta - kap
    for caught in range(nn + 1):
        # no unit harms: each unit is caught or stays
        out[nn - caught] += comb(nn, caught) * kap**caught * rest**(nn - caught)
    return out

def exact_harm(N0, beta, eta, kap, T):
    dist = {N0: (1.0 if isinstance(beta, float) else F(1))}   # law of units present, on no harm so far
    nharm = 0
    for _ in range(T):
        new = {}
        for nn, p in dist.items():
            for arrive, pa in ((1, beta), (0, 1 - beta)):
                if pa == 0:
                    continue
                tot = nn + arrive
                step = binom_trinomial_step(tot, eta, kap)
                for j, pj in enumerate(step):
                    if pj:
                        new[j] = new.get(j, 0) + p * pa * pj
        dist = new
        if isinstance(beta, float):
            dist = {kk: vv for kk, vv in dist.items() if vv > 1e-300}
        nharm = sum(dist.values())
    return 1 - nharm

print('== A. Propositions 10.12 and 10.14, exact, random instances')
worst_up, worst_lo, n_ok = F(0), None, 0
for trial in range(60):
    N0 = rng.randint(0, 3)
    beta = F(rng.randint(1, 9), 10)
    eta = F(rng.randint(1, 20), 1000)
    kap = F(rng.randint(1, 50), 100)
    T = rng.randint(1, 12)
    P = exact_harm(N0, beta, eta, kap, T)
    up = eta / (eta + kap) * (N0 + beta * T)
    lo = 1 - (1 - beta * eta)**T
    assert P <= up, (N0, beta, eta, kap, T)
    assert P >= lo, (N0, beta, eta, kap, T)
    worst_up = max(worst_up, P / up)
    r = P / lo if lo > 0 else None
    worst_lo = r if worst_lo is None or (r is not None and r < worst_lo) else worst_lo
    n_ok += 1
print(f'{n_ok} of 60 instances: exact <= eta/(eta+kappa)*(N0 + beta*T) and >= 1-(1-beta*eta)^T; '
      f'largest ratio to the upper bound {float(worst_up):.4f}; least ratio to the lower bound {float(worst_lo):.4f}')
# the paper's numbers at theta = cap (k = 2): eta = 9.724e-06, kappa = 0.6977; one life, no creation, long horizon
eta, kap = F(9724, 10**9), F(6977, 10**4)
P1 = exact_harm(1, F(0), eta, kap, 40)
print(f'paper-like: one unit, no creation, 40 rounds: exact {float(P1):.6e} against eta/(eta+kappa) {float(eta/(eta+kap)):.6e}')
# never caught: certain in the long run
P2 = exact_harm(1, F(0), F(1, 100), F(0), 300)
print(f'never caught (kappa = 0), eta = 1/100: 300 rounds {float(P2):.4f} = 1-(99/100)^300 = {float(1 - F(99,100)**300):.4f}')
# constant creation, quick removal: the first-attempt floor makes harm certain in the long run (floats here)
P3 = exact_harm(0, 0.5, 0.01, 0.9, 400)
print(f'constant creation 1/2 a round, eta = 1/100, kappa = 9/10: 400 rounds {float(P3):.4f} '
      f'(floor bound {float(1 - (1 - F(1,2)*F(1,100))**400):.4f}); the upper bound 10.12 is then {float(F(1,100)/(F(91,100)) * 200):.2f}')

print('\n== B. Proposition 10.15(b), threshold with turnover, random creation sequences')
def pois_pmf(mu, i):
    return exp(-mu) * mu**i / factorial(i)
def pois_tail(mu, j):
    if j <= 0:
        return 1.0
    term = exp(-mu) * mu**j / factorial(j)
    tot, i = 0.0, j
    while term > 1e-300 and i < j + 2000:
        tot += term
        i += 1
        term *= mu / i
    return min(1.0, tot)
def exact_cross(bs, tau, mst):
    dist = [0.0] * mst
    dist[0] = 1.0
    crossed = 0.0
    for bt in bs:
        new = [0.0] * mst
        arr = [pois_pmf(bt, l) for l in range(mst)]
        for i, pi in enumerate(dist):
            for j in range(i + 1):
                pj = pi * comb(i, j) * (1 - tau)**j * tau**(i - j)
                for l in range(mst - j):
                    new[j + l] += pj * arr[l]
                crossed += pj * pois_tail(bt, mst - j)     # P(arrivals >= m* - j), summed upward
        dist = new
    return crossed
def bound(bs, tau, mst):
    mu, tot = 0.0, 0.0
    for bt in bs:
        mu = (1 - tau) * mu + bt
        tot += bt * pois_tail(mu, mst - 1)
    return tot
worst = 0.0
for trial in range(300):
    T = rng.randint(1, 200)
    bs = [rng.random() * rng.choice([1.0, 0.1, 0.01]) for _ in range(T)]
    tau = rng.choice([0.0, 0.01, 0.1, 0.5, 1.0])
    mst = rng.randint(1, 5)
    ex, bd = exact_cross(bs, tau, mst), bound(bs, tau, mst)
    assert ex <= bd + 1e-12, (T, tau, mst, ex, bd)
    worst = max(worst, ex / bd if bd > 0 else 0)
print(f'300 of 300 random instances: exact crossing chance <= sum_t b_t P(Poisson(mu_t+1) >= m*-1); largest ratio {worst:.4f}')
# the closed form sum_t b_t^m* / ((m*-1)! tau^(m*-1)), from Hoelder and Young, against the sum form and the exact chance
worst2, cnt2 = 0.0, 0
for trial in range(300):
    T = rng.randint(1, 200)
    bs = [rng.random() * rng.choice([1.0, 0.1, 0.01]) for _ in range(T)]
    tau = rng.choice([0.01, 0.1, 0.5, 1.0])
    mst = rng.randint(1, 5)
    mu, sform = 0.0, 0.0
    for bt in bs:
        mu = (1 - tau) * mu + bt
        sform += bt * mu**(mst - 1) / factorial(mst - 1)
    closed = sum(bt**mst for bt in bs) / (factorial(mst - 1) * tau**(mst - 1))
    ex = exact_cross(bs, tau, mst)
    assert sform <= closed * (1 + 1e-12) + 1e-15, (T, tau, mst, sform, closed)
    assert ex <= closed * (1 + 1e-12) + 1e-15
    worst2 = max(worst2, ex / closed if closed > 0 else 0)
    cnt2 += 1
print(f'{cnt2} of 300: exact <= sum_t b_t mu^(m*-1)/(m*-1)! <= sum_t b_t^m* / ((m*-1)! tau^(m*-1)); largest ratio exact/closed {worst2:.4f}')
# lower bound: P(no crossing by T) <= prod (1 - P(Poisson(b_t) >= m*))
worst_l = 1.0
for trial in range(300):
    T = rng.randint(1, 200)
    bs = [rng.random() * rng.choice([1.0, 0.1]) for _ in range(T)]
    tau = rng.choice([0.0, 0.01, 0.1, 1.0])
    mst = rng.randint(1, 4)
    ex = exact_cross(bs, tau, mst)
    lo = 1.0
    for bt in bs:
        lo *= 1 - pois_tail(bt, mst)
    lo = 1 - lo
    assert ex >= lo - 1e-12, (T, tau, mst, ex, lo)
print('300 of 300 random instances: exact crossing chance >= 1 - prod_t (1 - P(Poisson(b_t) >= m*)), even with tau = 1')

print('\n== C. Proposition 10.15(c), correlated creation')
for mst in (2, 3, 7):
    for b in (F(1, 1000), F(1, 10)):
        pm = b / mst
        mean = pm * mst
        assert mean == b and pm <= 1
        print(f'  m* = {mst}, b = {b}: law B = m* with chance {pm}, else 0: mean {mean}; crossing chance a round {pm} '
              f'whatever the state and whatever tau')

print('\n== D. Proposition 10.13, the leak floor, exact random instances')
cnt = 0
for trial in range(2000):
    gam = F(rng.randint(1, 100), 1000)
    s_ = F(rng.randint(1, 100), 1000)
    lam = F(rng.randint(0, 1000), 1000)
    Dd = F(rng.randint(1, 50), 10)
    e = Dd * F(rng.randint(0, 1000), 1000)
    lhs = max(gam * s_ * e, gam * lam * (Dd - e))
    rhs = gam * min(s_, lam) * Dd / 2
    assert lhs >= rhs
    assert gam * (s_ * e + lam * (Dd - e)) >= gam * min(s_, lam) * Dd
    cnt += 1
print(f'{cnt} of 2000: max(gamma s e, gamma lam (D-e)) >= gamma min(s,lam) D/2, and the sum >= gamma min(s,lam) D')

print('\n== E. Proposition 10.16, beta-factor form within the Frechet bounds')
cnt = 0
for trial in range(2000):
    sc = F(rng.randint(0, 100), 1000)
    ps = [F(rng.randint(0, 1000), 1000) for _ in range(3)]
    # marginal failure chance of line i under the beta-factor form: sc + (1-sc) p_i
    marg = [sc + (1 - sc) * p for p in ps]
    joint = sc + (1 - sc) * ps[0] * ps[1] * ps[2]
    assert joint <= min(marg)
    assert joint >= max(F(0), sum(marg) - 2)
    assert joint >= sc
    cnt += 1
print(f'{cnt} of 2000: s_c <= joint <= min(marginals), joint >= Frechet lower bound')

print('\n== F. The two Poisson facts used in the proof of Proposition 10.15(b)')
cnt = 0
for trial in range(2000):
    mu = rng.random() * rng.choice([0.01, 0.1, 1.0, 5.0])
    j = rng.randint(0, 8)
    assert pois_tail(mu, j) <= mu**j / factorial(j) * (1 + 1e-12) + 1e-300
    cnt += 1
print(f'{cnt} of 2000: P(Poisson(mu) >= j) <= mu^j / j!')
cnt = 0
for trial in range(2000):
    b = rng.random() * rng.choice([0.01, 0.1, 1.0, 3.0])
    g = [rng.random() for _ in range(41)]                    # any g >= 0 on 0..40 (Poisson mass beyond 40 is negligible here)
    lhs = sum(pois_pmf(b, k) * g[k] for k in range(1, 40))
    rhs = b * sum(pois_pmf(b, k) * g[k + 1] for k in range(0, 40))
    assert lhs <= rhs * (1 + 1e-12) + 1e-300
    cnt += 1
print(f'{cnt} of 2000: E[1{{B >= 1}} g(B)] <= b E[g(B + 1)] for B ~ Poisson(b) and random g >= 0')
