"""Worked examples of risk aversion (Section 10, "Risk aversion" and Proposition 10.7; Section 7, Proposition 7.12).
Run: python3 -I examples/risk.py
Exact fractions. Inputs are Section 10's round and Section 7's removal example (examples/removal.py): n = 100, m = 6,
gamma = 1/1000, s = 1/100, rho_A = 77/500; 90 parties at u = 1e-7 and 10 at 1e-5, demand 1 each; panels of 12 judges
finding at 10 or more, q_J = 1/4, s_J = 1e-4, pi_J = 423/500; f = 1/100 (an honest authorizer refuses an honest
request). Numbers are examples, not recommendations."""
from fractions import Fraction as F
from math import comb
import itertools
import random


def f(x, k=4):
    return f'{float(x):.{k}g}'


def topm(v, m):
    return sum(sorted(v, reverse=True)[:m])


# ------------------------------------------------------------------ inputs
gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
iota = {k: s + (1 - s) * rho ** k for k in (1, 2, 3, 4)}
n, m = 100, 6
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
D = [F(1)] * n

print('== 1. Escape chance through k authorizers, iota_k = s + (1 - s) rho_A^k')
for k in (1, 2, 3, 4):
    print(f' k = {k}: iota = {f(iota[k])}')


# ------------------------------------------------------------------ Proposition 10.7
def H(e, lam, uo, ib, g=gamma, mm=m, uu=u, DD=D):
    """Worst-case total hazard: the adversary holds the mm parties where its harm is largest; its unit p harms with
    g*(ib*e_p + lam_p*(D_p - e_p)) (inside escape plus refused work run elsewhere unchecked); every party adds its own
    u_p*e_p + lam_p*uo_p*(D_p - e_p)."""
    adv = topm([g * (ib * ep + lp * (dp - ep)) for ep, lp, dp in zip(e, lam, DD)], mm)
    own = sum(up * ep + lp * uop * (dp - ep) for up, ep, lp, uop, dp in zip(uu, e, lam, uo, DD))
    return adv + own


def least(lam, uo, ib, g=gamma, mm=m, uu=u, DD=D):
    """Least worst-case total hazard, exactly. Top_m(v) = min over theta of m*theta + sum (v_p - theta)^+, so the
    problem separates by party for each theta; each party's part is convex and piecewise linear in e_p, least at
    0, D_p or the point where its adversarial harm equals theta; the outer function of theta is convex and piecewise
    linear with breakpoints among the values g*lam_p*D_p and g*ib*D_p (and 0), so trying those is exact."""
    def part(p, th):
        a0 = g * lam[p] * DD[p]                      # adversarial harm at e_p = 0
        sl = g * (ib - lam[p])                       # its slope in e_p
        own = uu[p] - lam[p] * uo[p]                 # slope of the party's own part
        cands = {F(0), DD[p]}
        if sl != 0:
            x = (th - a0) / sl
            if 0 < x < DD[p]:
                cands.add(x)
        best = None
        for x in cands:
            v = max(a0 + sl * x - th, 0) + own * x
            if best is None or v < best[0]:
                best = (v, x)
        return best
    ths = {F(0)} | {g * lam[p] * DD[p] for p in range(len(DD))} | {g * ib * DD[p] for p in range(len(DD))}
    best = None
    for th in sorted(ths):
        tot = mm * th + sum(part(p, th)[0] for p in range(len(DD))) + sum(lam[p] * uo[p] * DD[p] for p in range(len(DD)))
        if best is None or tot < best[0]:
            best = (tot, th, [part(p, th)[1] for p in range(len(DD))])
    tot, th, e = best
    return H(e, lam, uo, ib, g, mm, uu, DD), e


print('\n== 2. Proposition 10.7 on Section 10\'s round (k = 2), refused work run elsewhere with chance lam')
ib = iota[2]
uo = list(u)                                          # elsewhere, the same own hazard (Delta = 0)
serve_all, refuse_all = D, [F(0)] * n
print(f' worst-case total, serve all: {f(H(serve_all, [F(0)] * n, uo, ib))} at lam = 0')
for lam0 in (F(0), F(1, 100), F(3, 100), ib, F(4, 100), F(5, 100), F(6, 100), F(1, 10), F(1, 2), F(1)):
    lam = [lam0] * n
    v, e = least(lam, uo, ib)
    full = sum(1 for ep, dp in zip(e, D) if ep == dp)
    none = sum(1 for ep in e if ep == 0)
    print(f' lam = {f(lam0)}: least {f(v)} (serve all {f(H(serve_all, lam, uo, ib))}, refuse all '
          f'{f(H(refuse_all, lam, uo, ib))}); served in full {full}, refused {none}, served {f(sum(e))}')
num = m * gamma * ib + sum(u)
den = m * gamma + sum(u)
print(f' serving all beats refusing all exactly when m*gamma*(lam - iota) > (1 - lam)*U, i.e. lam > {f(num / den)}'
      f' (iota = {f(ib)})')
print(f' with k = 3 (iota = {f(iota[3])}) that switch is at lam > '
      f'{f((m * gamma * iota[3] + sum(u)) / (m * gamma + sum(u)))}')

print('\n== 3. Exactness of the least-hazard computation (exhaustive search on small cases)')
rng = random.Random(20261204)
grid = [F(i, 4) for i in range(0, 9)]
worst = F(0)
for trial in range(300):
    k = rng.randint(2, 4)
    mm = rng.randint(1, k)
    gg = F(rng.randint(1, 10), 10)
    ibb = F(rng.randint(0, 10), 10)
    uu = [F(rng.randint(0, 10), 10) for _ in range(k)]
    uoo = [F(rng.randint(0, 10), 10) for _ in range(k)]
    ll = [F(rng.randint(0, 10), 10) for _ in range(k)]
    DD = [F(rng.randint(1, 8), 4) for _ in range(k)]
    v, e = least(ll, uoo, ibb, gg, mm, uu, DD)
    assert all(0 <= ep <= dp for ep, dp in zip(e, DD))
    b = min(H(list(x), ll, uoo, ibb, gg, mm, uu, DD)
            for x in itertools.product(*[[g_ for g_ in grid if g_ <= d] for d in DD]))
    assert v <= b, (trial, v, b)
    worst = max(worst, v - b)
print(f' 300 cases: never worse than the best allocation on a grid of quarters (largest excess {worst})')

print('\n== 4. Proposition 10.7 (i)-(ii): the two corners')
for lam0 in (F(1, 50), F(1, 2)):
    lam = [lam0] * n
    for trial in range(200):
        e = [F(rng.randint(0, 4), 4) for _ in range(n)]
        if lam0 <= ib:
            assert H(refuse_all, lam, uo, ib) <= H(e, lam, uo, ib)
        uo_big = [up / lam0 for up in u]               # lam * uo >= u, as (i) needs
        if lam0 >= ib:
            assert H(serve_all, lam, uo_big, ib) <= H(e, lam, uo_big, ib)
print(' refusing all is least when lam <= iota and lam*uo <= u; serving all when lam >= iota and lam*uo >= u '
      '(200 random allocations each)')

# ------------------------------------------------------------------ Proposition 7.12
print('\n== 5. Proposition 7.12: the wrongful-finding budget that keeps an honest party through the horizon')
qJ, sJ, piJ = F(1, 4), F(1, 10**4), F(423, 500)
fref = F(1, 100)


def tail(k, p, t):
    return sum(comb(k, i) * p**i * (1 - p)**(k - i) for i in range(t, k + 1))


w = sJ + (1 - sJ) * tail(12, qJ, 10)
g = (1 - sJ) * tail(12, piJ, 10)
print(f' panel of 12 finding at 10 or more: wrongful chance per trial w = {f(w)} ({f(w / sJ, 3)} s_J), power g = {f(g, 3)}')


def upper_quantile(T, p, beta):
    """Least N with P(Binomial(T, p) > N) <= beta, exactly."""
    cdf, N = F(0), 0
    while True:
        cdf += comb(T, N) * p**N * (1 - p)**(T - N)
        if 1 - cdf <= beta:
            return N
        N += 1


for k in (2, 3):
    psi = 1 - (1 - fref) ** k
    for name, piH in (('every refusal referred', F(1)), ('referral by evidence', F(1, 100))):
        for T in (100, 1000, 10000):
            p = psi * piH
            row = []
            for beta in (F(1, 1000), F(1, 10**6)):
                N = upper_quantile(T, p, beta)
                row.append(f'beta = {f(beta)}: J = {N}, eps_W* = w J = {f(w * N, 3)}')
            print(f' k = {k}, {name}, T = {T}: mean referrals {f(T * p, 3)}; ' + '; '.join(row))
print(' (the example of Section 7 sets eps_W = 1/100 with J = 50 trials: a window of 2,513 rounds at k = 2 when every'
      ' refusal is referred)')
