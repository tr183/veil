"""Check 3 (Proposition 7.1; Appendix B, "Authorizers"): the least number of authorizers.

(a) Exact: for rational s, q, d and targets iota*, the least k with s + (1 - s) rho^k <= iota* (found by exact
    fractions) equals ceil(log((iota* - s)/(1 - s)) / log rho) when iota* > s, and no k reaches iota* <= s.
(b) Monte Carlo: attempts drawn as in the model (blind rounds with chance s; else k authorizers, each adversarial with
    chance q, otherwise detecting with chance d) escape with chance s + (1 - s) rho^k; also with authorizers drawn
    without replacement from a finite pool with a share q adversarial (escape at most the formula), and with an
    adversary that steers its attempts to its own authorizers (a breach of the premise: the formula fails).
(c) Honest refusal 1 - (1 - f)^k <= k f, exact.

Run: python3 -I check3_authorizers.py out.json   (needs numpy)
"""
import json, math, sys, os, time, itertools
from fractions import Fraction as F
import numpy as np


def least_k_exact(s, rho, iota, kmax=200):
    for k in range(kmax + 1):
        if s + (1 - s) * rho ** k <= iota:
            return k
    return None


def least_k_formula(s, rho, iota):
    if iota <= s:
        return None
    c = (iota - s) / (1 - s)
    if c >= 1:
        return 0
    x = math.log(c) / math.log(rho)
    return max(0, math.ceil(x - 1e-12)), x


def main():
    path = sys.argv[1]
    t0 = time.time()
    out = {}
    # (a) exact sweep
    rows, mism, near = [], [], []
    S = [F(0), F(1, 1000), F(1, 100), F(5, 100), F(1, 10)]
    Q = [F(0), F(1, 100), F(6, 100), F(2, 10)]
    D = [F(5, 10), F(9, 10), F(99, 100)]
    I = [F(1, 10000), F(1, 1000), F(5, 1000), F(1, 100), F(15, 1000), F(2, 100), F(5, 100), F(1, 10), F(3, 10)]
    for s, q, d, iota in itertools.product(S, Q, D, I):
        rho = q + (1 - q) * (1 - d)
        ke = least_k_exact(s, rho, iota)
        if iota <= s:
            ok = ke is None
            rows.append(ok)
            if not ok:
                mism.append(dict(s=str(s), q=str(q), d=str(d), iota=str(iota), exact=ke, formula=None))
            continue
        kf, x = least_k_formula(s, rho, iota)
        ok = ke == kf
        rows.append(ok)
        if abs(x - round(x)) < 1e-9:
            near.append(dict(s=str(s), rho=str(rho), iota=str(iota), x=x, exact=ke, formula=kf))
        if not ok:
            mism.append(dict(s=str(s), q=str(q), d=str(d), iota=str(iota), exact=ke, formula=kf, x=x))
    out['exact'] = dict(cases=len(rows), agree=sum(rows), mismatches=mism, near_integer_cases=near)
    print('exact least k:', len(rows), 'cases,', sum(rows), 'agree;', len(near), 'near-integer', flush=True)
    # (b) Monte Carlo of the escape chance
    rng = np.random.default_rng(20261204)
    mc = []
    N = 4_000_000
    for s, q, d, k in itertools.product((0.0, 0.01, 0.05), (0.0, 0.06, 0.2), (0.9,), (1, 3, 5)):
        rho = q + (1 - q) * (1 - d)
        formula = s + (1 - s) * rho ** k
        blind = rng.random(N) < s
        adv = rng.random((N, k)) < q
        miss = rng.random((N, k)) < 1 - d
        passed = (adv | miss).all(axis=1)
        esc = (blind | passed).mean()
        half = 1.96 * math.sqrt(max(esc * (1 - esc), 1e-300) / N)
        # finite pool without replacement: 50 authorizers, round(q*50) adversarial
        P = 50
        na = int(round(q * P))
        pool_adv = np.zeros(P, dtype=bool)
        pool_adv[:na] = True
        idx = np.argsort(rng.random((N // 4, P)), axis=1)[:, :k]
        adv2 = pool_adv[idx]
        miss2 = rng.random((N // 4, k)) < 1 - d
        blind2 = rng.random(N // 4) < s
        esc2 = (blind2 | (adv2 | miss2).all(axis=1)).mean()
        formula2 = s + (1 - s) * (na / P + (1 - na / P) * (1 - d)) ** k
        half2 = 1.96 * math.sqrt(max(esc2 * (1 - esc2), 1e-300) / (N // 4))
        # steering: the adversary routes its attempt to its own authorizers whenever it holds at least one seat in the
        # pool of size 50 and k <= its seats (a breach of independent draws)
        steer = s + (1 - s) * (1.0 if na >= k else formula2)
        mc.append(dict(s=s, q=q, d=d, k=k, formula=formula, mc=esc, lo=esc - half, hi=esc + half,
                       in_interval=esc - half <= formula <= esc + half, pool_formula=formula2, pool_mc=esc2,
                       pool_hi=esc2 + half2, pool_within=esc2 - half2 <= formula2, steered=steer))
    out['mc'] = mc
    print('mc escape: in interval', sum(r['in_interval'] for r in mc), 'of', len(mc),
          '; pool within formula', sum(r['pool_within'] for r in mc), flush=True)
    # (c) honest refusal
    bad = []
    for f in [F(i, 1000) for i in range(0, 1001, 7)]:
        for k in range(0, 60):
            if 1 - (1 - f) ** k > k * f:
                bad.append((str(f), k))
    out['refusal'] = dict(checked=len(range(0, 1001, 7)) * 60, violations=bad)
    print('refusal violations', len(bad))
    out['secs'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print('secs', round(out['secs'], 1))


if __name__ == '__main__':
    main()
