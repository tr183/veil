"""Joint sensitivity and value of information (Section S10).
Run: python3 -I sensitivity.py [N]   (needs numpy and scipy; default N = 400000, the run that made sensitivity.out)

Premises are drawn independently and log-uniformly over a box around the worked values (on the odds scale for chances):
the box "x3" is x/3 .. 3x and "x10" is x/10 .. 10x. These boxes are conventions of this script, not beliefs about the
world; they show which premises can move a decision, not how likely that is.

A. For each conditional branch of decisions.py, the share of the box on which it differs from its worked value, and a
   first-order index for each premise: Var(E[flip | premise]) / Var(flip), by 20 quantile bins.
B. Expected value of perfect information (EVPI) for two decisions taken before deployment, each with the paper's own
   utility:
   (i)  the number of authorizers k fixed in advance, utility = the least served share min(theta/D, 1)(1 - f)^k with
        theta = a/(gamma iota_k m) (examples/worked.py);
   (ii) building removal, utility = the common level over T rounds, with removal the lower bound
        L/(T D_R + M c/kappa) of Proposition 10.5(2) (unlinked unit open, no room), without it L/(T D_0), each at most 1.
   Total EVPI = E[max_a U] - max_a E[U]; partial EVPI of premise x = E_x[max_a E[U | x]] - max_a E[U], by 40
   quantile bins (a slight overestimate from bin noise; the bin noise floor is reported by a premise that enters no
   utility, 'dummy').
"""
import sys
import numpy as np
from scipy.stats import binom

N = int(sys.argv[1]) if len(sys.argv) > 1 else 400_000
rng = np.random.default_rng(20261204)

WORK = dict(gamma=1e-3, s=0.01, q=0.06, miss=0.10, f=0.01, m=6.0, qJ=0.25, dJ=0.9, sJ=1e-4, piA=1.0, M=5.0, T=100.0,
            dummy=0.5)
PROB = {'s', 'q', 'miss', 'f', 'qJ', 'dJ', 'sJ', 'piA', 'dummy'}
a, D, n, epsW, Kmax, L = 9e-5, 1.0, 100, 0.01, 12, 9e-3
U10 = 90 * 1e-7 + 10 * 1e-5


def draw(box):
    out = {}
    for k, x0 in WORK.items():
        u = rng.uniform(-1, 1, N) * np.log(box)
        if k in PROB:
            if x0 >= 1:
                out[k] = np.exp(rng.uniform(np.log(1 / box), 0, N))
            else:
                o = x0 / (1 - x0) * np.exp(u)
                out[k] = o / (1 + o)
        else:
            out[k] = x0 * np.exp(u)
    out['m'] = np.maximum(1, np.round(out['m']))
    out['M'] = np.maximum(1, np.round(out['M']))
    out['T'] = np.maximum(1, np.round(out['T']))
    return out


def iota(p, k):
    rho = p['q'] + (1 - p['q']) * p['miss']
    return p['s'] + (1 - p['s']) * rho ** k


def power(p):
    """Best threshold panel of at most Kmax judges under even charges 2 sJ (decisions.py), vectorized."""
    J = np.floor(epsW / (2 * p['sJ']))
    w = np.where(J >= 1, epsW / np.maximum(J, 1), -1.0)
    piJ = (1 - p['q']) * p['dJ']
    best = np.zeros(N)
    for k in range(1, Kmax + 1):
        found = np.zeros(N, dtype=bool)
        for t in range(1, k + 1):
            wr = p['sJ'] + (1 - p['sJ']) * binom.sf(t - 1, k, p['qJ'])
            ok = (wr <= w) & ~found
            g = (1 - p['sJ']) * binom.sf(t - 1, k, piJ)
            best = np.where(ok & (g > best), g, best)
            found |= ok
    return best


def branches(p):
    i2, i3 = iota(p, 2), iota(p, 3)
    g = power(p)
    kap = (1 - i2) * p['piA'] * g
    c2 = p['gamma'] * i2
    J = np.floor(epsW / (2 * p['sJ']))
    psi = 1 - (1 - p['f']) ** 2
    target = a / (p['gamma'] * p['m'] * D)
    # least k for 15/1000 (K3)
    kl = np.full(N, -1)
    for k in range(30, -1, -1):
        kl = np.where(iota(p, k) <= 0.015, k, kl)
    kl = np.where(0.015 <= p['s'], -1, kl)
    return {
        'K3 least k for 15/1000 is 3': kl == 3,
        'B4 full service by authorizers': target > p['s'],
        'B1 removal beats ledger': p['M'] <= p['T'] * 5 * kap,
        'B2 removal-backed full service': L * kap / (c2 * (p['M'] - L)) >= 1,
        'B3 window >= 1e4 (evidence)': (J >= 1) & (J / (psi * 0.01) >= 1e4),
        'B5 deposit gives full service': a / (p['gamma'] * i3) / D >= 1,
    }, kap, c2


def first_order(flag, x, bins=20):
    v = flag.var()
    if v == 0:
        return 0.0
    idx, nb = binned(x, bins)
    means = np.bincount(idx, weights=flag, minlength=nb) / np.maximum(np.bincount(idx, minlength=nb), 1)
    w = np.bincount(idx, minlength=nb) / len(x)
    return float(np.sum(w * (means - flag.mean()) ** 2) / v)


def binned(x, bins):
    """Bin index per sample: by value when the premise takes few values (m, M, T are integers), else by quantiles."""
    u = np.unique(x)
    if len(u) <= bins:
        return np.searchsorted(u, x), len(u)
    qs = np.quantile(x, np.linspace(0, 1, bins + 1))
    return np.clip(np.searchsorted(qs, x, side='right') - 1, 0, bins - 1), bins


def partial_evpi(Umat, x, bins=40):
    """Umat: N x A utilities. E_x[max_a E[U|x]] - max_a E[U]."""
    base = Umat.mean(axis=0).max()
    idx, nb = binned(x, bins)
    tot = 0.0
    for b in range(nb):
        sel = idx == b
        if sel.any():
            tot += sel.mean() * Umat[sel].mean(axis=0).max()
    return tot - base


def main():
    names = [k for k in WORK]
    for box in (3.0, 10.0):
        p = draw(box)
        br, kap, c2 = branches(p)
        w = {k: dict(WORK) for k in [0]}[0]
        print(f'==== box x{box:g} (N = {N})')
        print('A. share of the box on which each branch differs from its worked value; first-order index per premise'
              ' (premises with index < 0.02 omitted)')
        for title, flag in br.items():
            worked_val = {'K3 least k for 15/1000 is 3': True}.get(title, True)
            flip = (flag != worked_val).astype(float)
            idxs = {nm: first_order(flip, p[nm]) for nm in names}
            top = ', '.join(f'{nm} {v:.2f}' for nm, v in sorted(idxs.items(), key=lambda t: -t[1]) if v >= 0.02)
            print(f'   {title:34s} flips on {flip.mean():6.1%}   {top}')
        # B(i): k fixed in advance
        ks = list(range(1, 7))
        Uk = np.stack([np.minimum(a / (p['gamma'] * iota(p, k) * p['m']) / D, 1) * (1 - p['f']) ** k for k in ks], axis=1)
        tot = Uk.max(axis=1).mean() - Uk.mean(axis=0).max()
        kbest = ks[int(np.argmax(Uk.mean(axis=0)))]
        print(f'B(i) k fixed in advance: best fixed k = {kbest}, expected least served share {Uk.mean(axis=0).max():.4f};'
              f' total EVPI {tot:.4f}')
        pe = {nm: partial_evpi(Uk, p[nm]) for nm in ('gamma', 's', 'q', 'miss', 'f', 'm', 'dummy')}
        print('      partial EVPI:', ', '.join(f'{nm} {v:.4f}' for nm, v in pe.items()))
        meas = ('s', 'q', 'miss', 'f')
        # the in-loop measurable group jointly: bins on the escape chance at the best fixed k plus f, approximated by
        # conditioning on iota_3 and f together (2-D bins 20 x 10)
        i3 = iota(p, 3)
        qa = np.quantile(i3, np.linspace(0, 1, 21)); qb = np.quantile(p['f'], np.linspace(0, 1, 11))
        ia = np.clip(np.searchsorted(qa, i3, side='right') - 1, 0, 19); ib = np.clip(np.searchsorted(qb, p['f'], side='right') - 1, 0, 9)
        cell = ia * 10 + ib
        totg = 0.0
        for c in range(200):
            sel = cell == c
            if sel.any():
                totg += sel.mean() * Uk[sel].mean(axis=0).max()
        print(f'      EVPI of the in-loop measurable group (s, q, miss, f via iota_3 and f): {totg - Uk.mean(axis=0).max():.4f}'
              f' of the total {tot:.4f}; the rest (gamma, m) is modeled')
        # B(ii): build removal
        DR = c2 * 1 + U10
        D0 = c2 * p['m'] + U10
        with np.errstate(divide='ignore'):
            lr = np.where(kap > 0, L / (p['T'] * DR + p['M'] * c2 / np.maximum(kap, 1e-300)), 0.0)
        ll = L / (p['T'] * D0)
        Ur = np.stack([np.minimum(ll, 1), np.minimum(lr, 1)], axis=1)
        totr = Ur.max(axis=1).mean() - Ur.mean(axis=0).max()
        print(f'B(ii) build removal: E[level] without {Ur[:, 0].mean():.4f}, with {Ur[:, 1].mean():.4f};'
              f' removal is worse on {np.mean(Ur[:, 1] < Ur[:, 0]):.2%} of the box; total EVPI {totr:.5f}')
        pr = {nm: partial_evpi(Ur, p[nm]) for nm in ('s', 'q', 'miss', 'qJ', 'dJ', 'sJ', 'piA', 'M', 'T', 'm', 'gamma', 'dummy')}
        print('      partial EVPI:', ', '.join(f'{nm} {v:.5f}' for nm, v in pr.items()))
        print()


if __name__ == '__main__':
    main()
