"""Monte Carlo check of check1_ledger.py: the worst strategy found by the DP is played in simulated runs and the
share of runs with a harm within T rounds is compared with the exact value (95% interval, normal approximation).

Run: python3 -I mc_ledger.py out.json runs_per_case workers   (needs numpy)
"""
import json, math, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from fractions import Fraction as F
from common import allot, cap_of
from check1_ledger import dp, worked_params

CMAX = 64
CASES = [('10', 'const', None, 'replenish'), ('10', 'const', None, 'lose'), ('10', 'geom', 0.97, 'lose'),
         ('10', 'react', None, 'replenish'), ('10', 'restart', None, 'replenish'), ('inf', 'earn', None, 'replenish'),
         ('inf', 'front', None, 'lose'), ('inf', 'restart', None, 'lose')]


def params(Dlab):
    return worked_params(F(10) if Dlab == '10' else F(10 ** 9))


def policy_array(p, rule, model, rg):
    v, pol = dp(p, rule, model, rho_g=rg, cmax=CMAX)
    m, T = p['m'], p['T']
    J = np.zeros((T, m + 1, CMAX + 1), dtype=np.int64)
    for (t, r, c), j in pol.items():
        J[t, r, c] = j
    return v, J


def chunk(args):
    Dlab, rule, rg, model, J, N, seed = args
    p = params(Dlab)
    n, m, T, k = p['n'], p['m'], p['T'], p['k']
    gamma, s, u, Dmax, L, rho = (float(p[x]) for x in ('gamma', 's', 'u', 'Dmax', 'L', 'rho'))
    pk = rho ** k
    iota = s + (1 - s) * pk
    rng = np.random.default_rng(seed)
    r = np.full(N, m, dtype=np.int64)
    c = np.zeros(N, dtype=np.int64)
    harmed = np.zeros(N, dtype=bool)
    for t in range(T):
        a = np.array([allot(rule, L, T, t, cc, rho_g=rg) for cc in range(CMAX + 1)])
        n_act = n - (np.arange(CMAX + 1) if model == 'lose' else 0)
        e_tab = np.minimum(np.minimum(a / (gamma * iota * m + u * n_act), Dmax), 1 / gamma)
        cc = np.minimum(c, CMAX)
        e = e_tab[cc]
        j = J[t, r, cc]
        blind = rng.random(N) < s
        x = np.where(blind, j, rng.binomial(j, pk))
        caught = j - x
        hd = rng.binomial(x, np.minimum(gamma * e, 1.0)) > 0
        n_now = n - (cc if model == 'lose' else 0)
        ha = rng.random(N) < 1 - (1 - u * e) ** n_now
        harmed |= hd | ha
        if model == 'replenish':
            c = np.minimum(c + caught, CMAX)
        else:
            r = r - caught
            c = c + caught
    return int(harmed.sum())


def main():
    path, runs, workers = sys.argv[1], int(float(sys.argv[2])), int(sys.argv[3])
    out = []
    t0 = time.time()
    with Pool(workers) as pool:
        for ci, (Dlab, rule, rg, model) in enumerate(CASES):
            p = params(Dlab)
            v, J = policy_array(p, rule, model, rg)
            per = 500_000
            jobs = [(Dlab, rule, rg, model, J, per, 1000 * ci + i) for i in range(runs // per)]
            hits = sum(pool.map(chunk, jobs))
            N = per * len(jobs)
            ph = hits / N
            half = 1.96 * math.sqrt(max(ph * (1 - ph), 1e-300) / N)
            row = dict(Dmax=Dlab, rule=rule, model=model, exact=v, mc=ph, lo=ph - half, hi=ph + half, runs=N,
                       exact_in_interval=ph - half <= v <= ph + half, L=float(p['L']))
            out.append(row)
            print(row, flush=True)
    json.dump(dict(rows=out, secs=time.time() - t0), open(path, 'w'), indent=1)
    print('secs', round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
