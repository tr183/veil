"""Check 1, sweep: the worst adversary against every allotment rule over a grid of parameters (floats; exact DP as in
check1_ledger.py), plus a 'seer' adversary that learns whether the round is blind before it chooses (a breach of the
premise that blind rounds are unforeseeable), in the 'lose' model where foresight matters.

Run: python3 -I check1_sweep.py out.json [workers]
"""
import json, math, sys, os, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
from common import allot, cap_of
from check1_ledger import dp

CMAX = 64


def dp_seer(p, rule, rho_g=None):
    """'lose' model; the adversary chooses after seeing whether the round is blind."""
    n, m, T, k = p['n'], p['m'], p['T'], p['k']
    gamma, s, u, Dmax, L, rho = (float(p[x]) for x in ('gamma', 's', 'u', 'Dmax', 'L', 'rho'))
    pk = rho ** k
    iota = s + (1 - s) * pk
    V = {r: 0.0 for r in range(m + 1)}
    for t in reversed(range(T)):
        Vn = {}
        for r in range(m + 1):
            c = m - r
            a = allot(rule, L, T, t, c, rho_g=rho_g)
            n_act = n - c
            e = cap_of(a, gamma, iota, m, u * n_act, Dmax)
            no_acc = (1 - u * e) ** n_act
            blind = max(1 - no_acc * (1 - gamma * e) ** j * (1 - V[r]) for j in range(r + 1))
            nonb = None
            for j in range(r + 1):
                cont = 0.0
                for x in range(j + 1):
                    pr = math.comb(j, x) * pk ** x * (1 - pk) ** (j - x)
                    cont += pr * (1 - gamma * e) ** x * (1 - V[r - (j - x)])
                v = 1 - no_acc * cont
                nonb = v if nonb is None or v > nonb else nonb
            Vn[r] = s * blind + (1 - s) * nonb
        V = Vn
    return V[m]


def one(args):
    p, rule, rg = args
    out = dict(p={k: float(v) for k, v in p.items()}, rule=rule, rho_g=rg)
    for model in ('replenish', 'lose'):
        cm = CMAX if rule in ('react', 'earn') else 0     # other rules do not look at detections
        v, _ = dp(p, rule, model, rho_g=rg, cmax=cm)
        out[model] = v
    out['lose_seer'] = dp_seer(p, rule, rho_g=rg)
    return out


def main():
    path = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    grid = []
    for m, s, rho, k, gamma, T, u, L, Dmax in itertools.product(
            (1, 3, 6, 12), (0.0, 0.001, 0.01, 0.05), (0.05, 0.154, 0.5), (1, 3, 5), (1e-3, 1e-2),
            (10, 100), (0.0, 1e-6), (0.009, 0.1), (1.0, 10.0, 1e9)):
        p = dict(n=100, m=m, s=s, rho=rho, k=k, gamma=gamma, T=T, u=u, L=L, Dmax=Dmax)
        for rule, rg in (('const', None), ('geom', 0.97), ('front', None), ('react', None), ('restart', None),
                         ('earn', None)):
            grid.append((p, rule, rg))
    t0 = time.time()
    with Pool(workers) as pool:
        res = pool.map(one, grid, chunksize=16)
    summ = {}
    for r in res:
        for model in ('replenish', 'lose', 'lose_seer'):
            key = (r['rule'], model)
            ratio = r[model] / r['p']['L']
            cur = summ.get(key)
            if cur is None or ratio > cur['max_ratio']:
                summ[key] = dict(max_ratio=ratio, at=r['p'], worst=r[model],
                                 n_cases=0 if cur is None else cur['n_cases'],
                                 n_over=0 if cur is None else cur['n_over'])
            summ[key]['n_cases'] += 1
            summ[key]['n_over'] += ratio > 1 + 1e-12
    table = [dict(rule=k[0], model=k[1], **v) for k, v in sorted(summ.items())]
    json.dump(dict(cases=len(grid), secs=time.time() - t0, summary=table, results=res), open(path, 'w'))
    for row in table:
        print(f"{row['rule']:8s} {row['model']:10s} cases {row['n_cases']:5d} over L {row['n_over']:5d} "
              f"max ratio {row['max_ratio']:.6f}")
    print('cases', len(grid), 'secs', round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
