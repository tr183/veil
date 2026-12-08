"""Check 1 (the ledger, Section 5; Section S1, "The ledger") and check 2 (restarting the allowance), by exact computation.

For every allotment rule and two adversary models, the worst adversary is found by dynamic programming over the
adversary's choices (how many of its parties attempt in each round, as a function of everything it knows), so the
value is the largest chance of a harm within T rounds that any adversary strategy (pure or mixed) achieves.

Model I ('replenish'): the adversary always holds m parties (a caught party is replaced at no cost).
Model II ('lose'): a caught party is removed and not replaced.
Allotment rules: const, geom, front, react meet the ledger on every path; restart and earn do not.

Run: python3 -I check1_ledger.py [out.json]
"""
import json, math, sys, os, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from common import WORKED, rho_of, iota_of, cap_of, allot, binom_pmf

CMAX = 64   # detections counted up to here; beyond it the 'react' allotment is below 2^-64 of a round's share and
            # the 'earn' allotment has long reached the demand or 1/gamma, so states beyond are merged (checked below)


def dp(p, rule, model, exact=False, rho_g=None, cmax=CMAX):
    """Worst-case chance of a harm within T rounds, and the worst strategy (attempts per state)."""
    num = F if exact else float
    n, m, T, k = p['n'], p['m'], p['T'], p['k']
    gamma, s, u, Dmax = (num(p[x]) for x in ('gamma', 's', 'u', 'Dmax'))
    L = num(p['L'])
    rho = num(p['rho'])
    pk = rho ** k
    iota = s + (1 - s) * pk
    if model == 'replenish':
        states = [(m, c) for c in range(cmax + 1)]
    else:
        states = [(r, m - r) for r in range(m + 1)]
    V = {st: num(0) for st in states}
    pol = {}
    for t in reversed(range(T)):
        Vn = {}
        for (r, c) in states:
            a = allot(rule, L, T, t, c, rho_g=num(rho_g) if rho_g is not None else None)
            n_act = n - (c if model == 'lose' else 0)
            U = u * n_act
            e = cap_of(a, gamma, iota, m, U, Dmax)
            no_acc = (1 - u * e) ** n_act
            best, bj = None, None
            for j in range(r + 1):
                # blind round: all j escape, none caught
                cont = s * (1 - gamma * e) ** j * (1 - V[(r, c)])
                for x in range(j + 1):          # non-blind: x escape, j - x caught
                    pr = (1 - s) * math.comb(j, x) * pk ** x * (1 - pk) ** (j - x)
                    caught = j - x
                    if model == 'replenish':
                        nxt = (m, min(c + caught, cmax))
                    else:
                        nxt = (r - caught, c + caught)
                    cont += pr * (1 - gamma * e) ** x * (1 - V[nxt])
                val = 1 - no_acc * cont
                if best is None or val > best:
                    best, bj = val, j
            Vn[(r, c)] = best
            pol[(t, r, c)] = bj
        V = Vn
    start = (m, 0)
    return V[start], pol


def path_allotments(p, rule, rho_g=None):
    """Largest sum of allotments along any path (detections 0, 1, ..., per round), as a check of the ledger."""
    T, L = p['T'], p['L']
    if rule in ('const', 'geom', 'front', 'restart'):
        return sum(allot(rule, L, T, t, 0, rho_g) for t in range(T))
    if rule == 'react':
        return sum(allot(rule, L, T, t, 0) for t in range(T))      # no detection is the largest path
    if rule == 'earn':
        return sum(allot(rule, L, T, t, min(t * p['m'], CMAX)) for t in range(T))


def describe(pol, T, m, model):
    """A short description of the worst strategy from the start state along the no-detection path."""
    if model == 'replenish':
        seq = [pol[(t, m, 0)] for t in range(T)]
    else:
        seq = [pol[(t, m, 0)] for t in range(T)]
    runs = []
    for v, g in itertools.groupby(seq):
        runs.append(f"{v}x{len(list(g))}")
    return ' '.join(runs)


def worked_params(Dmax):
    w = dict(WORKED)
    L = w['eps'] - w['delta']
    return dict(n=w['n'], m=w['m'], T=w['T'], k=w['k'], gamma=w['gamma'], s=w['s'], u=w['u'], Dmax=Dmax, L=L,
                rho=rho_of(w['q'], w['d']))


def main():
    out = {'worked': [], 'sweep': None, 'exact_vs_float': [], 'cmax_check': []}
    t0 = time.time()
    INF = F(10 ** 9)
    rules = [('const', None), ('geom', F(97, 100)), ('front', None), ('react', None), ('restart', None),
             ('earn', None)]
    for Dlab, Dmax in (('1', F(1)), ('10', F(10)), ('inf', INF)):
        p = worked_params(Dmax)
        for rule, rg in rules:
            for model in ('replenish', 'lose'):
                v, pol = dp(p, rule, model, rho_g=rg)
                out['worked'].append(dict(Dmax=Dlab, rule=rule, rho_g=str(rg) if rg else None, model=model,
                                          worst=v, L=float(p['L']), ratio=v / float(p['L']),
                                          max_path_allotment=float(path_allotments(p, rule, rg)),
                                          within_L=v <= float(p['L']),
                                          strategy=describe(pol, p['T'], p['m'], model)))
                print(Dlab, rule, model, f"{v:.6g}", f"ratio {v / float(p['L']):.4f}", out['worked'][-1]['strategy'][:60],
                      flush=True)
    # exact (fractions) against float for a short horizon
    for rule, rg in (('const', None), ('geom', F(97, 100)), ('react', None), ('earn', None)):
        p = worked_params(F(10))
        p['T'] = 12
        for model in ('replenish', 'lose'):
            ve, _ = dp(p, rule, model, exact=True, rho_g=rg, cmax=12 * p['m'])
            vf, _ = dp(p, rule, model, exact=False, rho_g=rg, cmax=12 * p['m'])
            out['exact_vs_float'].append(dict(rule=rule, model=model, T=12, exact=str(ve)[:80] + '...',
                                              exact_float=float(ve), float=vf, absdiff=abs(float(ve) - vf),
                                              L=str(p['L']), within_L=ve <= p['L']))
    # the merge of detection counts beyond CMAX changes nothing
    for rule in ('react', 'earn'):
        p = worked_params(F(10))
        a, _ = dp(p, rule, 'replenish', cmax=64)
        b, _ = dp(p, rule, 'replenish', cmax=200)
        out['cmax_check'].append(dict(rule=rule, cmax64=a, cmax200=b, diff=abs(a - b)))
    # exact restart examples
    out['restart_exact'] = dict(two_rounds_tenth=str(1 - (1 - F(1, 10)) ** 2),
                                general=[dict(a=str(a), T=T, value=float(1 - (1 - a) ** T))
                                         for a in (F(1, 10), F(9, 1000), F(9, 100000)) for T in (2, 10, 100, 1000)])
    out['secs'] = time.time() - t0
    path = sys.argv[1] if len(sys.argv) > 1 else 'check1.json'
    json.dump(out, open(path, 'w'), indent=1, default=str)
    print('wrote', path, 'secs', round(out['secs'], 1))


if __name__ == '__main__':
    main()
