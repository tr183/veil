"""What the value-of-information ranking of examples/sensitivity.py establishes.

Run:  python3 -I sensitivity_bounds.py [N_cond] [N_rep] [replicates]
      (needs numpy and scipy, as examples/sensitivity.py does; defaults 100000, 400000, 20; fixed seeds)

It loads the project's own examples/sensitivity.py for the prior (`draw`), the escape chance (`iota`), the judges'
power (`power`) and the binned estimator (`partial_evpi`), so the utilities are the paper's, and extends that
script. Decision B(ii): build removal (utility U1) or not (U0), the common level over T rounds.

A. A bin example, exactly (fractions): the binned value is 0 and the value of the exact input is 1/2.
B. What a binned estimate is. For any input x and any bins, in the population
       E[max_a E[U_a | bin(x)]] - max_a E[U_a]  <=  E[max_a E[U_a | x]] - max_a E[U_a]  <=  E[max_a U_a] - max_a E[U_a]
   (conditional Jensen, twice): the binned value is a LOWER bound on the partial value of information, up to Monte
   Carlo noise, which biases it upward (a maximum of noisy means). So a binned estimate below 1e-5 is not an upper
   bound of 1e-5.
C. Monte Carlo error of the published numbers: independent replicates of the same computation, and other bin counts.
D. Bounds that do not depend on bins, for the inputs where the two utilities are monotone (checked draw by draw):
   U0 and U1 both fall as s, q or miss rises; U1 rises with dJ and piA and falls as qJ rises, and U0 ignores them;
   f enters neither. With u_a(x) = E[U_a | x] and the on-average best action a*, the partial value is
   E[(u_other(x) - u_a*(x))^+]. On a cell [lo, hi] of x, monotone u's are bracketed by their values at the ends.
   sJ is piecewise monotone: U1 falls as sJ rises while floor(epsW / (2 sJ)) is constant, and jumps where it changes.
"""
import importlib.util
import math
import os
import sys
from fractions import Fraction as F

import numpy as np

N_COND = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
N_REP = int(sys.argv[2]) if len(sys.argv) > 2 else 400_000
REPS = int(sys.argv[3]) if len(sys.argv) > 3 else 20
SENS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sensitivity.py')

_argv = sys.argv
sys.argv = ['sensitivity.py', str(N_COND)]
spec = importlib.util.spec_from_file_location('veil_sensitivity', SENS)
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
sys.argv = _argv


def utilities(p, g=None):
    """U0 (ledger alone) and U1 (with removal), as in sensitivity.py, part B(ii)."""
    i2 = S.iota(p, 2)
    if g is None:
        g = S.power(p)
    kap = (1 - i2) * p['piA'] * g
    c2 = p['gamma'] * i2
    DR = c2 * 1 + S.U10
    D0 = c2 * p['m'] + S.U10
    with np.errstate(divide='ignore'):
        lr = np.where(kap > 0, S.L / (p['T'] * DR + p['M'] * c2 / np.maximum(kap, 1e-300)), 0.0)
    ll = S.L / (p['T'] * D0)
    return np.minimum(ll, 1), np.minimum(lr, 1)


def set_n(n, seed):
    S.N = n
    S.rng = np.random.default_rng(seed)


def quantile(name, box, pr):
    """The prior's quantile function for the input `name` (the law of sensitivity.py's draw)."""
    x0 = S.WORK[name]
    if name in S.PROB:
        if x0 >= 1:
            return math.exp(math.log(1 / box) * (1 - pr))
        o = x0 / (1 - x0) * math.exp((2 * pr - 1) * math.log(box))
        return o / (1 + o)
    return x0 * math.exp((2 * pr - 1) * math.log(box))


def cdf(name, box, x):
    x0 = S.WORK[name]
    o0 = x0 / (1 - x0)
    o = x / (1 - x)
    return min(1.0, max(0.0, (math.log(o / o0) + math.log(box)) / (2 * math.log(box))))


# ---------------------------------------------------------------------------------------------------------------
print('== A. The bin example, exactly')


def bin_example(nbins, halves=40):
    """x uniform on [0, 1); installing is worth +1 on the first half of each of `halves` equal intervals and -1 on the
    second half; not installing is worth 0. Returns (value of the bin, value of the exact input), exact."""
    cuts = sorted({F(i, nbins) for i in range(nbins + 1)} | {F(i, 2 * halves) for i in range(2 * halves + 1)})
    binned = F(0)
    for b in range(nbins):
        lo, hi = F(b, nbins), F(b + 1, nbins)
        adv = F(0)
        for c0, c1 in zip(cuts, cuts[1:]):
            if c0 >= lo and c1 <= hi:
                sign = 1 if (int(c0 * 2 * halves) % 2 == 0) else -1
                adv += sign * (c1 - c0)
        binned += max(adv, F(0))                    # P(bin) * max(0, E[advantage | bin]) = max(0, integral)
    exact = F(1, 2)                                 # install exactly on the half where the advantage is +1
    return binned, exact


for nb in (40, 20, 10, 80, 79, 160):
    b, e = bin_example(nb)
    print(f'   {nb:>3} bins: value of knowing the bin = {b} = {float(b):.4f}; value of knowing the input = {e}')
b40, e40 = bin_example(40)
assert b40 == 0 and e40 == F(1, 2)
print('   With the 40 bins of the example the binned value is 0 and the exact value 1/2.')

# ---------------------------------------------------------------------------------------------------------------
print('\n== C. Monte Carlo error of the published estimates (box x3 and x10; N = %d; %d independent replicates)' % (N_REP, REPS))
names = ('s', 'q', 'miss', 'qJ', 'dJ', 'sJ', 'piA', 'M', 'T', 'm', 'gamma', 'dummy')
bins_list = (10, 20, 40, 80, 160, 320)
for box in (3.0, 10.0):
    tot, e0, e1, worse = [], [], [], []
    part = {(nm, b): [] for nm in names for b in bins_list}
    for rep in range(REPS):
        set_n(N_REP, 7_000_000 + 1000 * int(box) + rep)
        p = S.draw(box)
        U0, U1 = utilities(p)
        Ur = np.stack([U0, U1], axis=1)
        tot.append(Ur.max(axis=1).mean() - Ur.mean(axis=0).max())
        e0.append(U0.mean()); e1.append(U1.mean()); worse.append(np.mean(U1 < U0))
        for nm in names:
            for b in bins_list:
                part[(nm, b)].append(S.partial_evpi(Ur, p[nm], bins=b))
    sd = lambda v: float(np.std(v, ddof=1))
    print(f'  box x{box:g}: E[U0] = {np.mean(e0):.4f} (sd {sd(e0):.4f}), E[U1] = {np.mean(e1):.4f} (sd {sd(e1):.4f}),'
          f' removal worse on {np.mean(worse):.2%}; total EVPI {np.mean(tot):.5f} (sd of one run {sd(tot):.5f})')
    print('     binned partial EVPI, mean over replicates (sd of one run), by number of bins:')
    print('       input   ' + ''.join(f'{b:>22d}' for b in bins_list))
    for nm in names:
        print(f'       {nm:<7s} ' + ''.join(f'  {np.mean(part[(nm, b)]):>9.2e} ({sd(part[(nm, b)]):.1e})' for b in bins_list))
    print()

# ---------------------------------------------------------------------------------------------------------------
print('== D. Bounds without bins (N = %d common draws of the other inputs at every grid point)' % N_COND)


def hoeff(n, evals, alpha=1e-3, rng_width=2.0):
    """Simultaneous Hoeffding half-width for `evals` means of variables with range `rng_width`, total level alpha."""
    return rng_width * math.sqrt(math.log(2 * evals / alpha) / (2 * n))


for box in (3.0, 10.0):
    set_n(N_COND, 9_000_000 + int(box))
    p = S.draw(box)
    g_base = S.power(p)
    U0b, U1b = utilities(p, g_base)
    c0, c1 = float(U0b.mean()), float(U1b.mean())
    best = 1 if c1 >= c0 else 0
    tot = float(np.maximum(U0b, U1b).mean() - max(c0, c1))
    se_tot = float(np.std(np.maximum(U0b, U1b) - (U1b if best else U0b), ddof=1) / math.sqrt(N_COND))
    print(f'  box x{box:g}: E[U0] = {c0:.4f}, E[U1] = {c1:.4f}; best on average: {"build removal" if best else "do not build"};'
          f' total EVPI {tot:.5f} (standard error {se_tot:.5f})')
    n_evals = 0
    report = []

    def at(name, x, need_power):
        p2 = dict(p)
        p2[name] = np.full(N_COND, x)
        return utilities(p2, None if need_power else g_base)

    # --- s, miss, q: both utilities fall as the input rises
    for name, G, need_power in (('s', 200, False), ('miss', 200, False), ('q', 100, True)):
        xs = [quantile(name, box, j / G) for j in range(G + 1)]
        vals = [at(name, x, need_power) for x in xs]
        n_evals += G
        mono = all((vals[j + 1][0] <= vals[j][0] + 1e-12).all() and (vals[j + 1][1] <= vals[j][1] + 1e-12).all()
                   for j in range(G))
        # on the cell [x_j, x_{j+1}]: U_best - U_other >= U_best(x_{j+1}) - U_other(x_j), draw by draw
        lows = []
        for j in range(G):
            if best:
                diff = vals[j + 1][1] - vals[j][0]
            else:
                diff = vals[j + 1][0] - vals[j][1]
            lows.append((float(diff.mean()), float(diff.std(ddof=1) / math.sqrt(N_COND))))
        jmin = min(range(G), key=lambda j: lows[j][0])
        report.append((name, G, mono, lows[jmin][0], lows[jmin][1], 'both fall'))
    # --- dJ, piA: U1 rises with the input, U0 ignores it
    for name, need_power in (('dJ', True), ('piA', False)):
        x_lo, x_hi = quantile(name, box, 0.0), quantile(name, box, 1.0)
        G = 50
        xs = [quantile(name, box, j / G) for j in range(G + 1)]
        vals = [at(name, x, need_power) for x in xs]
        n_evals += G + 1
        mono = all((vals[j + 1][1] >= vals[j][1] - 1e-12).all() and np.array_equal(vals[j + 1][0], vals[j][0])
                   for j in range(G))
        if best:      # need u1 - u0 >= 0 everywhere: the least is at the lowest value
            diff = vals[0][1] - vals[0][0]
            report.append((name, G, mono, float(diff.mean()), float(diff.std(ddof=1) / math.sqrt(N_COND)), 'U1 rises'))
        else:         # need u0 - u1 >= 0 everywhere: the least is at the highest value; else bracket
            ups, los = [], []
            for j in range(G):
                ups.append(max(float((vals[j + 1][1] - vals[j + 1][0]).mean()), 0.0) / G)
                los.append(max(float((vals[j][1] - vals[j][0]).mean()), 0.0) / G)
            diff = vals[G][0] - vals[G][1]
            report.append((name, G, mono, float(diff.mean()), float(diff.std(ddof=1) / math.sqrt(N_COND)),
                           f'U1 rises; partial value in [{sum(los):.5f}, {sum(ups):.5f}]'))
    # --- qJ: U1 falls as qJ rises, U0 ignores it: bracket E[(u_other - u_best)^+]
    G = 1000
    xs = [quantile('qJ', box, j / G) for j in range(G + 1)]
    u1 = []
    mono = True
    prev = None
    for x in xs:
        _, U1x = at('qJ', x, True)
        if prev is not None and not (U1x <= prev + 1e-12).all():
            mono = False
        prev = U1x
        u1.append(float(U1x.mean()))
    n_evals += G + 1
    if best:   # value = E[(c0 - u1(qJ))^+]
        lo = sum(max(c0 - u1[j], 0.0) for j in range(G)) / G
        up = sum(max(c0 - u1[j + 1], 0.0) for j in range(G)) / G
    else:      # value = E[(u1(qJ) - c0)^+]
        lo = sum(max(u1[j + 1] - c0, 0.0) for j in range(G)) / G
        up = sum(max(u1[j] - c0, 0.0) for j in range(G)) / G
    cross = next((xs[j] for j in range(G + 1) if u1[j] < c0), None)
    qj_line = (f'    qJ ({G} cells; U1 falls draw by draw: {mono}): partial value of information in [{lo:.5f}, {up:.5f}];'
               f' u1 crosses u0 near qJ = {cross if cross is None else round(cross, 4)}')
    # --- sJ: U1 falls as sJ rises on each interval where J = floor(epsW / (2 sJ)) is constant
    s_lo, s_hi = quantile('sJ', box, 0.0), quantile('sJ', box, 1.0)
    J_hi = int(math.floor(S.epsW / (2 * s_lo)))
    J_lo = int(math.floor(S.epsW / (2 * s_hi)))
    worst = None
    lo_sum = up_sum = 0.0
    for J in range(J_lo, J_hi + 1):
        left = max(S.epsW / (2 * (J + 1)) * (1 + 1e-9), s_lo)      # just inside the interval where floor = J
        right = min(S.epsW / (2 * J) * (1 - 1e-9), s_hi)
        if left > right:
            continue
        w = cdf('sJ', box, right) - cdf('sJ', box, left)
        _, U1r = at('sJ', right, True)
        _, U1l = at('sJ', left, True)
        n_evals += 2
        dr = float((U1r - U0b).mean()) if best else float((U0b - U1l).mean())   # least advantage of the best action
        se = float(((U1r - U0b) if best else (U0b - U1l)).std(ddof=1) / math.sqrt(N_COND))
        if worst is None or dr < worst[0]:
            worst = (dr, se, J)
        if best:
            lo_sum += w * max(c0 - float(U1l.mean()), 0.0)
            up_sum += w * max(c0 - float(U1r.mean()), 0.0)
        else:
            lo_sum += w * max(float(U1r.mean()) - c0, 0.0)
            up_sum += w * max(float(U1l.mean()) - c0, 0.0)
    hw = hoeff(N_COND, n_evals)
    print(f'    {n_evals} conditional means; simultaneous Hoeffding half-width at level 1e-3: {hw:.4f}')
    print('    least advantage of the on-average best action over the other, over the whole range of the input')
    print('    (a positive value, beyond the half-width, means the partial value of information is exactly 0):')
    for name, G, mono, v, se, kind in report:
        verdict = 'exactly 0' if v - hw > 0 else ('not shown 0' if 'partial value' not in kind else '')
        print(f'      {name:<5s} ({G} cells; {kind}; monotone draw by draw: {mono}): {v:+.4f} (standard error {se:.4f})  {verdict}')
    print(f'      sJ    ({J_hi - J_lo + 1} intervals of constant trial cap): {worst[0]:+.4f} (standard error {worst[1]:.4f}), at cap J = {worst[2]};'
          f' partial value in [{lo_sum:.5f}, {up_sum:.5f}]  {"exactly 0" if worst[0] - hw > 0 else ""}')
    print('      f     enters neither utility: exactly 0')
    print(qj_line)
    print()
