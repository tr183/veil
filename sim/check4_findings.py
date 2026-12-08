"""Check 4 (Section 7, "Wrongful findings"; Section S1, "Findings"): a wrongful-finding ledger for every honest party.

Trial j = 1, 2, ... of an honest party is charged c_j = epsW / (j (j + 1)); its panel has k_j judges, the least k with
qw^k <= c_j (panel_size_iff: k_j = ceil(log(1/c_j) / log(1/qw))); a wrongful finding needs every judge wrong, each
independently with chance qw. Checks:
(a) exact: qw^{k_j} <= c_j and qw^{k_j - 1} > c_j (least) for j up to 10^5 on a grid, in fractions;
(b) the lifetime chance 1 - prod(1 - qw^{k_j}) <= sum c_j = epsW (1 - 1/(J+1)) < epsW, for J up to 10^6 (floats with
    log1p; the sum of the charges is exact);
(c) Monte Carlo of parties facing J trials with explicit judges;
(d) a common cause (with chance sJ per trial every judge is wrong together, as in a blind round): the lifetime chance is
    at least 1 - (1 - sJ)^J whatever the panels, so the ledger fails once J sJ is near epsW.

Run: python3 -I check4_findings.py out.json   (needs numpy)
"""
import json, math, sys, time, itertools
from fractions import Fraction as F
import numpy as np


def k_formula(c, qw):
    x = math.log(1 / c) / math.log(1 / qw)
    return max(0, math.ceil(x - 1e-12))


def main():
    path = sys.argv[1]
    t0 = time.time()
    out = {}
    # (a) exact
    bad = []
    checked = 0
    for qw, eW in itertools.product((F(1, 10), F(1, 4), F(1, 2), F(9, 10)), (F(1, 100), F(1, 1000))):
        for j in itertools.chain(range(1, 2001), (10 ** 4, 10 ** 5)):
            c = eW / (j * (j + 1))
            k = k_formula(float(c), float(qw))
            checked += 1
            if not (qw ** k <= c and (k == 0 or qw ** (k - 1) > c)):
                bad.append(dict(qw=str(qw), eW=str(eW), j=j, k=k))
    out['exact_least_k'] = dict(checked=checked, failures=bad)
    print('exact least k:', checked, 'checked,', len(bad), 'failures', flush=True)
    # (b) lifetime chance
    life = []
    for qw, eW in itertools.product((0.1, 0.25, 0.5, 0.9), (0.01, 0.001)):
        for J in (1, 10, 100, 10 ** 4, 10 ** 6):
            j = np.arange(1, J + 1, dtype=np.float64)
            c = eW / (j * (j + 1))
            k = np.maximum(0, np.ceil(np.log(1 / c) / np.log(1 / qw) - 1e-12))
            pw = qw ** k
            lifetime = -np.expm1(np.sum(np.log1p(-pw)))
            charges = float(F(1) - F(1, J + 1)) * eW
            life.append(dict(qw=qw, epsW=eW, J=J, lifetime=float(lifetime), sum_charges=charges,
                             within=bool(lifetime <= charges * (1 + 1e-12) and lifetime < eW),
                             k_first=int(k[0]), k_last=int(k[-1]), judges_total=int(k.sum())))
    out['lifetime'] = life
    print('lifetime within charges:', sum(r['within'] for r in life), 'of', len(life), flush=True)
    # (c) Monte Carlo with explicit judges: qw = 1/4, epsW = 1/100, J = 200 trials, 2e6 parties
    rng = np.random.default_rng(4)
    qw, eW, J, N = 0.25, 0.01, 200, 2_000_000
    found = np.zeros(N, dtype=bool)
    for j in range(1, J + 1):
        k = k_formula(eW / (j * (j + 1)), qw)
        wrong_all = (rng.random((N, k)) < qw).all(axis=1)
        found |= wrong_all
    ph = found.mean()
    half = 1.96 * math.sqrt(ph * (1 - ph) / N)
    j = np.arange(1, J + 1, dtype=np.float64)
    kk = np.maximum(0, np.ceil(np.log(1 / (eW / (j * (j + 1)))) / np.log(1 / qw) - 1e-12))
    exact = float(-np.expm1(np.sum(np.log1p(-(qw ** kk)))))
    out['mc'] = dict(qw=qw, epsW=eW, J=J, parties=N, mc=float(ph), lo=float(ph - half), hi=float(ph + half),
                     exact=exact, exact_in_interval=bool(ph - half <= exact <= ph + half), bound=eW)
    print('mc', out['mc'], flush=True)
    # (d) common cause among judges
    cc = []
    for sJ in (1e-5, 1e-4, 1e-3):
        for J in (10, 100, 1000):
            floor = 1 - (1 - sJ) ** J
            cc.append(dict(sJ=sJ, J=J, lifetime_at_least=floor, exceeds_epsW_001=floor > 0.01))
    out['common_cause'] = cc
    out['secs'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1)
    print('secs', round(out['secs'], 1))


if __name__ == '__main__':
    main()
