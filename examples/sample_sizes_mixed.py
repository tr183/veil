"""Sample sizes for Section S10, item 1, when the plant battery is drawn by the bottleneck's rule (Proposition 7.3(b)).
Run: python3 -I sample_sizes_mixed.py [reps]      (needs numpy; output sample_sizes_mixed.out)
     python3 -I sample_sizes_mixed.py 2000 fine   (the 90% line on a finer grid; sample_sizes_mixed_fine.out)
Extends examples/sample_sizes.py, section 3, and examples/burden_math.py, section 5; it replaces neither.

examples/sample_sizes.py shows each planted item to A = 4 authorizers that are all honest, so a blind item is passed by
all four and s_bar is read from the all-four-pass rate. A battery cannot be known to be honest (Section 7, "What plants
certify"). Here the battery is four distinct seats drawn uniformly from the worked pool of N' = 100 seats, 6 of them the
adversary's (qbar = 6/100), and the bounds are those of Proposition 7.3:
   s_bar  = (upper bound on pi_4) / (1 - qbar_4)^4,   qbar_k = 6/(100 - k + 1)                       (7.3(b))
   route 1 (independence outside blind rounds): iota_k <= s_bar + (1 - s_bar) (qbar_k + pi_1)^k         (7.2, 7.3)
   route 2 (no independence, k = 3):            iota_3 <= sum_j C(3,j) qbar_3^(3-j) pi_j                (7.3(a))
Three batteries are simulated on the same model of an item (blind with chance s = 1/100, each item an independent
draw of the state; otherwise an honest seat passes with chance 1/10, independently):
   H   every seat honest (the model of examples/sample_sizes.py; its bounds, for comparison)
   Mc  drawn by the rule; adversarial seats catch every plant (what an adversary hiding its share does)
   Mp  drawn by the rule; adversarial seats pass every plant (what an adversary denying service does)
All bounds are KL upper bounds for means of independent variables in [0,1] at delta_s = 1/6000, as in
examples/sample_sizes.py. The statistic of route 2 for Mc and Mp lies in [0, (1 + qbar_3)^3]; it is divided by that
number before the bound and multiplied back after it.
"""
import math
import sys
import numpy as np

REPS = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
CH = 50                                   # replicates per block (bounded memory)
rng = np.random.default_rng(20261204)
DS = 1 / 6000
g_, s_, q_, miss_, f_, m_, a_, D_ = 1e-3, 0.01, 0.06, 0.10, 0.01, 6, 9e-5, 1.0
NP, ADV, A = 100, 6, 4


def qk(k):
    return ADV / (NP - k + 1)


def kl(p, q):
    p = np.clip(p, 0, 1)
    q = np.clip(q, 1e-300, 1 - 1e-16)
    with np.errstate(divide='ignore', invalid='ignore'):
        t1 = np.where(p > 0, p * np.log(np.where(p > 0, p, 1) / q), 0.0)
        t2 = np.where(p < 1, (1 - p) * np.log(np.where(p < 1, 1 - p, 1) / (1 - q)), 0.0)
    return t1 + t2


def kl_ucb(xbar, n, delta):
    xbar = np.asarray(xbar, dtype=float)
    lo, hi = xbar.copy(), np.ones_like(xbar)
    target = math.log(1 / delta) / n
    for _ in range(60):
        mid = (lo + hi) / 2
        ok = kl(xbar, mid) <= target
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    return hi                              # the upper end of the bisection: never below the exact bound


def served(iota, k):
    return np.minimum(1.0, a_ / (g_ * iota * m_) / D_) * (1 - f_) ** k


def best_honest(sb, tb):
    """examples/sample_sizes.py, best_served: an honest battery, qbar = 6/100."""
    best = np.zeros_like(sb)
    for k in range(1, 9):
        rho = q_ + (1 - q_) * np.minimum(1.0, tb)
        best = np.maximum(best, served(sb + (1 - sb) * rho ** k, k))
    return best


def best_mixed(pi4b, pi1b):
    """Proposition 7.3: s_bar from pi_4 by part (b); a seat passes an attempt with chance at most qbar_k + pi_1."""
    sb = np.minimum(1.0, pi4b / (1 - qk(A)) ** A)
    best = np.zeros_like(sb)
    for k in range(1, 9):
        rho = np.minimum(1.0, qk(k) + pi1b)
        best = np.maximum(best, served(sb + (1 - sb) * rho ** k, k))
    return best


W_H = [math.comb(3, j) * q_ ** (3 - j) * (1 - q_) ** j for j in range(4)]
W_M = [math.comb(3, j) * qk(3) ** (3 - j) for j in range(4)]
SCALE_M = (1 + qk(3)) ** 3
CJ = np.array([[math.comb(y, j) / math.comb(A, j) for y in range(A + 1)] for j in range(4)])   # C(y,j)/C(4,j)


def draw(reps, n):
    """Counts of passes among the four seats of each item, for the three batteries."""
    blind = rng.random((reps, n)) < s_
    yH = np.where(blind, A, rng.binomial(A, miss_, (reps, n)))
    adv = rng.hypergeometric(ADV, NP - ADV, A, (reps, n))
    hon = A - adv
    yh = np.where(blind, hon, rng.binomial(hon, miss_))
    return yH, yh, yh + adv


def stats(y, n):
    allp = (y == A).mean(axis=1)
    single = y.mean(axis=1) / A
    sH = sum(W_H[j] * CJ[j][y] for j in range(4)).mean(axis=1)
    sM = (sum(W_M[j] * CJ[j][y] for j in range(4)) / SCALE_M).mean(axis=1)
    return allp, single, sH, sM


def main():
    full = float(best_honest(np.array([s_]), np.array([miss_]))[0])
    print(f'served share with the true rates: {full:.4f} (k = 3; examples/worked.py)')
    # exact population values of the plant statistics, and what each route gives with unlimited plants
    from fractions import Fraction as F
    s, miss = F(1, 100), F(1, 10)
    padv = [F(math.comb(ADV, i) * math.comb(NP - ADV, A - i), math.comb(NP, A)) for i in range(A + 1)]
    pi4_c = padv[0] * (s + (1 - s) * miss ** 4)
    pi4_p = sum(padv[i] * (s + (1 - s) * miss ** (A - i)) for i in range(A + 1))
    hon1 = s + (1 - s) * miss
    pi1_c = F(NP - ADV, NP) * hon1
    pi1_p = F(ADV, NP) + F(NP - ADV, NP) * hon1
    print('population values (exact): honest battery pi_4 = %.6f, single pass %.6f;' % (float(s + (1 - s) * miss ** 4), float(hon1)))
    print('   drawn by the rule, adversarial seats catching: pi_4 = %.6f, pi_1 = %.6f; passing: pi_4 = %.6f, pi_1 = %.6f'
          % (float(pi4_c), float(pi1_c), float(pi4_p), float(pi1_p)))
    lim_H = float(best_honest(np.array([float(s + (1 - s) * miss ** 4)]), np.array([float(hon1)]))[0])
    lim_c = float(best_mixed(np.array([float(pi4_c)]), np.array([float(pi1_c)]))[0])
    lim_p = float(best_mixed(np.array([float(pi4_p)]), np.array([float(pi1_p)]))[0])
    print(f'route 1 with unlimited plants: H {lim_H:.4f}, Mc {lim_c:.4f}, Mp {lim_p:.4f}')
    print(f'   s_bar with unlimited plants: H {float(s + (1 - s) * miss ** 4):.6f} (valid only for an honest battery);'
          f' Mc {float(pi4_c) / (1 - qk(A)) ** A:.6f}; Mp {float(pi4_p) / (1 - qk(A)) ** A:.6f};'
          f' Mc without Proposition 7.3(b) {float(pi4_c):.6f} < s = 0.01 (not a bound)')

    # route 2 with unlimited plants (exact moments of j distinct seats; k = 3)
    def moments(passing):
        out = []
        for j in range(4):
            pa = [F(math.comb(ADV, i) * math.comb(NP - ADV, j - i), math.comb(NP, j)) for i in range(j + 1)]
            out.append(sum(pa[i] * (s + (1 - s) * miss ** (j - i)) for i in range(j + 1)) if passing
                       else pa[0] * (s + (1 - s) * miss ** j))
        return out
    q3 = F(ADV, NP - 2)
    b2 = {}
    for nm, mo in (('Mc', moments(False)), ('Mp', moments(True))):
        b2[nm] = sum(math.comb(3, j) * q3 ** (3 - j) * mo[j] for j in range(4))
    bH = sum(math.comb(3, j) * F(6, 100) ** (3 - j) * F(94, 100) ** j * (s + (1 - s) * miss ** j) for j in range(4))
    print('route 2 with unlimited plants: escape bound at k = 3 and served share: '
          + '; '.join(f'{nm} {float(b):.6f}, {float(served(np.array([float(b)]), 3)[0]):.4f}'
                      for nm, b in (('H', bH), ('Mc', b2['Mc']), ('Mp', b2['Mp']))))

    ns = [250, 500, 1000, 2000, 4000, 8000, 16000, 32000, 64000, 128000, 256000]
    res = {}
    print(f'\n{REPS} replicates. Mean served share (5%-95%) at the best k, against the number of plant items;'
          ' four authorizer calls an item')
    print('route 1: independence outside blind rounds.   route 2: no independence, k = 3.')
    print('    items | route 1: H                  Mc                 Mp                 '
          '| route 2: H                  Mc                 Mp')
    for n in ns:
        out = [[] for _ in range(6)]
        done = 0
        while done < REPS:
            r = min(CH, REPS - done)
            yH, yc, yp = draw(r, n)
            aH, tH, sH, _ = stats(yH, n)
            out[0].append(best_honest(kl_ucb(aH, n, DS), kl_ucb(tH, n, DS)))
            out[3].append(served(kl_ucb(sH, n, DS), 3))
            for col, y in ((1, yc), (2, yp)):
                aM, tM, _, sM = stats(y, n)
                out[col].append(best_mixed(kl_ucb(aM, n, DS), kl_ucb(tM, n, DS)))
                out[col + 3].append(served(np.minimum(1.0, kl_ucb(sM, n, DS) * SCALE_M), 3))
            done += r
        out = [np.concatenate(o) for o in out]
        res[n] = [o.mean() for o in out]
        cells = [f'{o.mean():.4f} ({np.quantile(o, .05):.3f}-{np.quantile(o, .95):.3f})' for o in out]
        print(f'{n:>9,} | ' + '  '.join(cells[:3]) + ' | ' + '  '.join(cells[3:]), flush=True)
    names = ['route 1 H', 'route 1 Mc', 'route 1 Mp', 'route 2 H', 'route 2 Mc', 'route 2 Mp']
    for frac in (0.5, 0.9, 0.95, 0.99):
        parts = []
        for c, nm in enumerate(names):
            nn = next((n for n in ns if res[n][c] >= frac * full), None)
            parts.append(f'{nm} {nn:,}' if nn else f'{nm} more than {ns[-1]:,}')
        print(f'{int(frac * 100)}% of {full:.4f} from (items, on the grid above): ' + '; '.join(parts))

    # ---- examples/burden_math.py, section 5, with the battery drawn by the rule
    print('\nIn-loop learning over T = 100 rounds (examples/burden_math.py, section 5): mean served share, as a'
          ' percentage of full information; each plant an independent draw of the state; delta split over rounds'
          ' as there')
    T, R = 100, 400
    for Np in (10, 100, 1000):
        for n0 in (0, 1000, 10000):
            cnt = {c: [np.zeros(R), np.zeros(R)] for c in 'Hcp'}
            n = 0

            def add(k):
                yH, yc, yp = draw(R, k)
                for c, y in (('H', yH), ('c', yc), ('p', yp)):
                    cnt[c][0] += (y == A).sum(axis=1)
                    cnt[c][1] += y.sum(axis=1) / A
            if n0:
                add(n0)
                n = n0
            tot = {c: np.zeros(R) for c in 'Hcp'}
            for t in range(T):
                dt = DS * 6 / (math.pi ** 2 * (t + 1) ** 2)
                for c in 'Hcp':
                    if n:
                        b4, b1 = kl_ucb(cnt[c][0] / n, n, dt), kl_ucb(cnt[c][1] / n, n, dt)
                    else:
                        b4, b1 = np.ones(R), np.ones(R)
                    tot[c] += best_honest(b4, b1) if c == 'H' else best_mixed(b4, b1)
                add(Np)
                n += Np
            print(f'   {Np:>5} plants a round, head start {n0:>6,}: H {tot["H"].mean() / T / full:.1%},'
                  f' Mc {tot["c"].mean() / T / full:.1%}, Mp {tot["p"].mean() / T / full:.1%}', flush=True)


def fine():
    """The 90% line on a finer grid (argument 'fine'): mean served share, H and Mc only."""
    full = float(best_honest(np.array([s_]), np.array([miss_]))[0])
    print(f'{REPS} replicates; 90% of {full:.4f} is {0.9 * full:.4f}. Mean served share and its standard error')
    for route, grid in ((1, range(5000, 17001, 1000)), (2, range(24000, 68001, 4000))):
        first = {}
        for n in grid:
            H, M = [], []
            done = 0
            while done < REPS:
                r = min(CH, REPS - done)
                yH, yc, _ = draw(r, n)
                aH, tH, sH, _ = stats(yH, n)
                aM, tM, _, sM = stats(yc, n)
                if route == 1:
                    H.append(best_honest(kl_ucb(aH, n, DS), kl_ucb(tH, n, DS)))
                    M.append(best_mixed(kl_ucb(aM, n, DS), kl_ucb(tM, n, DS)))
                else:
                    H.append(served(kl_ucb(sH, n, DS), 3))
                    M.append(served(np.minimum(1.0, kl_ucb(sM, n, DS) * SCALE_M), 3))
                done += r
            H, M = np.concatenate(H), np.concatenate(M)
            for nm, o in (('H', H), ('Mc', M)):
                if nm not in first and o.mean() >= 0.9 * full:
                    first[nm] = n
            print(f'   route {route}, {n:>6,} items: H {H.mean():.4f} ({H.std() / REPS ** 0.5:.4f}),'
                  f' Mc {M.mean():.4f} ({M.std() / REPS ** 0.5:.4f})', flush=True)
        print(f'   route {route}: 90% first reached on this grid at H {first.get("H")}, Mc {first.get("Mc")}')


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[2] == 'fine':
        fine()
    else:
        main()
