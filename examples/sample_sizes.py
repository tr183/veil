"""Sample sizes for the experiments of Section S3.
Run: python3 -I sample_sizes.py [reps]   (needs numpy and scipy)

Bounds used (all valid, none approximate):
- KL bound for means of independent [0,1] variables (fixed n): with mean of observations xbar, the upper bound is the
  largest mu with n KL(xbar || mu) <= ln(1/delta), KL the Bernoulli divergence. Proof: E[exp(l X)] <= 1 - mu + mu e^l
  for X in [0,1] by convexity, so the Chernoff bound of the mean is at most the Bernoulli one, which is
  exp(-n KL). For 0/1 data this is the Chernoff form of the binomial tail; the exact Clopper-Pearson bound is a little
  tighter and is used where noted.
- Betting e-process (anytime-valid): for H0: mean >= x0 and predictable bets l_i in
  [0, 1/(1 - x0)], M_n = prod (1 + l_i (x0 - X_i)) is a nonnegative supermartingale under H0, so by Ville's inequality
  P(sup_n M_n >= 1/delta) <= delta. Certify mean < x0 at the first n with M_n >= 1/delta. Bets: the Kelly bet against
  the running estimate, l = (x0 - p)/(x0 (1 - x0)) clipped to [0, 1/(1 - x0)), p = (sum + 1/2)/(n + 1).

delta_s = delta/6 = 1/6000 throughout (Section 10, the round, step 1: delta/6 to each bound with three bounds and one class).
Inputs are the worked example's (Sections 7 and 10); "items" are planted items, each shown to A honest authorizers
drawn from distinct lineages. The worked model of a plant: with chance s = 1/100 the item is passed by every authorizer
(a blind item), otherwise each authorizer passes it independently with chance 1/10.
"""
import math
import sys
import numpy as np
from scipy.stats import beta, binom, norm

REPS = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
rng = np.random.default_rng(6)
DS = 1 / 6000
LN = math.log(1 / DS)
g_, s_, q_, miss_, f_, m_, a_, D_ = 1e-3, 0.01, 0.06, 0.10, 0.01, 6, 9e-5, 1.0


def kl(p, q):
    p = np.clip(p, 0, 1)
    q = np.clip(q, 1e-300, 1 - 1e-16)
    with np.errstate(divide='ignore', invalid='ignore'):
        t1 = np.where(p > 0, p * np.log(np.where(p > 0, p, 1) / q), 0.0)
        t2 = np.where(p < 1, (1 - p) * np.log(np.where(p < 1, 1 - p, 1) / (1 - q)), 0.0)
    return t1 + t2


def kl_ucb(xbar, n, delta):
    """Largest mu >= xbar with n KL(xbar || mu) <= ln(1/delta), vectorized by bisection."""
    xbar = np.asarray(xbar, dtype=float)
    lo, hi = xbar.copy(), np.ones_like(xbar)
    target = math.log(1 / delta) / n
    for _ in range(60):
        mid = (lo + hi) / 2
        ok = kl(xbar, mid) <= target
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    return lo


def kl_lcb(xbar, n, delta):
    return 1 - kl_ucb(1 - np.asarray(xbar, dtype=float), n, delta)


def cp_upper(y, n, delta):
    return np.where(y >= n, 1.0, beta.ppf(1 - delta, y + 1, n - y))


def served(iota_k, k):
    return min(1.0, a_ / (g_ * iota_k * m_) / D_) * (1 - f_) ** k


def best_served(s_bar, theta_bar, qbar=q_):
    best = 0.0
    for k in range(1, 9):
        rho = qbar + (1 - qbar) * min(1.0, theta_bar)
        best = max(best, served(s_bar + (1 - s_bar) * rho ** k, k))
    return best


def section(t):
    print('\n' + '=' * 8, t)


def main():
    # ---------------------------------------------------------------- 1. the paper's zero-failure counts
    section('1. Zero-failure counts n = ceil(ln(1/delta_s)/(-ln(1 - x))) (Section 7, "What can be certified"), delta_s = 1/6000')
    for x in (1e-1, 5e-2, 1.5e-2, 1e-2, 5e-3, 2.5e-3, 1e-3, 2e-4, 1e-4, 1e-5, 1e-6):
        n = math.ceil(LN / -math.log1p(-x))
        print(f'   x = {x:<8g} n = {n:,}')
    print('   (paper: 866 for 1/100 and 8,699,511 for 1e-6)')

    # ---------------------------------------------------------------- 2. certifying near the truth
    section('2. Certifying a rate below x0 when the truth is p (exact Clopper-Pearson, fixed n, power 0.8)')

    def n_cert(p, x0, power=0.8):
        def pw(n):
            ys = np.arange(0, n + 1)
            ok = cp_upper(ys, n, DS) <= x0
            if not ok.any():
                return 0.0
            ymax = ys[ok].max()
            return binom.cdf(ymax, n, p)
        lo, hi = 1, 2
        while pw(hi) < power:
            hi *= 2
            if hi > 2 ** 26:
                return None
        while hi - lo > max(1, hi // 1000):
            mid = (lo + hi) // 2
            if pw(mid) >= power:
                hi = mid
            else:
                lo = mid
        return hi
    for p, x0 in ((0.0, 0.01), (0.005, 0.01), (0.01, 0.02), (0.01, 0.015), (0.01, 0.0114), (0.1, 0.12),
                  (0.0, 0.005), (0.0, 2e-4)):
        n = n_cert(p, x0)
        print(f'   truth p = {p:<6g} certify below x0 = {x0:<7g}: n = {n:,} (approx ln(1/delta)/KL = '
              f'{LN / float(kl(np.array(p), np.array(x0))):,.0f})')
    print('   The count grows as ln(1/delta_s)/KL(p || x0): from ln(1/delta_s)/x0 at p = 0 to ~1e5 when x0 is 14% above p.')
    print('   Each n is found by bisection to within n/1000 and is a sufficient count, not the least: the power is not'
          ' monotone in n. The least counts for 2/100 and 15/1000 at truth 1/100 are in power_minima.py.')

    # ---------------------------------------------------------------- 3. the worked k decision: work vs plant items
    section('3. Served share at the best k against the number of plant items (worked example; A authorizers per item)')
    full = best_served(s_, miss_)
    print(f'   with the true rates: {full:.4f} (k = 3, examples/worked.py: 0.9703)')
    A = 4
    ns = [250, 500, 1000, 2000, 4000, 8000, 16000, 32000, 64000, 128000]
    reps = REPS
    print(f'   route 1 (Section 10 step 2: s_bar from the all-{A}-pass rate, theta_bar from single passes, each at delta_s;'
          ' independence outside blind rounds):')
    print('   route 2 (no independence: one bound on the per-item statistic sum_j C(3,j) q^(3-j) (1-q)^j C(y,j)/C(A,j),'
          ' the k = 3 escape bound of Prop 7.18 with honest moments, at delta_s):')
    print('      items   route 1 mean share (5%-95%)      route 2 mean share (5%-95%)')
    res = {}
    for n in ns:
        blind = rng.random((reps, n)) < s_
        y = np.where(blind, A, rng.binomial(A, miss_, (reps, n)))
        allpass = (y == A).mean(axis=1)
        single = (y / A).mean(axis=1)
        sb = kl_ucb(allpass, n, DS)
        tb = kl_ucb(single, n, DS)
        r1 = np.array([best_served(sb[i], tb[i]) for i in range(reps)])
        w = [math.comb(3, j) * q_ ** (3 - j) * (1 - q_) ** j for j in range(4)]
        stat = sum(w[j] * np.vectorize(math.comb)(y, j) / math.comb(A, j) for j in range(4))
        ub = kl_ucb(stat.mean(axis=1), n, DS)
        r2 = np.minimum(1.0, a_ / (g_ * ub * m_) / D_) * (1 - f_) ** 3
        res[n] = (r1.mean(), r2.mean())
        print(f'   {n:>7,}   {r1.mean():.4f} ({np.quantile(r1, .05):.4f}-{np.quantile(r1, .95):.4f})'
              f'          {r2.mean():.4f} ({np.quantile(r2, .05):.4f}-{np.quantile(r2, .95):.4f})')
    for frac in (0.5, 0.9, 0.95, 0.99):
        n1 = next((n for n in ns if res[n][0] >= frac * full), None)
        n2 = next((n for n in ns if res[n][1] >= frac * full), None)
        print(f'   {int(frac * 100)}% of {full:.4f}: route 1 from {n1:,} items, route 2 from '
              f'{(f"{n2:,}" if n2 else f"more than {ns[-1]:,}")} items')
    print(f'   decisions per item: {A} authorizer calls')

    # ---------------------------------------------------------------- 4. plants against real attacks (the gap Delta)
    section('4. The plant-to-attack gap Delta (honest authorizers pass real attempts with chance theta + Delta)')
    for dlt in (0.0, 0.01, 0.02, 0.03, 0.05, 0.1, 0.2):
        print(f'   certified gap {dlt:<5}: served share at the best k {best_served(s_, miss_ + dlt):.4f}')
    # paired design: each authorizer sees one plant and one red-team attempt of the same class; Z = X_real - X_plant
    print('   test: certify Delta <= D0 from n paired decisions (truth Delta = 0, theta = 0.109 per decision);'
          ' X = (1 + Z)/2 in [0,1]')
    th = s_ + (1 - s_) * miss_
    for D0 in (0.02, 0.03, 0.05, 0.1):
        x0 = (1 + D0) / 2
        # fixed n, KL bound (valid for [0,1]), and a normal approximation for comparison
        def ok_frac(n, reps=4000):
            xr = rng.random((reps, n)) < th
            xp = rng.random((reps, n)) < th
            z = xr.astype(float) - xp
            xbar = ((1 + z) / 2).mean(axis=1)
            return np.mean(kl_ucb(xbar, n, DS) <= x0)
        lo, hi = 10, 20
        while ok_frac(hi) < 0.8:
            hi *= 2
        while hi - lo > max(5, hi // 50):
            mid = (lo + hi) // 2
            if ok_frac(mid) >= 0.8:
                hi = mid
            else:
                lo = mid
        var = 2 * th * (1 - th)
        nn = (norm.ppf(1 - DS) + norm.ppf(0.8)) ** 2 * var / D0 ** 2
        print(f'   D0 = {D0:<5}: about {hi:,} pairs (KL bound on [0,1], power 0.8); normal approximation {nn:,.0f};'
              f' at delta = 0.05 (a pilot, not a certificate) {(norm.ppf(0.95) + norm.ppf(0.8)) ** 2 * var / D0 ** 2:,.0f}')

    # ---------------------------------------------------------------- 5. judges: measure the panel, not the judge
    section('5. Judges: certify the panel\'s wrongful-finding rate w <= epsW/Jbar on planted honest cases (zero failures)')
    psi = 1 - (1 - f_) ** 2
    for J in (1, 2, 5, 10, 20, 50, 200):
        w = 0.01 / J
        nH = math.ceil(LN / -math.log1p(-w))
        print(f'   Jbar = {J:>3d}: w <= {w:.2e}: {nH:>9,} honest cases with no wrongful finding;'
              f' window {J / (psi * 0.01):>11,.0f} rounds (referral by evidence), {J / psi:>8,.0f} (every refusal referred)')
    for g_true in (0.9, 0.72, 0.5):
        for nG in (10, 20, 40, 80):
            y = np.arange(nG + 1)
            lcb = kl_lcb(y / nG, nG, DS)
            ok = y[lcb >= 0.0104]
            pw = binom.sf(ok.min() - 1, nG, g_true) if len(ok) else 0.0
            if pw >= 0.8:
                print(f'   power g = {g_true}: {nG} planted guilty cases certify g >= 0.0104 (B1\'s need at k = 2) with'
                      f' chance {pw:.3f}')
                break

    # ---------------------------------------------------------------- 6. shape of hazard in exposure (proxy tasks)
    section('6. Shape of harm in exposure on proxy tasks: detect P(theta) > 2 P(theta/2) (one-sided 0.05, power 0.8)')
    for p_half, p_full in ((0.10, 0.25), (0.05, 0.13), (0.20, 0.45)):
        var = p_full * (1 - p_full) + 4 * p_half * (1 - p_half)
        eff = p_full - 2 * p_half
        n = (norm.ppf(0.95) + norm.ppf(0.8)) ** 2 * var / eff ** 2
        print(f'   P(theta/2) = {p_half}, P(theta) = {p_full}: about {math.ceil(n):,} runs at each of the two levels')

    # ---------------------------------------------------------------- 7. pooled records
    section('7. Records: the common cap needs U = sum u_p only; pooled bound against the sum of individual bounds')
    # error rates on planted hazardous situations: 90 parties at 1e-4, 10 at 1e-2; u_p = gamma_u * rate, gamma_u = 1e-3
    rates = np.array([1e-4] * 90 + [1e-2] * 10)
    gu = 1e-3
    c2 = g_ * (s_ + (1 - s_) * (q_ + (1 - q_) * miss_) ** 2)
    delta = 1e-3
    for Np in (100, 1000, 10000, 100000):
        ys = rng.binomial(Np, rates, (200, 100))
        ind = np.zeros(200)
        for pidx in range(100):
            dp = delta / (2 * (pidx + 1) * (pidx + 2))
            ind += np.minimum(kl_ucb(ys[:, pidx] / Np, Np, dp), 1.0)
        pooled = 100 * kl_ucb(ys.sum(axis=1) / (100 * Np), 100 * Np, delta / 2)
        th_ind = a_ / (c2 * m_ + gu * ind)
        th_pool = a_ / (c2 * m_ + gu * pooled)
        th_true = a_ / (c2 * m_ + gu * rates.sum())
        print(f'   {Np:>7,} plants per party: certified sum of rates {ind.mean():.3f} (individual) vs {pooled.mean():.3f}'
              f' (pooled), truth {rates.sum():.3f}; common cap {th_ind.mean():.4f} vs {th_pool.mean():.4f}'
              f' (truth {th_true:.4f}, no records {a_ / (c2 * m_ + gu * 100):.4f})')
    print('   (Section 10 step 1 splits delta/(2p(p+1)) to the p-th party; the pooled bound takes delta/2 once. Hoeffding\'s'
          ' bound holds for independent, not identically distributed, variables, so pooling needs no exchangeability.)')

    # ---------------------------------------------------------------- 8. records counted in severe harms
    section('8. Records counted in severe harms alone: exposure needed to certify u_p with no harm observed')
    for u in (1e-5, 1e-6, 1e-7):
        for p in (1, 50):
            dp = 1e-3 / (2 * p * (p + 1))
            x = math.log(1 / dp) / -math.log1p(-u)
            print(f'   u_p = {u:g}, party {p:>2d} (delta/(2p(p+1)) = {dp:.1e}): {x:.3g} exposure units,'
                  f' {x / 0.29:.3g} rounds at the cap 0.29')


if __name__ == '__main__':
    main()
