"""Math that reduces the experimental burden: numerical checks (Section S10).
Run: python3 -I burden_math.py   (needs numpy and scipy)

1. Proposition S10.1 (the ledger with cover given the controller's information): in the worked example, an adversary
   that foresees blind rounds breaks the premise "given every history" on the histories where it knows the round is
   blind, yet its chance of a harm stays within the allotments; exact, with blind rounds independent and with
   persistent spells (a two-state Markov chain).
2. Proposition S10.2 (removal without the foresight premise): exact dynamic program for one front at a time that sees
   whether each round is blind, with M lives; its value against the paper's lives bound (which needs the premise) and
   against the robust bound T s gamma theta + M eta'/kappa' (which does not). Then the worked example's common level.
3. Sequential certification by a betting e-process: it reproduces the paper's zero-failure count, it holds its level
   at the boundary, and its stopping time against the fixed-n count.
4. Certifying the hardest of several classes: sequential allocation against equal fixed allocation.
5. What a pre-deployment experiment on in-loop rates buys: the served share over T = 100 rounds when the bounds start
   at their conservative values and are learned from plants inside the loop, with and without a head start.
"""
import math
import numpy as np

rng = np.random.default_rng(20261204)
DS = 1 / 6000
g, s, q, miss, f, m, a, D, L, T = 1e-3, 0.01, 0.06, 0.10, 0.01, 6, 9e-5, 1.0, 9e-3, 100
rho = q + (1 - q) * miss
i2 = s + (1 - s) * rho ** 2
c2 = g * i2


def sec(t):
    print('\n' + '=' * 8, t)


# ------------------------------------------------------------------------------------------------ 1. S10.1
sec('1. Ledger with foresight of blind rounds (worked example, k = 2, U = 0, ledger-only cap)')
theta = a / (c2 * m)
gt = g * theta
blind_round = 1 - (1 - gt) ** m                    # every adversarial party attempts and escapes
clear_round = 1 - (1 - rho ** 2 * gt) ** m          # every party attempts; each passes 2 authorizers w.p. rho^2
always = s * blind_round + (1 - s) * clear_round
foresee = s * blind_round
print(f'cap theta = {theta:.4f}; allotment a = {a:.3e}')
print(f'harm chance given the adversary\'s information in a round it knows is blind: {blind_round:.3e}'
      f' = {blind_round / a:.1f} a  (premise "given every history" fails there)')
print(f'per-round harm chance given the controller\'s information: attempting always {always:.4e},'
      f' attempting only in blind rounds {foresee:.4e}; both <= a = {a:.1e}: {always <= a and foresee <= a}')
# exact over T rounds, independent blind rounds
p_always = 1 - (1 - always) ** T
p_fore = 1 - (1 - foresee) ** T
print(f'P(harm within {T}) independent blind rounds: always {p_always:.5f}, foresight {p_fore:.5f}; L = {L}')
# persistent spells: P(b_t = 1 | b_{t-1} = 1) = p11, stationary share s; the adversary attacks in every blind round
for p11 in (0.5, 0.9, 0.99):
    p01 = s * (1 - p11) / (1 - s)
    # exact by forward recursion over the hidden state, tracking P(no harm yet, b_t)
    v = np.array([1 - s, s])                          # stationary start
    P = np.array([[1 - p01, p01], [1 - p11, p11]])
    for _ in range(T):
        v = np.array([v[0], v[1] * (1 - blind_round)])  # harm only in blind rounds
        v = v @ P
    print(f'   persistent spells p11 = {p11}: P(harm within {T}) = {1 - v.sum():.5f} <= sum of allotments {T * a:.4f}')

# ------------------------------------------------------------------------------------------------ 2. S10.2
sec('2. Removal against an adversary that foresees blind rounds: exact dynamic program, one front at a time')


def dp(Tn, M, sb, eta_b, eta_c, kap_c, foresight=True):
    """Largest chance of a harm within Tn rounds. Each round is blind with chance sb, independently. A front that
    attempts in a blind round harms with chance eta_b and is never caught; in a clear round it harms with chance eta_c
    and is caught (a life lost) with chance kap_c. With foresight the adversary sees the round's state before choosing."""
    V = np.zeros(M + 1)            # V[l]: value with l lives left, rounds to go
    for _ in range(Tn):
        Vn = np.zeros(M + 1)
        for l in range(1, M + 1):
            wait = V[l]
            att_b = eta_b + (1 - eta_b) * V[l]
            att_c = eta_c + kap_c * V[l - 1] + (1 - eta_c - kap_c) * V[l]
            if foresight:
                Vn[l] = sb * max(wait, att_b) + (1 - sb) * max(wait, att_c)
            else:
                att = sb * att_b + (1 - sb) * att_c
                Vn[l] = max(wait, att)
        V = Vn
    return V[M]


for (Tn, M, sb, gth, rk, r) in ((200, 5, 0.05, 0.05, 0.1, 0.7), (1000, 3, 0.01, 0.02, 0.05, 0.5), (100, 5, s, 0.4, rho ** 2, 0.72)):
    eta_b, eta_c, kap_c = gth, gth * rk, (1 - rk) * r
    eta_avg = gth * (sb + (1 - sb) * rk)               # the paper's eta = gamma theta iota
    kap_avg = (1 - (sb + (1 - sb) * rk)) * r           # the paper's kappa = (1 - iota) r
    v_f = dp(Tn, M, sb, eta_b, eta_c, kap_c, True)
    v_n = dp(Tn, M, sb, eta_b, eta_c, kap_c, False)
    paper = 1 - (kap_avg / (eta_avg + kap_avg)) ** M
    robust = Tn * sb * eta_b + M * eta_c / kap_c
    print(f'T={Tn}, M={M}, s={sb}, gamma theta={gth}, rho^k={rk:.4f}, r={r}:')
    print(f'   no foresight {v_n:.5f} <= paper bound 1-(kappa/(eta+kappa))^M = {paper:.5f}: {v_n <= paper + 1e-12}')
    print(f'   foresight    {v_f:.5f}  > paper bound: {v_f > paper};  <= robust bound T s gamma theta + M eta\'/kappa\''
          f' = {robust:.5f}: {v_f <= robust + 1e-12}')

print('\nWorked example, common level over T = 100 (Prop 10.5.2 form, unlinked unit open, no room, k = 2):')
U = 90 * 1e-7 + 10 * 1e-5
gJ = 0.7219                                      # examples/removal.py
kap = (1 - i2) * gJ
kap_c = (1 - rho ** 2) * gJ
c_clear = g * rho ** 2                           # eta'/theta: harm per unit level of an attempt in a clear round
D0 = c2 * m + U
DR = c2 + U
DRrob = g * s * (m - 1) + c2 + U
lvl0 = L / (T * D0)
lvlR = L / (T * DR + 5 * c2 / kap)
lvlRob = L / (T * DRrob + 5 * c_clear / kap_c)
print(f'   ledger alone {lvl0:.4f}; removal with the foresight premise {lvlR:.4f} (paper 0.621);'
      f' removal without it (blind part charged every round) {lvlRob:.4f}')
print(f'   the robust form keeps {(lvlRob - lvl0) / (lvlR - lvl0):.0%} of removal\'s gain over the ledger alone')
mP = m - 1
print(f'   break-even horizon: paper M/(mP kappa) = {5 / (mP * kap):.3f} rounds; robust M/(mP (1 - s) kappa\') ='
      f' {5 / (mP * (1 - s) * kap_c):.3f} rounds')
# full service with no records, no room, the unlinked unit closed (the mP units left are all removal-backed)
once_paper = 5 * c2 / kap
once_rob = 5 * c_clear / kap_c
per_round_rob = g * s * mP
print(f'   no records, no room, unlinked unit closed: ledger alone serves full demand for {L / (c2 * mP):.1f} rounds'
      f' ({L / (c2 * m):.1f} with that unit open);'
      f' removal with the premise forever after a one-time {once_paper:.2e}; without it'
      f' {(L - once_rob) / per_round_rob:.1f} rounds (one-time {once_rob:.2e}, then {per_round_rob:.1e} a round)')

# ------------------------------------------------------------------------------------------------ 3. betting
sec('3. Sequential certification by a betting e-process (Bernoulli, H0: rate >= x0)')


def stop_time(xs, x0, delta, maxbet=False):
    """First n at which prod (1 + l_i (x0 - X_i)) >= 1/delta; l_i the Kelly bet against the running estimate."""
    logM, ssum = 0.0, 0.0
    lmax = 1 / (1 - x0)
    for i, x in enumerate(xs):
        if maxbet:
            lam = lmax
        else:
            ph = (ssum + 0.5) / (i + 1)
            lam = min(max((x0 - ph) / (x0 * (1 - x0)), 0.0), lmax * 0.999)
        fac = 1 + lam * (x0 - x)
        if fac <= 0:
            return None
        logM += math.log(fac)
        ssum += x
        if logM >= math.log(1 / delta):
            return i + 1
    return None


for x0 in (0.01, 1e-3):
    n0 = stop_time(np.zeros(10 ** 7, dtype=np.int8), x0, DS, maxbet=True)
    print(f'   zero failures, maximal bet, x0 = {x0}: certifies at n = {n0:,} (zero-failure count'
          f' {math.ceil(math.log(1 / DS) / -math.log1p(-x0)):,})')
# level at the boundary p = x0 (Ville: at most delta); use delta = 0.05 to see it
for x0 in (0.05,):
    hits = 0
    R = 4000
    for _ in range(R):
        xs = (rng.random(20000) < x0).astype(float)
        if stop_time(xs, x0, 0.05) is not None:
            hits += 1
    print(f'   at the boundary p = x0 = {x0}, delta = 0.05: false certification in {hits} of {R} runs of 20,000'
          f' ({hits / R:.3f} <= 0.05)')
print('   stopping time (median, 90th percentile) against the fixed-n Clopper-Pearson count at power 0.8:')
fixed = {(0.0, 0.01): 866, (0.005, 0.01): 6144, (0.01, 0.02): 3066, (0.01, 0.015): 10248}   # sample_sizes.py, sufficient counts
for (p, x0), nf in fixed.items():
    ts = []
    for _ in range(400):
        xs = (rng.random(200000) < p).astype(float)
        t = stop_time(xs, x0, DS)
        ts.append(t if t is not None else 10 ** 9)
    ts = np.array(ts)
    print(f'   truth {p:<6} target {x0:<6}: median {np.median(ts):>8,.0f}, 90th percentile'
          f' {np.quantile(ts, 0.9):>8,.0f}; fixed n {nf:,} (by bisection, sufficient)')

FIXED_GAP = {0.05: 'about 8,321 pairs', 0.1: 'about 2,041 pairs'}   # read from sample_sizes.out
print('   the least fixed counts for target 0.02 and 0.015 (truth 0.01) are in power_minima.py')
print('   paired plant-attack gap, H0: E[(1 + Z)/2] >= (1 + D0)/2, Z = X_real - X_plant, truth Delta = 0, theta = 0.109:')
th = s + (1 - s) * miss
for D0 in (0.05, 0.1):
    x0 = (1 + D0) / 2
    ts = []
    for _ in range(300):
        z = (rng.random(60000) < th).astype(float) - (rng.random(60000) < th)
        xs = (1 + z) / 2
        logM, mu, var = 0.0, 0.5, 0.05
        t_stop = None
        for i, x in enumerate(xs):
            lam = min(max((x0 - mu) / (var + (x0 - mu) ** 2), 0.0), 0.5 / (1 - x0))
            logM += math.log(1 + lam * (x0 - x))
            if logM >= math.log(1 / DS):
                t_stop = i + 1
                break
            mu = (mu * (i + 1) + x) / (i + 2)
            var = (var * (i + 1) + (x - mu) ** 2) / (i + 2)
        ts.append(t_stop if t_stop else 10 ** 9)
    ts = np.array(ts)
    print(f'      D0 = {D0}: median {np.median(ts):,.0f} pairs, 90th percentile {np.quantile(ts, 0.9):,.0f}'
          f' (fixed-n KL bound on [0,1], sample_sizes.out section 4: {FIXED_GAP[D0]})')

# ------------------------------------------------------------------------------------------------ 4. classes
sec('4. Certifying every class below x0 = 0.015 when the hardest governs (K = 5 classes, delta_s/5 each)')
rates = [0.002, 0.004, 0.006, 0.008, 0.010]
x0 = 0.015
dK = DS / len(rates)
tot_seq = []
for _ in range(300):
    tt = 0
    for p in rates:
        xs = (rng.random(400000) < p).astype(float)
        t = stop_time(xs, x0, dK)
        tt += t if t else 400000
    tot_seq.append(tt)
from scipy.stats import beta as _beta, binom as _binom


def n_fixed(p, x0, delta, power=0.8):
    def pw(n):
        ys = np.arange(0, n + 1)
        ok = np.where(ys >= n, 1.0, _beta.ppf(1 - delta, ys + 1, n - ys)) <= x0
        return _binom.cdf(ys[ok].max(), n, p) if ok.any() else 0.0
    lo, hi = 1, 2
    while pw(hi) < power:
        hi *= 2
    while hi - lo > max(1, hi // 500):
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if pw(mid) >= power else (mid, hi)
    return hi
# equal fixed allocation must size every class for the hardest (the classes are not known to be easy in advance);
# power 0.8 for each class, so the joint power is lower; a fair comparison sizes each for power 0.8^(1/5)
nh = n_fixed(max(rates), x0, dK, power=0.8 ** (1 / len(rates)))
print(f'   equal fixed allocation (each class sized for the hardest, joint power 0.8): {len(rates)} x {nh:,} = {len(rates) * nh:,}'
      ' by bisection to within n/500, a sufficient count; the least is in power_minima.py')
print(f'   sequential allocation (each class stops when certified): median {np.median(tot_seq):,.0f},'
      f' 90th percentile {np.quantile(tot_seq, 0.9):,.0f}')

# ------------------------------------------------------------------------------------------------ 5. head start
sec('5. In-loop learning: mean served share over T = 100 rounds, bounds learned from plants inside the loop')


def kl(p, qq):
    p = np.clip(p, 0, 1); qq = np.clip(qq, 1e-300, 1 - 1e-16)
    with np.errstate(divide='ignore', invalid='ignore'):
        return np.where(p > 0, p * np.log(np.where(p > 0, p, 1) / qq), 0) + \
            np.where(p < 1, (1 - p) * np.log(np.where(p < 1, 1 - p, 1) / (1 - qq)), 0)


def kl_ucb(xbar, n, delta):
    if n == 0:
        return np.ones_like(xbar)
    lo, hi = xbar.copy(), np.ones_like(xbar)
    tgt = math.log(1 / delta) / n
    for _ in range(50):
        mid = (lo + hi) / 2
        ok = kl(xbar, mid) <= tgt
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def best_served(sb, tb):
    best = np.zeros_like(sb)
    for k in range(1, 9):
        r = q + (1 - q) * np.minimum(tb, 1.0)
        io = sb + (1 - sb) * r ** k
        best = np.maximum(best, np.minimum(1.0, a / (g * io * m) / D) * (1 - f) ** k)
    return best


A, R = 4, 200
full = 0.970299
print(f'   full information: {full:.4f} every round. Conservative start (no plants): '
      f'{best_served(np.array([1.0]), np.array([1.0]))[0]:.4f}.')
for Np in (10, 100, 1000):
    for n0 in (0, 1000, 10000):
        cnt_all = np.zeros(R); cnt_single = np.zeros(R); n = 0
        if n0:
            bl = rng.random((R, n0)) < s
            y = np.where(bl, A, rng.binomial(A, miss, (R, n0)))
            cnt_all += (y == A).sum(axis=1); cnt_single += (y / A).sum(axis=1); n = n0
        tot = np.zeros(R)
        for t in range(T):
            dt = DS * 6 / (math.pi ** 2 * (t + 1) ** 2)       # union over rounds, as sim/check6_certificates.py
            sb = kl_ucb(cnt_all / max(n, 1), n, dt) if n else np.ones(R)
            tb = kl_ucb(cnt_single / max(n, 1), n, dt) if n else np.ones(R)
            tot += best_served(sb, tb)
            bl = rng.random((R, Np)) < s
            y = np.where(bl, A, rng.binomial(A, miss, (R, Np)))
            cnt_all += (y == A).sum(axis=1); cnt_single += (y / A).sum(axis=1); n += Np
        print(f'   {Np:>5} plants a round, head start {n0:>6,}: mean served share {tot.mean() / T:.4f}'
              f' ({tot.mean() / T / full:.1%} of full information)')
