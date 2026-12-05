"""Check 5 (Section 8, Proposition 8.1; Appendix B, "Generations"): sustainability across generations.

(a) Exact: with floors phi_t = phi0 rho^t and work W = L(1 - rho)/phi0 in every round, hazards h_t = phi_t W sum to
    L(1 - rho^T) <= L for every T (fractions, T up to 5000), and W is the largest constant work that does so.
(b) Exact: with a constant floor phi, the largest work every round can have over T rounds within L is L/(T phi), which
    goes to 0; with phi_t = phi0/(t+1) (sum diverges) it is L/(phi0 H_T), also to 0.
(c) The floor per unit of work: Top_m(e) >= (m/n) sum(e) for random allocations (exact fractions by sorting).
(d) Intrinsic bound: for random harm chances x_t in [0,1] with prod(1 - x_t) >= 1 - eps, sum x_t <= -log(1 - eps);
    and the adversary attempting every round against independent blind rounds with Top_m(e_t) exposure meets it.
(e) Monte Carlo: T = 2000 rounds of the geometric schedule, the adversary attempting with all m parties every round
    (replenished), certified escape iota_t falling by rho per round; harm within T at most L.

Run: python3 -I check5_generations.py out.json   (needs numpy)
"""
import json, math, sys, time, random
from fractions import Fraction as F
import numpy as np


def main():
    path = sys.argv[1]
    t0 = time.time()
    out = {}
    # (a)
    rows = []
    for phi0, rho, L in ((F(3, 5000000), F(99, 100), F(9, 1000)), (F(3, 5000000), F(999, 1000), F(9, 1000)),
                         (F(1, 1000), F(1, 2), F(1, 100))):
        W = L * (1 - rho) / phi0
        ok, partial, rt = True, F(0), F(1)
        for t in range(5000):
            partial += phi0 * rt * W          # rt = rho^t
            rt *= rho
            if partial > L:
                ok = False
                break
        closed = L * (1 - rt)
        # a larger constant work fails at some finite T: W' = W (1 + 1/1000); partial sums in closed form
        W2 = W * F(1001, 1000)
        Tfail, rt = None, F(1)
        for T in range(1, 200000):
            rt *= rho
            if W2 * phi0 * (1 - rt) / (1 - rho) > L:
                Tfail = T
                break
        rows.append(dict(phi0=str(phi0), rho=str(rho), L=str(L), W=float(W), within_L_5000=ok,
                         partial_equals_closed=partial == closed, larger_W_fails_at=Tfail))
    out['geometric'] = rows
    print('geometric:', rows, flush=True)
    # (b)
    phi, L = F(3, 5000000), F(9, 1000)
    out['constant_floor'] = [dict(T=T, best_constant_work=float(L / (T * phi))) for T in (10, 100, 10 ** 4, 10 ** 6)]
    H = lambda T: sum(F(1, t + 1) for t in range(T))
    out['harmonic_floor'] = [dict(T=T, best_constant_work=float(L / (phi * H(T)))) for T in (10, 100, 1000, 5000)]
    # (c)
    rnd = random.Random(5)
    bad = 0
    for _ in range(20000):
        n = rnd.randint(1, 30)
        m = rnd.randint(1, n)
        e = [F(rnd.randint(0, 1000), rnd.randint(1, 50)) for _ in range(n)]
        top = sum(sorted(e, reverse=True)[:m])
        if not (top >= F(m, n) * sum(e)):
            bad += 1
    out['top_m_floor'] = dict(trials=20000, failures=bad)
    # (d)
    bad = 0
    tight = 0.0
    for _ in range(20000):
        T = rnd.randint(1, 200)
        x = [rnd.random() * rnd.choice((1e-4, 1e-3, 1e-2, 0.1)) for _ in range(T)]
        surv = math.prod(1 - xi for xi in x)
        eps = 1 - surv
        if eps <= 0 or eps >= 1:
            continue
        lhs, rhs = sum(x), -math.log1p(-eps)
        if lhs > rhs * (1 + 1e-12):
            bad += 1
        tight = max(tight, lhs / rhs)
    out['intrinsic'] = dict(trials=20000, failures=bad, max_ratio=tight)
    print('top_m failures', out['top_m_floor']['failures'], 'intrinsic failures', bad, 'max ratio', tight, flush=True)
    # (e) Monte Carlo of the geometric schedule over 2000 rounds
    rng = np.random.default_rng(55)
    n, m, gamma0, k, s0, rho_dec = 100, 6, 1e-3, 3, 0.01, 0.995
    L = 0.009
    pk0 = 0.154 ** k
    iota0 = s0 + (1 - s0) * pk0
    T, N = 2000, 2_000_000
    harmed = np.zeros(N, dtype=bool)
    exact_surv = 1.0
    hsum = 0.0
    for t in range(T):
        a = L * (1 - rho_dec) * rho_dec ** t
        gamma_t = gamma0 * rho_dec ** t          # the certified harm per unit falls by rho per round
        e = a / (gamma_t * iota0 * m)            # so the cap (and work n e) stays constant
        blind = rng.random(N) < s0
        x = np.where(blind, m, rng.binomial(m, pk0, N))
        harmed |= rng.binomial(x, min(gamma_t * e, 1.0)) > 0
        p_round = 1 - (s0 * (1 - gamma_t * e) ** m + (1 - s0) * (1 - pk0 * gamma_t * e) ** m)
        exact_surv *= 1 - p_round
        hsum += gamma_t * iota0 * m * e
    ph = harmed.mean()
    half = 1.96 * math.sqrt(ph * (1 - ph) / N)
    out['mc_geometric'] = dict(T=T, rho=rho_dec, work_per_round=n * e, L=L, certified_sum=hsum, exact=1 - exact_surv,
                               mc=float(ph), lo=float(ph - half), hi=float(ph + half),
                               within_L=bool(1 - exact_surv <= L), exact_in_interval=bool(ph - half <= 1 - exact_surv <= ph + half))
    print('mc geometric', out['mc_geometric'], flush=True)
    out['secs'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1)
    print('secs', round(out['secs'], 1))


if __name__ == '__main__':
    main()
