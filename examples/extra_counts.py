"""Extra counts for Section S3. Run: python3 -I extra_counts.py
1. X4: planted (or red-team) guilty cases of the least incriminating class needed to certify the removal chance r above
   what branch B1 of decisions.py needs (kappa >= M/(T mP), so r >= M/(T mP (1 - iota_2)) with pi_A in r), at delta_s = 1/6000,
   power 0.8, exact binomial with the KL lower bound (valid for [0,1] means).
2. X2: the honest window bought per planted honest case: n_H = ceil(ln(1/delta_s)/(-ln(1 - epsW/Jbar))) cases certify
   a panel wrongful rate epsW/Jbar with none wrongful; the window is Jbar/(psi piH); their ratio.
3. Under Proposition S10.2 the break-even condition for removal is M <= T mP (1 - s) kappa', kappa' = (1 - rho^k) r.
4. The KL test of part 1 is for one look at a count fixed in advance: the chance, when r equals what B1 needs, that it
   certifies at some count up to n when checked after every case (review 5), exact, by a dynamic
   program over the running count.
"""
import math

DS = 1 / 6000
LN = math.log(1 / DS)
s, q, miss, f, M, T, mP, epsW = 0.01, 0.06, 0.10, 0.01, 5, 100, 5, 0.01
rho = q + (1 - q) * miss
i2 = s + (1 - s) * rho ** 2


def kl(p, x):
    eps = 1e-300
    t1 = 0.0 if p == 0 else p * math.log(p / max(x, eps))
    t2 = 0.0 if p == 1 else (1 - p) * math.log((1 - p) / max(1 - x, eps))
    return t1 + t2


def kl_lcb(phat, n, d):
    """Smallest mu <= phat with n KL(phat || mu) <= ln(1/d)."""
    if phat == 0:
        return 0.0
    lo, hi = 0.0, phat
    for _ in range(100):
        mid = (lo + hi) / 2
        if n * kl(phat, mid) > math.log(1 / d):
            lo = mid
        else:
            hi = mid
    return hi


def binom_sf(k, n, p):
    """P(Y >= k), Y ~ Bin(n, p), by summing the pmf in logs."""
    if k <= 0:
        return 1.0
    tot = 0.0
    for y in range(k, n + 1):
        tot += math.exp(math.lgamma(n + 1) - math.lgamma(y + 1) - math.lgamma(n - y + 1)
                        + y * math.log(p) + (n - y) * math.log1p(-p))
    return tot


need_r = M / (T * mP * (1 - i2))
print(f'1. X4: B1 needs r >= M/(T mP (1 - iota_2)) = {need_r:.5f} (iota_2 = {i2:.6f})')
for r in (0.72, 0.3, 0.1, 0.05, 0.03, 0.02):
    n = 1
    while True:
        ymin = next((y for y in range(n + 1) if kl_lcb(y / n, n, DS) >= need_r), None)
        if ymin is not None and binom_sf(ymin, n, r) >= 0.8:
            break
        n += 1
    print(f'   truth r = {r:<5}: {n:,} cases certify r >= {need_r:.4f} with chance >= 0.8')

psi = 1 - (1 - f) ** 2
print(f'\n2. X2: window per planted honest case (psi = {psi:.4f})')
for piH in (1.0, 0.01):
    for J in (2, 50):
        nH = math.ceil(LN / -math.log1p(-epsW / J))
        W = J / (psi * piH)
        print(f'   piH = {piH:<4}, Jbar = {J:>2}: {nH:,} cases, window {W:,.0f} rounds, {W / nH:.3f} rounds per case')
print(f'   in closed form, rounds per case ~ epsW/(ln(1/delta_s) psi piH): {epsW / (LN * psi * 1.0):.4f} (piH = 1),'
      f' {epsW / (LN * psi * 0.01):.3f} (piH = 1/100)')

kc = (1 - rho ** 2) * 0.7219
print(f'\n3. S10.2 break-even: M/(mP (1 - s) kappa\') = {M / (mP * (1 - s) * kc):.4f} rounds'
      f' (kappa\' = {kc:.4f}; the paper\'s M/(mP kappa) = {M / (mP * (1 - i2) * 0.7219):.4f})')


def least_certifying(n):
    """Least y with kl_lcb(y/n, n, DS) >= need_r (n + 1 if none); kl_lcb rises with y."""
    lo, hi = 0, n + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid <= n and kl_lcb(mid / n, n, DS) >= need_r:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ever_certified(N, p):
    """P[some n <= N has at least least_certifying(n) removals among n cases], each removed with chance p."""
    live, hit = [1.0], 0.0
    for n in range(1, N + 1):
        nxt = [0.0] * (len(live) + 1)
        for k, m in enumerate(live):
            nxt[k] += m * (1 - p)
            nxt[k + 1] += m * p
        for k in range(least_certifying(n), n + 1):
            hit += nxt[k]
            nxt[k] = 0.0
        live = nxt
    return hit


print(f'\n4. The KL test of part 1 checked after every case, not once: removal chance exactly {need_r:.5f}')
for N in (101, 3580):
    once = binom_sf(least_certifying(N), N, need_r)
    ever = ever_certified(N, need_r)
    print(f'   to {N:,} cases: once at {N:,}, {once:.6f} ({once / DS:.2f} delta_s); '
          f'after every case, {ever:.6f} ({ever / DS:.2f} delta_s)')
