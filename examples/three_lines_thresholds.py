"""Proposition 10.21 (c) and (e): entry means do not determine capture; the repaired claims.

Run: python3 -I examples/three_lines_thresholds.py > examples/three_lines_thresholds.out

Extends examples/three_lines.py (section 5 "(c) correlated creation" and the turnover line of section 7) and
examples/three_lines_checks.py. Nothing here is copied from an outside package: both counterexamples are rebuilt
in the paper's own terms and checked against every premise the paper states.

1. (c) as first stated: B_t in {0, m*} with Pr(B_t = m*) = b_t/m*, b_t = E[B_t] (a marginal chance).
   A cause drawn once satisfies it in every round and captures with chance 1/10 ever, though sum_t b_t diverges.
2. (c) repaired: if, given every history free of capture, a batch of m* arrives with chance at least beta_t, then
   Pr(no capture within T) <= prod_{t<T} (1 - beta_t). Exact check on random history-dependent processes.
3. (e) as first stated: terms end at rate tau, each of n_L units is replaced when its term ends, each
   replacement is harmful with chance eps0. Two seats refreshed every round, exactly one fresh holder harmful:
   every premise holds, b = tau n_L eps0 = 1, and two harmful units never hold seats at once. Also m* > n_L.
4. (e) repaired, the finite-seat replacement kernel: each seat's term ends with chance tau, independently; a seat
   whose term ends is refilled, and the new holder is harmful with chance eps_t, independently of all else.
   (i) from every state, Pr(at least m* harmful next round) >= Pr(Bin(n_L, tau eps_t) >= m*) >= (tau eps_t)^m*;
   (ii) from no harmful unit, Pr(capture within T) <= C(n_L, m*) sum_{t<T} p_{t+1}^m* <= C(n_L, m*) sum_{t<T} eps_t^m*,
        with p_0 = 0, p_{t+1} = (1 - tau) p_t + tau eps_t;
   (iii) exact hitting probabilities and mean times, and the paper's example (20 lineages, eps0 = 1e-4).
"""
from fractions import Fraction as F
from itertools import product
from math import comb, exp, factorial
import random

rng = random.Random(20261204)
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


# ---------------------------------------------------------------------------------------------------------------- 1
print('== 1. Proposition 10.21(c) as stated: a marginal batch chance')
for mstar in (2, 7):
    pz = F(1, 10)                       # the cause Z is drawn once: Pr(Z = 1) = 1/10; B_t = m* Z in every round
    # the two worlds and their weights
    worlds = [(pz, mstar), (1 - pz, 0)]            # (weight, B_t for every t)
    for T in (1, 5, 50, 500):
        # premises of the earlier text, round by round
        for t in range(min(T, 5)):
            ok(all(B in (0, mstar) for _, B in worlds), 'B_t in {0, m*}')
            b_t = sum(w * B for w, B in worlds)                         # b_t = E[B_t]
            pr_batch = sum(w for w, B in worlds if B == mstar)          # Pr(B_t = m*)
            ok(pr_batch == b_t / mstar, 'Pr(B_t = m*) = b_t/m*')
        sum_b = T * sum(w * B for w, B in worlds)
        capture_within_T = sum(w for w, B in worlds if B >= mstar)      # a batch in round 0 captures, else never
        ok(capture_within_T == pz, 'capture ever = 1/10')
    print(f' m* = {mstar}: one cause drawn once with chance 1/10 makes a batch of m* in every round. In every round '
          f'B_t in {{0, m*}} and Pr(B_t = m*) = b_t/m* = 1/10, so b_t = {F(mstar, 10)} and sum_t b_t = {F(mstar, 10)} T '
          f'diverges; Pr(capture within T) = 1/10 for every T >= 1, not 1.')
    # what the earlier text's sentence would give if read with independent rounds
    for T in (10, 100):
        indep = 1 - (1 - pz) ** T
        print(f'    for comparison, independent rounds at the same marginal chance: Pr(capture within {T}) = '
              f'{float(indep):.6f}')
print(' the claim "a capture happens in round t with chance b_t/m* whatever the state" fails for this law: given no '
      'capture in round 0, the chance in round 1 is 0.')


# ---------------------------------------------------------------------------------------------------------------- 2
print('\n== 2. (c) repaired: a batch chance of at least beta_t given every history free of capture')


def survival(law, capt, T, h=()):
    """Exact Pr(no capture within T rounds) from history h; law(h) is a dict outcome -> chance."""
    if T == 0:
        return F(1)
    tot = F(0)
    for x, p in law(h).items():
        if p == 0 or capt(h, x):
            continue
        tot += p * survival(law, capt, T - 1, h + (x,))
    return tot


worst = F(0)
n_inst = 0
for inst in range(300):
    T = rng.randint(1, 6)
    beta = [F(rng.randint(0, 6), 20) for _ in range(T)]
    # outcomes: 0 nothing, 1 a batch of m* (captures at once whatever the state), 2 a harmless event that changes
    # later chances. The batch chance given the history is beta_t plus a history-dependent excess >= 0.
    table = {}

    def law(h, T=T, beta=beta, table=table):
        if h not in table:
            t = len(h)
            excess = F(rng.randint(0, 5), 20) if rng.random() < 0.6 else F(0)
            pb = min(F(1), beta[t] + excess)
            noise = (1 - pb) * F(rng.randint(0, 10), 20)
            table[h] = {1: pb, 2: noise, 0: 1 - pb - noise}
        return table[h]

    capt = lambda h, x: x == 1
    S = survival(law, capt, T)
    bound = F(1)
    for t in range(T):
        bound *= 1 - beta[t]
    ok(S <= bound, 'survival <= product of (1 - beta_t)')
    n_inst += 1
    if bound > 0:
        worst = max(worst, S / bound)
# equality when the batch chance is exactly beta_t whatever the history
for inst in range(50):
    T = rng.randint(1, 6)
    beta = [F(rng.randint(0, 9), 20) for _ in range(T)]
    law = lambda h, beta=beta: {1: beta[len(h)], 0: 1 - beta[len(h)]}
    S = survival(law, lambda h, x: x == 1, T)
    bound = F(1)
    for t in range(T):
        bound *= 1 - beta[t]
    ok(S == bound, 'equality at the floor')
print(f' {n_inst} random history-dependent processes (T <= 6): Pr(no capture within T) <= prod_t (1 - beta_t) in every '
      f'one, largest ratio {float(worst):.4f}; equality in 50 of 50 processes whose batch chance is exactly beta_t '
      f'given every history.')
# the cause drawn once violates the repaired premise: given no batch in round 0 the chance is 0
law1 = lambda h: {1: F(1, 10), 0: F(9, 10)} if len(h) == 0 else ({1: F(1), 0: F(0)} if h[0] == 1 else {1: F(0), 0: F(1)})
ok(law1((0,))[1] == 0, 'conditional chance after a round with no batch is 0')
ok(survival(law1, lambda h, x: x == 1, 40) == F(9, 10), 'survival stays 9/10')
print(' the cause drawn once has conditional batch chance 0 after a round with no batch, so its only floors are '
      'beta_0 = 1/10 and beta_t = 0 for t >= 1; the repaired bound gives Pr(no capture) <= 9/10, with equality.')
# the paper's worked numbers under the repaired premise: beta = b/m* in every round
for mstar, b in ((7, F(1, 1000)), (2, F(1, 1000))):
    q = b / mstar
    # least T with 1 - (1 - q)^T >= 1/2, by exact search around the log estimate
    from math import log
    T0 = int(log(0.5) / log(1 - float(q)))
    T50 = next(T for T in range(max(1, T0 - 3), T0 + 4) if 1 - (1 - q) ** T >= F(1, 2))
    print(f' m* = {mstar}, b = {b}: a batch with chance {float(q):.3e} given every history free of capture; '
          f'Pr(capture within T) >= 1/2 from T = {T50:,} on (exact).')


# ---------------------------------------------------------------------------------------------------------------- 3
print('\n== 3. Proposition 10.21(e) as stated: each replacement harmful with chance eps0')
# two seats, both terms end every round (tau = 1); each round exactly one of the two fresh holders is harmful,
# chosen uniformly and independently of the past.
tau, nL, mstar, eps0 = F(1), 2, 2, F(1, 2)
outcomes = [((1, 0), F(1, 2)), ((0, 1), F(1, 2))]          # (harmful flags of the two fresh holders, chance)
for seat in range(2):
    ok(sum(p for v, p in outcomes if v[seat] == 1) == eps0, 'each replacement harmful with chance 1/2 given the past')
mean_new = sum(p * sum(v) for v, p in outcomes)
ok(mean_new == tau * nL * eps0 == 1, 'b = tau n_L eps0 = 1')
ok(all(sum(v) < mstar for v, _ in outcomes), 'two harmful units never hold seats at once')
print(f' two seats, tau = 1, exactly one of the two fresh holders harmful each round (a fair draw, independent of the '
      f'past): each replacement is harmful with chance {eps0} given the past, b = tau n_L eps0 = {mean_new} a round, '
      f'constant; the number of harmful holders is 1 in every round, so Pr(capture within T) = 0 for every T at '
      f'm* = 2. Part (b) does not apply: B_t = 1 is not Poisson, and the entries are not independent of the seats.')
# independent replacements do not rescue the statement when the threshold exceeds the number of seats
print(' with independent replacements the statement still fails when m* > n_L: n_L = 6 seats never hold m* = 7 '
      'harmful units, whatever tau and eps0.')


# ---------------------------------------------------------------------------------------------------------------- 4
print('\n== 4. (e) repaired: the finite-seat replacement kernel')


def binom_tail(n, p, j):
    """Pr(Bin(n, p) >= j), exact."""
    return sum(F(comb(n, i)) * p ** i * (1 - p) ** (n - i) for i in range(max(j, 0), n + 1))


def next_dist(n, k, tau, eps):
    """Law of the number of harmful holders next round, from k harmful among n seats."""
    stay = 1 - tau + tau * eps            # a harmful holder is harmful next round (kept, or replaced by a harmful one)
    turn = tau * eps                      # an honest holder's seat is held by a harmful unit next round
    out = [F(0)] * (n + 1)
    for i in range(k + 1):
        pi = F(comb(k, i)) * stay ** i * (1 - stay) ** (k - i)
        for j in range(n - k + 1):
            out[i + j] += pi * F(comb(n - k, j)) * turn ** j * (1 - turn) ** (n - k - j)
    return out


# (i) the one-round floor, from every state
cnt = 0
for n in range(1, 7):
    for mst in range(1, n + 1):
        for tau in (F(1, 100), F(1, 3), F(1)):
            for eps in (F(1, 1000), F(1, 4), F(1)):
                floor_bin = binom_tail(n, tau * eps, mst)
                for k in range(n + 1):
                    d = next_dist(n, k, tau, eps)
                    ok(sum(d) == 1, 'law sums to one')
                    p_capt = sum(d[mst:])
                    ok(p_capt >= floor_bin >= (tau * eps) ** mst > 0, 'one-round floor')
                    cnt += 1
print(f' (i) from every state k (n_L <= 6, m* <= n_L, tau and eps over grids): Pr(at least m* harmful next round) >= '
      f'Pr(Bin(n_L, tau eps) >= m*) >= (tau eps)^m* > 0 in {cnt} of {cnt} cases; the floor is attained from k = 0.')
# by the seat-level law, not only the count: brute force over seat vectors for small n
for n, mst, tau, eps in ((3, 2, F(1, 3), F(1, 4)), (4, 3, F(1, 2), F(1, 5)), (2, 2, F(1), F(1, 2))):
    for sigma in product((0, 1), repeat=n):
        tot, capt = F(0), F(0)
        for nxt in product((0, 1), repeat=n):
            pr = F(1)
            for i in range(n):
                p1 = (1 - tau) * sigma[i] + tau * eps
                pr *= p1 if nxt[i] else 1 - p1
            tot += pr
            if sum(nxt) >= mst:
                capt += pr
        ok(tot == 1 and capt >= (tau * eps) ** mst, 'seat-level floor')
        ok(capt == sum(next_dist(n, sum(sigma), tau, eps)[mst:]), 'count chain agrees with the seat-level law')
print(' the count of harmful holders is a Markov chain with the same law as the seat-level kernel (brute force over '
      'seat vectors, n_L <= 4).')


def capture_within(n, mst, tau, eps_seq, start=0):
    """Exact Pr(the count reaches m* within len(eps_seq) rounds), chain killed at capture."""
    dist = [F(0)] * mst
    dist[start] = F(1)
    capt = F(0)
    for eps in eps_seq:
        new = [F(0)] * mst
        for k, pk in enumerate(dist):
            if pk == 0:
                continue
            d = next_dist(n, k, tau, eps)
            for j in range(mst):
                new[j] += pk * d[j]
            capt += pk * sum(d[mst:])
        dist = new
    return capt


# (ii) upper and lower bounds on random instances with eps_t that varies
r_up, r_lo, cnt = F(0), F(0), 0
for inst in range(250):
    n = rng.randint(1, 5)
    mst = rng.randint(1, n)
    tau = F(rng.randint(1, 10), 10)
    T = rng.randint(1, 7)
    eps_seq = [F(rng.randint(0, 8), 40) for _ in range(T)]
    exact = capture_within(n, mst, tau, eps_seq)
    p, up1, up2, surv = F(0), F(0), F(0), F(1)
    for eps in eps_seq:
        p = (1 - tau) * p + tau * eps
        up1 += comb(n, mst) * p ** mst
        up2 += comb(n, mst) * eps ** mst
        surv *= 1 - binom_tail(n, tau * eps, mst)
    ok(1 - surv <= exact <= up1 <= up2, 'floor <= exact <= C(n,m) sum p^m <= C(n,m) sum eps^m')
    cnt += 1
    if up1 > 0:
        r_up = max(r_up, exact / up1)
    if exact > 0:
        r_lo = max(r_lo, (1 - surv) / exact)
print(f' (ii) {cnt} random instances (n_L <= 5, T <= 7, eps_t varying): 1 - prod_t (1 - Pr(Bin(n_L, tau eps_t) >= m*)) '
      f'<= exact Pr(capture within T) <= C(n_L, m*) sum_t p_(t+1)^m* <= C(n_L, m*) sum_t eps_t^m* in every one; '
      f'largest exact/upper {float(r_up):.4f}, largest lower/exact {float(r_lo):.4f}.')
# the step sum_t p_{t+1}^m <= sum_t eps_t^m alone, on longer sequences
cnt = 0
for inst in range(300):
    mst = rng.randint(1, 6)
    tau = F(rng.randint(1, 20), 20)
    T = rng.randint(1, 30)
    eps_seq = [F(rng.randint(0, 20), 20) for _ in range(T)]
    p, s1, s2 = F(0), F(0), F(0)
    for eps in eps_seq:
        p = (1 - tau) * p + tau * eps
        s1 += p ** mst
        s2 += eps ** mst
    ok(s1 <= s2, 'sum p^m <= sum eps^m')
    cnt += 1
print(f'      sum_t p_(t+1)^m* <= sum_t eps_t^m* in {cnt} of {cnt} random sequences (T <= 30, m* <= 6), with equality '
      f'at tau = 1.')


def mean_hit(n, mst, tau, eps):
    """Exact mean number of rounds until the count first reaches m*, from 0 (linear system over 0..m*-1)."""
    A = [[F(0)] * mst for _ in range(mst)]
    rhs = [F(1)] * mst
    for k in range(mst):
        d = next_dist(n, k, tau, eps)
        for j in range(mst):
            A[k][j] = (F(1) if j == k else F(0)) - d[j]
    for col in range(mst):
        piv = next(r for r in range(col, mst) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        rhs[col], rhs[piv] = rhs[piv], rhs[col]
        for r in range(mst):
            if r != col and A[r][col] != 0:
                f_ = A[r][col] / A[col][col]
                for cc in range(col, mst):
                    A[r][cc] -= f_ * A[col][cc]
                rhs[r] -= f_ * rhs[col]
    return rhs[0] / A[0][0]


def poisson_hit2(tau, b):
    """The earlier text's figure: mean rounds to two at once under part (b)'s model (Poisson(b) entries a round, each
    unit's term ending with chance tau), states 0 and 1; floats, as examples/three_lines.py computes it."""
    p0, p1 = exp(-b), b * exp(-b)
    # from 0: stay 0 w.p. p0, to 1 w.p. p1; from 1: survivor w.p. 1 - tau
    a00, a01 = 1 - p0, -p1
    a10, a11 = -(tau * p0), 1 - ((1 - tau) * p0 + tau * p1)
    det = a00 * a11 - a01 * a10
    return (a11 - a01) / det


print(' (iii) the paper\'s example: n_L = 20 lineages hold seats, each replacement harmful with '
      'chance eps0 = 1/10000:')
for tau in (F(1, 100), F(1, 1000)):
    nL, eps0 = 20, F(1, 10 ** 4)
    b = tau * nL * eps0
    t2 = mean_hit(nL, 2, tau, eps0)
    q1 = binom_tail(nL, tau * eps0, 2)
    old = poisson_hit2(float(tau), float(b))
    print(f'    tau = {tau}: harmful replacements arrive at tau n_L eps0 = {float(b):.3e} a round on average; '
          f'one-round floor Pr(Bin(20, tau eps0) >= 2) = {float(q1):.3e}; exact mean rounds until two harmful units '
          f'hold seats at once (m* = 2), from none: {float(t2):.4e}  [the earlier text\'s figure, from part (b)\'s Poisson '
          f'model at the same mean: {old:.4e}]')
t7 = mean_hit(20, 7, F(1, 100), F(1, 10 ** 4))
print(f'    tau = 1/100, m* = 7 (the quorum example): exact mean rounds from none {float(t7):.3e}')
# a larger chance per replacement, to show the certainty at human scales
for eps0 in (F(1, 100), F(1, 10)):
    t2 = mean_hit(20, 2, F(1, 100), eps0)
    t7 = mean_hit(20, 7, F(1, 100), eps0)
    print(f'    tau = 1/100, eps0 = {eps0}: mean rounds to m* = 2: {float(t2):.4e}; to m* = 7: {float(t7):.4e}')
# capture is certain at constant eps0 > 0 when m* <= n_L: the floor each round is positive
q = binom_tail(20, F(1, 100) * F(1, 10 ** 4), 2)
ok(q > 0, 'positive floor')
print(f'    with eps0 constant the floor {float(q):.3e} holds in every round given every history, so '
      f'Pr(no capture within T) <= (1 - {float(q):.3e})^T -> 0: capture is certain (m* = 2 <= n_L = 20).')
# a chance per replacement that falls: eps_t = eps0/(t + 1)
print(' (iii) a chance per replacement that falls, eps_t = eps0/(t+1), n_L = 20, tau = 1/100, from none:')
for eps0 in (F(1, 10), F(1, 100)):
    for mst in (1, 2, 3):
        # float chain for long horizons (the exact chain above is checked against its bounds on short ones)
        tauf, n = 0.01, 20
        dist = [0.0] * mst
        dist[0] = 1.0
        capt, p, up1 = 0.0, 0.0, 0.0
        marks = {}
        for t in range(10 ** 5):
            eps = float(eps0) / (t + 1)
            stay, turn = 1 - tauf + tauf * eps, tauf * eps
            new = [0.0] * mst
            for k, pk in enumerate(dist):
                if pk < 1e-300:
                    continue
                # law of next count restricted to < mst
                below = 0.0
                for i in range(min(k, mst - 1) + 1):
                    pi = comb(k, i) * stay ** i * (1 - stay) ** (k - i)
                    for j in range(mst - i):
                        pj = pi * comb(n - k, j) * turn ** j * (1 - turn) ** (n - k - j)
                        new[i + j] += pk * pj
                        below += pj
                capt += pk * (1 - below)
            dist = new
            p = (1 - tauf) * p + tauf * eps
            up1 += comb(n, mst) * p ** mst
            if t + 1 in (10 ** 3, 10 ** 4, 10 ** 5):
                marks[t + 1] = capt
        zeta = {1: float('inf'), 2: 1.6449340668482264, 3: 1.2020569031595942}[mst]
        up2 = comb(n, mst) * float(eps0) ** mst * zeta
        vals = ', '.join(f'T={T:,}: {v:.3e}' for T, v in marks.items())
        print(f'    eps0 = {eps0}, m* = {mst}: Pr(capture within T) {vals}; bound C(20, m*) sum_t p_(t+1)^m* to 1e5 = '
              f'{up1:.3e}; closed form C(20, m*) sum_t eps_t^m* = {up2:.3e}')
print('    m* = 1: sum_t eps_t diverges and capture is certain; m* >= 2: sum_t eps_t^m* is finite and the chance '
      'levels off below the bound.')

print(f'\nALL PASS: {checks} exact checks.')
