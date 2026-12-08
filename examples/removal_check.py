"""Exact and Monte Carlo checks of removal on incrimination (Sections 7 and 10; Section S1). R1 is the race
(Proposition 7.19), R2 the lives (Proposition 7.20), R3 and R4 the panels and the honest
window (Section 7). Run: python3 -I removal_check.py  (about a minute)
Sections:
  1. R1 race bound on random adaptive trees (exact fractions) and its converse race_ge.
  2. R2a lives one after another on random adaptive trees (exact).
  3. R2 for concurrent fronts with a common blind round: the worst adversary by exact dynamic programming
     (stationary values, exact fractions), against M eta/(eta+kappa), 1 - (kappa/(eta+kappa))^M and M eta/kappa;
     the adversary that foresees blind rounds.
  4. R2b with laundering, exit at the cap, re-entry and renewal: Monte Carlo of the full model.
  5. R3 panels: unanimity power against w^a; threshold panels (exact binomial tails).
  6. The algebra of the Lean statements on random rationals.
  7. R3/R4 the honest window: Monte Carlo of the number of rounds to the trial cap.
"""
from fractions import Fraction as F
from math import comb, log, ceil
import random

rng = random.Random(20261203)
fails = 0


def check(cond, what):
    global fails
    if not cond:
        fails += 1
        print('FAIL', what)


def rfrac(lo=0, hi=1, den=97):
    return F(rng.randint(int(lo * den), int(hi * den)), den)


# ------------------------------------------------------------------ 1. race bound on adaptive trees
# alphabet: 0 harm, 1 catch, 2 and 3 neither (two of them, so that the law can adapt to which one happened)
def random_law(eta, kap, wait_prob=F(1, 5)):
    """A random law at a history: harm H and catch C with kap*H <= eta*C (sometimes H = C = 0: waiting)."""
    if rng.random() < float(wait_prob):
        H, C = F(0), F(0)
    else:
        C = kap + (1 - kap) * rfrac() * F(1, 2)
        C = min(C, F(1))
        Hmax = min(eta * C / kap if kap > 0 else F(1), 1 - C)
        H = Hmax * rfrac()
    rest = 1 - H - C
    x = rfrac()
    return [H, C, rest * x, rest * (1 - x)]


def race_value(depth, eta, kap, memo_seed):
    """raceHarm over `depth` attempts on a random adaptive tree (law drawn per history)."""
    def go(n, h):
        if n == 0:
            return F(0)
        law = random_law(eta, kap)
        return law[0] + law[2] * go(n - 1, h + (2,)) + law[3] * go(n - 1, h + (3,))
    return go(depth, ())


worst = 0.0
for it in range(150):
    eta = rfrac(0, F(1, 2))
    kap = rfrac(F(1, 97), 1)
    v = race_value(8, eta, kap, it)
    bound = eta / (eta + kap)
    check(v <= bound, f'race {eta} {kap} {v}')
    if bound > 0:
        worst = max(worst, float(v / bound))
print(f'1. race_le: 150 random adaptive trees of depth 8, exact; largest value/bound {worst:.4f}')
# constant laws attain the bound in the limit
eta, kap = F(1, 10), F(3, 10)
v = sum(eta * (1 - eta - kap)**t for t in range(200))
print(f'   constant eta = 1/10, kappa = 3/10: 200 attempts give {float(v):.6f} against {float(eta / (eta + kap)):.6f}')
# converse race_ge on random sequences
for it in range(2000):
    eta = rfrac(0, F(1, 2))
    T = rng.randint(0, 30)
    kap = [rfrac(0, 1 - eta) for _ in range(T)]
    val, surv = F(0), F(1)
    for t in range(T):
        val += eta * surv
        surv *= 1 - eta - kap[t]
    check(1 - (1 - eta)**T - sum(kap) <= val, 'race_ge')
print('   race_ge: 2,000 random sequences, exact')


# ------------------------------------------------------------------ 2. lives one after another
def lives_value(M, depth, eta, kap):
    def go(M, n):
        if M == 0 or n == 0:
            return F(0)
        law = random_law(eta, kap)
        return law[0] + law[1] * go(M - 1, n - 1) + (law[2] + law[3]) * go(M, n - 1)
    return go(M, depth)


worst = 0.0
for it in range(150):
    eta = rfrac(0, F(1, 2))
    kap = rfrac(F(1, 97), 1)
    M = rng.randint(1, 4)
    v = lives_value(M, 9, eta, kap)
    b1 = 1 - (kap / (eta + kap))**M
    check(v <= b1, 'lives_le')
    check(b1 <= M * eta / (eta + kap), 'lives_le_mul')
    if b1 > 0:
        worst = max(worst, float(v / b1))
print(f'2. lives_le and lives_le_mul: 150 random adaptive trees, exact; largest value/bound {worst:.4f}')


# ------------------------------------------------------------------ 3. concurrent fronts, worst adversary, exact
def concurrent_value(M, s, rhok, gth, r, seer=False):
    """Stationary worst-case chance of a harm when M fronts (= lives) are present at once and each round the
    adversary chooses how many attack. Blind round (chance s): every attacker escapes, none is caught. Otherwise each
    attacker independently escapes with chance rhok, else is intercepted and removed with chance r. An escaped
    attempt harms with chance gth. Waiting changes nothing in the stationary value. seer: attacks only in blind
    rounds (then the value is 1 for every M >= 1)."""
    h1 = rhok * gth
    c1 = (1 - rhok) * r
    n1 = 1 - h1 - c1
    V = [F(0)]
    best_j = [0]
    for ell in range(1, M + 1):
        if seer:
            V.append(F(1))
            best_j.append(ell)
            continue
        best = None
        for j in range(1, ell + 1):
            H = s * (1 - (1 - gth)**j) + (1 - s) * (1 - (1 - h1)**j)
            P0 = s * (1 - gth)**j + (1 - s) * n1**j
            rest = sum((1 - s) * comb(j, i) * c1**i * n1**(j - i) * V[ell - i] for i in range(1, j + 1))
            val = (H + rest) / (1 - P0)
            if best is None or val > best:
                best, bj = val, j
        V.append(best)
        best_j.append(bj)
    return V, best_j


s, rho, gamma = F(1, 100), F(77, 500), F(1, 1000)
for k in (2, 3):
    rhok = rho**k
    iota = s + (1 - s) * rhok
    # the power of the worked panel exactly (examples/removal.py: 12 judges, find against at 10, s_J = 1/10^4)
    pJ = F(94, 100) * F(9, 10)
    g_exact = (1 - F(1, 10**4)) * sum(comb(12, i) * pJ**i * (1 - pJ)**(12 - i) for i in range(10, 13))
    for r in (g_exact, F(1, 10), F(1, 100)):
        V, bj = concurrent_value(5, s, rhok, gamma, r)
        eta = gamma * iota
        kap = (1 - iota) * r
        b_union = 5 * eta / (eta + kap)
        check(V[5] <= b_union, 'concurrent')
        print(f'3. k = {k}, r = {float(r)}: worst adversary with 5 fronts {float(V[5]):.4e} (attacks with {bj[5]}); '
              f'5 eta/(eta+kappa) = {float(b_union):.4e}, 1-(kappa/(eta+kappa))^5 = '
              f'{float(1 - (kap / (eta + kap))**5):.4e}, 5 eta/kappa = {float(5 * eta / kap):.4e}')
cnt = 0
for it in range(300):
    s_ = rfrac(0, F(1, 5))
    rhok = rfrac(0, F(1, 2))
    gth = rfrac(F(1, 97), 1)
    r = rfrac(F(1, 97), 1)
    M = rng.randint(1, 6)
    V, _ = concurrent_value(M, s_, rhok, gth, r)
    iota = s_ + (1 - s_) * rhok
    eta, kap = gth * iota, (1 - iota) * r
    check(V[M] <= M * eta / (eta + kap), 'concurrent random')
    check(V[M] <= 1, 'concurrent <= 1')
    cnt += 1
print(f'   {cnt} random parameter sets (s <= 1/5, any pass chance, potency and r; 1 to 6 fronts): the worst adversary '
      f'stays within M eta/(eta+kappa) in all')
V, _ = concurrent_value(5, s, rho**3, gamma, F(7219, 10000), seer=True)
print(f'   foreseen blind rounds: value {V[5]} for every number of fronts (never caught), against the bound above')


# ------------------------------------------------------------------ 4. Monte Carlo: laundering, exit, re-entry, renewal
def mc_full(runs, rounds, M0, lam, s, rhok, gth, r, Jbar, launder_to, seed):
    """Fronts: each holds a trial count. A front launders (benign suspicious requests, each referred and acquitted)
    until it has `launder_to` trials, then attacks every round. Intercepted attempts go to trial (power r); at
    Jbar trials a front exits with its deposit returned and re-enters at once as a fresh front (lives are
    forfeits, not identities). New lives arrive at rate lam per round (Bernoulli). Blind rounds are common to all.
    Returns the fraction of runs with a harm, and the mean number of forfeits."""
    R = random.Random(seed)
    harmed = 0
    forfeits_total = 0
    for _ in range(runs):
        lives = M0
        fronts = [0] * lives   # trial counts
        hit = False
        forfeits = 0
        for t in range(rounds):
            if lam and R.random() < lam:
                lives += 1
                fronts.append(0)
            if not fronts:
                if lam == 0:
                    break
                continue
            blind = R.random() < s
            nxt = []
            for tc in fronts:
                if tc < launder_to:              # laundering round: a benign request referred and acquitted
                    nxt.append(tc + 1)
                    continue
                if blind or R.random() < rhok:   # escaped
                    if R.random() < gth:
                        hit = True
                    nxt.append(tc)
                    continue
                tc += 1                          # intercepted: a trial
                if R.random() < r:
                    forfeits += 1                # found against: removed, deposit forfeited
                    continue
                if tc >= Jbar:                   # at the cap: exit, deposit returned, re-enter fresh
                    nxt.append(0)
                    continue
                nxt.append(tc)
            fronts = nxt
            if hit:
                break
        harmed += hit
        forfeits_total += forfeits
    return harmed / runs, forfeits_total / runs


gth = F(1, 20)   # a larger potency per attempt than the example, so that harms are seen in a feasible run count
for (k, r, lam, launder) in ((3, 0.7219, 0, 49), (3, 0.7219, 0, 0), (2, 0.3, 0.01, 49)):
    rhok = float(rho**k)
    iota = 0.01 + 0.99 * rhok
    eta, kap = float(gth) * iota, (1 - iota) * r
    rounds = 2000
    p, fo = mc_full(20000, rounds, 5, lam, 0.01, rhok, float(gth), r, 50, launder, 7 + k)
    lives = 5 + lam * rounds
    bound = lives * eta / kap
    se = (p * (1 - p) / 20000) ** 0.5
    check(p <= bound + 3 * se, 'mc full model')
    print(f'4. k = {k}, r = {r}, renewal {lam}/round, launder to {launder} of 50 trials: P(harm within {rounds}) = '
          f'{p:.4f} +- {se:.4f}; bound (lives eta/kappa) = {bound:.4f} with {lives:g} lives; mean forfeits {fo:.2f}')


# ------------------------------------------------------------------ 5. panels
qJ, piJ, epsW = F(1, 4), F(423, 500), F(1, 100)
a = log(float(piJ)) / log(float(qJ))


def tail(kk, p, t):
    return sum(comb(kk, i) * p**i * (1 - p)**(kk - i) for i in range(t, kk + 1))


for j in list(range(1, 200)) + [10**3, 10**4, 10**6, 10**9]:
    w = epsW / (j * (j + 1))
    kj = ceil(log(1 / float(w)) / log(4))
    while qJ**kj > w:
        kj += 1
    while kj > 1 and qJ**(kj - 1) <= w:
        kj -= 1
    check(float(piJ**kj) <= float(w)**a * (1 + 1e-12), 'unanimity')
print(f'5. unanimity_power_le: power pi_J^k_j <= w_j^{a:.4f} at 203 trial indices (the least unanimous panel)')
# Hoeffding sufficient panel size for threshold rules, against the exact least size
lam_ = (qJ + piJ) / 2
for w in (F(1, 100), F(1, 10**4), F(1, 10**8)):
    khoef = ceil(2 * log(1 / float(w)) / float(piJ - qJ)**2)
    t = ceil(lam_ * khoef)
    check(tail(khoef, qJ, t) <= w, 'hoeffding wrongful')
    check(tail(khoef, piJ, t) >= 1 - w, 'hoeffding power')
    print(f'   threshold panel by Hoeffding for w = {float(w):.0e}: {khoef} judges at {t}: wrongful '
          f'{float(tail(khoef, qJ, t)):.2e}, miss {float(1 - tail(khoef, piJ, t)):.2e}')

# ------------------------------------------------------------------ 6. algebra of the statements
for it in range(5000):
    c, kap = rfrac(F(1, 97), 1, 997), rfrac(F(1, 97), 1, 997)
    M = F(rng.randint(1, 20))
    L = rfrac(0, 1) * M * F(96, 97)
    th = rfrac(0, 5)
    lhs = M * (c * th / (c * th + kap)) <= L
    rhs = th <= L * kap / (c * (M - L))
    check(lhs == rhs, 'once_cap_iff')
    T, DR = F(rng.randint(0, 200)), rfrac(0, 1) / 1000
    ell = L / (T * DR + M * c / kap) if T * DR + M * c / kap > 0 else F(0)
    check(T * DR * ell + M * (c * ell / (c * ell + kap)) <= L, 'removal_level_feasible')
    if L > 0 and T > 0:
        mP = F(rng.randint(1, 10))
        A = L / (T * (DR + c * mP))
        B = L / (T * DR + M * c / kap)
        check((A <= B) == (M <= T * mP * kap), 'removal_level_ge_iff')
    s1, s2 = sorted([rfrac(), rfrac()])
    p1, p2 = sorted([rfrac(), rfrac()])
    kk = rng.randint(0, 6)
    rr = rfrac()
    check((1 - s2) * (1 - p2**kk) * rr <= (1 - s1) * (1 - p1**kk) * rr, 'catch_antitone')
print('6. once_cap_iff, removal_level_feasible, removal_level_ge_iff, catch_antitone: 5,000 random rational cases')

# ------------------------------------------------------------------ 7. the honest window
R = random.Random(11)
for psi, piH in ((0.0199, 1.0), (0.134, 1.0), (0.0199, 0.05)):
    Jbar = 50
    times = []
    for _ in range(4000):
        t, trials = 0, 0
        p = psi * piH
        while trials < Jbar:
            # rounds until the next referral: geometric
            u = R.random()
            t += int(log(u) / log(1 - p)) + 1
            trials += 1
        times.append(t)
    mean = sum(times) / len(times)
    first = sorted(min(R.choice(times) for _ in range(94)) for _ in range(200))[100]
    print(f'7. honest referral rate {psi * piH:.5f}/round: mean rounds to {Jbar} trials {mean:.0f} '
          f'(formula {Jbar / (psi * piH):.0f}); median first of 94 parties {first}')
    check(abs(mean - Jbar / (psi * piH)) < 0.05 * Jbar / (psi * piH), 'window mean')

print('\nfailures:', fails)
