"""Three lines of defense (creation, Sybil thresholds, removal) in veil's model: every number in
Section 10's block "Three lines of defense" (Propositions 10.18-10.22, the costs and containment) comes from
this script; the exact and randomized checks are in examples/three_lines_checks.py.
Run: python3 -I examples/three_lines.py

Paper inputs (Sections 7, 10 and 12; examples/round.py, examples/removal.py):
  gamma = 1/1000, s = 1/100, q = 6/100, d = 9/10, rho_A = 77/500, k = 2 authorizers, n = 100, m = 6, D = 1,
  a_t = 9/100000, records 90 at 1e-7 and 10 at 1e-5, room of 10 newcomers at u0 = 1e-5,
  removal: panels of at most 12 judges, trial cap 50, eps_W = 1/100, q_J = 1/4, s_J = 1e-4, pi_J = 423/500,
  every refusal referred; quorum N = 100 seats, Q = 67, seat cap 5 per unit, room of 2 seats.
NEW inputs, illustrative only, are marked NEW where they appear. Exact fractions where cheap; floats for exp and log.
"""
from fractions import Fraction as F
from math import comb, exp, log, log1p, ceil, floor, factorial, sqrt

def sci(x, p=3):
    return f'{float(x):.{p}e}'

def rounds_to(q, target):
    """Least t with 1 - (1 - q)^t >= target, for a constant per-round floor q."""
    return ceil(log1p(-target) / log1p(-float(q)))

print('== 0. Paper inputs')
gamma, s, q, d = F(1, 1000), F(1, 100), F(6, 100), F(9, 10)
rhoA = q + (1 - q) * (1 - d)
k = 2
iota = s + (1 - s) * rhoA**k
c = gamma * iota
n, m, D = 100, 6, F(1)
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
a = F(9, 1000) / 100
theta = a / (c * m + U)                       # common cap, Proposition 10.1
u0, Nroom = F(1, 10**5), 10
ell = a / (c * m + U + Nroom * (c + u0))      # room level, Proposition 10.4
print(f'rho_A = {rhoA}; iota (k=2) = {iota} ~ {float(iota):.6f}; c = gamma*iota = {sci(c)}')
print(f'common cap theta* = {float(theta):.4f}; room level ell = {float(ell):.4f}')

# removal: the panel power g as in examples/removal.py
epsW, qJ, sJ = F(1, 100), F(1, 4), F(1, 10**4)
piJ = (1 - q) * F(9, 10)
Kmax, Jbar = 12, 50
def tail(kk, p, t):
    return sum(comb(kk, i) * p**i * (1 - p)**(kk - i) for i in range(t, kk + 1))
best = None
for kk in range(1, Kmax + 1):
    for t in range(1, kk + 1):
        w = sJ + (1 - sJ) * tail(kk, qJ, t)
        if w <= epsW / Jbar:
            g = (1 - sJ) * tail(kk, piJ, t)
            if best is None or g > best[0]:
                best = (g, kk, t, w)
            break
g, kp, tp, wp = best
kappa = (1 - iota) * 1 * g                    # every refusal referred: pi_A = 1
print(f'panel: {kp} judges, find against at {tp}; power g = {float(g):.4f}; wrongful w = {sci(wp, 4)}; '
      f'catch kappa = (1 - iota) g = {float(kappa):.4f}')
for label, th in (('theta = 1', F(1)), ('theta = cap', theta), ('theta = room level', ell)):
    eta = gamma * iota * th
    print(f'  {label}: eta = gamma*iota*theta = {sci(eta)}; race rho = eta/(eta+kappa) = {sci(eta / (eta + kappa))}; '
          f'first-attempt floor gamma*s*theta = {sci(gamma * s * th)}')

print('\n== 1. Section 12 quorum: the Sybil threshold in units')
Nseat, Q, capseat, Rseat = 100, 67, 5, 2
z = min(2 * Q - Nseat, Nseat - Q + 1)
mstar = next(uu for uu in range(0, 100) if uu * capseat + Rseat >= z)
print(f'harmful level z = min(2Q - N, N - Q + 1) = {z}; seats of m = {m} units: {m * capseat + Rseat}; '
      f'least number of units at the harmful level m* = {mstar}; margin m* - m = {mstar - m} unit(s)')

print('\n== 2. Dose channel: P(ever) <= rho_bar * E[units ever] (Proposition 10.18)')
eta1 = gamma * iota * theta
rho_bar = eta1 / (eta1 + kappa)
for N0, B, label in ((5, F(0), 'five lives, no creation'),
                     (5, F(1, 10**4), 'five lives + creation summing to 1e-4 (NEW, delta_S-like)'),
                     (5, F(5), 'five lives + creation summing to 5 (NEW)')):
    print(f'  {label}: bound {sci(rho_bar * (N0 + B))} at the cap theta* (rho_bar = {sci(rho_bar)})')
print('  with rho_bar = 1 (a unit that is never eliminated), the bound is N0 + sum b: line 1 alone')

print('\n== 3. Necessity of line 1: the first-attempt floor (Proposition 10.20)')
# NEW: a new harmful unit enters through the room with chance beta a round and attempts at once.
for beta in (F(1, 100), F(1, 1000), F(1, 10**4)):
    qfl = beta * gamma * s * ell
    print(f'  beta = {beta} a round (NEW), room level ell: floor q = beta*gamma*s*ell = {sci(qfl)}; '
          f'1% at {rounds_to(qfl, 0.01):,} rounds, 10% at {rounds_to(qfl, 0.10):,}, 50% at {rounds_to(qfl, 0.5):,}; '
          'removal (any kappa) does not change it')
# summable creation beta_t = beta0 * r^t: the floor sum
for beta0, r in ((F(1, 100), F(99, 100)), (F(1, 100), F(999, 1000))):
    tot = beta0 / (1 - r)
    print(f'  beta_t = {beta0}*{r}^t (NEW): sum beta = {float(tot):.1f}; sum of floors = {sci(tot * gamma * s * ell)}; '
          f'dose bound rho_bar*(5 + sum b) at the room level = '
          f'{sci((gamma*iota*ell/(gamma*iota*ell+kappa)) * (5 + tot))}')

print('\n== 4. A unit that persists, with a leak (Proposition 10.19)')
for lam in (F(1), iota, F(1, 100), F(1, 1000)):
    fl_half = gamma * min(s, lam) * D / 2
    fl_add = gamma * min(s, lam) * D
    print(f'  leak lambda = {float(lam):.4f}: floor gamma*min(s,lambda)*D/2 = {sci(fl_half)} '
          f'(1% at {rounds_to(fl_half, 0.01):,}, 50% at {rounds_to(fl_half, 0.5):,} rounds); '
          f'additive (H) form {sci(fl_add)} (50% at {rounds_to(fl_add, 0.5):,})')
print('  removal that relocates: lifetime chance rho + (1 - rho)*1 = 1; removal that eliminates: rho =', sci(rho_bar))
# leak after removal decaying geometrically: outside lifetime chance <= gamma*D*lam0/(1-r)  (NEW)
for lam0, r in ((F(1), F(99, 100)), (F(1), F(999, 1000)), (F(1, 10), F(99, 100))):
    out = gamma * D * lam0 / (1 - r)
    print(f'  leak after removal lam0*r^t = {lam0}*{r}^t (NEW): outside lifetime chance <= {float(min(out, 1)):.4f}; '
          f'per-unit lifetime <= rho + (1-rho)*that = {float(min(1, rho_bar + (1 - rho_bar) * out)):.4f}')
# archival: a per-round escape chance eps_a of archived weights, potency gamma when escaped (NEW)
for eps_a in (F(1, 10**4), F(1, 10**6)):
    qa = eps_a * gamma * D
    print(f'  archive escape {eps_a} a round (NEW), potency gamma: floor {sci(qa)}; 1% at {rounds_to(qa, 0.01):,} rounds, '
          f'50% at {rounds_to(qa, 0.5):,}; with potency falling by 1% a round: lifetime <= {sci(qa / F(1, 100))}')

print('\n== 5. Threshold channel (Proposition 10.21)')
def pois_tail(mu, j):
    """P(Poisson(mu) >= j), summed from j upward (no cancellation for small mu)."""
    if j <= 0:
        return 1.0
    term = exp(-mu) * mu**j / factorial(j)
    tot, i = 0.0, j
    while term > 1e-300 and i < j + 2000:
        tot += term
        i += 1
        term *= mu / i
    return min(1.0, tot)
def pois_pmf(mu, i):
    return exp(-mu) * mu**i / factorial(i)
# (a) patient coalition, no conduct-blind turnover: crossing iff total created >= m* - N0
print(' (a) patient coalition, no turnover, N0 = 0, threshold m* = 7:')
for B in (0.1, 1.0, 3.0):
    print(f'    expected creations ever B = {B}: independent (Poisson) {pois_tail(B, 7):.3e}; '
          f'worst case for any dependence (Markov) min(1, B/7) = {min(1, B / 7):.4f}')
print('    N0 = m = 6 (the assumed adversary), m* = 7: one creation crosses; P = 1 - exp(-B):',
      ', '.join(f'B={B}: {1 - exp(-B):.4f}' for B in (1e-4, 1e-2, 1.0)))
# (b) turnover tau, Poisson creation b: stationary law Poisson(b/tau); exact check of the fixed point
def step_dist(dist, tau, b, cap=60):
    """One round: binomial thinning with survival 1 - tau, then Poisson(b) arrivals; truncated at cap."""
    out = [0.0] * (cap + 1)
    thin = [0.0] * (cap + 1)
    for i, pi in enumerate(dist):
        if pi == 0.0:
            continue
        for j in range(i + 1):
            thin[j] += pi * comb(i, j) * (1 - tau)**j * tau**(i - j)
    arr = [pois_pmf(b, j) for j in range(cap + 1)]
    for i, pi in enumerate(thin):
        if pi == 0.0:
            continue
        for j in range(cap + 1 - i):
            out[i + j] += pi * arr[j]
    return out
tau, b = 0.01, 0.01   # NEW
dist = [pois_pmf(b / tau, i) for i in range(61)]
nxt = step_dist(dist, tau, b)
err = max(abs(x - y) for x, y in zip(dist, nxt))
print(f' (b) turnover tau = {tau} and Poisson(b = {b}) creation a round (NEW): Poisson(b/tau) is a fixed point, '
      f'largest change in one step {err:.2e}')
# mean hitting time of m* from 0 (killed chain on 0..m*-1), Gaussian elimination in floats
def hit_time(tau, b, mst):
    nS = mst
    A = [[0.0] * nS for _ in range(nS)]
    rhs = [1.0] * nS
    for i in range(nS):
        A[i][i] += 1.0
        for j in range(i + 1):                      # j survivors
            pj = comb(i, j) * (1 - tau)**j * tau**(i - j)
            for l in range(nS - j):                 # l arrivals, stay below m*
                A[i][j + l] -= pj * pois_pmf(b, l)
    for col in range(nS):                           # solve A h = rhs
        piv = max(range(col, nS), key=lambda r_: abs(A[r_][col]))
        A[col], A[piv] = A[piv], A[col]; rhs[col], rhs[piv] = rhs[piv], rhs[col]
        for r_ in range(nS):
            if r_ != col and A[r_][col] != 0.0:
                f_ = A[r_][col] / A[col][col]
                for cc in range(col, nS):
                    A[r_][cc] -= f_ * A[col][cc]
                rhs[r_] -= f_ * rhs[col]
    return [rhs[i] / A[i][i] for i in range(nS)][0]
for (tau_, b_) in ((0.01, 0.01), (0.01, 0.001), (0.001, 0.001)):
    times = ', '.join(f'm*={ms}: {hit_time(tau_, b_, ms):.3e}' for ms in (1, 2, 3, 5, 7))
    print(f'    tau = {tau_}, b = {b_} (NEW; mean present b/tau = {b_ / tau_:g}): mean rounds to first reach m*: {times}')
print('    with constant b > 0 every finite m* is reached with chance one (per-round floor P(Poisson(b) >= m*) > 0)')
# decaying creation b_t = c0/(t+1): exact chance of crossing within T (killed chain), and the analytic bound
def cross_prob(c0, tau, mst, T, start=0):
    """Exact P(N reaches m* within T rounds), N_{t+1} = Thin(N_t) + Poisson(c0/(t+1)), killed at m*."""
    dist = [0.0] * mst
    dist[start] = 1.0
    crossed = 0.0
    for t in range(T):
        bt = c0 / (t + 1)
        new = [0.0] * mst
        arr = [pois_pmf(bt, l) for l in range(mst)]
        for i, pi in enumerate(dist):
            if pi < 1e-300:
                continue
            for j in range(i + 1):
                pj = pi * comb(i, j) * (1 - tau)**j * tau**(i - j)
                for l in range(mst - j):
                    new[j + l] += pj * arr[l]
                crossed += pj * pois_tail(bt, mst - j)     # P(arrivals >= m* - j), summed upward
        dist = new
    return crossed
def cross_bound(c0, tau, mst, T):
    mu, tot = 0.0, 0.0
    for t in range(T):
        bt = c0 / (t + 1)
        mu = (1 - tau) * mu + bt               # mean of N_{t+1}
        tot += bt * mu**(mst - 1) / factorial(mst - 1)
    return tot
print(' (b) decaying creation b_t = c0/(t+1) (NEW), turnover tau = 0.01: chance of ever crossing m*')
for c0 in (0.01, 0.1):
    for mst in (1, 2, 3):
        vals = ', '.join(f'T={T:,}: {cross_prob(c0, 0.01, mst, T):.3e}' for T in (10**3, 10**4, 10**5))
        bnd = cross_bound(c0, 0.01, mst, 10**5)
        zeta = sum((c0 / (t + 1))**mst for t in range(10**6)) + (c0**mst) / ((mst - 1) * 10**(6 * (mst - 1))) if mst > 1 else float('inf')
        closed = zeta / (factorial(mst - 1) * 0.01**(mst - 1))
        print(f'    c0 = {c0}, m* = {mst}: {vals}; bound sum_t b_t mu_t^(m*-1)/(m*-1)! to 1e5 = {bnd:.3e}; '
              f'closed form sum_t b_t^m*/((m*-1)! tau^(m*-1)) = {closed:.3e}')
print('    m* = 1: sum b_t diverges, the chance tends to one (1 - exp(-c0*H_T)); m* >= 2: sum b_t^m* converges and the '
      'chance levels off')
print(' (b) same, patient coalition (tau = 0): chance of crossing m* = 2 within T rounds')
for c0 in (0.01, 0.1):
    vals = ', '.join(f'T={T:,}: {cross_prob(c0, 0.0, 2, T):.3e}' for T in (10**3, 10**4, 10**5))
    print(f'    c0 = {c0}: {vals} (total created ~ Poisson(c0*H_T), H_T harmonic, unbounded)')
# (c) correlated creation: B_t in {0, m*} with E[B_t] = b_t
print(' (c) correlated creation (one cause makes m* units at once), E[B_t] = b_t:')
for mst in (2, 7):
    for b_ in (1e-3, 1e-4):
        pc = b_ / mst
        pi_ = pois_tail(b_, mst)
        print(f'    m* = {mst}, b = {b_} (NEW): per-round crossing chance {pc:.2e} (correlated) against '
              f'{pi_:.2e} (independent Poisson); 50% at {rounds_to(pc, 0.5):,} rounds against '
              f'{rounds_to(pi_, 0.5):,}')

print('\n== 6. Defense in depth per round (Proposition 10.22)')
for p in (F(1, 10), F(1, 100)):
    for sc in (F(0), F(1, 1000), F(1, 100)):
        joint = sc + (1 - sc) * p**3
        print(f'  three lines each failing with chance {p}, common cause {sc}: all fail with chance {float(joint):.3e} '
              f'(independent {float(p**3):.1e}; Frechet upper bound {float(p)}; lower bound {float(max(0, 3*p - 2))})')
# common-cause floor over an unbounded horizon (NEW): s_c = 1e-4 a round, harm 1/10 given all fail
qc = F(1, 10**4) * F(1, 10)
print(f'  a common cause of chance 1e-4 a round failing all three, then harm 1/10 (NEW): floor {sci(qc)}; '
      f'1% at {rounds_to(qc, 0.01):,} rounds, 50% at {rounds_to(qc, 0.5):,}')

print('\n== 7. Removal selects (Section 11 "Removal selects", recomputed)')
mass = {'A': (F(9, 10), F(4, 5)), 'B': (F(1, 10), F(1, 10))}
for rnd in range(3):
    tot = sum(mm for mm, _ in mass.values())
    avg = sum(mm * dd for mm, dd in mass.values()) / tot
    print(f'  after {rnd} round(s) of removal: share of B {mass["B"][0] / tot} ; average detection {float(avg):.4f}')
    mass = {kk: (mm * (1 - dd), dd) for kk, (mm, dd) in mass.items()}
# two types created at the same rate; per-unit lifetime chances and stationary shares (NEW kappa_B)
etaR = gamma * iota * theta
for kB in (kappa, kappa / 100, F(0)):
    rhoB = etaR / (etaR + kB) if etaR + kB > 0 else F(1)
    share = 'all of it' if kB == 0 else f'{float((1/kB) / (1/kappa + 1/kB)):.4f}'
    print(f'  type B with catch {float(kB):.4f}: per-unit lifetime chance {sci(rhoB)} (type A {sci(etaR/(etaR+kappa))}); '
          f'B share of the dormant-free attacking population at equal creation: {share}')

print('\n== 8. What the lines cost the honest (Section 10, costs to the honest)')
# successors under a per-creation floor eps0: decaying charges delta_S/(i(i+1)) vs even charges
deltaS = F(1, 10**4)   # NEW, illustrative
for eps0 in (F(1, 10**6), F(1, 10**7), F(1, 10**8)):
    idec = max(i for i in range(1, 10**6) if eps0 * i * (i + 1) <= deltaS) if eps0 * 2 <= deltaS else 0
    # the paper's charges by lineage: the i-th successor of the l-th lineage gets delta_S/(l(l+1) i(i+1))
    pairs, lins = 0, 0
    for l in range(1, 10**4):
        if eps0 * l * (l + 1) * 2 > deltaS:
            break
        lins += 1
        pairs += max(i for i in range(1, 10**4) if eps0 * l * (l + 1) * i * (i + 1) <= deltaS)
    print(f'  delta_S = {deltaS} (NEW), floor eps0 = {eps0} per creation: any charges of at least eps0 certify at most '
          f'{floor(deltaS / eps0):,} creations over all time (even charges reach it); one index delta_S/(i(i+1)): '
          f'{idec}; the paper\'s charges by lineage delta_S/(l(l+1) i(i+1)): {pairs} successors over {lins} lineages')
# turnover: honest tenure and replacements; replacements are creations
for tauL in (F(1, 100), F(1, 1000)):
    nL, eps0 = 20, F(1, 10**4)  # NEW
    brep = tauL * nL * eps0
    print(f'  conduct-blind term tau = {tauL} a round: honest tenure 1/tau = {int(1 / tauL)} rounds; '
          f'{nL} lineages replaced at {float(tauL * nL):.2f} a round; each new one harmful with {eps0} (NEW): '
          f'creation b = {sci(brep)} a round, constant, so every threshold is crossed in the end '
          f'(m* = 2, independent Poisson creation, terms ending at tau: mean rounds to two at once '
          f'{hit_time(float(tauL), float(brep), 2):.3e})')
# mimicry: weeding dormant units at rate kappa_d costs the honest at least kappa_d - eta_TV a round
for kd, etv in ((F(1, 100), F(0)), (F(1, 100), F(1, 200))):
    hon = kd - etv
    print(f'  weeding dormant units at {kd} a round with record distance eta_TV = {etv}: honest removal >= {hon} a round; '
          f'an honest unit survives 100 rounds with chance <= {float((1 - hon)**100):.4f}')

print('\n== 8b. Containment: a smaller potency gamma_t (Section 10, containment paragraph)')
# a persistent unit served under the checks: floor gamma_t * s * D per round (additive form), D = 1
base = gamma * s * D
for fac in (F(1), F(1, 10), F(1, 100)):
    qq = base * fac
    print(f'  gamma times {fac}: floor {sci(qq)}; 1% at {rounds_to(qq, 0.01):,} rounds, 50% at {rounds_to(qq, 0.5):,}; '
          'harm still certain')
for r in (F(99, 100), F(999, 1000)):
    tot = base / (1 - r)
    up1 = gamma * iota * theta / (1 - r)                       # one unit at the cap, no removal: sum_t gamma_t iota theta*
    beta = F(1, 100)                                           # NEW: entries that persist at the cap, no removal
    upE = gamma * iota * theta * (1 / (1 - r) + beta * r / (1 - r)**2)   # sum_t (1 + beta t) gamma r^t iota theta*
    print(f'  gamma_t = gamma*{r}^t (NEW): the floors sum to {sci(tot)} (finite), and a unit at the cap with no removal '
          f'has lifetime chance at most sum_t gamma_t*iota*theta* = {sci(up1)}; with entries at beta = 1/100 a round that '
          f'persist at the cap, at most {sci(min(1, upE))}')
# gamma_t = gamma/(t+1): sum diverges; harm certain, slowly. Survival product exp(-gamma s D H_T)
from math import log as _ln
for T in (10**4, 10**8, 10**16):
    HT = _ln(T) + 0.5772156649
    print(f'  gamma_t = gamma/(t+1) (NEW): chance of a harm within {T:.0e} rounds at least {1 - exp(-float(base) * HT):.3e} '
          '(the sum diverges, so harm is certain)')

print('\n== 9. Cross-check of the reading of Wang (2026, Theorem 2, Poisson offspring)')
def wang_R(RA, p):
    h = 1.0
    for _ in range(200000):
        h2 = (1 - p) * exp(RA * (h - 1))
        if abs(h2 - h) < 1e-15:
            break
        h = h2
    return 1 - h
for RA, p in ((0.6, 0.005), (1.0, 0.005), (1.4, 0.005), (1.4, 1e-5), (0.6, 1e-5)):
    print(f'  R_A = {RA}, p = {p}: chance of harm anywhere in the tree {wang_R(RA, p):.4%}')
xi = 0.5
for _ in range(10000):
    xi = exp(1.4 * (xi - 1))
print(f'  R_A = 1.4: non-extinction 1 - xi = {1 - xi:.4%}; subcritical bound p/(1-R_A) at R_A = 0.6, p = 1e-5: {1e-5/0.4:.3e}')
print('  Under the lineage count (Section 6) every configuration derived from a lineage is that lineage: a tree of')
print('  derived configurations is one unit, so the branching floor applies only to new lineages that escape the count.')
