"""Worked example of removal on incrimination (Section 7 and Proposition 10.5), exact fractions where possible.
Run: python3 -I examples/removal.py

Inputs of Sections 7 and 10: n = 100, m = 6 (five fronts and the unit of unlinked names, xi = 0), gamma = 1/1000,
s = 1/100, q = 6/100, d = 9/10, f = 1/100, allowance L = 9/1000, T = 100 rounds (a = 9/100000); Section 10's records
(90 parties at u = 1e-7, 10 at 1e-5, the unlinked unit among them); a room of 10 newcomers at u0 = 1e-5; eps_W = 1/100,
q_J = 1/4; the judges' common-cause floor s_J = 1e-4 of Section S1.
NEW inputs, illustrative only:
  d_J = 9/10, an honest judge's chance to find against an intercepted deliberate attempt; a judge is adversarial (and
  acquits) with chance q, so a judge finds against a guilty party with chance pi_J = (1 - q) d_J = 423/500;
  panels of at most 12 judges, any threshold; even charges eps_W/Jbar per trial with a trial cap Jbar = 50;
  referral of refusals to trial: every refusal (pi_A = pi_H = 1), or by evidence (pi_A = 9/10, pi_H = 1/100);
  the adversary's capital never grows, so its lives are its five fronts: M = 5.
"""
from fractions import Fraction as F
from math import comb, log, ceil

# ---------------------------------------------------------------- inputs
n, m, xi = 100, 6, 0
mP = m - xi - 1                      # priced fronts (deposits); the unlinked unit is free
gamma, s, q, d, f = F(1, 1000), F(1, 100), F(6, 100), F(9, 10), F(1, 100)
eps, delta, T = F(1, 100), F(1, 1000), 100
L = eps - delta
a = L / T
rho = q + (1 - q) * (1 - d)          # one authorizer's pass chance, 77/500
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
u0, N = F(1, 10**5), 10
epsW, qJ, sJ = F(1, 100), F(1, 4), F(1, 10**4)
dJ = F(9, 10)                        # NEW
piJ = (1 - q) * dJ                   # NEW: 423/500
Kmax, Jbar = 12, 50                  # NEW
M = mP                               # NEW: lives = fronts, no income


def fl(x, p=4):
    return round(float(x), p)


def sci(x):
    return f'{float(x):.3e}'


def tail(k, p, t):
    """P(Binomial(k, p) >= t), exact."""
    return sum(comb(k, i) * p**i * (1 - p)**(k - i) for i in range(t, k + 1))


def best_panel(wmax, K, sJ):
    """Panel (k <= K, threshold t) with wrongful chance sJ + (1 - sJ) P(Bin(k, qJ) >= t) <= wmax and the most power
    (1 - sJ) P(Bin(k, piJ) >= t); returns (power, k, t, wrongful) or None."""
    best = None
    for k in range(1, K + 1):
        for t in range(1, k + 1):
            w = sJ + (1 - sJ) * tail(k, qJ, t)
            if w <= wmax:
                g = (1 - sJ) * tail(k, piJ, t)
                if best is None or g > best[0]:
                    best = (g, k, t, w)
                break
    return best


print('== 1. Interception (Section 7)')
iota = {k: s + (1 - s) * rho**k for k in (2, 3)}
for k in (2, 3):
    print(f'k = {k}: escape iota = {fl(iota[k], 6)}; intercepted 1 - iota = {fl(1 - iota[k], 6)}; '
          f'c = gamma*iota = {sci(gamma * iota[k])}')

print('\n== 2. Panels and the power g of a trial')
k1 = ceil(log(2 / float(epsW)) / log(1 / float(qJ)))
print(f'decaying charges of Section 7, first trial, unanimity: {k1} judges, power pi_J^{k1} = {fl(piJ**k1)}')
pan = best_panel(epsW / Jbar, Kmax, sJ)
g, kp, tp, wp = pan
print(f'even charges with Jbar = {Jbar} (charge {sci(epsW / Jbar)} = {fl(epsW / Jbar / sJ, 2)} s_J): best panel of at most '
      f'{Kmax}: {kp} judges, find against at {tp} or more; wrongful {sci(wp)}, power g = {fl(g)}')
for J in (10, 25):
    b = best_panel(epsW / J, Kmax, sJ)
    print(f'  (Jbar = {J}: {b[1]} judges at {b[2]}, power {fl(b[0])})')
print(f'trial cap from s_J alone: Jbar <= eps_W/s_J = {epsW / sJ}; the decaying charges of Section 7 stop near '
      f'sqrt(eps_W/s_J) = {fl((epsW / sJ) ** 0.5, 1)} trials')
alpha = log(float(piJ)) / log(float(qJ))
print(f'unanimity with s_J = 0 (Section 7 panels, charge eps_W/(j(j+1))): power bound w^a, a = {fl(alpha)}')
for j in (1, 10, 1000, 10**6):
    w = epsW / (j * (j + 1))
    kj = ceil(log(1 / float(w)) / log(1 / float(qJ)))
    print(f'  trial {j}: {kj} judges, power {fl(float(piJ)**kj)} <= {fl(float(w)**alpha)}')


def least_threshold(w, target):
    for k in range(1, 300):
        for t in range(1, k + 1):
            if tail(k, qJ, t) <= w:
                if tail(k, piJ, t) >= target:
                    return k, t, tail(k, piJ, t)
                break


print('threshold panels with s_J = 0 keep power 9/10 at every trial:')
for j in (1, 10, 1000, 10**6):
    kk, tt, gg = least_threshold(epsW / (j * (j + 1)), F(9, 10))
    print(f'  trial {j}: {kk} judges, find against at {tt} or more, power {fl(gg)}')

print('\n== 3. The removal chance r, the catch kappa and the race (R1, R2)')
cases = {'every refusal referred': (F(1), F(1)), 'referral by evidence': (F(9, 10), F(1, 100))}
for name, (piA, piH) in cases.items():
    r = piA * g
    for k in (2, 3):
        kap = (1 - iota[k]) * r
        eta = gamma * iota[k]                       # at exposure theta = 1
        race = eta / (eta + kap)
        print(f'{name}, k = {k}: r = {fl(r)}, kappa = {fl(kap)}; at theta = 1: eta = {sci(eta)}, '
              f'eta/(eta+kappa) = {sci(race)}; M = {M} lives charged once: {sci(M * race)} '
              f'({fl(100 * M * race / L, 2)}% of L)')

print('\n== 4. What the honest pay (R3, R4)')
for k in (2, 3):
    psi0 = 1 - (1 - f)**k
    psiq = 1 - ((1 - q) * (1 - f))**k
    print(f'k = {k}: an honest request refused with chance psi = {fl(psi0)} (honest authorizers), '
          f'{fl(psiq)} (adversarial authorizers refusing at will)')
    for name, (piA, piH) in cases.items():
        print(f'   {name}: expected removal-backed window Jbar/(psi pi_H) = {fl(Jbar / (psi0 * piH), 0)} rounds '
              f'({fl(Jbar / (psiq * piH), 0)} with framing)')
print(f'lifetime wrongful-finding chance at most Jbar * {sci(wp)} = {fl(Jbar * wp, 5)} <= eps_W = {float(epsW)}; '
      f'expected wrongful forfeit at most eps_W * b')
print(f'laundering: an adversary that spends its {Jbar} trials on benign suspicious requests is found against '
      f'with chance at most {fl(Jbar * wp, 5)}; without a rule past the cap it then attacks with kappa = 0')
eta3 = gamma * iota[3]
for TT in (100, 1000, 10000):
    print(f'   uncaught identity at theta = 1, k = 3, harm within {TT} attempts: {fl(1 - (1 - eta3)**TT)}')

print('\n== 5. The common level over T = 100 rounds (R7, R8), k = 2, records of Section 10')
k = 2
c = gamma * iota[k]
r = cases['every refusal referred'][0] * g
kap = (1 - iota[k]) * r
print(f'break-even horizon: removal is at least as good once T >= M/(mP kappa) = {fl(M / (mP * kap), 2)} rounds')
for room in (False, True):
    roomterm = N * (c + u0) if room else 0
    for unl, nF in (('unlinked unit open', 1), ('unlinked unit closed', 0)):
        DR = c * nF + U + roomterm
        D0 = DR + c * mP                          # Proposition 10.5(2)
        lvl_ledger = L / (T * D0)
        lvl_rem = L / (T * DR + M * c / kap)      # removal_level_feasible: affordable
        # exact level: largest l with T*DR*l + M*c*l/(c*l + kap) <= L, by bisection
        lo, hi = float(lvl_rem), float(L / (T * DR)) if DR > 0 else 1e9
        for _ in range(200):
            mid = (lo + hi) / 2
            cost = float(T * DR) * mid + float(M) * float(c) * mid / (float(c) * mid + float(kap))
            lo, hi = (mid, hi) if cost <= float(L) else (lo, mid)
        tag = 'with room  ' if room else 'no room    '
        print(f'{tag} {unl}: ledger only {fl(lvl_ledger)}; with removal >= {fl(lvl_rem)} (exact {fl(lo)}), '
              f'once-charge {sci(M * c * lvl_rem / (c * lvl_rem + kap))}')

c = gamma * iota[2]
kap = (1 - iota[2]) * g
once = M * c / (c + kap)
print(f'laundering into the per-round class under strict priority (D1): after about Jbar/pi_A = {Jbar} rounds the '
      f'five fronts and the unlinked unit fill it, the common level returns to the ledger-only level times '
      f'1 - once/L = {fl(1 - once / L)}: no room {fl((1 - once / L) * L / (T * (c * m + U)))}, '
      f'with room {fl((1 - once / L) * L / (T * (c * m + U + N * (c + u0))))}')
nR = n - 1
uR = (U - F(1, 10**7)) / nR      # the unlinked unit taken at 1e-7, the others average
print(f'holding the per-round class below the common level instead: each unit of its level costs '
      f'c min(m, nF) + U_F a round, about {fl((c * m + 6 * F(1, 10**7)) / uR, 0)} units of removal-backed work '
      f'(at the average record {sci(uR)}) with nF = 6')

print('\n== 6. Infinite horizon')
for k in (2, 3):
    c = gamma * iota[k]
    kap = (1 - iota[k]) * cases['every refusal referred'][0] * g
    th = L * kap / (c * (M - L))                    # once_cap_iff
    print(f'k = {k}, no per-round terms (U = 0, no room, unlinked unit closed): every party at '
          f'min(1, {fl(th, 2)}) = {min(F(1), th)} forever; once-charge {sci(M * c / (c + kap))}. '
          f'Ledger only: full service lasts {fl(L / (c * mP), 1)} rounds ({fl(L / (c * m), 1)} with that unit open).')
c = gamma * iota[2]
kap = (1 - iota[2]) * g
print('per-round certified hazard per unit of work at the common level (k = 2):')
print(f'  ledger only (c m + U)/n = {sci((c * m + U) / n)}; floor gamma s m/n = {sci(gamma * s * m / n)}')
print(f'  removal, unlinked unit open (c + U)/n = {sci((c + U) / n)}; closed U/n = {sci(U / n)}')
for lam in (F(1, 100), F(1, 10)):
    print(f'  fresh lives at rate {fl(lam)} a round add lam*c/(kappa n) = {sci(lam * c / (kap * n))}')
print(f'  fronts replaced as fast as they are caught (lam = mP kappa = {fl(mP * kap)}) add {sci(mP * kap * c / (kap * n))} '
      f'= c mP/n: the ledger-only charge for them')
for share in (F(1, 10), F(1, 2)):
    print(f'  a share {share} of the potency in deniable attacks (interception looks like an honest error) stays per '
          f'round: floor gamma_den s m/n = {sci(share * gamma * s * m / n)}')
print('\n== 7. Premises that removal makes load-bearing')
c = gamma * iota[3]
for TT in (100, 1000):
    print(f'foreseen blind rounds: one front attacking only in blind rounds is never caught; harm within {TT} rounds '
          f'{fl(1 - (1 - s * gamma)**TT, 4)} at theta = 1 (-> 1); the ledger-only cap is unaffected')
print(f'a persistent bypass (R4) has the same effect from its discovery on; it must be in delta')
