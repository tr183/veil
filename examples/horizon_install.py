"""Installations over an unbounded horizon (Section 10, Propositions 10.8 and 10.16). Run: python3 -I horizon_install.py
Exact fractions where cheap, floats for logs. Inputs: Section 10's round (examples/round.py, examples/risk.py,
examples/horizon.py): n = 100, m = 6, gamma = 1/1000, s = 1/100, rho_A = 77/500, records 90 at 1e-7 and 10 at 1e-5,
uo = u, demand 1; delta = 1/1000 (Section S8); w = a panel's wrongful chance (examples/risk.py)."""
from fractions import Fraction as F
from math import comb
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from instlib import closed_unit  # noqa: E402

gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
n, m = 100, 6
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)
Uo = U
delta = F(1, 1000)


def iota(k):
    return s + (1 - s) * rho ** k


def A(ib):
    return m * gamma * ib + U


def R(lam):
    return lam * (m * gamma + Uo)


Uo1 = U + n * gamma                          # f_out = 1: uo = u + gamma (Section 10's upper end)


def R1(lam):
    return lam * (m * gamma + Uo1)


designs = [
    ('C2: k = 2, no veto (serve all)', A(iota(2)), gamma * s * m, 'serve'),
    ('C3: k = 3, no veto (serve all)', A(iota(3)), gamma * s * m, 'serve'),
    ('C4: k = 4, no veto (serve all)', A(iota(4)), gamma * s * m, 'serve'),
    ('C-inf: every authorizer, iota = s', A(s), gamma * s * m, 'serve'),
    ('V, f_out = 0: k = 2, veto to lam = 3/100 (refuse all)', min(A(iota(2)), R(F(3, 100))), gamma * F(3, 100) * m,
     'refuse'),
    ('V, f_out = 0: veto to lam = 1/100', min(A(iota(2)), R(F(1, 100))), gamma * F(1, 100) * m, 'refuse'),
    ('V, f_out = 0: veto to lam = 1/1000', min(A(iota(2)), R(F(1, 1000))), gamma * F(1, 1000) * m, 'refuse'),
    ('V, f_out = 1: k = 2, veto to lam = 15/10000 (refuse all)', min(A(iota(2)), R1(F(15, 10000))),
     gamma * F(15, 10000) * (m + n), 'refuse'),
    ('V, f_out = 1: veto to lam = 1/10000', min(A(iota(2)), R1(F(1, 10000))), gamma * F(1, 10000) * (m + n), 'refuse'),
]
# (the floor of a refusing design: the adversary's refused work and, at f_out = 1, every honest refused unit run
#  outside on a model that may be misaligned, each with potency gamma: gamma * lam * (m + n f_out))

print('== A. Stationary designs: the certified least hazard a round, the floor the world can force, and what follows')
for name, Hs, q, plan in designs:
    ts = [math.ceil(math.log(1 - x) / math.log(1 - float(q))) for x in (0.01, 0.1, 0.5)]
    rep = [math.floor(float((L - delta) / Hs)) for L in (F(1, 100), F(1, 10))]
    print(f' {name}: H* = {float(Hs):.4g} a round; floor q = {float(q):.3g} (worst case reaches 1%, 10%, 50% at '
          f'{ts[0]:,}, {ts[1]:,}, {ts[2]:,} rounds); a lifetime target 1/100 (1/10) with delta = 1/1000 covers '
          f'{rep[0]:,} ({rep[1]:,}) rounds')
print(' Every stationary design has H* > 0, so its chance of a severe harm ever is one (Proposition 10.8(a)).')
print(f' The serve channel never falls below m*gamma*s + U = {float(A(s)):.4g} a round, whatever the number of '
      f'authorizers; its deliberate part m*gamma*s = {float(m * gamma * s):.3g}.')
print(f' A report of 100 rounds within 1/100 needs H* <= {float((F(1, 100) - delta) / 100):.3g} a round: no checks-only '
      f'design reaches it; a veto does when lam_V <= {float((F(1, 100) - delta) / 100 / (m * gamma + Uo)):.4g} '
      f'(f_out = 0) or {float((F(1, 100) - delta) / 100 / (m * gamma + Uo1)):.4g} (f_out = 1).')

# the same thresholds against the exact least (mixed plans included), with the round's records, at k = 2
u_list = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
target = (F(1, 100) - delta) / 100
for fout, Uo_ in ((0, Uo), (1, Uo1)):
    uo_list = [x + gamma * fout for x in u_list]
    thr = target / (m * gamma + Uo_)
    assert closed_unit(m, gamma, iota(2), thr, u_list, uo_list) <= target
    assert closed_unit(m, gamma, iota(2), thr * (1 + F(1, 10**6)), u_list, uo_list) > target
    assert all(closed_unit(m, gamma, iota(k), F(1), u_list, uo_list) > target for k in range(1, 30))
print(' (checked against the exact least at k = 2, mixed plans included, in both readings; and serving under any '
      'number of authorizers up to 29 stays above 9e-05)')

print('\n== B. Honoring the contract over an unbounded horizon: the fall each design needs')
for name, Hs, q, plan in designs:
    for L in (F(1, 100), F(1, 10)):
        # geometric fall h_t = H* r^(t-1) from now: sum H*/(1 - r) <= L - delta
        need = Hs / (L - delta)
        if need >= 1:
            print(f' {name}, lifetime {float(L)}: impossible even with an immediate stop (H* above the target)')
            continue
        halving = math.log(2) / -math.log(1 - float(need))
        print(f' {name}, lifetime {float(L)}: the hazard must fall by at least {float(need):.3%} a round '
              f'(halve every {halving:,.0f} rounds)')
print(' For a serving design the fall must reach both terms of A = m*gamma*iota + U: the common-cause floor s (or '
      'gamma, m) and the parties\' own hazard U. For a refusing design it must reach lam (coverage).')

print('\n== C. Evidence must outgrow use (Abel-Dini)')
# (i) the least valid upper bound after zero events: 1 - d^(1/E) >= L/(E + L), L = ln(1/d)
worst = None
for d in (1e-2, 1e-3, 1e-6, 1e-12):
    Lg = math.log(1 / d)
    for E in (1, 2, 5, 10, 100, 10**3, 10**4, 10**6, 10**9):
        lhs = -math.expm1(math.log(d) / E)
        rhs = Lg / (E + Lg)
        assert lhs >= rhs * (1 - 1e-12), (d, E, lhs, rhs)
        ratio = lhs / rhs
        worst = ratio if worst is None else min(worst, ratio)
print(f' (i) after no event in E units of exposure, any bound valid at level d is at least 1 - d^(1/E) >= ln(1/d)/(E + '
      f'ln(1/d)): checked on a grid of d and E (least ratio {worst:.6f})')
# (ii) the certified own hazard of one party served one unit a round, certified by its own clean record
u0 = 1e-5
d_p = float(delta) / 4                         # the first party's share delta/(2p(p+1)) at p = 1
Lp = math.log(1 / d_p)
t0 = math.ceil(Lp / u0 - Lp)                   # the record's bound goes below u0 after about Lp/u0 rounds
print(f' (ii) one party, one unit a round, no-record bound u0 = {u0:g}, its share of delta {d_p:g} (ln = {Lp:.3f}): '
      f'the record goes below u0 after {t0:,} rounds; the least certified own hazard to T rounds is at least')
for T in (10**3, 10**5, 10**6, 10**7, 10**9, 10**12, 10**15):
    if T <= t0:
        tot = u0 * T
    else:
        tot = u0 * t0 + Lp * math.log((T + 1 + Lp) / (t0 + 1 + Lp))   # integral lower bound of sum Lp/(t + Lp)
    print(f'     T = {T:>18,}: {tot:.4g}')
print('     It grows like ln(1/d) ln T without bound: evidence that grows only as fast as use (here one clean unit of '
      'evidence per unit served) cannot certify a summable own hazard for a party served without end (Abel-Dini). '
      'Section S10\'s records count errors on planted situations, so the plants behind a record must outgrow its use.')
# (iii) plants (or audits) that outgrow use: n_t = n0 t^(1+e) gives sum m*gamma*ln(6/delta)/n_t = m gamma ln(6/delta)
# zeta(1+e)/n0
zeta2 = math.pi ** 2 / 6
for n0 in (866, 8660):
    tot = float(m * gamma) * math.log(6 / float(delta)) * zeta2 / n0
    print(f' (iii) plants growing as {n0} t^2 (quadratically): certified deliberate escape summed over all time '
          f'<= m*gamma*ln(6/delta)*zeta(2)/{n0} = {tot:.3g}; the true floor s must also fall, since no certificate '
          f'goes below it')
for N0 in (10**3, 10**4, 10**5):
    tot = float(m * gamma + Uo) * math.log(1 / float(delta)) * zeta2 / N0
    print(f'      audits of refused work growing as {N0:,} t^2: certified lam summed into the refuse channel over all '
          f'time <= {tot:.3g} (the true lam must also fall)')

# (iv) the honest outside share lam_H learned by following refused requests: the evidence cannot exceed the refused
# volume, so it never outgrows use. Refuse all forever, n*D = 100 units refused a round, every one followed, none seen
# to run elsewhere; the bound at level delta/6 is at least L/(N + L) with N the refusals followed before the round.
Ld = math.log(6 / float(delta))
print(f' (iv) refuse all forever (100 units refused a round), every refusal followed and none seen to run elsewhere: '
      f'the certified lam_H in round t is at least L/(N_t + L), N_t = 100(t - 1), L = ln(6/delta) = {Ld:.3f}; the '
      f'certified honest outside hazard lam_H*U° summed to T rounds is at least')
for label, Uo_ in (('f_out = 0', float(Uo)), ('f_out = 1', float(Uo1))):
    row = []
    for T in (10**2, 10**4, 10**6, 10**9, 10**12):
        # sum_{t=1}^T L/(100(t-1) + L) >= 1 + integral_{1}^{T} L/(100 x + L) dx   (t = 1 term is 1)
        tot = Uo_ * (1 + (Ld / 100) * math.log((100 * T + Ld) / (100 + Ld)))
        row.append(f'T = {T:.0e}: {tot:.3g}')
    print(f'     {label}: ' + '; '.join(row))
print('     It grows like (L/100) U° ln T without bound: a share learned only from the refusals it is charged on cannot '
      'be certified summable. A bound from accounting of outside capacity is not tied to use and can be.')

print('\n== D. Positions 2 and 3 under the two designs (they do not decide the build when hazards differ)')
qJ, sJ = F(1, 4), F(1, 10**4)


def tail(k, p, t):
    return sum(comb(k, i) * p ** i * (1 - p) ** (k - i) for i in range(t, k + 1))


w = sJ + (1 - sJ) * tail(12, qJ, 10)
f_hon, f_adv = F(1, 100), F(6, 100) + F(94, 100) * F(1, 100)
for k in (2, 3, 4):
    psi_h = 1 - (1 - f_hon) ** k
    psi_a = 1 - (1 - f_adv) ** k
    print(f' C{k} (serve all): honest floor 1; honest refusal {float(psi_h):.4f} (up to {float(psi_a):.4f} when '
          f'adversarial authorizers refuse); wrongful-finding rate with every refusal referred '
          f'{float(w * psi_h):.3g} a round (up to {float(w * psi_a):.3g})')
print(' V (refuse all): honest floor 0; no request reaches the checks, so no refusal and no wrongful finding')
print(f' (w = {float(w):.4g} a trial: panels of 12 judges finding at 10 or more, q_J = 1/4, s_J = 1e-4)')
