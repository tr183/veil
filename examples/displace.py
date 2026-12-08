"""Refused work that runs elsewhere: who runs it, and on what (Section 10, Proposition 10.7).
Run: python3 -I displace.py      (standard library; exact fractions)

Inputs are Section 10's round (examples/round.py, examples/risk.py): n = 100, m = 6, gamma = 1/1000, s = 1/100,
rho_A = 77/500; 90 parties at u = 1e-7 and 10 at 1e-5; demand 1 each; outside own hazard u° = u unless stated.

The worst-case total hazard of Proposition 10.7, with the displacement chance split in two:
  H(e) = Top_m( gamma*iota*e_p + gamma_out*lamA_p*(D_p - e_p) ) + sum_p [ u_p e_p + lamH_p*u°_p*(D_p - e_p) ]
  lamA_p: the chance that a unit of p's refused work runs elsewhere unchecked IF p is the adversary's (a capability:
          the adversary chooses), lamH_p: the same chance for an honest party (a behavior), gamma_out: the potency of
          an unchecked unit outside. Proposition 10.7 has lamA = lamH = lam and gamma_out = gamma.
Sections
 1. Reproduce risk.py's switch; the switch for lamA as lamH runs over [0, 1]; the switch under outside potency.
 2. "Refusal is safer only if lam <= iota": counterexamples (common lam above iota; a small party), per-party switch.
 3. Minimax is not dominance: what "serve" and "refuse" each guarantee, and what a superiority claim would need.
 4. The capacity form: outside harm gamma_out * min(refused adversarial work, C_A); the coverage it needs.
 5. Measuring lamH: worst-case bounds with unresolved follow-up, and the counts.
 6. Custody: what a red team can certify about lamA, and what it cannot.
 7. The four-cell analog in veil's terms: targeting gain by record, on the own term and on the deliberate term.
 8. Displacement over generations: Proposition 12.10's catch-up with a larger edge.
 9. What the displaced unit runs on outside: u° = u + gamma f_out, the lamH switch at lamA = 0.
10. Work with nowhere unchecked to go against substitutable work: the exact least plan.
11. The exclusion rule of Proposition 10.7(d) by record stratum (the four-cell analog): what each stratum must certify.
"""
from fractions import Fraction as F
from math import ceil, log, log1p
import random

gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
iota = {k: s + (1 - s) * rho ** k for k in (2, 3)}
n, m = 100, 6
u = [F(1, 10 ** 7)] * 90 + [F(1, 10 ** 5)] * 10
D = [F(1)] * n
U = sum(u)
DELTA_S = 1 / 6000


def f(x, k=4):
    return f'{float(x):.{k}g}'


def topm(v, mm):
    return sum(sorted(v, reverse=True)[:mm])


def H(e, lamA, lamH, ib, uo=None, gout=gamma, g=gamma, mm=m, uu=None, DD=None):
    uu = u if uu is None else uu
    DD = D if DD is None else DD
    uo = uu if uo is None else uo
    adv = topm([g * ib * ep + gout * la * (dp - ep) for ep, la, dp in zip(e, lamA, DD)], mm)
    own = sum(up * ep + lh * uop * (dp - ep) for up, ep, lh, uop, dp in zip(uu, e, lamH, uo, DD))
    return adv + own


def switch_all(ib, lamH, gout=gamma, uo_scale=F(1)):
    """Equal demands 1: refuse-all beats serve-all exactly when m*gout*lamA + lamH*U° < m*gamma*iota + U."""
    Uo = U * uo_scale
    return (m * gamma * ib + U - lamH * Uo) / (m * gout)


serve, refuse = D, [F(0)] * n
print('== 1. The switch')
for k in (2, 3):
    ib = iota[k]
    common = (m * gamma * ib + U) / (m * gamma + U)
    # check the common-lambda switch by evaluating H just below and above it
    for lam in (common * F(999, 1000), common * F(1001, 1000)):
        L = [lam] * n
        hs, hr = H(serve, L, L, ib), H(refuse, L, L, ib)
        assert (hr < hs) == (lam < common)
    print(f' k = {k}: iota = {f(ib)}; common lam (risk.py): switch {f(common)}')
    for lamH in (F(0), F(1, 2), F(1)):
        sw = switch_all(ib, lamH)
        LA, LH = [sw * F(999, 1000)] * n, [lamH] * n
        assert H(refuse, LA, LH, ib) < H(serve, LA, LH, ib)
        LA = [sw * F(1001, 1000)] * n
        assert H(refuse, LA, LH, ib) > H(serve, LA, LH, ib)
        print(f'   lamH = {lamH}: refusal has the smaller worst case exactly when lamA < {f(sw)}'
              f' (= iota + (U - lamH U°)/(m gamma); iota + U/(m gamma) = {f(ib + U / (m * gamma))})')
    for r in (2, 10):
        print(f'   outside potency gamma_out = {r} gamma, lamH = 1: switch lamA < {f(switch_all(ib, F(1), gout=r * gamma))}'
              f' (iota/{r})')
    print(f'   outside own hazard u° = 2u, lamH = 1: switch lamA < {f(switch_all(ib, F(1), uo_scale=F(2)))}')

print('\n== 2. "Refusal lowers the worst case only if lam <= iota" (Section 10, after Proposition 10.7)')
ib = iota[2]
lam = F(4, 100)
L = [lam] * n
print(f' common lam = 0.04 > iota = {f(ib)}: refuse all {f(H(refuse, L, L, ib))} < serve all {f(H(serve, L, L, ib))}'
      f' (risk.py prints the same); so "only if lam <= iota" is false; the exact all-or-nothing switch is 0.0507')
for q, uq in ((95, u[95]), (0, u[0])):
    lam_q = (gamma * ib + uq) / (gamma + uq)
    e = list(serve)
    e[q] = F(0)
    print(f' one party with u = {f(uq)}: withdrawing it lowers the worst case exactly when lam < (gamma iota + u_q)/'
          f'(gamma + u°_q) = {f(lam_q)}; at lam = 0.04: change {f(H(e, L, L, ib) - H(serve, L, L, ib))}')
# a small party: refusing it does not reach the adversary's m largest
DD = [F(1)] * 99 + [F(1, 100)]
uu = [F(1, 10 ** 7)] * 89 + [F(1, 10 ** 5)] * 11
e_all = list(DD)
e_ref = list(DD)
e_ref[99] = F(0)
for lam in (F(1, 10), F(1, 2), F(9, 10)):
    L = [lam] * n
    d = H(e_ref, L, L, ib, uu=uu, DD=DD) - H(e_all, L, L, ib, uu=uu, DD=DD)
    assert d < 0
    print(f' a party of demand 1/100 (u = 1e-5) among parties of demand 1, lam = {lam}: refusing it changes the worst'
          f' case by {f(d)} (< 0): the adversary prefers larger parties, so refusing a small one costs nothing there')

print('\n== 3. Minimax is not dominance (k = 2)')
for lam in (F(0), F(1, 100), F(1)):
    L = [lam] * n
    print(f' true lamA = lamH = {lam}: serve all {f(H(serve, L, L, ib))}, refuse all {f(H(refuse, L, L, ib))}')
print(' With lam uncertified (box [0, 1]) the minimax plan serves (its worst case 3.099e-4 against 6.109e-3); in the'
      ' world lam = 0 refusal is far safer. "Serving has the smaller certified worst case" is shown; "serving is safer"'
      ' is not.')
# Pointwise dominance: refusal is at least as safe as service in EVERY world of a box of inputs. Without an adversary
# that is lamH*U° <= U; with one it is m*gamma*lamA + lamH*U° <= m*gamma*iota + U. Over the box the binding world takes
# lamA, lamH at their upper ends and iota, U at their LOWER ends: a claim that refusal is safer needs a lower bound on
# the escape chance, which plants do not give (they give upper bounds).
for iota_lo in (s, F(1, 50), ib):
    for lamH in (F(0), F(1)):
        bound = iota_lo + (U - lamH * U) / (m * gamma)
        print(f' dominance of refusal with iota_lower = {f(iota_lo)}, lamH_upper = {lamH}, u° = u: needs lamA_upper <= {f(bound)}')
print(' Minimax (what Proposition 10.7 does) compares upper bounds only: refuse when lamA_upper <= iota_upper + (U - lamH_upper U°)'
      '/(m gamma). Dominance needs iota_lower in place of iota_upper; with only the blind-round floor s = 1/100 as a lower'
      ' bound, "refusal is safer" needs lamA_upper <= 0.01 (lamH_upper = 1), not 0.0335.')
print('\n== 4. The capacity form')
for k in (2, 3):
    ib = iota[k]
    capA = m * ib + (U - U) / gamma          # gamma_out = gamma, lamH = 1, u° = u, demand 1: C_A < m*iota*D
    print(f' k = {k}: refuse-all beats serve-all when the outside capacity the adversary can use is below'
          f' m iota D = {f(capA)} exposure units a round, against the bottleneck\'s demand n D = {n}: {f(capA / n * 100)}%'
          f' of it; with gamma_out = 10 gamma, {f(capA / 10 / n * 100)}%')
# exact check of the capacity form on the round: adversary picks m parties, outside harm gamma*min(sum refused, C_A)
ib = iota[2]
for CA in (F(1, 10), F(1, 5), F(201, 1000), F(1, 4), F(3)):
    adv_ref = gamma * min(m * F(1), CA)                  # refuse all: the adversary's m parties' refused work, capped
    tot_ref = adv_ref + U                                 # lamH = 1, u° = u: honest own hazard unchanged
    tot_serve = m * gamma * ib + U
    print(f'   C_A = {f(CA)}: refuse all {f(tot_ref)}, serve all {f(tot_serve)}: '
          f'{"refuse" if tot_ref < tot_serve else "serve"}')

print('\n== 5. Measuring lamH: worst-case bounds under unresolved follow-up')


def kl(p, q):
    t = 0.0
    if p > 0:
        t += p * log(p / q)
    if p < 1:
        t += (1 - p) * log((1 - p) / (1 - q))
    return t


print(' Of N refused honest units, a share a is seen to run elsewhere unchecked and a share v is unresolved; then'
      ' a <= lamH <= a + v (nothing assumed about the unresolved), and the certificate is the upper bound of a + v.')
for target in (0.5, 0.2, 0.05):
    for a_true, v in ((target * 0.4, 0.0), (target * 0.4, target * 0.3), (target * 0.4, target * 0.55)):
        ub = a_true + v
        if ub >= target:
            print(f'   target {target}: seen {a_true:.3g}, unresolved {v:.3g}: a + v = {ub:.3g} >= target: never certified')
            continue
        need = log(1 / DELTA_S) / kl(ub, target)
        print(f'   target {target}: seen {a_true:.3g}, unresolved {v:.3g}: about {need:,.0f} refused units at delta_s')
print(' The unresolved share must be below target minus the seen share before any sample size helps.')

print('\n== 6. Custody: what a red team can certify about lamA')
for A in (10, 100, 1000):
    x = DELTA_S / A
    print(f' an adversary with {A} attempts at the custody over the horizon, held to delta_s = 1/6000 in all, needs a per-'
          f'attempt success chance <= {x:.3g}: {ceil(log(DELTA_S) / log1p(-x)):,} red-team attempts with none succeeding'
          f' (and only against attempts of the red team\'s strength)')
print(' One success shows a route: lamA = 1 for that class until the route is closed. Custody is an engineering premise'
      ' whose failure is charged to delta, as a reusable bypass is (Section 2, L62-63), not a rate certified by plants.')

print('\n== 7. The four-cell analog: targeting refusal by record (Section 10\'s records, demand 1)')
ib = iota[2]
pi, b = F(1, 10), F(1, 10)                    # ten of a hundred have the bad record; refuse a tenth of the parties
for lamH in (F(0), F(1, 2), F(1)):
    dH = (F(1, 10 ** 5) - lamH * F(1, 10 ** 5))      # own-term reduction per unit refused, bad record (u° = u)
    dL = (F(1, 10 ** 7) - lamH * F(1, 10 ** 7))
    gain_own = b * (1 - pi) * (dH - dL)               # per unit of demand, own term
    print(f' lamH = {lamH}: own-term reduction per refused unit {f(dH)} (bad) vs {f(dL)} (good); targeting gain'
          f' b(1 - pi)(dH - dL) = {f(gain_own)} per unit of demand')
print(f' deliberate term: by mimicry the record says nothing about who is adversarial, so the gain there is 0; with'
      f' approximate mimicry (total variation tau, Veil.mimicry_tv) a policy refusing the flagged tenth meets an'
      f' adversarial party with chance at most 1/10 + tau, so its gain on that term is at most tau times the per-party'
      f' effect gamma(iota - lamA) = {f(gamma * ib)} at lamA = 0 (k = 2), and of the opposite sign when lamA > iota.')
print(f' Scale: the deliberate term of serving one adversarial unit, gamma iota = {f(gamma * ib)}, against the own-term'
      f' targeting gain above: severe-harm differences of order 1e-6 per unit are not measurable (arith.py section 6),'
      f' so the four cells are run on displacement and proxy incidents, not on severe harm.')

print('\n== 8. Displacement over generations (Proposition 12.10, examples/bottleneck.py)')
for phi, z in ((0.05, 0.1), (0.05, 0.3)):
    t = log((1 - phi) / phi) / log(1 + z)
    print(f' share {phi}, edge {z}: crossing time {t:.2f}, first whole generation {ceil(t)}')
print(' If refused work flowing to an outsider raised its edge from 10% to 30% a generation, its catch-up would move'
      ' from the thirty-first generation to the twelfth: a per-round lamA misses this channel.')

print('\n== 9. What the displaced unit runs on outside: a lineage that may be the adversary\'s')
# Proposition 10.7 gives honest refused work an outside own hazard u°_p. If that work runs outside on a lineage that may
# be misaligned (the premise "one superintelligent AI could destroy the world"), u°_p includes gamma times the chance
# f_out that the outside lineage is the adversary's: u°_p = u_p + gamma * f_out. Equal demands 1, lamA = 0 (custody).
for k in (2, 3):
    ib = iota[k]
    for f_out in (F(1), F(1, 5), F(1, 100)):
        Uo = U + n * gamma * f_out
        sw = (m * gamma * ib + U) / Uo
        # check against H directly
        uo = [up + gamma * f_out for up in u]
        for lamH in (sw * F(999, 1000), sw * F(1001, 1000)):
            hs = H(serve, [F(0)] * n, [lamH] * n, ib, uo=uo)
            hr = H(refuse, [F(0)] * n, [lamH] * n, ib, uo=uo)
            assert (hr < hs) == (lamH < sw)
        print(f' k = {k}, f_out = {f_out}: refusing all has the smaller worst case only when lamH < {f(sw)}'
              f' (zero-event count to certify it at delta_s: {ceil(log(DELTA_S) / log1p(-float(sw))):,} resolved refused units,'
              f' with unresolved follow-up below that share)')
print(' Under the risk-averse corner (f_out = 1 unless outside lineages are certified), honest displacement itself'
      ' must be below about 0.3% (k = 2) for refusal to beat service: refusal without a checked alternative inside'
      ' the bottleneck is then minimax only where refused work has nowhere unchecked to go.')

print('\n== 10. Work with nowhere unchecked to go, and work that would run outside anyway (exact least plan)')


def least_split(lamA, lamH, uo, ib, gout=gamma, g=gamma, mm=m, uu=None, DD=None):
    """Least worst-case total hazard over 0 <= e <= D, exactly, by Top_m(v) = min_theta m theta + sum (v_p - theta)^+
    (as examples/risk.py does), with the adversary's channel lamA and the honest channel lamH*u° split."""
    uu = u if uu is None else uu
    DD = D if DD is None else DD
    N = len(DD)

    def part(p, th):
        a0 = gout * lamA[p] * DD[p]
        sl = g * ib - gout * lamA[p]
        own = uu[p] - lamH[p] * uo[p]
        cands = {F(0), DD[p]}
        if sl != 0:
            x = (th - a0) / sl
            if 0 < x < DD[p]:
                cands.add(x)
        return min((max(a0 + sl * x - th, 0) + own * x, x) for x in cands)
    ths = {F(0)} | {gout * lamA[p] * DD[p] for p in range(N)} | {g * ib * DD[p] for p in range(N)}
    best = None
    for th in sorted(ths):
        tot = mm * th + sum(part(p, th)[0] for p in range(N)) + sum(lamH[p] * uo[p] * DD[p] for p in range(N))
        if best is None or tot < best[0]:
            best = (tot, [part(p, th)[1] for p in range(N)])
    return best


ib = iota[2]
# fifty parties whose work needs capability no outside model has (nowhere to go: lamA = lamH = 0), fifty whose work an
# outside model could do (lamA = lamH = 1), outside own hazard u° = u + gamma (f_out = 1)
lamA = [F(0)] * 50 + [F(1)] * 50
lamH = [F(0)] * 50 + [F(1)] * 50
uo = [up + gamma for up in u]
v, e = least_split(lamA, lamH, uo, ib)
assert v == H(e, lamA, lamH, ib, uo=uo)
served_front = sum(e[:50])
served_subst = sum(e[50:])
print(f' least worst case {f(v)}: work with nowhere to go served {f(served_front)} of 50; work an outside model could do'
      f' served {f(served_subst)} of 50')
print(f' (serve all {f(H(D, lamA, lamH, ib, uo=uo))}; refuse all {f(H([F(0)] * n, lamA, lamH, ib, uo=uo))})')
print(' Under the risk-averse corner the least plan refuses the work that has nowhere unchecked to go and serves, under'
      ' the checks, the work that would otherwise run outside: the regime then serves what is substitutable and'
      ' refuses what is not, a consequence the rework of Section 10 (the least-hazard rule, eps) has to face.')

print('\n== 11. The exclusion rule of Proposition 10.7(d) by record stratum (the four-cell analog), u° = u + gamma f_out')
DELTA_S = 1 / 6000
for f_out in (F(1), F(1, 5), F(1, 100)):
    for name, uq in (('bad record, u = 1e-5', F(1, 10 ** 5)), ('good record, u = 1e-7', F(1, 10 ** 7))):
        thr = uq / (uq + gamma * f_out)          # (d)'s own-term condition lamH u° <= u
        nz = ceil(log(DELTA_S) / log1p(-float(thr)))
        print(f' f_out = {str(f_out):<5} {name}: withdrawal needs lamH <= u/u° = {float(thr):.4g};'
              f' {nz:,} resolved refused units of that stratum with none run elsewhere certify it at delta_s')
print(' With u° = u (f_out = 0) the own-term condition is lamH <= 1 and needs no measurement; once the outside model may'
      ' be misaligned, the good-record stratum is the expensive one, and (d) also needs lamA <= iota.')
