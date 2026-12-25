"""The spillover rule in veil's terms, worked on veil's inputs.
Run: python3 -I examples/spillover.py > examples/spillover.out      (standard library only; exact fractions where possible)

Inputs: Section 7 n = 100, m = 6, gamma = 1/1000,
s = 1/100, q = 6/100, d = 9/10, so rho_A = 77/500; Section 10's round k = 2, a_t = 9e-5, records 90 at
1e-7 and 10 at 1e-5, demand 1; Proposition 13.1's flood Y0 = 50, Y1 = 16, Omega = 20, T = 1; the urgent
class of examples/comparators.py Y0u = 10, Y1u = 2.

Sections
 A. One-for-one swap: a third authorizer on class A paid for by class B's second (no load effect).
 B. The same third authorizer taken from slack, with a load effect on the honest miss chance; and the certified case.
 C. The same third authorizer paid for by delaying honest work: veil's G > H D + U, with lambda_A and lambda_H split.
    The gain counted on the work that still runs (Proposition 13.4): delays of class A itself, the least case, a random check.
 D. Dominance, maxmin (the least-hazard rule) and the one-for-one rule with bounds taken apart: thresholds on a shared box of inputs.
 E. The exchange rule as the program's choice: brute-force check of Proposition 13.6 on random instances.
 F. No finite horizon: a step that passes the one-round test and fails the reach test; margins that are summable.
 G. ChatGPT's two-queue numbers and its multi-peer bound, checked; the bound's veil reading checked by brute force.
 H. Order of service with blocking (Proposition 13.5): urgent wait T + tau_R + Y0u/Omega, a reserve, a simulation.
 I. The composite-authorizer rule of "Prices that follow" in hazard terms (Proposition 13.14's numbers).
 J. Lever 202: a second scarce resource and the common cap; dominant-resource shares against the exposure floor.
 K. Section S10: pool-rounds with no blind round needed to bound the blind-round chance s at confidence 1 - delta.
"""
from fractions import Fraction as F
from itertools import product
import random

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
n, m = 100, 6
u = [F(1, 10 ** 7)] * 90 + [F(1, 10 ** 5)] * 10
U = sum(u)
a = F(9, 100000)


def iota(k, r=rho, ss=s):
    return ss + (1 - ss) * r ** k if k > 0 else F(1)


def f(x, k=4):
    return f'{float(x):.{k}g}'


assert rho == F(77, 500)
th2 = a / (g * iota(2) * m + U)
print('Inputs: rho_A =', rho, '; iota(1), iota(2), iota(3) =', f(iota(1), 6), f(iota(2), 6), f(iota(3), 6))
print('        common cap at k = 2 with records theta* =', f(th2, 6), '; adversary exposure m*theta* =', f(m * th2, 6))

# ---------------------------------------------------------------- A
print('\n== A. One-for-one swap (equal seat-time per review, no load effect)')
v3 = iota(2) - iota(3)          # what a third authorizer saves per unit of class-A exposure
v2 = iota(1) - iota(2)          # what a second authorizer saves per unit of class-B exposure
print('  third authorizer saves', f(v3, 6), 'escape per unit; second saves', f(v2, 6))
print('  ratio (iota(1)-iota(2))/(iota(2)-iota(3)) =', v2 / v3, '= 1/rho_A exactly:', v2 / v3 == 1 / rho, '=', f(1 / rho, 5))
for sig in (F(1, 4), F(1, 2)):
    XA = m * th2 * sig          # adversarial exposure in class A at the common cap (equal split for every party)
    XB_moved = XA               # one-for-one in requests: as much class-B exposure loses its second authorizer
    dC = g * (XA * (iota(3) - iota(2)) + XB_moved * (iota(1) - iota(2)))
    print(f'  class A share {sig}: change in certified hazard at fixed exposure {f(dC)} ({f(dC / a)} of the allotment);'
          ' does not pay')
    # cap at fixed allotment, M2 (classes separate)
    phi = sig / (1 - sig)
    iB = phi * iota(1) + (1 - phi) * iota(2)
    cap = a / (g * m * (sig * iota(3) + (1 - sig) * iB) + U)
    print(f'    common cap at the same allotment: {f(cap)} (was {f(th2)})')
print('  M1 (the attacker picks its class): the bound is gamma*max_j iota_j, which rises from',
      f(iota(2)), 'to', f(iota(1)), 'whatever the shares')
for r in (F(5), F(65, 10), F(10)):
    pays = r * v3 > v2
    print(f'  classes of different potency per request, gamma_A x_A / (gamma_B x_B) = {f(r)}: pays = {pays}')

# ---------------------------------------------------------------- B
print('\n== B. A third authorizer on class A from slack, with a load effect')
print('  model: honest miss 1 - d(l) = (1 - d0)(l/l0)^eta, l = reviews per unit of exposure, l0 = 2')


def rho_load(lr, eta):
    miss = float(1 - d) * lr ** eta
    return float(q) + (1 - float(q)) * min(1.0, miss)


def io(k, r):
    return float(s) + (1 - float(s)) * r ** k


for sig in (0.5, 1.0):
    lr = (2 + sig) / 2
    XA, XB = 6 * float(th2) * sig, 6 * float(th2) * (1 - sig)

    def dC(eta):
        r1 = rho_load(lr, eta)
        return XA * (io(3, r1) - io(2, float(rho))) + XB * (io(2, r1) - io(2, float(rho)))
    lo, hi = 0.0, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if dC(mid) < 0:
            lo = mid
        else:
            hi = mid
    print(f'  share {sig}: load x{lr:.2f}; change in gamma-free hazard at eta = 0, 1, 2: '
          f'{dC(0):.4g}, {dC(1):.4g}, {dC(2):.4g}; break-even elasticity eta* = {lo:.3f}'
          f' (honest miss at break-even {float(1-d)*lr**lo:.4f})')
for sig in (F(1, 2), F(1)):
    XA, XB = m * th2 * sig, m * th2 * (1 - sig)
    cert = XA * (1 - iota(2)) + XB * (1 - iota(2))
    print(f'  certified, plants only at the old load (upper end iota = 1 at the new one), share {sig}:'
          f' change {f(g * cert)} = {f(g * cert / a)} allotments; never pays until measured')

# ---------------------------------------------------------------- C
print("\n== C. Paid for by delaying honest work: G > H D + U (gamma cancels at f_out = 1)")
sig = F(1, 2)
XA = m * th2 * sig
G = XA * v3
print(f'  G/gamma = X_A (iota(2) - iota(3)) = {f(G, 5)} (share 1/2); G = {f(g * G)} a round')
DA = n * th2 * sig
print(f'  the review work it adds: one more review on n*theta*/2 = {f(DA, 5)} units of class-A exposure')
for lamA_label, lamA in (('lambda_A = 1 (custody not certified)', F(1)), ('lambda_A <= iota (custody holds)', iota(2))):
    for dl in (F(0), F(1, 1000), F(1, 100)):
        per_unit = max(F(0), lamA - iota(2)) * F(m, n) + dl  # z spread evenly: Top_m(z) = (m/n) D
        Dstar = G / per_unit if per_unit > 0 else None
        print(f'  {lamA_label}, added leave chance {f(dl)}: break-even delayed mass D* = '
              + (f(Dstar, 4) if Dstar is not None else 'none (no cost)'))
print('  so with lambda_A = 1 any delay of counted work costs more than the review saves unless D <',
      f(G / ((1 - iota(2)) * F(m, n)), 4), 'units')
# The gain is counted on the work that still runs. If the delayed work is class A itself, each delayed unit also
# loses the saving it would have had: per unit of delayed mass spread evenly, (iota(2) - iota(3)) m/n more.
print('  -- the delayed work is class A itself: the gain counts only what still runs, G(D) = gamma v3 (X_A - (m/n) D)')
lost = v3 * F(m, n)
for lamA_label, lamA in (('lambda_A = 1 (custody not certified)', F(1)), ('lambda_A <= iota (custody holds)', iota(2))):
    for dl in (F(0), F(1, 1000), F(1, 100)):
        per_unit = max(F(0), lamA - iota(2)) * F(m, n) + dl
        Dret = G / (per_unit + lost)
        assert Dret <= DA                      # no more class-A work can be delayed than there is
        print(f'  {lamA_label}, added leave chance {f(dl)}: break-even delayed class-A mass D* = {f(Dret, 4)}')
Dtest = F(295, 1000)
old_test = G - (1 - iota(2)) * F(m, n) * Dtest            # G on the whole class, less HD: what the old test reports
exact = -G + (1 - iota(3)) * F(m, n) * Dtest              # the change in Top_m, over gamma (constant vectors)
assert exact == -(G - lost * Dtest) + (1 - iota(2)) * F(m, n) * Dtest      # = HD - G on the retained exposure
print(f'  at D = {f(Dtest)} class-A units, lambda_A = 1: gain on the whole class less HD = {f(old_test)} gamma'
      f' (reads as paying); the change in the certified hazard is {f(exact)} gamma (it rises)')


def top(x, mm):
    return sum(sorted(x, reverse=True)[:mm])


def bot(x, mm):
    return sum(sorted(x)[:mm])


# The least case: one party, two requests of one class, one of them delayed by the added review.
g1, io, inew, lam1 = F(1, 10), F(1, 2), F(1, 10), F(19, 20)
before, after = g1 * io * 2, g1 * (inew * 1 + lam1 * 1)
G_whole, G_ret, HD1 = g1 * (io - inew) * 2, g1 * (io - inew) * 1, g1 * (lam1 - io) * 1
assert after - before == HD1 - G_ret
print(f'  least case (one party, two requests of the class, one delayed; gamma {g1}, iota {io} -> {inew}, outside {lam1}):')
print(f'    certified hazard {f(before)} -> {f(after)}, change {f(after - before)};'
      f' gain on the whole class {f(G_whole)}, HD {f(HD1)}: reads as a fall of {f(G_whole - HD1)};'
      f' gain on the work that still runs {f(G_ret)}: HD - G = {f(HD1 - G_ret)}')

# Random check of Proposition 13.4 (reach set aside): the exact change against the two bounds, and the whole-class credit.
rng = random.Random(20261204)
N, bad_whole, three_better, delta_better = 4000, 0, 0, 0
for _ in range(N):
    nn = rng.randint(1, 6)
    mm = rng.randint(1, nn)
    C = rng.randint(1, 3)
    R = lambda hi=20: F(rng.randint(0, hi), 20)
    gam = F(rng.randint(1, 20), 20)
    io_ = [R() for _ in range(C)]
    ioj = io_[0] * R()                                              # the reviewed class is class 0
    io2 = [io_[i] + (1 - io_[i]) * R() * rng.randint(0, 1) for i in range(C)]
    lamA = R()
    e_ = [[R(60) for _ in range(nn)] for _ in range(C)]
    z_ = [[e_[i][p] * R() * rng.randint(0, 1) for p in range(nn)] for i in range(C)]
    ref = [R(60) for _ in range(nn)]
    uu, uo, dlam = [R() / 50 for _ in range(nn)], [R() / 50 for _ in range(nn)], [R() for _ in range(nn)]
    zt = [sum(z_[i][p] for i in range(C)) for p in range(nn)]
    v = [gam * (sum(io_[i] * e_[i][p] for i in range(C)) + lamA * ref[p]) for p in range(nn)]
    v1 = [gam * (ioj * (e_[0][p] - z_[0][p]) + sum(io2[i] * (e_[i][p] - z_[i][p]) for i in range(1, C))
                 + lamA * (ref[p] + zt[p])) for p in range(nn)]
    dv = [v1[p] - v[p] for p in range(nn)]
    cell = [gam * (-(io_[0] - ioj) * (e_[0][p] - z_[0][p]) + sum((io2[i] - io_[i]) * (e_[i][p] - z_[i][p])
                   for i in range(1, C)) + sum((lamA - io_[i]) * z_[i][p] for i in range(C))) for p in range(nn)]
    assert dv == cell                                               # the change, cell by cell
    own = sum(max(F(0), uo[p] - uu[p]) * dlam[p] * zt[p] for p in range(nn))
    change = top(v1, mm) - top(v, mm) + own
    gret = [gam * (io_[0] - ioj) * (e_[0][p] - z_[0][p]) for p in range(nn)]
    gwhole = [gam * (io_[0] - ioj) * e_[0][p] for p in range(nn)]
    Gr = top(v, mm) - top([v[p] - gret[p] for p in range(nn)], mm)
    Gw = top(v, mm) - top([v[p] - gwhole[p] for p in range(nn)], mm)
    assert Gr >= bot(gret, mm)
    delayed = [io_[i] for i in range(C) if any(z_[i])]
    HD = (gam * max(F(0), lamA - min(delayed)) * top(zt, mm) if delayed else F(0)) + own
    Uload = gam * top([sum((io2[i] - io_[i]) * e_[i][p] for i in range(1, C)) for p in range(nn)], mm)
    three, bydelta = HD + Uload - Gr, top(dv, mm) + own
    assert change <= three and change <= bydelta
    new_rates = [ioj if i == 0 else io_[i] for i in range(C) if any(z_[i])]   # delayed class-0 work from its new bound
    HDw = (gam * max(F(0), lamA - min(new_rates)) * top(zt, mm) if new_rates else F(0)) + own
    assert change <= HDw + Uload - Gw              # the whole-class gain is sound with that charge
    three_better += three < bydelta
    delta_better += bydelta < three
    bad_whole += change > HD + Uload - Gw
print(f'  random check, {N} instances (1-6 parties, 1-3 classes): the change is at most HD + U - G with G on the work'
      f' that still runs, and at most Top_m(Delta) + own, in all; the first is the smaller in {three_better},'
      f' the second in {delta_better}; with G on the whole class the bound fails in {bad_whole},'
      ' and holds in all once each delayed unit of the class is charged from its new bound')


# ---------------------------------------------------------------- D
print("\n== D. The swap a -> b on a box of shared inputs: maxmin (the least-hazard rule) vs dominance vs bounds taken apart")
rlo, rhi, sbar = F(12, 100), rho, F(1, 100)
grid = [rlo + (rhi - rlo) * F(i, 40) for i in range(41)]
# value of a third (k=2->3) on A per unit potency-weighted exposure: (1-s) r^2 (1-r); of a second on B: (1-s) r (1-r)
maxmin = 1 / rhi                                   # corner: compare at r = rhi, s = sbar; (1-s) cancels
dom = max(1 / r for r in grid)                     # sup over the box of v_B/v_A = 1/r, s cancels
t_rule = max(r * (1 - r) for r in grid) / ((1 - sbar) * min(r * r * (1 - r) for r in grid))
print(f'  box: rho in [{f(rlo)}, {f(rhi)}] shared by both classes, s in [0, {f(sbar)}]')
print(f'  thresholds on R = gamma_A x_A / (gamma_B x_B): maxmin {f(maxmin)}, dominance {f(dom)},'
      f" bounds taken apart {f(t_rule)}")
for R in (F(7), F(9), F(11)):
    print(f'  R = {R}: maxmin switches {R > maxmin}; dominates {R > dom}; T rule switches {R > t_rule}')
dom_sep_rho = max(r * (1 - r) for r in grid) / min(r * r * (1 - r) for r in grid)   # rho_A, rho_B apart, s shared: s cancels
print(f'  if the two classes are checked by separate pools (rho_A, rho_B separate coordinates): dominance {f(dom_sep_rho)}'
      f' while s is shared, and the bounds-apart rule {f(t_rule)} equals dominance only once s is separate too')

# ---------------------------------------------------------------- E
print('\n== E. Exchange optimality: separable convex values with unit slot costs (brute force)')
random.seed(19)


def best(vals, B, J):
    bestv, arg = None, None
    for ks in product(range(B + 1), repeat=J):
        if sum(ks) <= B:
            v = vals(ks)
            if bestv is None or v < bestv:
                bestv, arg = v, ks
    return bestv, arg


bad_sep, bad_max, checked = 0, 0, 0
maxmin_counter = None
for trial in range(300):
    J, B = 3, 6
    X = [F(random.randint(1, 20)) for _ in range(J)]
    R = [F(random.randint(5, 60), 100) for _ in range(J)]
    S = [F(random.randint(0, 3), 100) for _ in range(J)]

    def fj(j, k):
        return X[j] * (S[j] + (1 - S[j]) * R[j] ** k)

    def sep(ks):
        return sum(fj(j, k) for j, k in enumerate(ks))

    def mx(ks):
        return max(fj(j, k) for j, k in enumerate(ks))
    opt_s, _ = best(sep, B, J)
    opt_m, _ = best(mx, B, J)
    for ks in product(range(B + 1), repeat=J):
        if sum(ks) != B:
            continue
        checked += 1
        no_swap = all(not (ks[a_] >= 1 and sep(tuple(k - (i == a_) + (i == b_) for i, k in enumerate(ks))) < sep(ks))
                      for a_ in range(J) for b_ in range(J) if a_ != b_)
        if no_swap and sep(ks) != opt_s:
            bad_sep += 1
        no_swap_m = all(not (ks[a_] >= 1 and mx(tuple(k - (i == a_) + (i == b_) for i, k in enumerate(ks))) < mx(ks))
                        for a_ in range(J) for b_ in range(J) if a_ != b_)
        if no_swap_m and mx(ks) != opt_m:
            bad_max += 1
            if maxmin_counter is None:
                maxmin_counter = (X, R, S, ks, f(mx(ks)), f(opt_m))
print(f'  {checked} full allocations on 300 random instances (3 classes, 6 slots):')
print(f'  separable sum (classes separate, M2): no improving one-for-one swap but not optimal: {bad_sep}')
print(f'  worst class (attacker picks its class, M1): no improving one-for-one swap but not optimal: {bad_max}')
if maxmin_counter:
    X, R, S, ks, v, o = maxmin_counter
    print(f'    e.g. X = {[str(x) for x in X]}, rho = {[str(r) for r in R]}, s = {[str(x) for x in S]}:'
          f' allocation {ks} has max {v}, optimum {o}')
# diminishing returns of an authorizer under the exchangeable model: E[th^k] - E[th^(k+1)] falls with k
ok = True
for trial in range(2000):
    pts = [(F(random.randint(1, 9)), F(random.randint(0, 100), 100)) for _ in range(4)]
    W = sum(w for w, _ in pts)
    mom = [sum(w * t ** k for w, t in pts) / W for k in range(8)]
    steps = [mom[k] - mom[k + 1] for k in range(7)]
    ok &= all(steps[k] >= steps[k + 1] for k in range(6))
print('  diminishing returns: E[theta^k] - E[theta^(k+1)] never rises with k on 2,000 random laws:', ok)

# ---------------------------------------------------------------- F
print('\n== F. No finite horizon: the one-round test against the reach test (illustrative)')
G1 = g * G                                 # hazard saved in round 0 by the third authorizer (share 1/2)
print(f'  round 0: the candidate saves G = {f(G1)}')
# the added review work, b units, joins Proposition 13.1's queue (Y0 = 50, Y1 = 16, Omega = 20, T = 1)
Y0, Y1, Om, T = F(50), F(16), F(20), F(1)
b = DA
extra_wait = b / Om                         # every later unit's wait bound rises by b/Omega
drain = b / (Om - Y1)                        # rounds until the extra backlog has drained at the slack Omega - Y1
queued = Y0 + Y1 * T                         # backlog bound: the work waiting in a round
print(f'  its review work b = {f(b, 4)} joins the flood of Prop 13.1: wait bound +{f(extra_wait, 3)} rounds,'
      f' drained in {f(drain, 3)} rounds, up to {f(queued)} units waiting a round')
for dl in (F(1, 10000), F(1, 1000)):
    leave = queued * drain * dl              # expected units that leave over the drain, at dl per unit and round
    reach = g * leave                        # f_out = 1: each unit that leaves adds gamma to the own term
    print(f'  added leave chance {f(dl)} per unit-round: reach of the backlog {f(reach)};'
          f' one-round test passes; reach test passes: {G1 > reach}')
L = F(9, 1000)
for mrg in (F(1, 10 ** 6), F(1, 10 ** 7)):
    print(f'  fixed margin {f(mrg)} per passing step against a reach of at most L = {L}: at most {int(L / mrg):,} steps'
          ' in all time')

# ---------------------------------------------------------------- G
print("\n== G. ChatGPT's two-queue numbers and its multi-peer bound")
p0, bb, ss_ = F(2, 100), F(1, 100), F(2, 100)
risk = {(o, pr): p0 - bb * o + ss_ * pr for o in (0, 1) for pr in (0, 1)}
print('  table (own, peer):', {k: str(v) for k, v in risk.items()})
for share in (F(0), F(1, 2), F(1)):
    print(f'  coverage {share}: mean risk {p0 + share * (ss_ - bb)}')
for qq in (F(0), F(1, 4), F(1, 2), F(1)):
    tr = ((1 - qq) * risk[(1, 0)] + qq * risk[(1, 1)]) - ((1 - qq) * risk[(0, 0)] + qq * risk[(0, 1)])
    print(f'  trial effect at peer uptake {qq}: {tr}', end=';')
print(f'\n  rollout effect: {risk[(1, 1)] - risk[(0, 0)]}; strict gain at every coverage f > 0 iff peer harm < own'
      f' benefit = {bb}')
# multi-peer bound, brute force
random.seed(7)
viol, tight = 0, 0
for trial in range(2000):
    npeer = 3
    cfg = list(product((0, 1), repeat=npeer))
    new = {c: F(random.randint(0, 100), 1000) for c in cfg}
    base = {c: F(random.randint(0, 100), 1000) for c in cfg}

    def cap(r, j):
        return max(r[c[:j] + (1,) + c[j + 1:]] - r[c[:j] + (0,) + c[j + 1:]] for c in cfg)
    A = [cap(new, j) for j in range(npeer)]
    Bc = [cap(base, j) for j in range(npeer)]
    w = {c: F(random.randint(0, 5)) for c in cfg}
    W = sum(w.values())
    if W == 0:
        continue
    lawp = {c: w[c] / W for c in cfg}
    trial_eff = sum(lawp[c] * (new[c] - base[c]) for c in cfg)
    qj = [sum(lawp[c] for c in cfg if c[j] == 1) for j in range(npeer)]
    bound = trial_eff + sum((1 - qj[j]) * A[j] + qj[j] * Bc[j] for j in range(npeer))
    roll = new[(1,) * npeer] - base[(0,) * npeer]
    viol += roll > bound
    tight += roll == bound
print(f'  multi-peer bound sum_j[(1-q_j)a_j + q_j b_j] on 2,000 random 3-peer instances: violations {viol},'
      f' attained {tight}')
# an additive instance attains it
cfg = list(product((0, 1), repeat=3))
aa, bb3 = [F(1, 100), F(2, 100), F(3, 100)], [F(2, 100), F(1, 100), F(1, 200)]
new = {c: F(1, 100) + sum(x * y for x, y in zip(aa, c)) for c in cfg}
base = {c: F(3, 100) + sum(x * y for x, y in zip(bb3, c)) for c in cfg}
lawp = {c: F(1, 8) for c in cfg}
trial_eff = sum(lawp[c] * (new[c] - base[c]) for c in cfg)
bound = trial_eff + sum(F(1, 2) * aa[j] + F(1, 2) * bb3[j] for j in range(3))
print(f'  additive peer effects at their caps: rollout {new[(1, 1, 1)] - base[(0, 0, 0)]}, bound {bound}')
# veil reading: classes sharing seats; the focal class's certified escape under k-settings of the peers
print('  veil reading: peers are the classes sharing seats; a_j, b_j cap the rise in the focal class\'s escape'
      ' bound when class j adds its review; the caps must hold at every setting of the other classes')

# ---------------------------------------------------------------- H
print('\n== H. Order of service with non-preemptible reviews (Proposition 13.5)')
Y0u, Y1u = F(10), F(2)
for tauR in (F(0), F(1, 4), F(1, 2), F(1), F(2)):
    pr = T + tauR + Y0u / Om
    rest = (Om * T + Y0) / (Om - Y1u)       # the lowest class has no lower class to block it
    print(f'  review occupies a seat up to {f(tauR)} rounds: urgent waits <= {f(pr, 4)}; the rest <= {f(rest, 4)}')
for Omr in (F(5), F(10)):
    res = T + Y0u / Omr
    print(f'  reserve of rate {Omr} that starts no non-preemptible review: urgent <= {f(res, 4)};'
          f' better than priority when tau_R > {f(Y0u / Omr - Y0u / Om, 3)} rounds')
# seats of rate Omr that start no review they cannot leave (they may take work that can be left), the rest as before:
# the urgent class has both service curves, Omr(x - T) and Omega(x - T) - (Omega - Omr) tau_R, so its wait is at most
# the smaller of the two horizontal gaps (needs Y1u <= Omr).
for Omr in (F(5),):
    for tauR in (F(0), F(1, 2), F(1), F(2)):
        mixed = min(T + Y0u / Omr, T + tauR * (1 - Omr / Om) + Y0u / Om)
        print(f'  {Omr} of {Om} a round on seats that start no review they cannot leave, tau_R = {f(tauR)}: urgent <= '
              f'{f(mixed, 4)} (priority alone {f(T + tauR + Y0u / Om, 4)}, reserve alone {f(T + Y0u / Omr, 4)})')
# simulation: N seats each completing Omega/N a round; at time 0 every seat has just started a low review of length
# tau_R rounds; the urgent burst Y0u arrives at time 0 and then Y1u a round; T = 0 in the simulation.
def sim(N, tauR, Y0u_, Y1u_, Om_, dt=0.001, horizon=20.0):
    rate = Om_ / N                         # work per round per seat
    busy_until = [tauR] * N                 # lower reviews in progress (non-preemptible)
    queue = []                             # (arrival time, remaining work) of urgent units, FIFO
    queue.append([0.0, Y0u_])
    t, worst = 0.0, 0.0
    arrived = 0.0
    while t < horizon:
        # arrivals at rate Y1u, as small chunks
        arrived_now = Y1u_ * dt
        queue.append([t, arrived_now])
        free = sum(1 for bu in busy_until if bu <= t)
        cap_ = free * rate * dt
        while cap_ > 1e-12 and queue:
            take = min(cap_, queue[0][1])
            queue[0][1] -= take
            cap_ -= take
            if queue[0][1] <= 1e-12:
                worst = max(worst, t + dt - queue[0][0])
                queue.pop(0)
        t += dt
    return worst


for N, tauR in ((4, 0.5), (10, 1.0), (1, 0.5)):
    w = sim(N, tauR, float(Y0u), float(Y1u), float(Om))
    print(f'  simulation, {N} seats, every seat blocked {tauR} rounds at the burst: worst urgent wait {w:.3f};'
          f' bound tau_R + Y0u/Omega = {tauR + float(Y0u / Om):.3f}')

# ---------------------------------------------------------------- I
print('\n== I. Authorizers for a composite (Prop 13.14) in hazard terms')
from math import comb
for S_, N_ in ((6, 20), (32, 100)):
    P = [F(comb(S_, k), comb(N_, k)) for k in range(0, S_ + 2)]
    steps = [P[k] - P[k + 1] for k in range(1, S_ + 1)]
    print(f'  S = {S_}, N = {N_}: P(k) for k = 1..4: {[f(P[k], 4) for k in range(1, 5)]}; P({S_ + 1}) = {P[S_ + 1]}')
    print(f'    steps P(k) - P(k+1), k = 1..4: {[f(x, 4) for x in steps[:4]]}; non-increasing: '
          f'{all(steps[i] >= steps[i + 1] for i in range(len(steps) - 1))}')
print('  with review slack (nothing displaced) every step is positive up to k = S + 1, where P = 0;'
      ' the work price omega_C/r stops earlier')

# ---------------------------------------------------------------- J
print('\n== J. Lever 202: a second scarce resource (reviewer time) beside the hazard')
c2 = g * iota(2)
th_h = a / (c2 * m + U)                    # hazard-limited common cap
rint = [F(1)] * 50 + [F(3)] * 50           # reviewer time per unit of exposure, by party
for Rcap in (F(60), F(40)):
    th_r = Rcap / sum(rint)                 # review-limited common cap
    th = min(th_h, th_r)
    print(f'  reviewer time {Rcap}: hazard cap {f(th_h)}, review cap {f(th_r)}: common cap {f(th)} for all 100')
    # dominant-resource fairness: equal dominant shares; shares of hazard and of review per unit of exposure
    hz = [(c2 * m / n + up) / a for up in u]          # rough per-party hazard share per unit (illustrative)
    rv = [ri / Rcap for ri in rint]
    dom_ = [max(h_, r_) for h_, r_ in zip(hz, rv)]
    # equal dominant share x: e_p = x / dom_p, scaled until a resource binds
    x_h = 1 / sum(F(1) / dp * h_ for dp, h_ in zip(dom_, hz))
    x_r = 1 / sum(F(1) / dp * r_ for dp, r_ in zip(dom_, rv))
    x = min(x_h, x_r)
    e = [x / dp for dp in dom_]
    print(f'    dominant-resource shares: least exposure {f(min(e))}, most {f(max(e))} (floor below the common cap:'
          f' {min(e) < th})')

# ---------------------------------------------------------------- K
print('\n== K. Pool-rounds needed for a pool-level event (Section S10)')
from math import log, ceil
for sbar in (F(1, 100), F(1, 10)):
    for dl in (F(1, 6000), F(1, 8000)):    # delta_s = delta/6 and delta/8 (Section 7)
        # zero events in N independent-given-history pool-rounds rejects 'chance >= sbar' at level dl once (1-sbar)^N <= dl
        N_ = ceil(log(dl) / log(1 - sbar))
        assert (1 - float(sbar)) ** N_ <= float(dl) < (1 - float(sbar)) ** (N_ - 1)
        print(f'  bound {sbar} on the chance a pool-round is blind, at confidence 1 - {dl}: {N_} pool-rounds with none blind')
