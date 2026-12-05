"""Boundary cases of Propositions 9.2, 10.1 and 10.10 (c), (d).

Run: python3 -I examples/boundary_cases.py > examples/boundary_cases.out

Extends examples/deposit_checks.py (Proposition 9.2), examples/round.py (Proposition 10.1) and
examples/installation.py (Proposition 10.10). an outside instances are rebuilt here from the paper's own
formulas and checked against the premises the paper states.

1. Proposition 9.2: net(j) = min(D, A/(j + c)) - nu beta/(j + 1) over the affordable counts.
   At A = beta = nu = w = D = 1, c = 2 it rises toward 0 from below and no count attains the supremum.
   The classification: a best count exists exactly when nu beta < A (or nu beta = A with c = 1); otherwise every
   deposit has negative net service. With deposits in whole units of a least deposit, a best deposit always exists.
2. Proposition 10.1: "the largest theta with C(min(D, theta)) <= a_t" does not exist when all
   demand fits; the largest theta in [0, max_p D_p] always does, and gives the same allocation.
3. Proposition 10.10(c): at lambda_V (m gamma + U°) = m gamma s + U exactly, no number of
   authorizers matches the coverage. The dichotomy with <= in place of <.
4. Proposition 10.10(d): the shares at which coverage beats a rival form an initial segment that
   is empty, everything, or [0, threshold); and the least hazard has plateaus, where the two designs tie.
"""
from fractions import Fraction as F
from math import ceil, log
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from instlib import least, closed_unit, topm          # noqa: E402  (the project's own library; it prints nothing)

rng = random.Random(20261204)
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


# ---------------------------------------------------------------------------------------------------------------- 1
print('== 1. Proposition 9.2: the supremum of net service need not be attained')


def net_at(A, D, c, beta, nu, j):
    return min(D, A / (j + c)) - nu * beta / (j + 1)


def net_free(A, c, beta, nu, j):
    return A / (j + c) - nu * beta / (j + 1)


def net_dep(A, D, c, beta, nu, b):
    """Net service at deposit b > 0: the adversary fields floor(beta/b) fronts."""
    return min(D, A / (beta // b + c)) - nu * b


A, beta, nu, w, D, c = F(1), F(1), F(1), F(1), F(1), F(2)
ok(c >= 1 and A > 0 and D > 0 and nu >= 0 and beta > 0 and w > 0, 'premises of 9.1-9.2')
j0 = beta // w                      # counts open to the rule: j >= floor(beta/w)
ok(j0 == 1, 'least affordable count')
for j in range(1, 400):
    ok(net_at(A, D, c, beta, nu, j) == -F(1, (j + 1) * (j + 2)), 'closed form of the instance')
    ok(net_at(A, D, c, beta, nu, j) < net_at(A, D, c, beta, nu, j + 1) < 0, 'rises, stays negative')
for b in [F(i, 1000) for i in range(1, 1001)]:
    ok(b <= w and net_dep(A, D, c, beta, nu, b) < 0, 'every affordable deposit has negative net service')
print(f' A = beta = nu = w = D = 1, c = 2: affordable counts j >= {j0}; net(j) = -1/((j+1)(j+2)): '
      f'net(1) = {net_at(A, D, c, beta, nu, 1)}, net(2) = {net_at(A, D, c, beta, nu, 2)}, '
      f'net(100) = {net_at(A, D, c, beta, nu, 100)}; it rises at every count and stays below 0, so the supremum 0 is '
      f'attained by no count and by no deposit (1,000 deposits in (0, w] checked: all negative).')
print(' the earlier text\'s "net rises and then never rises again" presumes a count at which it stops rising; here there '
      'is none.')

# the classification
n_att, n_not, n_tie = 0, 0, 0
for inst in range(600):
    A = F(rng.randint(1, 60), 10)
    c = F(rng.randint(10, 60), 10)                     # c >= 1
    beta = F(rng.randint(1, 40), 10)
    nu = F(rng.randint(0, 40), 10)
    D = F(rng.randint(1, 30), 10)
    if inst % 5 == 0:
        nu = A / beta                                  # the boundary nu beta = A
    if inst % 10 == 0:
        c = F(1)
    step_pos = lambda j: nu * beta * (j + c) * (j + c + 1) > A * (j + 1) * (j + 2)     # netFree(j) < netFree(j+1)
    J = 3000
    if nu * beta < A:
        # a first count at which one more front stops raising netFree exists, and it is the maximizer
        jstar = next(j for j in range(J) if not step_pos(j))
        ok(all(step_pos(j) for j in range(jstar)), 'rises before j*')
        ok(all(not step_pos(j) for j in range(jstar, jstar + 400)), 'never rises again')
        best = max(range(jstar + 400), key=lambda j: net_free(A, c, beta, nu, j))
        ok(net_free(A, c, beta, nu, best) == net_free(A, c, beta, nu, jstar), 'j* is a maximizer of netFree')
        # with the demand bound a maximizer over the affordable counts exists as well: net(j) is positive at some
        # count and tends to 0
        jpos = next(j for j in range(J) if net_at(A, D, c, beta, nu, j) > 0)
        ok(jpos is not None, 'positive net service at some count')
        n_att += 1
    elif nu * beta == A and c == 1:
        ok(all(net_free(A, c, beta, nu, j) == 0 for j in range(200)), 'constant 0')
        n_tie += 1
    else:
        # nu beta >= A, c > 1 (or nu beta > A): rises forever, negative, tends to 0
        ok(all(step_pos(j) for j in range(J)), 'rises at every count')
        ok(all(net_free(A, c, beta, nu, j) < 0 for j in range(J)), 'negative at every count')
        ok(all(net_at(A, D, c, beta, nu, j) < net_at(A, D, c, beta, nu, j + 1) < 0 for j in range(J)),
           'with the demand bound: rises at every count and stays negative')
        ok(-net_at(A, D, c, beta, nu, 10 ** 7) < F(1, 10 ** 5), 'tends to 0')
        n_not += 1
print(f' 600 random instances (c >= 1): with nu beta < A a best count exists and is the first at which one more front '
      f'stops raising netFree ({n_att} instances); with nu beta >= A net service is negative at every count and rises '
      f'toward 0 without reaching it ({n_not}); with nu beta = A and c = 1 netFree is 0 at every count ({n_tie}).')

# deposits in whole units of a least deposit d0: a best deposit exists
cnt = 0
for inst in range(400):
    A = F(rng.randint(1, 60), 10)
    c = F(rng.randint(10, 60), 10)
    beta = F(rng.randint(1, 40), 10)
    nu = F(rng.randint(0, 40), 10)
    D = F(rng.randint(1, 30), 10)
    d0 = F(rng.randint(1, 30), 100)
    k0 = int(beta // d0) + 1                            # the least k with k d0 > beta
    ok(k0 * d0 > beta and (k0 - 1) * d0 <= beta, 'k0')
    vals = [net_dep(A, D, c, beta, nu, k * d0) for k in range(1, k0 + 1)]
    best = max(vals)
    ok(all(net_dep(A, D, c, beta, nu, k * d0) <= best for k in range(1, 6 * k0 + 50)), 'attained among k <= k0')
    cnt += 1
print(f' deposits in whole units of a least deposit d0: the best net service is attained at some k d0 with '
      f'k <= floor(beta/d0) + 1, in {cnt} of {cnt} random instances (beyond beta a larger deposit only costs).')
A, beta, nu, w, D, c = F(1), F(1), F(1), F(1), F(1), F(2)
for d0 in (F(1, 10), F(1, 100)):
    k0 = int(beta // d0) + 1
    vals = {k: net_dep(A, D, c, beta, nu, k * d0) for k in range(1, k0 + 1) if k * d0 <= w}
    kb = max(vals, key=lambda k: vals[k])
    print(f' the instance above with d0 = {d0}: best affordable deposit {kb * d0} (count {beta // (kb * d0)}), net '
          f'service {vals[kb]} = {float(vals[kb]):.5f}, attained and still negative: not serving (net service 0) is '
          f'better.')


# ---------------------------------------------------------------------------------------------------------------- 2
print('\n== 2. Proposition 10.1: the largest cap')


def C(e, m, c, u):
    return c * topm(e, m) + sum(up * ep for up, ep in zip(u, e))


def cap_in_range(D, m, c, u, a):
    """The largest theta in [0, max D] with C(min(D, theta)) <= a, exactly (C is piecewise linear and nondecreasing in
    theta, with kinks at the demands)."""
    pts = sorted(set([F(0)] + list(D)))
    g = lambda th: C([min(d, th) for d in D], m, c, u)
    if g(pts[-1]) <= a:
        return pts[-1]
    for lo, hi in zip(pts, pts[1:]):
        if g(hi) > a:
            glo, ghi = g(lo), g(hi)
            return lo + (a - glo) * (hi - lo) / (ghi - glo)
    raise AssertionError


# the boundary instance: all demand fits
D, m, c, u, a = [F(1), F(1)], 1, F(1), [F(0), F(0)], F(5)
g = lambda th: C([min(d, th) for d in D], m, c, u)
ok(all(g(F(th)) <= a for th in (0, 1, 2, 10, 10 ** 6)), 'every theta is within the allotment')
ok(all(g(F(th)) == g(F(1)) for th in (1, 2, 10, 10 ** 6)), 'every theta above the largest demand gives the same')
ok(cap_in_range(D, m, c, u, a) == 1, 'largest cap in [0, max D]')
print(' two parties, D = (1, 1), m = 1, c = 1, u = 0, a_t = 5: C(min(D, theta)) = min(1, theta) <= 5 for every theta, so '
      '"the largest theta with C(min(D, theta)) <= a_t" does not exist; every theta >= 1 gives the allocation (1, 1). '
      'The largest theta in [0, max_p D_p] = [0, 1] is 1.')
n_fit, n_bind = 0, 0
for inst in range(800):
    n = rng.randint(1, 7)
    m = rng.randint(1, n)
    c = F(rng.randint(1, 20), 10)
    u = [F(rng.randint(0, 10), 10) for _ in range(n)]
    D = [F(rng.randint(0, 20), 10) for _ in range(n)]
    a = F(rng.randint(0, 200), 10)
    Dmax = max(D)
    th = cap_in_range(D, m, c, u, a)
    x = [min(d, th) for d in D]
    ok(0 <= th <= Dmax and C(x, m, c, u) <= a, 'in range and feasible')
    # it is the largest in the range: any larger theta in the range is infeasible
    for k in range(1, 6):
        th2 = th + (Dmax - th) * F(k, 5)
        if th2 > th:
            ok(C([min(d, th2) for d in D], m, c, u) > a, 'no larger cap in the range is feasible')
    if C(D, m, c, u) <= a:
        ok(th == Dmax and x == D, 'all demand fits: theta* = max D and everyone is served in full')
        ok(all(C([min(d, Dmax + F(k)) for d in D], m, c, u) <= a for k in (1, 7, 1000)), 'no largest unrestricted cap')
        n_fit += 1
    else:
        ok(C(x, m, c, u) == a and th < Dmax, 'demand binds: the allotment is used up, and theta* < max D')
        n_bind += 1
    # the floor of an allocation, with phi restricted to [0, max D]: F(x) = theta*
    # F(e) = max{phi in [0, Dmax] : e_p >= min(D_p, phi) for all p}
    def floor_of(e):
        cands = [Dmax] + [e[p] for p in range(n) if e[p] < D[p]]
        return min(cands)
    ok(floor_of(x) == th or (th < Dmax and all(D[p] <= th for p in range(n))) or floor_of(x) >= th, 'floor of the cap')
    ok(floor_of(x) >= th, 'the cap allocation has floor at least theta*')
    # no feasible allocation has a higher restricted floor: random feasible allocations
    for _ in range(10):
        e = [d * F(rng.randint(0, 10), 10) for d in D]
        if C(e, m, c, u) <= a:
            ok(floor_of(e) <= floor_of(x), 'no feasible allocation has a higher floor')
print(f' 800 random rounds: the largest theta in [0, max D] exists in every one; when all demand fits ({n_fit} rounds) '
      f'it is max D, everyone is served in full and no largest unrestricted theta exists; otherwise ({n_bind}) it is '
      f'below max D and uses the whole allotment. With phi restricted to [0, max D] as well, the floor F is defined for '
      f'every allocation, and no feasible allocation tried had a higher floor than the cap\'s.')


# ---------------------------------------------------------------------------------------------------------------- 3
print('\n== 3. Proposition 10.10(c): coverage exactly at the floor of the checks')
mg, U, Uo, s, rho = F(1), F(0), F(0), F(1, 10), F(1, 2)
lamV = F(1, 10)
RV = lamV * (mg + Uo)
ok(RV == mg * s + U, 'R_V equals the limit of the checks')
ok(not (lamV * (mg + Uo) < mg * s + U), 'the earlier text\'s condition for "no number matches" is false here')
iotaV = lamV + (lamV * Uo - U) / mg
ok(iotaV == s, 'iota_V = s: Proposition 7.1 reaches no target at or below s')
for k in range(0, 400):
    Ak = mg * (s + (1 - s) * rho ** k) + U
    ok(Ak - RV == F(9, 10) * rho ** k > 0, 'every finite number of authorizers is strictly worse')
print(f' m gamma = 1, U = U° = 0, s = 1/10, rho_A = 1/2, lambda_V = 1/10: R_V = {RV} = m gamma s + U, so the earlier text '
      f'sends the case to "otherwise", with iota_V = {iotaV} = s; but A_k - R_V = (9/10)(1/2)^k > 0 for every k '
      f'(checked to k = 399): no number of authorizers matches the coverage.')
# the dichotomy with <=
n_no, n_yes = 0, 0
for inst in range(1500):
    mg = F(rng.randint(1, 30), 10)
    U = F(rng.randint(0, 30), 10)
    Uo = F(rng.randint(0, 30), 10)
    s = F(rng.randint(0, 9), 10)
    rho = F(rng.randint(1, 9), 10)
    lamV = F(rng.randint(0, 20), 20)
    if inst % 4 == 0:                                  # put R_V exactly at the floor when that share is admissible
        lamV = (mg * s + U) / (mg + Uo)
    RV = lamV * (mg + Uo)
    Ak = lambda k: mg * (s + (1 - s) * rho ** k) + U
    if RV <= mg * s + U:
        ok(all(Ak(k) > RV for k in range(0, 300)), 'no number of authorizers matches')
        n_no += 1
    else:
        k1 = next(k for k in range(0, 5000) if Ak(k) <= RV)       # the least number that matches
        iotaV = lamV + (lamV * Uo - U) / mg
        ok(iotaV > s, 'iota_V above the floor')
        if iotaV >= 1:
            ok(k1 == 0, 'zero authorizers already match')
        else:
            kform = ceil(log(float((iotaV - s) / (1 - s))) / log(float(rho)) - 1e-12)
            ok(k1 == kform, 'the least number is Proposition 7.1\'s')
        n_yes += 1
print(f' 1,500 random cases (a quarter with R_V exactly at m gamma s + U): when lambda_V (m gamma + U°) <= m gamma s + U '
      f'no number of authorizers matches ({n_no} cases, k up to 299); otherwise the least number that matches is '
      f'Proposition 7.1\'s at the target iota_V > s ({n_yes} cases).')
# the worked example of Section 10: lambda*(s) = 169/6109
gamma, s, rho = F(1, 1000), F(1, 100), F(77, 500)
n, m = 100, 6
u = [F(1, 10 ** 7)] * 90 + [F(1, 10 ** 5)] * 10
U = sum(u)
lam_s = (m * gamma * s + U) / (m * gamma + U)
ok(lam_s == F(169, 6109), 'lambda*(s)')
RV = lam_s * (m * gamma + U)
ok(RV == m * gamma * s + U == F(169, 10 ** 6), 'R_V at lambda*(s)')
ok(all(m * gamma * (s + (1 - s) * rho ** k) + U > RV for k in range(0, 200)), 'beats every number at the switch itself')
print(f' Section 10\'s round, u° = u: at lambda_V = lambda*(s) = {lam_s} exactly, refusing behind the coverage has '
      f'hazard {float(RV):.3e} = m gamma s + U, below m gamma iota_k + U for every k: the coverage beats every number '
      f'of authorizers at or below lambda*(s), not only below it.')


# ---------------------------------------------------------------------------------------------------------------- 4
print('\n== 4. Proposition 10.10(d): no crossing, a win at every share, plateaus')
D = [F(1)] * n
iota = {k: s + (1 - s) * rho ** k for k in range(1, 9)}
Aex = lambda ib: m * gamma * ib + U


def Hstar(lam, k=2, uo=None, lamH=None):
    uo = u if uo is None else uo
    return closed_unit(m, gamma, iota[k], lam, u, uo, lamH=lamH)


grid = [F(i, 2000) for i in range(0, 2001)]
vals = [Hstar(l) for l in grid]
ok(all(x <= y for x, y in zip(vals, vals[1:])), 'the least hazard never falls as the share rises')
ok(Hstar(F(1, 3)) == least(D, m, gamma, iota[2], [F(1, 3)] * n, u, u)[0], 'closed form agrees with the exact least')
A2, A3, A1 = Aex(iota[2]), Aex(iota[3]), Aex(iota[1])
lam2 = (m * gamma * iota[2] + U) / (m * gamma + U)                  # the design's own switch at k0 = 2
ok(all((Hstar(l) == A2) == (l >= lam2) for l in grid), 'the least hazard is flat at A_2 from the switch on')
print(f' Section 10\'s round, k0 = 2, u° = u, one common share lambda in [0, 1] (2,001 grid points): the least hazard '
      f'H*(lambda) never falls, and it is flat, equal to A_2 = {float(A2):.4e}, on [{float(lam2):.4f}, 1] (a plateau).')


def segment(cval, strict=True):
    """The grid shares at which H* < c (strict) or H* <= c."""
    return [l for l, v in zip(grid, vals) if (v < cval if strict else v <= cval)]


for name, cval in (('a third authorizer, c = A_3', A3), ('the design it started from, c = A_2', A2),
                   ('one authorizer, c = A_1', A1), ('a rival with hazard 0', F(0))):
    st, wk = segment(cval, True), segment(cval, False)
    # initial segments
    ok(st == grid[:len(st)] and wk == grid[:len(wk)], 'initial segments')
    if not st:
        d = 'never beats it (no crossing)'
    elif len(st) == len(grid):
        d = 'beats it at every share in [0, 1]'
    else:
        d = f'beats it exactly below a threshold in ({float(st[-1]):.4f}, {float(grid[len(st)]):.4f}]'
    if len(wk) == len(st):
        t = 'no ties on the grid'
    else:
        t = f'ties with it on [{float(wk[len(st)]):.4f}, {float(wk[-1]):.4f}]'
    print(f'   against {name} ({float(cval):.4e}): coverage {d}; {t}.')
# exact thresholds for the two interior cases (refusal: R(lambda) = lambda (m gamma + U) crosses c)
t3 = A3 / (m * gamma + U)
ok(Hstar(t3) == A3 and Hstar(t3 - F(1, 10 ** 9)) < A3, 'exact threshold against a third authorizer')
print(f'   exact thresholds: against a third authorizer {float(t3):.4f} (the earlier text\'s 0.0312); against the design it '
      f'started from {float(lam2):.4f} (the earlier text\'s 0.0507), above which the two tie.')
# lam_A alone (lam_H = 1): no crossing against A_3 at u° = u, since H*(0) = min over plans with honest refusals at full
# outside hazard
v0 = Hstar(F(0), lamH=F(1))
print(f'   lowering lambda_A alone (lambda_H = 1, u° = u): H* at lambda_A = 0 is {float(v0):.4e}; against a rival at or '
      f'below that level there is no crossing: coverage never beats it, at any share.')
ok(v0 > 0, 'positive least hazard at share 0 when lambda_H = 1')
# random monotone continuous piecewise-linear functions: the trichotomy and the two thresholds
cnt = 0
for inst in range(500):
    K = rng.randint(1, 6)
    xs = sorted(set([F(0), F(1)] + [F(rng.randint(1, 19), 20) for _ in range(K)]))
    ys = [F(rng.randint(0, 5), 10)]
    for _ in xs[1:]:
        ys.append(ys[-1] + (F(rng.randint(0, 5), 10) if rng.random() < 0.7 else F(0)))   # flat pieces allowed

    def f(x, xs=xs, ys=ys):
        for (x0, y0), (x1, y1) in zip(zip(xs, ys), zip(xs[1:], ys[1:])):
            if x0 <= x <= x1:
                return y0 + (y1 - y0) * (x - x0) / (x1 - x0)
        raise AssertionError

    cval = F(rng.randint(-2, 32), 10)
    pts = [F(i, 400) for i in range(401)]
    st = [x for x in pts if f(x) < cval]
    wk = [x for x in pts if f(x) <= cval]
    ok(st == pts[:len(st)] and wk == pts[:len(wk)] and len(st) <= len(wk), 'initial segments, strict inside weak')
    if f(F(0)) >= cval:
        ok(not st, 'no crossing')
    elif f(F(1)) < cval:
        ok(len(st) == len(pts), 'wins at every share')
    else:
        # one threshold t in (0, 1] with f(t) = c, and f < c exactly below it
        t = min(x for x in pts if f(x) >= cval)
        ok(all((f(x) < cval) == (x < t) for x in pts), 'exactly below the threshold')
    ok(all(f(x) == cval for x in wk[len(st):]), 'between the two ends the designs tie')
    cnt += 1
print(f' {cnt} random nondecreasing continuous piecewise-linear least hazards on [0, 1] with flat pieces, against a '
      f'random rival: the shares that beat it are empty, all of [0, 1] or [0, t); the shares at least as safe form a '
      f'closed initial segment, and between the two ends the designs tie.')

print(f'\nALL PASS: {checks} exact checks.')
