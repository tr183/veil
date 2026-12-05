"""The confidence level: when it may be chosen, and what it should make least (Section 10, "The confidence level").

Run: python3 -I examples/level.py > examples/level.out     (standard library only; exact fractions, floats where a logarithm is needed)

Extends examples/horizon.py, part B. Five parts.
 A. A level chosen after the evidence loses coverage: an exact two-level example, and a grid of K levels.
 B. A realized sum of allotments is a report; the bound on the chance is the expected sum or the largest sum.
 C. The level fixed before the evidence, in the worked example: the design's least point (the numbers of
    examples/horizon.py), and what committing to a level that turns out not to be the least costs.
 D. A grid of levels kept open until after the evidence: what it costs in the worked example.
 E. Which bound the level should make least: the ledger's (through the bottleneck) or the bound over every route.
    An exact two-setting example, then the worked round with a certified outside share.
"""
from fractions import Fraction as F
import math

# ---------------------------------------------------------------------------------------------- A
print('== A. A level chosen after the evidence')
# True rate theta = 1. X is uniform on [0, 1]. The bound at level alpha is U_alpha = 1 if X > alpha, else 0.
# For each fixed alpha it fails (U_alpha < theta) exactly when X <= alpha: chance alpha.


def select(levels, x):
    """The level that makes bound + level least on the sample x (ties to the smaller level)."""
    return min(levels, key=lambda a: (a + (1 if x > a else 0), a))


def chosen_after(levels):
    """Exact failure chance, mean reported level and mean reported total when the level is chosen after seeing X.
    X is uniform, so integrate over the intervals cut by the levels (the selection is constant on each)."""
    cuts = [F(0)] + sorted(levels) + [F(1)]
    fail = mean_level = mean_total = F(0)
    for lo, hi in zip(cuts, cuts[1:]):
        if hi == lo:
            continue
        x = (lo + hi) / 2
        a = select(levels, x)
        up = 1 if x > a else 0
        mass = hi - lo
        fail += mass * (1 if up < 1 else 0)
        mean_level += mass * a
        mean_total += mass * (a + up)
    return fail, mean_level, mean_total


two = [F(1, 100), F(1, 20)]
for a in two:
    f1, l1, t1 = chosen_after([a])
    assert f1 == a and l1 == a
    print(f' level fixed in advance at {a}: the bound fails with chance {f1} (its level); mean reported total {t1}')
fail, lvl, tot = chosen_after(two)
assert (fail, lvl, tot) == (F(1, 20), F(29, 2500), F(601, 625))
print(f' level chosen after the sample, between {two[0]} and {two[1]}, as the one with the smaller bound + level:')
print(f'   the chosen bound fails with chance {fail} = {float(fail)}; the level it reports averages {lvl} = {float(lvl)};')
print(f'   the reported total averages {tot} = {float(tot):.4f}, below the true rate 1')
for K in (2, 5, 10, 100):
    levels = [F(j, 20 * K) for j in range(1, K + 1)]          # K levels up to 1/20
    fail, lvl, tot = chosen_after(levels)
    assert fail == max(levels)
    print(f'   K = {K:>3} levels up to {max(levels)}: failure chance {fail} (the largest level), mean reported level '
          f'{float(lvl):.5f}, ratio {float(fail / lvl):.1f}')
print(' The failure chance of a level chosen after the evidence is that of the largest level it could have chosen.')

# ---------------------------------------------------------------------------------------------- B
print('\n== B. The sum on one history is a report; the bound is the expected sum, or the largest sum')
# Round 1: allotment 1/100, harm with chance 1/100. If no harm, a measurement moves the bounds: with chance 1/2 the
# round-2 allotment is 0 (nothing served), with chance 1/2 it is 1/50; the round-2 harm chance equals the allotment.
a1 = F(1, 100)
branches = [(F(1, 2), F(0)), (F(1, 2), F(1, 50))]
p_harm = a1 + (1 - a1) * sum(w * a2 for w, a2 in branches)
exp_sum = a1 + (1 - a1) * sum(w * a2 for w, a2 in branches)        # spending stops at a harm
exp_sum_all = a1 + sum(w * a2 for w, a2 in branches)               # spending counted on every path
sums = [a1 + a2 for _, a2 in branches]
assert p_harm == F(199, 10000) and min(sums) == F(1, 100) and max(sums) == F(3, 100) and exp_sum_all == F(1, 50)
assert min(sums) < p_harm <= exp_sum <= exp_sum_all <= max(sums)
print(f' chance of a harm within two rounds: {p_harm} = {float(p_harm)}')
print(f' sum of allotments on the two histories: {sums[0]} and {sums[1]}; expected sum {exp_sum_all} '
      f'(counting only rounds reached without harm: {exp_sum}); largest sum {max(sums)}')
print(f' the sum on the first history, {sums[0]}, is below the chance {p_harm}: a realized sum does not bound it. '
      f'The expected sum and the largest sum do.')

# ---------------------------------------------------------------------------------------------- C
print('\n== C. The level fixed before the evidence: the design\'s least point (inputs of examples/horizon.py)')
gamma, m, D = F(1, 1000), 6, F(1)
s, rhoA, k = F(1, 100), F(77, 500), 2
n_plants = 866
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)
Uo = U                                                # the reading u° = u


def s_bar(delta, n=n_plants):
    return 1 - (delta / 6) ** (1 / n)                 # zero passes in n plants, at the share delta/6


def iota_bar(delta, n=n_plants):
    sb = s_bar(delta, n)
    return sb + (1 - sb) * float(rhoA) ** k


def bound_served(delta, T, n=n_plants, own=False):
    """T rounds of serving all at the level delta: the deliberate term (as examples/horizon.py), plus the parties'
    own hazard when own=True, plus delta."""
    return T * (float(gamma) * m * float(D) * iota_bar(delta, n) + (float(U) if own else 0.0)) + delta


def argmin(f, lo=1e-12, hi=0.5):
    for _ in range(300):                               # golden section on a function with one least point
        a = lo + (hi - lo) * 0.381966
        b = lo + (hi - lo) * 0.618034
        if f(a) < f(b):
            hi = b
        else:
            lo = a
    return (lo + hi) / 2


dstar = {}
for T in (100, 1000):
    d = argmin(lambda x: bound_served(x, T))
    dstar[T] = d
    G = T * float(gamma) * m * float(D) * (1 - float(rhoA) ** k)
    print(f' T = {T:>5} rounds, {n_plants} plants planned, no pass expected: least point delta* = {d:.3e} '
          f'(G/n = {G / n_plants:.3e}); bound at delta* {bound_served(d, T):.4e}')
assert abs(dstar[100] - 6.693e-4) < 1e-6 and abs(dstar[1000] - 6.711e-3) < 1e-5     # examples/horizon.out
print(' (these are the values the paper quotes, 6.7e-4 and 6.7e-3: they use the number of plants and the exposure, and'
      ' no outcome of a plant)')
print(' What a committed level costs when it is not the least point (the bound is flat there):')
for T in (100, 1000):
    d = dstar[T]
    b0 = bound_served(d, T)
    for x in (F(1, 10), F(1, 2), 2, 10):
        b = bound_served(d * float(x), T)
        approx = d * (float(x) - 1 - math.log(float(x)))
        print(f'   T = {T:>5}: committed at {str(x):>4} x delta*: excess {b - b0:.3e} ({(b - b0) / b0:.2%} of the bound); '
              f'delta*(x - 1 - ln x) = {approx:.3e}')
b_100_at_1000 = bound_served(dstar[100], 1000) - bound_served(dstar[1000], 1000)
b_1000_at_100 = bound_served(dstar[1000], 100) - bound_served(dstar[100], 100)
print(f' the level fixed for a report of 100 rounds, kept for a report of 1,000: excess {b_100_at_1000:.3e} '
      f'({b_100_at_1000 / bound_served(dstar[1000], 1000):.2%}); the level for 1,000 used at 100: excess {b_1000_at_100:.3e} '
      f'({b_1000_at_100 / bound_served(dstar[100], 100):.2%})')
# if a plant passes, the committed level still holds; the bound is then the exact one-sided bound with one pass


def cp_upper(passes, n, level):
    """Exact (Clopper-Pearson) upper bound: the largest p with P(Bin(n, p) <= passes) >= level, by bisection."""
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        cdf = sum(math.comb(n, j) * mid ** j * (1 - mid) ** (n - j) for j in range(passes + 1))
        if cdf >= level:
            lo = mid
        else:
            hi = mid
    return lo


d = dstar[100]
for passes in (0, 1, 2):
    sb = cp_upper(passes, n_plants, d / 6)
    ib = sb + (1 - sb) * float(rhoA) ** k
    print(f'   at the committed level {d:.3e}, with {passes} of {n_plants} plants passed: s_bar = {sb:.5f}, iota_bar = {ib:.5f},'
          f' 100-round bound {100 * float(gamma) * m * ib + d:.4e}')
assert abs(cp_upper(0, n_plants, d / 6) - s_bar(d)) < 1e-12

# ---------------------------------------------------------------------------------------------- D
print('\n== D. A grid of levels kept open until the plants are graded (100-round report, 866 plants, no pass)')
d = dstar[100]
b0 = bound_served(d, 100)
grid = [d / 2, d, 2 * d]
# nested bounds (one construction, as the zero-pass bound): all hold together unless the bound at the largest level
# fails, so the charge is the largest level, and the least total is then the bound at that level
nested = bound_served(max(grid), 100)
# a union bound over the grid: charge the sum of the levels, and take the tightest bound (the largest level's)
union = bound_served(max(grid), 100) - max(grid) + sum(grid)
print(f' grid (delta*/2, delta*, 2 delta*) = ({grid[0]:.3e}, {grid[1]:.3e}, {grid[2]:.3e})')
print(f' fixed at delta*:                     bound {b0:.4e}')
print(f' grid, bounds nested, charge max:     bound {nested:.4e} (excess {nested - b0:.3e}, {(nested - b0) / b0:.2%}) '
      f'= the bound of the single level 2 delta*')
print(f' grid, union bound, charge the sum:   bound {union:.4e} (excess {union - b0:.3e}, {(union - b0) / b0:.2%})')
print(' Keeping the grid open buys nothing: with nested bounds it is the single level at the top of the grid.')

# ---------------------------------------------------------------------------------------------- E
print('\n== E. Which bound the level makes least')
# E1. One party, unit demand, m = 1, gamma = 1, escape 3/10, no own hazard. Two settings fixed in advance:
# level 1/100 with the outside share bounded by 31/100, level 2/100 with 299/1000.
iota1 = F(3, 10)
print(' E1. one party, unit demand and potency, escape 3/10, no own hazard; two settings fixed in advance')
rows = []
for delta, lam in ((F(1, 100), F(31, 100)), (F(2, 100), F(299, 1000))):
    serve, refuse = iota1, lam                         # H_lambda(1) and H_lambda(0)
    plan = 'serve' if serve <= refuse else 'refuse'
    Hs = min(serve, refuse)
    a_in = serve if plan == 'serve' else F(0)
    rows.append((delta, lam, plan, a_in + delta, Hs + delta))
    print(f'   level {delta}, outside share at most {lam}: least plan {plan}; ledger + level = {a_in + delta} = '
          f'{float(a_in + delta)}; every route + level = {Hs + delta} = {float(Hs + delta)}')
assert rows[0][2] == 'serve' and rows[1][2] == 'refuse'
assert rows[1][3] < rows[0][3] and rows[0][4] < rows[1][4]
assert (rows[0][3], rows[1][3], rows[0][4], rows[1][4]) == (F(31, 100), F(1, 50), F(31, 100), F(319, 1000))
print(f'   the ledger\'s total prefers the second setting ({rows[1][3]} < {rows[0][3]}); the bound over every route prefers '
      f'the first ({rows[0][4]} < {rows[1][4]})')

# E2. The worked round (n = 100, m = 6, k = 2, records 90 at 1e-7 and 10 at 1e-5, u° = u), T rounds, 866 clean
# plants for s_bar and n_lam resolved refusals with none run elsewhere for the outside share, each at the share
# delta/6. Equal lam for all, unit demands: the least plan is serve all or refuse all here (examples/installation.py,
# section 3), with A = m gamma iota + U and R = lam (m gamma + U°).
T, n_lam = 100, 150
mg = float(gamma) * m


def lam_bar(delta, n=n_lam):
    return 1 - (delta / 6) ** (1 / n)


def A_of(delta):
    return mg * iota_bar(delta) + float(U)


def R_of(delta):
    return lam_bar(delta) * (mg + float(Uo))


def ledger_total(delta):
    return T * (A_of(delta) if A_of(delta) <= R_of(delta) else 0.0) + delta


def route_total(delta):
    return T * min(A_of(delta), R_of(delta)) + delta


print(f' E2. the worked round over {T} rounds, {n_plants} clean plants, {n_lam} resolved refusals with none run elsewhere')
# the flip: refuse all becomes least where R(delta) = A(delta)
lo, hi = 1e-9, 0.5
assert A_of(lo) < R_of(lo) and A_of(hi) > R_of(hi)
for _ in range(200):
    mid = math.sqrt(lo * hi)
    if A_of(mid) <= R_of(mid):
        lo = mid
    else:
        hi = mid
flip = hi
d_serve = argmin(lambda x: T * A_of(x) + x, 1e-9, flip)
d_refuse = argmin(lambda x: T * R_of(x) + x, flip, 0.5)
d_route = d_serve if route_total(d_serve) <= route_total(d_refuse) else d_refuse
print(f'   below delta = {flip:.3e} the least plan serves all (the outside share\'s bound {lam_bar(flip):.4f} is above the '
      f'switch); above it, it refuses all')
print(f'   the ledger\'s total sum a* + delta: {ledger_total(d_serve):.4e} at its best serving level {d_serve:.3e}; just above '
      f'the flip it is delta alone, {flip:.3e}: the ledger\'s least point is the flip')
print(f'   the bound over every route there: {route_total(flip * (1 + 1e-9)):.4e}')
print(f'   the bound over every route is least at delta = {d_route:.3e}: {route_total(d_route):.4e} '
      f'({"serve all" if d_route == d_serve else "refuse all"}); its best refusing level {d_refuse:.3e} gives '
      f'{route_total(d_refuse):.4e}')
extra = route_total(flip * (1 + 1e-9)) - route_total(d_route)
print(f'   choosing the level by the ledger\'s total costs {extra:.3e} in the bound over every route '
      f'({extra / route_total(d_route):.2%}), reports {flip:.3e} and serves no one')
assert ledger_total(flip * (1 + 1e-9)) < ledger_total(d_serve) and extra > 0
# E3. With the outside share uncertified (its upper end 1) the plan is serve all at every level, and the two totals
# differ by nothing: the least point is the one of part C, with the parties' own hazard added as a constant.
d_own = argmin(lambda x: bound_served(x, 100, own=True))
print(f' E3. outside share uncertified (upper end 1): serve all at every level; least point of the bound over every '
      f'route {d_own:.3e} (part C: {dstar[100]:.3e}); the paper\'s 6.7e-4 stands')
assert abs(d_own - dstar[100]) < 1e-9
