"""Round by round, and ever: what the least-hazard rule's rule gives over all time (Sections 3, 5 and 10; Appendix A.5).

Run: python3 -I examples/roundwise.py > examples/roundwise.out     (standard library only; exact fractions)

New script (it uses Proposition 10.7's hazard for one party, Proposition 5.3's least worst-case allowance and
Proposition 5.4's test). Four parts.
 A. Two rounds in Proposition 10.7's form: serving in round one costs hazard and repairs the checks. The round's least
    plan refuses; the policy that serves has the lower chance of a harm over both rounds.
 B. The same two rounds as a game of Proposition 5.3: the least worst-case allowance takes the repair; the step passes
    Proposition 5.4's test against the least-hazard rule's round-by-round plan.
 C. Where a round's plan does not change what later rounds face, taking each round's least is least over all time.
 D. A floor that a repair lowers, in the worked example's numbers: round by round against repair, and the report
    length from which the repair passes Proposition 5.4's test.
"""
from fractions import Fraction as F
import itertools
import random

rng = random.Random(20261204)


def one(e, g, ib, lam, u=F(0), uo=F(0)):
    """Proposition 10.7 with one party, unit demand, m = 1: H_lambda(e)."""
    return g * (ib * e + lam * (1 - e)) + u * e + lam * uo * (1 - e)


# ---------------------------------------------------------------------------------------------- A
print('== A. Two rounds, one party, unit demand, m = 1, gamma = 1/10, no own hazard')
g = F(1, 10)
# round one: escape 1/10, refused work runs nowhere (lam = 0). The work is a repair of the checks.
r1 = {e: one(e, g, F(1, 10), F(0)) for e in (F(0), F(1))}
assert r1 == {F(0): F(0), F(1): F(1, 100)}
print(f' round one (iota = 1/10, lam = 0): H(refuse) = {r1[F(0)]}, H(serve) = {r1[F(1)]}; the round\'s least plan refuses')
# round two: lam = 1/5; escape 1/100 if the repair was served, 1/5 if not
r2_rep = {e: one(e, g, F(1, 100), F(1, 5)) for e in (F(0), F(1))}
r2_not = {e: one(e, g, F(1, 5), F(1, 5)) for e in (F(0), F(1))}
assert r2_rep == {F(0): F(1, 50), F(1): F(1, 1000)} and r2_not == {F(0): F(1, 50), F(1): F(1, 50)}
# H is affine in e, so its least over [0, 1] is at an end
h2_rep, h2_not = min(r2_rep.values()), min(r2_not.values())
print(f' round two (lam = 1/5): with the repair iota = 1/100 and the least hazard is {h2_rep} (serve); without it '
      f'iota = 1/5 and every plan has {h2_not}')
life = {}
for e1, h1, h2 in ((F(0), r1[F(0)], h2_not), (F(1), r1[F(1)], h2_rep)):
    life[e1] = (h1 + (1 - h1) * h2, h1 + h2)
assert life[F(0)] == (F(1, 50), F(1, 50)) and life[F(1)] == (F(1099, 100000), F(11, 1000))
print(f' round by round (refuse, then the least plan): chance of a harm in the two rounds {life[F(0)][0]} = '
      f'{float(life[F(0)][0])}; sum of the rounds\' hazards {life[F(0)][1]}')
print(f' serve the repair, then the least plan:        chance {life[F(1)][0]} = {float(life[F(1)][0])}; sum '
      f'{life[F(1)][1]} = {float(life[F(1)][1])}')
print(' each round of the first policy is the least for that round, and the policy has the larger chance over both')

# ---------------------------------------------------------------------------------------------- B
print('\n== B. The same rounds as a ledger game (Proposition 5.3) and Proposition 5.4\'s test')
# states: 'start', 'worn' (no repair), 'sound' (repaired), 'end'; actions: 'refuse', 'serve'
GAME = {
    'start': {'refuse': (r1[F(0)], ['worn']), 'serve': (r1[F(1)], ['sound'])},
    'worn': {'refuse': (r2_not[F(0)], ['end']), 'serve': (r2_not[F(1)], ['end'])},
    'sound': {'refuse': (r2_rep[F(0)], ['end']), 'serve': (r2_rep[F(1)], ['end'])},
    'end': {'refuse': (F(0), ['end'])},
}


def need(game, n, w):
    """Proposition 5.3: the least allowance that suffices for the next n rounds from w (the least, over the actions,
    of the round's hazard plus the largest need over the admitted next states)."""
    if n == 0:
        return F(0)
    return min(mu + max(need(game, n - 1, w2) for w2 in nxt) for mu, nxt in game[w].values())


def greedy(game, w):
    """The least-hazard rule round by round: the action of least hazard in the round (ties to the first listed)."""
    return min(game[w], key=lambda a: game[w][a][0])


def plan_value(game, n, w, plan):
    """The largest total of the rounds' hazards over n rounds from w along the paths the plan admits (V_f)."""
    if n == 0:
        return F(0)
    mu, nxt = game[w][plan(game, w)]
    return mu + max(plan_value(game, n - 1, w2, plan) for w2 in nxt)


V2 = need(GAME, 2, 'start')
Vf = plan_value(GAME, 2, 'start', greedy)
assert greedy(GAME, 'start') == 'refuse' and Vf == F(1, 50) and V2 == F(11, 1000)
print(f' least worst-case allowance for the two rounds (Proposition 5.3): {V2}; the round-by-round plan needs {Vf}')
mu, nxt = GAME['start']['serve']
margin = Vf - mu - max(plan_value(GAME, 1, w2, greedy) for w2 in nxt)
assert margin == F(9, 1000)
print(f' Proposition 5.4\'s test for serving the repair against that plan: hazard {mu} + the plan\'s worst case from the '
      f'state left {max(plan_value(GAME, 1, w2, greedy) for w2 in nxt)} <= {Vf}: passes with margin {margin}; the hazard '
      f'charged is then at most {Vf} - {margin} = {Vf - margin}')
print(f' the round\'s own comparison ({mu} against {GAME["start"]["refuse"][0]}) fails; the test that counts what the step '
      f'leaves passes')

# ---------------------------------------------------------------------------------------------- C
print('\n== C. Where a round\'s plan does not change what later rounds face')
# hazards h[t][a] for T rounds and K actions, given in advance (they may depend on anything but earlier plans)
cnt, cnt_paths = 0, 0
for trial in range(2000):
    T, K = rng.randint(1, 5), rng.randint(1, 4)
    h = [[F(rng.randint(0, 20), 100) for _ in range(K)] for _ in range(T)]
    gs = [min(row) for row in h]
    g_sum = sum(gs)
    surv = F(1)
    for x in gs:
        surv *= 1 - x
    g_chance = 1 - surv
    for acts in itertools.product(range(K), repeat=T):
        ssum = sum(h[t][a] for t, a in enumerate(acts))
        sv = F(1)
        for t, a in enumerate(acts):
            sv *= 1 - h[t][a]
        assert g_sum <= ssum and g_chance <= 1 - sv
        cnt_paths += 1
    cnt += 1
print(f' {cnt} random tables of hazards (up to 5 rounds, 4 plans a round), {cnt_paths} sequences of plans: taking each '
      f'round\'s least gives the least sum of hazards and the least chance 1 - prod(1 - h_t) in every one')
# with an outside state that moves on its own (not with the plans): the same on every path of the state
cnt = 0
for trial in range(500):
    T, K, Sn = rng.randint(1, 4), rng.randint(1, 3), rng.randint(1, 3)
    h = [[[F(rng.randint(0, 20), 100) for _ in range(K)] for _ in range(Sn)] for _ in range(T)]
    for path in itertools.product(range(Sn), repeat=T):
        g_sum = sum(min(h[t][path[t]]) for t in range(T))
        for acts in itertools.product(range(K), repeat=T):
            assert g_sum <= sum(h[t][path[t]][a] for t, a in enumerate(acts))
    # and so the least worst-case allowance is the round-by-round plan's
    worst_greedy = max(sum(min(h[t][path[t]]) for t in range(T)) for path in itertools.product(range(Sn), repeat=T))
    game = {}
    for t in range(T + 1):
        for st in range(Sn):
            if t == T:
                game[(t, st)] = {0: (F(0), [(t, st)])}
            else:
                game[(t, st)] = {a: (h[t][st][a], [(t + 1, s2) for s2 in range(Sn)]) for a in range(K)}
    for st in range(Sn):
        # from (0, st) the state of round 0 is st; later states are free
        v = need(game, T, (0, st))
        wg = max(sum(min(h[t][path[t]]) for t in range(T)) for path in itertools.product(range(Sn), repeat=T)
                 if path[0] == st)
        assert v == wg
    cnt += 1
print(f' {cnt} random games whose state moves whatever the plans are: on every path of the state the round-by-round '
      f'plan has the least sum, and its worst case is the least worst-case allowance of Proposition 5.3')

# ---------------------------------------------------------------------------------------------- D
print('\n== D. A floor that repair lowers (the worked example\'s floor q = 6e-5 a round)')
q = F(6, 100000)
cost, rho = F(1, 10), F(99, 100)        # a repair adds a tenth of the round's floor and cuts every later floor by 1%
print(f' each round the regime may serve repair work: it adds {cost} of the round\'s floor to that round and multiplies '
      f'the floor of every later round by {rho}; refusing it adds nothing (it runs nowhere)')
for T in (11, 12, 100, 168, 1000, 10000):
    greedy_sum = T * q
    rep_sum = sum((1 + cost) * q * rho ** t for t in range(T))
    print(f'   T = {T:>5}: round by round (never repair) sum {float(greedy_sum):.4e}; repair every round sum '
          f'{float(rep_sum):.4e}')
lim = (1 + cost) * q / (1 - rho)
print(f'   over all time: round by round has no finite sum (a harm is certain, Proposition 10.8(a)); repair every '
      f'round sums to (1 + {cost}) q/(1 - {rho}) = {lim} = {float(lim)}')
# Proposition 5.4's test for one repair in the first round against the round-by-round plan, over a report of T rounds
first = None
for T in range(1, 200):
    Vf0 = T * q                                      # the plan in force: never repair
    left = (T - 1) * q * rho                         # after one repair, the plan in force goes on at the lower floor
    if (1 + cost) * q + left <= Vf0:
        first = T
        break
assert first == 11 and (1 + cost) * q + (first - 2) * q * rho > (first - 1) * q
print(f'   one repair in the first round passes Proposition 5.4\'s test against the round-by-round plan for reports of '
      f'{first} rounds or more ({cost} <= (T - 1)(1 - {rho})), and fails it for shorter ones')
