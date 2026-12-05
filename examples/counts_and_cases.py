"""A recorded count and what it enforces: merged counters, seats behind a unit count, holds by case.

Run: python3 -I examples/counts_and_cases.py > examples/counts_and_cases.out

Extends examples/grants.py (Proposition 13.3), the quorum-margin lines of examples/three_lines.py (Propositions 10.15
and 13.6) and the seeded faults of the draft kernel (Section 13, "A verified admission kernel"). The
instances are built in the paper's terms.

1. Proposition 13.3: a merge that takes, for each grantor, the larger record counts what was
   consumed only if each grantor's record is written in one sequence. Two copies of one grantor that each let one
   distinct effect through both record 1; the merged record is 1 and two effects occurred.
2. Propositions 10.15 and 13.6: seven units at the cap reach the harmful level; a seventh
   unit that holds one seat does not. "m* harmful units hold seats" is necessary for a capture, and sufficient when
   their seats reach z - R_N.
3. The draft kernel: one Boolean hold per party. With two referrals
   outstanding, resolving one clears the hold. The case-level kernel keeps the set of outstanding referrals.
"""
from fractions import Fraction as F
from itertools import product
import random

rng = random.Random(20261204)
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


# ---------------------------------------------------------------------------------------------------------------- 1
print('== 1. Proposition 13.3: what a merged counter counts')
# the earlier text's model: a state records, for each grantor, what it has consumed; a merge takes the larger record.
left = {'g': 1}          # copy 1 of grantor g let effect x through
right = {'g': 1}         # copy 2 of grantor g, apart from copy 1, let effect y through
effects_left, effects_right = {('g', 'x')}, {('g', 'y')}
merged = {k: max(left.get(k, 0), right.get(k, 0)) for k in set(left) | set(right)}
effects = effects_left | effects_right
ok(merged['g'] == 1 and len(effects) == 2, 'the merged record is 1; two effects occurred')
b_g = 1
ok(merged['g'] <= b_g < len(effects), 'the merged record keeps the bound b_g = 1 while the effects break it')
print(f' one grantor with share b = {b_g}, copied to two enforcement points that grant apart: each lets one distinct '
      f'effect through and records 1; the merge records max(1, 1) = {merged["g"]} <= b, and {len(effects)} effects '
      f'occurred. Proposition 13.3(2) holds of the records; the effects exceed the share.')


def run_trial(n_grantors, writers_per, share, steps):
    """Random run. Each writer (g, w) has its own share; it lets effects through one at a time, each with a fresh
    identifier, never beyond its share. Replicas hold states and merge at random. Returns the three accountings."""
    writers = [(g, w) for g in range(n_grantors) for w in range(writers_per[g])]
    done = {wr: 0 for wr in writers}                     # effects each writer has let through (its own sequence)
    # each replica state: per-writer counter, per-grantor counter (writers of a grantor share the entry), id set
    R = 4
    per_writer = [dict() for _ in range(R)]
    per_grantor = [dict() for _ in range(R)]
    ids = [set() for _ in range(R)]
    home = {wr: rng.randrange(R) for wr in writers}      # the replica at which each writer records
    for _ in range(steps):
        if rng.random() < 0.6:
            wr = rng.choice(writers)
            if done[wr] < share[wr]:
                done[wr] += 1
                h = home[wr]
                per_writer[h][wr] = done[wr]             # the writer's own record: a prefix count of its sequence
                # a per-grantor entry shared by several writers: each writer adds to the entry it sees
                per_grantor[h][wr[0]] = per_grantor[h].get(wr[0], 0) + 1
                ids[h].add((wr, done[wr]))
        else:
            a, b = rng.sample(range(R), 2)
            for k in set(per_writer[a]) | set(per_writer[b]):
                per_writer[a][k] = max(per_writer[a].get(k, 0), per_writer[b].get(k, 0))
            for k in set(per_grantor[a]) | set(per_grantor[b]):
                per_grantor[a][k] = max(per_grantor[a].get(k, 0), per_grantor[b].get(k, 0))
            ids[a] |= ids[b]
    # final: merge everything
    pw, pg, allid = {}, {}, set()
    for i in range(R):
        for k, v in per_writer[i].items():
            pw[k] = max(pw.get(k, 0), v)
        for k, v in per_grantor[i].items():
            pg[k] = max(pg.get(k, 0), v)
        allid |= ids[i]
    true_total = sum(done.values())
    return true_total, sum(pw.values()), sum(pg.values()), len(allid)


n_under, n_runs, n_single = 0, 0, 0
for inst in range(600):
    G = rng.randint(1, 4)
    single = inst % 2 == 0
    writers_per = [1 if single else rng.randint(1, 3) for _ in range(G)]
    share = {(g, w): rng.randint(0, 4) for g in range(G) for w in range(writers_per[g])}
    true_total, by_writer, by_grantor, by_ids = run_trial(G, writers_per, share, rng.randint(5, 60))
    ok(by_writer == true_total == by_ids, 'one entry per writer, and the union of identifiers, count every effect once')
    ok(true_total <= sum(share.values()), 'shares divided among writers bound the effects')
    ok(by_grantor <= true_total, 'a shared entry merged by max never over-counts')
    if single:
        # one writer per grantor whose record sits at one replica: additions there are a prefix count, so max is exact
        ok(by_grantor == true_total, 'one writer per grantor: the max-merge is exact')
        n_single += 1
    elif by_grantor < true_total:
        n_under += 1
    n_runs += 1
print(f' {n_runs} random runs (up to 4 grantors, 4 replicas, merges at random): with one entry per writer the max-merge '
      f'equals the number of effects in every run, and so does the union of effect identifiers; the effects never '
      f'exceed the sum of the writers\' shares. With one writer per grantor ({n_single} runs) the per-grantor max-merge '
      f'is exact. With several writers sharing a grantor\'s entry it under-counted in {n_under} of '
      f'{n_runs - n_single} runs and never over-counted.')
# union of identifiers reports truly but does not prevent: two copies that each see the whole share
ok(len({('g', 'x')} | {('g', 'y')}) == 2 > b_g, 'union reports the overspend')
print(' merging by the union of effect identifiers reports the two effects of the instance above (2 > b = 1): it '
      'detects the overspend after the fact. Only shares divided among the writers before they grant prevent it.')


# ---------------------------------------------------------------------------------------------------------------- 2
print('\n== 2. Seats behind a count of units (Propositions 10.15 and 13.6)')
z, cap, room = 34, 5, 2
mstar = next(k for k in range(100) if k * cap + room >= z)
ok(mstar == 7 and 6 * cap + room == 32 < z <= 7 * cap + room, 'm* = 7; six units and the room hold 32')
ok(6 * cap + room + 1 == 33 < z and 6 * cap + room + 2 == 34 >= z, 'a seventh unit needs two seats')
print(f' z = {z}, seat cap {cap}, room {room}: m* = {mstar}; six units at the cap and the room hold {6 * cap + room}. '
      f'A seventh harmful unit with one seat brings the coalition to 33 < {z}; with two seats, to 34: the entry '
      f'captures only if the entering unit holds at least z - R_N - 30 = {z - room - 30} seats while the six hold theirs.')
# all seat vectors of seven units
reach = sum(1 for v in product(range(cap + 1), repeat=7) if sum(v) + room >= z)
total = (cap + 1) ** 7
ok(reach == 120, 'vectors of seven units that reach the harmful level')
ok(all(sum(v) + room < z for v in product(range(cap + 1), repeat=6)), 'six units never reach it')
print(f' of the {total:,} ways seven units can hold 0 to {cap} seats each, {reach} reach the harmful level with the room '
      f'(those within 3 seats of all seven caps); no six units do. So "m* harmful units hold seats at once" is necessary '
      f'for a capture, and sufficient only when their seats sum to at least z - R_N = {z - room}.')
# the chance of the entry bounds the chance of capture from above
p_entry = F(1, 10 ** 4)
for p_seats in (F(1), F(1, 2), F(0)):
    p_capt = p_entry * p_seats            # the entering unit gets its two seats with chance p_seats, given entry
    ok(p_capt <= p_entry, 'capture chance at most the entry chance')
print(f' with a harmful seventh entry of chance {p_entry} and a chance p of its holding two seats while the six hold '
      f'theirs, the capture chance by this route is {p_entry} p: equal to the entry chance at p = 1 and below it '
      f'otherwise.')


# ---------------------------------------------------------------------------------------------------------------- 3
print('\n== 3. The hold: one Boolean per party against the set of outstanding referrals')


def step_bool(state, ev):
    """The draft kernel's hold and exit (the draft kernel): refer sets the bit, resolve clears it."""
    held, gone = state
    kind, p = ev[0], ev[1]
    if kind == 'refer':
        return (held | {p}, gone)
    if kind == 'resolve':
        return (held - {p}, gone)
    if kind == 'admit':
        return state if (p not in held and p not in gone) else None
    if kind == 'exit':
        return (held, gone | {p}) if p not in held else None
    raise AssertionError


def step_cases(state, ev):
    """The case-level kernel: the state keeps each party's set of outstanding referrals."""
    cases, gone = state
    kind, p = ev[0], ev[1]
    cur = cases.get(p, frozenset())
    if kind == 'refer':
        return ({**cases, p: cur | {ev[2]}}, gone)
    if kind == 'resolve':
        if ev[2] not in cur:
            return None                                   # resolving a case that is not outstanding is refused
        return ({**cases, p: cur - {ev[2]}}, gone)
    if kind == 'admit':
        return state if (not cur and p not in gone) else None
    if kind == 'exit':
        return (cases, gone | {p}) if not cur else None
    raise AssertionError


def run(step, state, trace):
    for ev in trace:
        state = step(state, ev)
        if state is None:
            return None
    return state


trace = [('refer', 1, 'a'), ('refer', 1, 'b'), ('resolve', 1, 'a'), ('exit', 1)]
ok(run(step_bool, (frozenset(), frozenset()), trace) is not None, 'the Boolean kernel accepts the exit')
ok(run(step_cases, ({}, frozenset()), trace) is None, 'the case-level kernel refuses it')
ok(run(step_cases, ({}, frozenset()), trace[:3] + [('resolve', 1, 'b'), ('exit', 1)]) is not None,
   'after both are resolved the exit is accepted')
ok(run(step_bool, (frozenset(), frozenset()), trace[:3] + [('admit', 1)]) is not None, 'Boolean: new work admitted')
ok(run(step_cases, ({}, frozenset()), trace[:3] + [('admit', 1)]) is None, 'case-level: new work refused')
print(' refer(party 1, case a), refer(party 1, case b), resolve(case a), exit(party 1): the Boolean kernel accepts the '
      'exit (and new work) with case b outstanding; the case-level kernel refuses both, and accepts the exit after '
      'case b is resolved.')


def outstanding(trace, p):
    """The referrals of party p filed and not yet resolved along a trace of accepted events."""
    cur = set()
    for ev in trace:
        if ev[1] != p:
            continue
        if ev[0] == 'refer':
            cur.add(ev[2])
        elif ev[0] == 'resolve':
            cur.discard(ev[2])
    return cur


n_tr, n_early, n_agree, n_single = 0, 0, 0, 0
for inst in range(4000):
    P = 3
    L = rng.randint(1, 14)
    single = inst % 2 == 0          # at most one referral of a party outstanding at a time
    acc, sb, sc = [], (frozenset(), frozenset()), ({}, frozenset())
    early = False
    overlap = False
    for _ in range(L):
        p = rng.randrange(P)
        kind = rng.choice(['refer', 'resolve', 'admit', 'exit', 'refer', 'resolve'])
        out = outstanding(acc, p)
        if kind == 'refer':
            if single and out:
                continue
            ev = ('refer', p, rng.choice('abcd'))
            if ev[2] in out:
                continue
        elif kind == 'resolve':
            if not out:
                continue
            ev = ('resolve', p, rng.choice(sorted(out)))
        else:
            ev = (kind, p)
        nb, nc = step_bool(sb, ev), step_cases(sc, ev)
        # the case-level guard is exactly "no referral outstanding" (and not gone, for admit)
        if kind in ('admit', 'exit'):
            want = (not out) and (kind == 'exit' or p not in sc[1])
            ok((nc is not None) == want, 'the case-level kernel refuses exactly while a referral is outstanding')
            if nb is not None and out:
                early = True
        if len(out) >= 1 and kind == 'refer':
            overlap = True
        if nc is None:
            # keep the two kernels on the same accepted trace: skip events the case-level kernel refuses
            continue
        acc.append(ev)
        sc = nc
        sb = nb if nb is not None else sb
        ok(all(sc[0].get(q, frozenset()) == outstanding(acc, q) for q in range(P)),
           'the kernel\'s set is the set of outstanding referrals')
    n_tr += 1
    if single:
        n_single += 1
        ok(not early, 'with at most one outstanding referral per party the Boolean kernel is right')
    elif early:
        n_early += 1
print(f' {n_tr} random traces over 3 parties: the case-level kernel\'s state equals the set of outstanding referrals '
      f'after every accepted event, and it refuses new work and exit exactly while that set is nonempty. With at most '
      f'one referral of a party outstanding at a time ({n_single} traces) the Boolean kernel never released early; with '
      f'overlapping referrals it accepted new work or an exit under an outstanding referral in {n_early} of '
      f'{n_tr - n_single} traces.')

print(f'\nALL PASS: {checks} exact checks.')
