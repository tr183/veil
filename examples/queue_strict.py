"""Proposition 13.5, part 1: service over a shorter stretch than the premise guarantees.
Run: python3 -I queue_strict.py > queue_strict.out     (standard library only; exact fractions)

Extends examples/spillover.py, part H (it would be added there as part H2; part H's numbers are unchanged).

Discrete rounds, as in Proposition 13.1 and its Lean model (Veil.backlog_le, Veil.wait_le): in round j class X
admits a_X[j] and completes c_X[j]; Q_X[j+1] = Q_X[j] + a_X[j] - c_X[j], Q_X[0] = 0. Three groups of classes seen
from class c: H (earlier classes), M (class c), L (later classes).

Premises computed from a trace (each is the least constant for which the trace meets the premise):
  T_empty   least T with: completions over [s, t) >= Omega (t - s - T) for every stretch that STARTS with nothing
            waiting (Q[s] = 0) and throughout which work waits (Q[j] > 0, s < j <= t)     [the paper's premise]
  T_class   least T with the same over every stretch that starts with no work of H, M waiting and throughout
            which such work waits (Q_H + Q_M)             [the repaired premise; hserv of the Lean class_wait_le]
  T_strict  least T with the same over EVERY stretch throughout which any work waits, wherever in a busy period
            it begins (a strict service guarantee); T_class <= T_strict always             [implies the repaired premise]
  b         most that later classes complete over a stretch that starts with no H, M work waiting and throughout
            which H, M work waits (the blocking by reviews that cannot be left)
  Y0        least burst for a given rate Y1, per class

Sections
 1. A counterexample to the earlier wording, rebuilt; every stated premise of Proposition 13.5 checked; the bound of part 1.
 2. The same trace against Proposition 13.1 (whole queue, first in first out) and against the strict premise.
 3. Random traces of a priority server with reviews that cannot be left: the paper's bound with T_empty, the
    repaired bound with T_class (Lean statement class_wait_le), and how close the repaired bound comes.
 4. Part 2 (two services at once) on random traces (Lean statement urgent_wait_two_le).
"""
from fractions import Fraction as F
import random


def backlog(a, c):
    Q = [F(0)]
    for x, y in zip(a, c):
        Q.append(Q[-1] + x - y)
    return Q


def least_T(Om, ctot, busy, start_empty=None):
    """Least T >= 0 with sum(ctot[s:t]) >= Om * (t - s - T) over the stretches [s, t) with busy[j] for s < j <= t
    (and start_empty[s] if given)."""
    n = len(ctot)
    T = F(0)
    for s in range(n + 1):
        if start_empty is not None and not start_empty[s]:
            continue
        done = F(0)
        for t in range(s + 1, n + 1):
            if not busy[t]:
                break
            done += ctot[t - 1]
            T = max(T, (t - s) - done / Om)
    return T


def least_block(cL, busy, start_empty):
    n = len(cL)
    b = F(0)
    for s in range(n + 1):
        if not start_empty[s]:
            continue
        done = F(0)
        for t in range(s + 1, n + 1):
            if not busy[t]:
                break
            done += cL[t - 1]
            b = max(b, done)
    return b


def least_burst(a, Y1):
    n = len(a)
    Y0 = F(0)
    for s in range(n + 1):
        tot = F(0)
        for t in range(s + 1, n + 1):
            tot += a[t - 1]
            Y0 = max(Y0, tot - Y1 * (t - s))
    return Y0


def worst_wait(a, c):
    """Largest, over rounds u in which work is admitted, of (first t with all work admitted through round u
    completed in rounds < t) - (u + 1); None if some work is never completed within the trace."""
    n = len(a)
    worst = F(0)
    for u in range(n):
        if a[u] == 0:
            continue
        need = sum(a[:u + 1])
        done, t = F(0), 0
        while done < need:
            if t == n:
                return None
            done += c[t]
            t += 1
        worst = max(worst, F(t - (u + 1)))
    return worst


def holds(a, c, W):
    """The conclusion in the form of Veil.wait_le: for all u, t with u + 1 + W <= t (t within the trace),
    work admitted in rounds 0..u is at most work completed in rounds 0..t-1."""
    n = len(a)
    for u in range(n):
        need = sum(a[:u + 1])
        for t in range(n + 1):
            if u + 1 + W <= t and need > sum(c[:t]):
                return False
    return True


# ---------------------------------------------------------------- 1
print("== 1. A counterexample to the earlier wording")
N = 16
Om = F(1)
aU = [F(0)] * N
aO = [F(0)] * N
aO[0] = F(12)               # twelve ordinary unit reviews at time 0
aU[4] = F(1)                # one urgent unit at time 4
cO = [F(2)] * 4 + [F(0)] * 4 + [F(0)] + [F(1)] * 4 + [F(0)] * 3   # two a round, then none, then one a round
cU = [F(0)] * 8 + [F(1)] + [F(0)] * 7                             # the urgent unit starts at 8, is done by 9
QU, QO = backlog(aU, cU), backlog(aO, cO)
Q = [x + y for x, y in zip(QU, QO)]
ctot = [x + y for x, y in zip(cU, cO)]
print('  round            :', ' '.join(f'{j:2d}' for j in range(N)))
print('  urgent admitted  :', ' '.join(f'{str(x):>2s}' for x in aU))
print('  ordinary admitted:', ' '.join(f'{str(x):>2s}' for x in aO))
print('  urgent completed :', ' '.join(f'{str(x):>2s}' for x in cU))
print('  ordinary complete:', ' '.join(f'{str(x):>2s}' for x in cO))
print('  waiting at start :', ' '.join(f'{str(x):>2s}' for x in Q[:N]))
assert all(x >= 0 for x in Q) and Q[13] == 0 and all(x >= 0 for x in QU + QO)
busy = [x > 0 for x in Q]
empty = [x == 0 for x in Q]
T_empty = least_T(Om, ctot, busy, empty)
print(f'  Omega = {Om}. Least T for which review completes Omega (x - T) over every stretch that starts with nothing'
      f' waiting and throughout which work waits: {T_empty}  (the premise holds with T = 0)')
print('    prefix of the one busy period:', ', '.join(f'{t}: {sum(ctot[:t])}' for t in range(1, 14)))
# order of service: ordinary work completes only when no urgent work waits, or was in progress
order_ok = all(not (cO[j] > 0 and QU[j] > 0) for j in range(N))
print('  ordinary work is completed in a round only when no urgent work waited at its start:', order_ok)
busyU = [x > 0 for x in QU]
emptyU = [x == 0 for x in QU]
b = least_block(cO, busyU, emptyU)
print(f'  ordinary work completed while urgent work waits (blocking): {b}; one unit in progress at most, so b = 1')
Y0U, Y0O = least_burst(aU, F(0)), least_burst(aO, F(0))
print(f'  arrival bounds: urgent Y0 = {Y0U}, Y1 = 0; ordinary Y0 = {Y0O}, Y1 = 0; sum of rates 0 <= Omega;'
      f' R_1 = R_2 = {Om} > 0')
bnd = T_empty + (F(1) + Y0U) / Om
ww = worst_wait(aU, cU)
print(f'  part 1 claims the first class waits at most T + (b + Y0)/Omega = {bnd} rounds (b = 1); {T_empty + Y0U / Om}'
      f' with b = 0')
print(f'  the urgent unit is admitted in round 4 and completed in round 8: done by round 9, {ww} rounds after the'
      f' end of its round of admission; it starts {8 - 4} rounds after it is admitted')
print('  conclusion of part 1 in the form of Veil.wait_le (done by round u + 1 + bound) holds:', holds(aU, cU, bnd))
assert T_empty == 0 and order_ok and b == 0 and not holds(aU, cU, bnd) and ww == 4

# ---------------------------------------------------------------- 2
print('\n== 2. The same trace against Proposition 13.1 and against the strict premise')
a_all = [x + y for x, y in zip(aU, aO)]
for Y1 in (F(0), F(1, 4)):
    Y0 = least_burst(a_all, Y1)
    W = T_empty + Y0 / Om
    print(f'  Proposition 13.1 on the whole queue, Y1 = {Y1}, Y0 = {Y0}: wait bound T + Y0/Omega = {W};'
          f' holds (first in, first out over all work): {holds(a_all, ctot, W)};'
          f' worst wait of the whole queue {worst_wait(a_all, ctot)}')
T_strict = least_T(Om, ctot, busy)
T_class_U = least_T(Om, ctot, busyU, emptyU)
print(f'  least T over every stretch throughout which work waits (strict): {T_strict};'
      f' over every stretch that starts with no urgent work waiting and throughout which urgent work waits:'
      f' {T_class_U}')
for bb in (F(0), F(1)):
    W = T_class_U + (bb + Y0U) / Om
    print(f'  repaired part 1 with T = {T_class_U}, b = {bb}: bound {W}; holds: {holds(aU, cU, W)}')
assert T_strict == 4 and T_class_U == 4 and holds(aU, cU, T_class_U + Y0U / Om)
# the witness of the Lean control first_class_wait_from_empty_false, premise by premise
u_, t_ = 4, 7
print(f'  Lean control first_class_wait_from_empty_false: Omega = 1, T = 0, b = 1, Y0 = 1, Y1 = 0; u = {u_}, t = {t_}:'
      f' u + 1 + T + (b + Y0)/Omega = {u_ + 1 + 0 + (1 + Y0U) / Om} <= t; admitted through round u:'
      f' {sum(aU[:u_ + 1])}; completed before round t: {sum(cU[:t_])}')
assert u_ + 1 + (1 + Y0U) / Om <= t_ and sum(aU[:u_ + 1]) > sum(cU[:t_])
assert all(x >= 0 for x in aU + aO + cU + cO) and least_block(cO, busyU, emptyU) <= 1 and Y0U == 1

# ---------------------------------------------------------------- 3
print('\n== 3. Random traces: a priority server with reviews that cannot be left (seed 20261204)')
random.seed(20261204)


def trace(N=40, blocks=False):
    """Unit work. Each round the server has a random whole capacity. A later-class (L) review has a random length
    and, once started, is finished before anything else is taken. Order: the review in progress, then H, M, L."""
    aH = [F(random.choice((0, 0, 0, 0, 0, 1, 2))) for _ in range(N)]
    aM = [F(random.choice((0, 0, 0, 0, 1, 3))) for _ in range(N)]
    aL = [F(random.choice((0, 0, 0, 2, 4))) for _ in range(N)]
    for x in (aH, aM, aL):                      # stop admitting so that the trace drains
        for j in range(N - 14, N):
            x[j] = F(0)
    cap = [random.choice((0, 0, 0, 2, 3, 4, 4, 6)) for _ in range(N)]
    if blocks:                                  # a server that works ahead of its rate and then stalls
        cap = []
        while len(cap) < N:
            cap += [random.choice((0, 6, 6))] * random.randint(2, 5)
        cap = cap[:N]
    cH, cM, cL = [F(0)] * N, [F(0)] * N, [F(0)] * N
    qH = qM = qL = 0
    prog = 0                                    # units left of the L review in progress
    for j in range(N):
        k = cap[j]
        # arrivals of round j are available in round j (the bound's "+1" covers the other convention)
        qH += int(aH[j]); qM += int(aM[j]); qL += int(aL[j])
        while k > 0:
            if prog > 0:
                d = min(k, prog); prog -= d; k -= d; cL[j] += d; qL -= d
            elif qH > 0:
                d = min(k, qH); qH -= d; k -= d; cH[j] += d
            elif qM > 0:
                d = min(k, qM); qM -= d; k -= d; cM[j] += d
            elif qL > 0:
                prog = min(qL, random.choice((1, 2, 3)))      # start a review that cannot be left
            else:
                break
    return aH, aM, aL, cH, cM, cL


def family(blocks, label):
    stats = dict(n=0, paper_fail=0, rep_ok=0, slack=[], class_lt_strict=0)
    ex = None
    for _ in range(3000):
        aH, aM, aL, cH, cM, cL = trace(blocks=blocks)
        QH, QM, QL = backlog(aH, cH), backlog(aM, cM), backlog(aL, cL)
        if QH[-1] or QM[-1] or QL[-1]:
            continue                            # not drained within the trace: skip
        Qall = [x + y + w for x, y, w in zip(QH, QM, QL)]
        QHM = [x + y for x, y in zip(QH, QM)]
        ctot = [x + y + w for x, y, w in zip(cH, cM, cL)]
        Om = F(2)
        Y1H, Y1 = F(1, 2), F(1)
        R = Om - Y1H
        Y0H, Y0 = least_burst(aH, Y1H), least_burst(aM, Y1)
        busyHM, emptyHM = [x > 0 for x in QHM], [x == 0 for x in QHM]
        bL = least_block(cL, busyHM, emptyHM)
        Te = least_T(Om, ctot, [x > 0 for x in Qall], [x == 0 for x in Qall])
        Ts = least_T(Om, ctot, busyHM, emptyHM)                    # T_class
        Tstrict = least_T(Om, ctot, [x > 0 for x in Qall])        # T_strict
        assert Ts <= Tstrict
        stats['class_lt_strict'] += Ts < Tstrict
        W_paper = (Om * Te + bL + Y0H) / R + Y0 / R
        W_rep = (Om * Ts + bL + Y0H) / R + Y0 / R
        stats['n'] += 1
        okp, okr = holds(aM, cM, W_paper), holds(aM, cM, W_rep)
        stats['paper_fail'] += not okp
        stats['rep_ok'] += okr
        ww = worst_wait(aM, cM)
        if ww is not None:
            stats['slack'].append(W_rep - ww)
        if not okp and ex is None:
            ex = (Te, Ts, bL, Y0H, Y0, W_paper, W_rep, ww)
    print(f"  {label}: {stats['n']} drained traces of 40 rounds; Omega = 2, earlier classes' rate 1/2, class c's rate"
          f" 1, R_c = 3/2")
    print(f"    part 1 as stated (T from stretches that start with nothing waiting): fails on {stats['paper_fail']}"
          f" traces")
    print(f"    part 1 repaired (T over every stretch that starts with no work of class c or earlier waiting and"
          f" throughout which such work waits): holds on {stats['rep_ok']} of {stats['n']}")
    print(f"    that T is at most the strict T (every stretch throughout which any work waits) on every trace, and"
          f" strictly below it on {stats['class_lt_strict']}")
    print(f"    repaired bound less the worst wait seen: least {min(stats['slack'])}, median"
          f" {sorted(stats['slack'])[len(stats['slack']) // 2]}")
    if ex:
        Te, Ts, bL, Y0H, Y0, Wp, Wr, ww = ex
        print(f'    first failing trace: T (from empty) = {Te}, T (class) = {Ts}, b = {bL}, earlier burst {Y0H}, own'
              f' burst {Y0}: stated bound {Wp}, worst wait {ww}, repaired bound {Wr}')
    assert stats['rep_ok'] == stats['n']
    return stats['paper_fail']


fails = family(False, 'capacity drawn afresh each round') + family(True, 'capacity in blocks (works ahead, then stalls)')
assert fails > 0

# ---------------------------------------------------------------- 4
print('\n== 4. Part 2: two services at once (random sequences meeting the premise of urgent_wait_two_le)')
bad = tested = 0
for _ in range(3000):
    N = 30
    Om, Omr, T, b2 = F(4), F(random.choice((1, 2, 3))), F(random.choice((0, 1, 2))), F(random.choice((0, 2, 5)))
    a = [F(random.choice((0, 0, 0, 1, 2, 6))) for _ in range(N)]
    for j in range(N - 12, N):
        a[j] = F(0)
    # the slowest service the premise allows: over each busy period from its start at s, the class has completed
    # exactly max(Omr max(0, x - T), Om max(0, x - T) - b2) by x rounds, capped by what is waiting
    c, Qc, s, done = [], F(0), 0, F(0)
    for j in range(N):
        if Qc == 0:
            s, done = j, F(0)
        x = j + 1 - s
        target = max(Omr * max(F(0), x - T), Om * max(F(0), x - T) - b2)
        cj = min(max(F(0), target - done), Qc + a[j])
        c.append(cj)
        done += cj
        Qc = Qc + a[j] - cj
    if Qc != 0:
        continue
    Y1 = min(F(1), Omr)
    Y0 = least_burst(a, Y1)
    W = T + min(Y0 / Omr, (b2 + Y0) / Om)
    tested += 1
    bad += not holds(a, c, W)
print(f'  {tested} drained sequences at the slowest service allowed: the bound T + min(Y0/Omega_r, (b\' + Y0)/Omega)'
      f' fails on {bad}')
assert bad == 0
