"""Proposition 10.8 and the times the paper quotes: which measure, and which kind of time.

Exact fractions except where a logarithm or the float search for G_P (copied from examples/hold.py) is needed.
Extends section A of examples/horizon.py and section 5 of examples/hold.py; it replaces neither.
Run: python3 -I examples/horizon_labels.py > examples/horizon_labels.out
"""
from fractions import Fraction as F
import itertools
import math
import random

random.seed(20261204)

print("== A. The survival recursion and its measure (Proposition 10.8(a), proof)")


def tree_stats(law, harm, depth, alphabet):
    """A process that goes on after a harm (the unconditioned law on all histories).
    law(h) -> list of chances over the alphabet; harm(h, x) -> bool, for the round that extends h by x.
    Returns S[t] = P(no harm in the first t rounds); the least hazard q over harm-free reachable histories;
    one-step sums E[1{tau>t}(1-hz_t)]; the mean over ALL histories of prod(1-hz) with hz := 0 once harmed;
    and the mean of prod(1-hz) under the law conditioned, step by step, on no harm."""
    S = [F(1)]
    onestep = []
    q = None
    # level: list of (history, chance, harmed?, product of survival factors, weight under conditioned law)
    level = [((), F(1), False, F(1), F(1))]
    mean_all = [F(1)]
    mean_cond = [F(1)]
    for t in range(depth):
        nxt = []
        step = F(0)
        for h, p, harmed, prod, pc in level:
            pr = law(h)
            hz = sum(pr[i] for i, x in enumerate(alphabet) if harm(h, x)) if not harmed else F(0)
            if not harmed and p > 0:
                q = hz if q is None else min(q, hz)
                step += p * (1 - hz)
            for i, x in enumerate(alphabet):
                if pr[i] == 0:
                    continue
                hx = harmed or harm(h, x)
                # conditioned law: only harm-free moves, renormalized by 1 - hz
                pc_next = pc * pr[i] / (1 - hz) if (not harmed and not harm(h, x) and hz < 1) else F(0)
                nxt.append((h + (x,), p * pr[i], hx, prod * (1 - hz), pc_next))
        level = nxt
        S.append(sum(p for _, p, harmed, _, _ in level if not harmed))
        onestep.append(step)
        mean_all.append(sum(p * prod for _, p, _, prod, _ in level))
        mean_cond.append(sum(pc * prod for _, _, harmed, prod, pc in level if not harmed))
    return S, q, onestep, mean_all, mean_cond


# example: hazard 1/2 while alive, 0 after the first harm; two rounds
alpha = ("harm", "ok")
S, q, onestep, mean_all, mean_cond = tree_stats(lambda h: [F(1, 2), F(1, 2)], lambda h, x: x == "harm", 2, alpha)
print(f"example: P(no harm in 2 rounds) = {S[2]}; mean over all histories of (1-h_0)(1-h_1) = {mean_all[2]};")
print(f"  mean of the same product under the law conditioned on no harm = {mean_cond[2]}; (1-q)^2 = {(1 - q) ** 2}")
assert S[2] == F(1, 4) and mean_all[2] == F(3, 8) and mean_cond[2] == F(1, 4)

# random trees: hazards that depend on the whole history, and outcomes that are not harms but change later hazards
bad_id = bad_ineq = bad_floor = bad_cond = differ = 0
N_TREES, DEPTH = 300, 5
alpha3 = (0, 1, 2)
for _ in range(N_TREES):
    cache_law, cache_harm = {}, {}

    def law(h):
        if h not in cache_law:
            w = [random.randint(0, 6) for _ in alpha3]
            if sum(w) == 0:
                w[0] = 1
            cache_law[h] = [F(x, sum(w)) for x in w]
        return cache_law[h]

    def harm(h, x):
        if (h, x) not in cache_harm:
            cache_harm[(h, x)] = random.random() < 0.3
        return cache_harm[(h, x)]

    S, q, onestep, mean_all, mean_cond = tree_stats(law, harm, DEPTH, alpha3)
    for t in range(DEPTH):
        if S[t + 1] != onestep[t]:
            bad_id += 1                      # P(tau > t+1) = E[1{tau > t}(1 - h_t)]
        if S[t + 1] > (1 - q) * S[t]:
            bad_ineq += 1                    # <= (1 - q) P(tau > t)
        if S[t + 1] > (1 - q) ** (t + 1):
            bad_floor += 1                   # P(tau > t) <= (1 - q)^t
        if S[t + 1] != mean_cond[t + 1]:
            bad_cond += 1                    # the product formula holds under the conditioned law
        if S[t + 1] != mean_all[t + 1]:
            differ += 1                      # and fails under the law of all histories
print(f"{N_TREES} random trees of depth {DEPTH} on three outcomes, {N_TREES * DEPTH} steps:")
print(f"  P(tau>t+1) = E[1(tau>t)(1-h_t)] failed {bad_id} times; <= (1-q) P(tau>t) failed {bad_ineq} times;")
print(f"  P(tau>t) <= (1-q)^t failed {bad_floor} times; the product under the conditioned law differed {bad_cond} times;")
print(f"  the mean of the product over all histories differed from the survival chance in {differ} of {N_TREES * DEPTH} steps")

print("\n== B. Harms that coincide: equal chances per party do not add to a lower bound")
gamma, m, D, s = F(1, 1000), 6, 1, F(1, 100)
x = gamma * s * D                               # each party's chance of a harm in a round (blind, then potent)
q_dis = s * min(F(1), m * D * gamma)            # at most one of the m D units harms: the chances add
q_ind = s * (1 - (1 - gamma) ** (m * D))        # the units harm independently once the round is blind
q_coin = s * gamma                              # the units harm on the same event
print(f"each of m = {m} parties harms with chance gamma s D = {x} a round; the round's chance of at least one harm is")
print(f"  {q_dis} = {float(q_dis):.4e} if the harms never coincide (the sum gamma s m D),")
print(f"  {float(q_ind):.4e} if the units harm independently in a blind round, and {q_coin} = {float(q_coin):.4e} if they coincide.")
assert q_coin <= q_ind <= q_dis
# a law with no harm at all meets every upper bound of (H)
print("  an admissible law with every party honest and no realized own hazard has chance 0, under the same certificate.")


def first_t(q, target):
    """Least t with 1 - (1-q)^t >= target, checked exactly for rational q."""
    t = math.ceil(math.log(1 - float(target)) / math.log(1 - float(q)))
    while 1 - (1 - q) ** t < target:            # exact
        t += 1
    while t > 0 and 1 - (1 - q) ** (t - 1) >= target:
        t -= 1
    return t


targets = (F(1, 100), F(1, 10), F(1, 2))
for label, q in (("never coincide (sum)", q_dis), ("independent units", q_ind), ("coincide", q_coin)):
    ts = [first_t(q, tg) for tg in targets]
    print(f"  harms {label:<22} q = {float(q):.4e}: 1% at {ts[0]:,}, 10% at {ts[1]:,}, 50% at {ts[2]:,} rounds")

print("\n== C. Three kinds of time in the worked example (full service, 100 units a round)")
L, delta = F(9, 1000), F(1, 1000)
rhoA = F(77, 500)
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)
print("(i) the time a budget certificate is exhausted (a fact about the ledger, whatever any party does):")
print(f"    at the floor q = gamma s m D = {q_dis}: L/q = {L / q_dis} rounds (the certified bound T q + delta reaches 1/100 at T = {(F(1, 100) - delta) / q_dis})")
for k in (2, 3):
    iota = s + (1 - s) * rhoA ** k
    charge = gamma * iota * m * D + U
    print(f"    at the charge of k = {k} authorizers, gamma iota m D + U = {float(charge):.4e}: L/charge = {float(L / charge):.2f} rounds")
print("(ii) a lower bound for an exhibited adversary (holds m parties, each served D, attempts in every round;")
print("     given every history free of harm the round is blind with chance s and a blind attempt harms with chance gamma per unit):")
print(f"     1 - (1-q)^t with q as in B: 1% at {first_t(q_dis, targets[0]):,} (sum), {first_t(q_ind, targets[0]):,} (independent), {first_t(q_coin, targets[0]):,} (coincide)")
print("(iii) an illustration under a stated hazard law: a hazard of exactly q in every round gives exactly 1 - (1-q)^t,")
print(f"     so q = {q_dis} gives 1% at {first_t(q_dis, targets[0]):,}, 10% at {first_t(q_dis, targets[1]):,}, 50% at {first_t(q_dis, targets[2]):,}")

print("\n== D. The hold of Proposition 7.17: the certificate's floor against a lower bound")
qb, th0 = F(6, 100), F(1, 10)


def G(k, kP, P):
    """sup over theta in [th0, 1] of (qb+(1-qb)theta)^k (1-((1-qb)theta)^kP)^P; float ternary search as in
    examples/hold.py (log g is concave in theta), endpoints checked."""
    a, b = float(qb), float(th0)
    f = lambda th: (a + (1 - a) * th) ** k * (1 - ((1 - a) * th) ** kP) ** P
    lo, hi = b, 1.0
    for _ in range(200):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(m1) < f(m2):
            lo = m1
        else:
            hi = m2
    return max((f(b), b), (f(1.0), 1.0), (f((lo + hi) / 2), (lo + hi) / 2))


def t_float(q, target):
    return math.ceil(math.log(1 - target) / math.log(1 - q))


q0 = float(q_dis)
for k, kP, P in ((2, 2, 3), (3, 2, 3), (3, 3, 126)):
    Gp, arg = G(k, kP, P)
    blind = (1 - (1 - qb) ** kP) ** P               # a fully blind round escapes only if every plant's panel holds an adversarial seat
    q_cert = q0 * Gp
    q_blind = q_dis * blind
    print(f"k = {k}, k_P = {kP}, P = {P}: G_P = {Gp:.5f} at theta = {arg:.3f}")
    print(f"  certified floor gamma s G_P m D = {q_cert:.3e}: no certificate of Proposition 7.17 charges full service less,")
    print(f"    so the allowance L pays for at most L/(gamma s G_P m D) = {math.floor(L / q_cert):,} rounds of it (150 without the hold)")
    print(f"  exhibited world, worst for the hold (states at theta = {arg:.3f} with chance s; the adversary's seats pass its")
    print(f"    attempts and refuse plants; harms that never coincide): hazard at least {q_cert:.3e} a round,")
    print(f"    1% at {t_float(q_cert, 0.01):,}, 10% at {t_float(q_cert, 0.1):,}, 50% at {t_float(q_cert, 0.5):,} rounds")
    if float(q_blind) > 1e-300:
        qf = float(q_blind)
        t1 = math.log(0.99) / math.log1p(-qf) if qf > 1e-17 else 0.01005033585 / qf
        print(f"  exhibited world of fully blind rounds (theta = 1 with chance s, seat share exactly qbar): factor {float(blind):.3e},")
        when = f"{t1:,.0f}" if t1 < 1e12 else f"{t1:.2e}"
        print(f"    hazard at least {qf:.3e} a round, 1% at about {when} rounds")
    print(f"  with no adversarial seat, a fully blind round passes every plant and the batch halts: factor 0, no lower bound")

print("\n== E. 'The floor must fall by 0.67% a round': a threshold for one family of schedules")
q = q_dis
one_minus_rho = q / L
rho = 1 - one_minus_rho
print(f"geometric schedule q rho^t from q = {q}: total q/(1-rho) <= L = {L} exactly when 1-rho >= q/L = {one_minus_rho} = {float(one_minus_rho):.4%}"
      f" (halving every {math.log(2) / -math.log(float(rho)):.0f} rounds)")
plateau = 100 * q
print(f"plateau schedule: q for 100 rounds, then 0: total {plateau} = {float(plateau)} <= L: {plateau <= L}; the longest such plateau is {L / q} rounds")
half = sum(q * F(1, 2) ** (t // 75) for t in range(75 * 40))
print(f"step schedule: q halved every 75 rounds: total over 3,000 rounds {float(half):.6f} (limit {float(150 * q)}) <= L: {150 * q <= L}")
slow = q / (1 - F(999, 1000))
print(f"geometric fall of 0.1% a round: total {float(slow)} > L: {slow > L}")
print(f"what every schedule needs: sum_t q_t <= L for the certificate; and against an adversary that meets q_t in every round,")
print(f"  a chance of harm within eps needs sum_t q_t <= -ln(1-eps) (Proposition 8.1(d)): {-math.log(1 - 0.01):.6f} for eps = 1/100, {-math.log(1 - 0.009):.6f} for 9/1000")
