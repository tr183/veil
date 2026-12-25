"""Corollary 5.2 against Proposition S10.1 (the conditioning information changes). Exact fractions.
Run: python3 -I ledger_observed.py

1. A hidden certificate bit, in the paper's terms: the bottleneck's observation is constant; after round one the
   certificates hold with chance 1/2, unseen; round two brings a severe harm exactly when they hold.
2. The repaired corollary, checked by brute force. World outcomes of a round are (o, z, harm, g): o observed,
   z hidden, harm whether the round brings a severe harm, g whether the certificates hold after it (once failed they
   stay failed). The law of each round is any function of the whole world history. Allotments are functions of the
   observed history (o_1, ..., o_t) and satisfy
        joint cover:  P(harm in round t+1 and certificates hold at t | o_1..o_t) <= a_t
        spend:        a_0 + ... + a_{T-1} <= L0 on every observed path.
   Claim: P(harm within T) <= P(certificates fail within T) + L0.
   (Cover in Corollary 5.2's first form conditions on the certificate flag as well, which the bottleneck does not see.)
3. Proposition S10.1's round with the certificate's indicator inside the expectation.
4. "Each authorizer passes with chance at most rho" does not give rho^k: two verdicts that agree.
"""
from fractions import Fraction as F
from itertools import product
import random

print('1. Constant observation; certificates hold after round one with chance 1/2 (unseen); harm in round two iff they hold')
p_valid = F(1, 2)
p_harm_given_obs = p_valid * 1 + (1 - p_valid) * 0
p_harm_given_obs_valid = F(1)
p_joint = p_valid * 1
print(f'   P(harm in round two | observations) = {p_harm_given_obs}')
print(f'   P(harm in round two | observations, certificates hold) = {p_harm_given_obs_valid}'
      f'   <- what Corollary 5.2 as stated asks an allotment to cover')
print(f'   P(harm in round two and certificates hold | observations) = {p_joint}'
      f'   <- what the repaired corollary asks')
print(f'   with a_1 = 0, a_2 = 1/2, L0 = 1/2: Corollary 5.2\'s cover fails (1 > 1/2); the joint cover holds;'
      f' P(harm by 2) = {p_joint} <= P(certificates fail by 2) + L0 = {1 - p_valid} + 1/2: {p_joint <= 1 - p_valid + F(1, 2)}')

print('\n2. Brute force of the repaired corollary')
rnd = random.Random(20261204)
OUT = list(product((0, 1), repeat=4))          # (o, z, harm, g)


def run(T, slack, observe_harm, nested=True):
    law = {}

    def get(h):
        if h not in law:
            w = [rnd.choice((0, 0, 1, 2, 3)) for _ in OUT]
            if sum(w) == 0:
                w[rnd.randrange(len(OUT))] = 1
            law[h] = [F(v, sum(w)) for v in w]
        return law[h]

    def obs(h):
        return tuple((x[0], x[2]) if observe_harm else x[0] for x in h)

    def holds(h):
        if nested:
            return all(x[3] == 1 for x in h)    # the certificates hold at h iff they held after every round
        return (not h) or h[-1][3] == 1         # not nested: the flag of the last round only (true at the start)

    def failed(h):
        return any(not holds(h[:i]) for i in range(1, len(h) + 1))     # some history along the path fails

    # mass of each world history, by length
    levels = [{(): F(1)}]
    for t in range(T):
        nxt = {}
        for h, m in levels[-1].items():
            pr = get(h)
            for j, x in enumerate(OUT):
                if pr[j]:
                    nxt[h + (x,)] = m * pr[j]
        levels.append(nxt)
    # joint cover: the least allotment at each observed history
    a = {}
    for t in range(T):
        num, den = {}, {}
        for h, m in levels[t].items():
            o = obs(h)
            den[o] = den.get(o, F(0)) + m
            if holds(h):
                pr = get(h)
                num[o] = num.get(o, F(0)) + m * sum(pr[j] for j, x in enumerate(OUT) if x[2] == 1)
        for o in den:
            a[o] = num.get(o, F(0)) / den[o] + (F(rnd.randint(0, 3), 100) if slack else 0)
    # spend: L0 = the largest sum of allotments along an observed path
    L0 = F(0)
    for h in levels[T]:
        o = obs(h)
        L0 = max(L0, sum(a[o[:t]] for t in range(T)))
    harm = sum(m for h, m in levels[T].items() if any(x[2] == 1 for x in h))
    fail = sum(m for h, m in levels[T].items() if failed(h))
    # Corollary 5.2's first form: the least allotment that covers given the observations and the flags
    worstY = F(0)
    for t in range(T):
        num, den = {}, {}
        for h, m in levels[t].items():
            if not holds(h):
                continue
            y = tuple((x[0], x[2], x[3]) for x in h)
            pr = get(h)
            den[y] = den.get(y, F(0)) + m
            num[y] = num.get(y, F(0)) + m * sum(pr[j] for j, x in enumerate(OUT) if x[2] == 1)
        for y in den:
            o = obs(tuple((yy[0], 0, yy[1], yy[2]) for yy in y))
            worstY = max(worstY, num[y] / den[y] - a[o])
    return harm, fail, L0, worstY


n, tight, yfail = 0, F(0), 0
for trial in range(400):
    T = rnd.choice((2, 3))
    harm, fail, L0, worstY = run(T, slack=rnd.random() < 0.5, observe_harm=rnd.random() < 0.5)
    assert harm <= fail + L0, (harm, fail, L0)
    n += 1
    if fail + L0 > 0:
        tight = max(tight, harm / (fail + L0))
    if worstY > 0:
        yfail += 1
print(f'   {n} random worlds (2 or 3 rounds, 16 outcomes a round): P(harm) <= P(certificates fail) + L0 in every one'
      f' (largest ratio {float(tight):.4f})')
print(f'   in {yfail} of them the same allotments do not cover the harm chance given the observations and the'
      f' certificate flag (Corollary 5.2\'s first form), and the bound holds all the same')

n2 = 0
for trial in range(200):
    harm, fail, L0, _ = run(rnd.choice((2, 3)), slack=False, observe_harm=rnd.random() < 0.5, nested=False)
    assert harm <= fail + L0, (harm, fail, L0)
    n2 += 1
print(f'   {n2} more with a certificate event that is not nested (it may hold again after failing; the joint cover is'
      f' asked wherever it holds, the failure term counts the first failure): the bound holds in every one')

print('\n3. Proposition S10.1\'s round with the certificate\'s indicator')
viol = 0
for trial in range(2000):
    N = rnd.randint(2, 6)
    w = [rnd.randint(1, 5) for _ in range(N)]
    P = [F(v, sum(w)) for v in w]
    b = [rnd.randint(0, 1) for _ in range(N)]                 # blind
    g = [rnd.randint(0, 1) for _ in range(N)]                 # certificates hold
    al = [F(rnd.randint(0, 4), 4) for _ in range(N)]          # the adversary attempts, any function of the state
    r = F(rnd.randint(0, 10), 10)                             # joint pass bound outside blind rounds
    x = sum(P[i] for i in range(N) if b[i] and g[i])          # P(blind and certificates hold | O_t)
    sbar = x + F(rnd.randint(0, 3), 10) * (1 - x)             # any s_bar >= x
    lhs = sum(P[i] * g[i] * al[i] * (1 if b[i] else r) for i in range(N))
    if lhs > sbar + (1 - sbar) * r:
        viol += 1
print(f'   2000 random rounds: E[g alpha (b + (1 - b) rho_k)] <= s_bar + (1 - s_bar) rho_k whenever'
      f' P(blind and certificates hold | O_t) <= s_bar: violations {viol}')

print('\n4. Two authorizers outside a blind round, each passing an attempt with chance 1/2, drawn independently of it')
rho = F(1, 2)
print(f'   verdicts independent given the state: both pass with chance {rho ** 2}; verdicts that always agree: {rho}'
      f' > rho^2 = {rho ** 2}. The premise must bound the joint pass, or state that the verdicts are independent')
