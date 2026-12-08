"""Three wrongful-finding claims and the assumption each needs.

Run: python3 -I examples/wrongful_findings.py > examples/wrongful_findings.out

Extends examples/panels.py (Proposition 7.18), examples/horizon.py (Proposition 7.22) and sim/check4_findings.py
(Section S1, "Findings", part (d)). an outside instances are rebuilt from the paper's formulas.

1. Proposition 7.18(1): a floor s_J on each trial's wrongful chance gives a NECESSARY
   limit J <= eps_W/s_J on the trials a union-bound budget can cover. It does not make that many trials safe: the
   count a budget covers is floor(eps_W/w), with w an upper certificate on the chosen panel's wrongful chance.
2. Proposition 7.18(2) and Section S1: the floor 1 - (1 - s_J)^J on the lifetime chance needs
   trials that are independent, or a floor that holds given every history with no wrongful finding so far. A cause
   drawn once gives s_J at every trial and s_J ever.
3. Proposition 7.22(b): the bound w E[N_t] holds whatever the cap, but the count N_t is
   the count under the rule in force. If a party that exits at its cap is out for d rounds before it can be referred
   again, E[N_t] depends on the cap.
"""
from fractions import Fraction as F
from math import log
import random

rng = random.Random(20261204)
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


# ---------------------------------------------------------------------------------------------------------------- 1
print('== 1. Proposition 7.18(1): a floor is a necessary limit, an upper certificate a sufficient one')
sJ, epsW = F(1, 1000), F(1, 100)
J = epsW / sJ
ok(J == 10, 'the maximal count of the earlier text')
p = F(2, 1000)                                   # each trial's actual wrongful chance
ok(p >= sJ, 'premise of Proposition 7.18: each trial\'s wrongful chance is at least s_J')
life = 1 - (1 - p) ** 10                         # ten independent trials
ok(life > epsW, 'the lifetime chance exceeds the budget')
print(f' s_J = {sJ}, eps_W = {epsW}: the earlier text allows floor(eps_W/s_J) = {J} trials. Ten independent trials, each '
      f'wrong with chance {p} >= s_J (the premise holds), give a lifetime chance of 1 - (1 - {p})^10 = '
      f'{float(life):.6f} > eps_W = {float(epsW)}.')
ok(10 * p > epsW and 5 * p <= epsW and 6 * p > epsW, 'what the union bound covers at w = 2/1000')
print(f'   the union bound charges each trial an upper bound on its wrongful chance: at w = {p} it covers '
      f'floor(eps_W/w) = {epsW // p} trials, not {J}.')
# necessary and sufficient, on random instances
cnt = 0
for inst in range(2000):
    sJ = F(rng.randint(1, 50), 10 ** 4)
    w = sJ + F(rng.randint(0, 100), 10 ** 4)                       # an upper certificate: s_J <= chance <= w
    epsW = F(rng.randint(1, 500), 10 ** 3)
    Jn = rng.randint(1, 60)
    chances = [sJ + (w - sJ) * F(rng.randint(0, 10), 10) for _ in range(Jn)]      # between the floor and w
    # sufficient: J w <= eps_W  ==>  union bound sum <= eps_W, whatever the dependence
    if Jn * w <= epsW:
        ok(sum(chances) <= epsW, 'sufficient cap from the upper certificate')
    # necessary: charges cover the chances and sum to at most eps_W  ==>  J s_J <= eps_W
    if sum(chances) <= epsW:
        ok(Jn * sJ <= epsW, 'necessary limit from the floor')
    cnt += 1
print(f' {cnt} random instances with s_J <= each chance <= w: J w <= eps_W gives sum of chances <= eps_W (sufficient, '
      f'whatever the dependence); sum of chances <= eps_W gives J s_J <= eps_W (necessary). Between floor(eps_W/w) and '
      f'floor(eps_W/s_J) the floor decides nothing.')
# the paper's example: s_J = 1e-6, q_J = 1/4, eps_W = 1/100; a panel of k judges that finds only when all are wrong
sJ, qJ, epsW = F(1, 10 ** 6), F(1, 4), F(1, 100)
print(f' the paper\'s example (s_J = 1e-6, q_J = 1/4, eps_W = 1/100; a panel of k finds when all k are wrong, and they '
      f'are wrong together with chance s_J and independently otherwise): w_k = s_J + (1 - s_J) q_J^k')
prev = None
for k in (4, 8, 10, 12, 16, 17, 20, 40):
    wk = sJ + (1 - sJ) * qJ ** k
    cap = epsW // wk
    ok(wk > sJ and cap < epsW / sJ, 'no finite panel attains the floor, and none reaches eps_W/s_J trials')
    print(f'    k = {k:>2}: w_k = {float(wk):.6e}; even charges cover floor(eps_W/w_k) = {cap:,} trials')
k_first = next(k for k in range(1, 200) if epsW // (sJ + (1 - sJ) * qJ ** k) == 9999)
ok(all(epsW // (sJ + (1 - sJ) * qJ ** k) <= 9999 for k in range(1, 400)), 'never 10,000')
ok(sJ + (1 - sJ) * qJ ** 10 <= 2 * sJ, 'a panel of 10 is within a charge of 2 s_J')
ok(epsW // (2 * sJ) == 5000, '5,000 trials at a charge of 2 s_J')
assert (epsW / sJ).denominator == 1  # an integer, so int() prints it exactly on any Python 3
print(f'    eps_W/s_J = {int(epsW / sJ):,} is not reached by any panel: the most is 9,999, from k = {k_first} on. The '
      f'paper\'s 5,000 trials at a charge of 2 s_J before panels of 10 stand: w_10 <= 2 s_J.')


# ---------------------------------------------------------------------------------------------------------------- 2
print('\n== 2. Proposition 7.18(2) and Section S1: the product floor needs a law across trials')
p = F(1, 10 ** 4)
for Jn in (1, 10, 1000, 10 ** 6):
    # a cause drawn once (chance p): if present, every trial of the party is wrong; if absent, none is
    marg = p                                      # each trial's chance of a wrongful finding
    ever = p                                      # the lifetime chance, whatever J
    indep = 1 - (1 - p) ** Jn
    ok(marg == p and ever == p and (ever < indep or Jn == 1), 'persistent cause')
    print(f' a cause drawn once with chance {p}: every one of J = {Jn:,} trials is wrong with chance {p}, and the '
          f'lifetime chance is {p}; independent trials at the same chance give 1 - (1 - s_J)^J = {float(indep):.6f}')
ok(abs(float(1 - (1 - p) ** 1000) - 0.0952) < 5e-5, 'Section S1\'s 0.095 is the independent-trials value')


def survival(law, wrong, T, h=()):
    if T == 0:
        return F(1)
    tot = F(0)
    for x, pr in law(h).items():
        if pr == 0 or wrong(h, x):
            continue
        tot += pr * survival(law, wrong, T - 1, h + (x,))
    return tot


worst, cnt = F(0), 0
for inst in range(300):
    T = rng.randint(1, 6)
    sJ = F(rng.randint(0, 6), 20)
    table = {}

    def law(h, sJ=sJ, table=table):
        if h not in table:
            pw = min(F(1), sJ + (F(rng.randint(0, 6), 20) if rng.random() < 0.6 else F(0)))
            noise = (1 - pw) * F(rng.randint(0, 10), 20)
            table[h] = {1: pw, 2: noise, 0: 1 - pw - noise}
        return table[h]

    S = survival(law, lambda h, x: x == 1, T)
    ok(1 - S >= 1 - (1 - sJ) ** T, 'conditional floor gives the product floor')
    cnt += 1
print(f' {cnt} random history-dependent trial processes whose wrongful chance is at least s_J given every history with '
      f'no wrongful finding so far: the lifetime chance is at least 1 - (1 - s_J)^J in every one. Independence across '
      f'trials is one way to have that premise; a marginal floor is not.')


# ---------------------------------------------------------------------------------------------------------------- 3
print('\n== 3. Proposition 7.22(b): the number of trials is the number under the rule in force')


def on_rounds(J, d, t):
    """Trials in the first t rounds of a party referred in every round it is in the class, which exits after each J
    trials and can be referred again only after d further rounds."""
    return sum(1 for i in range(t) if i % (J + d) < J)


ok((on_rounds(1, 1, 4), on_rounds(2, 1, 4), on_rounds(4, 1, 4)) == (2, 3, 4), 'the small example')
print(f' referred every round, one round out after each exit, 4 rounds: cap 1 gives {on_rounds(1, 1, 4)} trials, cap 2 '
      f'gives {on_rounds(2, 1, 4)}, cap 4 gives {on_rounds(4, 1, 4)}: E[N_t] depends on the cap.')
cnt = 0
for J in range(1, 25):
    for d in range(0, 12):
        for t in range(0, 60):
            ok(on_rounds(J, d, t) <= on_rounds(J + 1, d, t), 'a larger cap never means fewer trials')
            if d == 0:
                ok(on_rounds(J, 0, t) == t, 'with an immediate return the count does not depend on the cap')
            cnt += 1
print(f' {cnt} cases (cap <= 24, d <= 11, t < 60): a larger cap never gives fewer trials in the same rounds; with an '
      f'immediate return (d = 0) the count is t whatever the cap.')


def expected_trials(r, J, d, t):
    """Exact E[N_t]: referred with chance r in each round in the class; after J trials, out for d rounds."""
    # state: (trials in this identity, rounds still out); distribution as dict
    dist = {(0, 0): F(1)}
    total = F(0)
    for _ in range(t):
        new = {}
        for (j, out), pr in dist.items():
            if out > 0:
                key = (0, out - 1)
                new[key] = new.get(key, 0) + pr
                continue
            total += pr * r
            # referred
            j2 = j + 1
            key = (0, d) if j2 == J else (j2, 0)
            new[key] = new.get(key, 0) + pr * r
            key = (j, 0)
            new[key] = new.get(key, 0) + pr * (1 - r)
        dist = new
    return total


# exact check of the renewal rate on small cases
for (r, J, d, t) in ((F(1, 2), 2, 3, 40), (F(1, 3), 1, 2, 30), (F(1), 3, 2, 25)):
    e = expected_trials(r, J, d, t)
    ok(e <= r * t and (d > 0 or e == r * t), 'never more than with an immediate return')
    if r == 1:
        ok(e == on_rounds(J, d, t), 'deterministic case')
ok(expected_trials(F(1, 2), 3, 0, 30) == 15, 'd = 0: E[N_t] = r t whatever the cap')
ok(expected_trials(F(1, 2), 7, 0, 30) == 15, 'd = 0: E[N_t] = r t whatever the cap')
print(' exact E[N_t] by recursion agrees with r t when the return is immediate, whatever the cap, and is smaller when '
      'it is not.')
# the worked example of Section 7 (floats: 10,000 rounds of a 50-state recursion)
w, r = 1.376e-4, 0.0199


def expected_trials_f(r, J, d, t):
    cls = [0.0] * J          # in the class with j trials so far
    out = [0.0] * (d + 1)    # out, with i rounds left
    cls[0] = 1.0
    total = 0.0
    for _ in range(t):
        ncls = [0.0] * J
        nout = [0.0] * (d + 1)
        for i in range(1, d + 1):
            if i == 1:
                ncls[0] += out[1]
            else:
                nout[i - 1] += out[i]
        for j in range(J):
            pj = cls[j]
            if pj == 0.0:
                continue
            total += pj * r
            if j + 1 == J:
                if d == 0:
                    ncls[0] += pj * r
                else:
                    nout[d] += pj * r
            else:
                ncls[j + 1] += pj * r
            ncls[j] += pj * (1 - r)
        cls, out = ncls, nout
    return total


print(f' Section 7\'s worked example (w = 1.376e-4 a trial, an honest party referred with chance {r} a round while in '
      f'the class), t = 10,000 rounds [floats]:')
base = None
for J in (2, 10, 50, 200):
    row = []
    for d in (0, 100, 1000):
        e = expected_trials_f(r, J, d, 10 ** 4)
        rate = J / (J / r + d)
        row.append(f'd = {d}: E[N_t] = {e:.1f}, bound w E[N_t] = {w * e:.5f} (long-run {rate:.5f} trials a round)')
        if d == 0:
            assert abs(e - r * 10 ** 4) < 1e-6
    print(f'    cap {J:>3}: ' + '; '.join(row))
print(f'    per identity the bound is w J: {w * 50:.5f} at the cap of 50 (within eps_W = 0.01); over the party\'s first '
      f'10,000 rounds with an immediate return it is w E[N_t] = {w * r * 10 ** 4:.5f}, above eps_W.')
# the quoted crossing rounds, and the law they are computed under
rate = w * r
t1 = log(0.99) / log(1 - rate)
t50 = log(0.5) / log(1 - rate)
print(f' the earlier text\'s rounds are those of independent rounds at exactly the rate w r_H = {rate:.3e}: '
      f'1 - (1 - w r_H)^t = 1% at t = {t1:.1f} and 50% at t = {t50:.1f} (the earlier text rounds these to 3,670 and '
      f'253,136). With w and r_H only upper bounds given the past, the chance within t rounds is at most '
      f'1 - (1 - w r_H)^t <= w r_H t, so these are the earliest such rounds.')
ok(abs(t1 - 3670) < 1 and abs(t50 - 253136) < 1, 'the earlier text\'s rounds')

print(f'\nALL PASS: {checks} exact checks.')
