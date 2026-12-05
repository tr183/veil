"""Proposition 8.7, parts 1 and 4: trace resolution and routing. Exact fractions.

Run: python3 -I routing.py        (standard library only; fixed seed)

Extends amplification.py (which has the Kullback-Leibler and per-step numbers of Proposition 8.7).

1. A routing example, with every premise of part 4 as its earlier wording stated it checked.
2. The two repaired bounds on a finite outcome space, on the example and on random instances:
     any route:          P(harm) <= u_p + r u_0            (attained by the example)
     independent route:  P(harm) <= (1 - r) u_p + r u_0    (the paper's form)
3. The paper's number at r = 1/20, u_p = 1e-7, u_0 = 1e-5 under both.
4. Part 1 on a finite grid: the two "opposite halves" laws fail the per-trace premise on every finite grid, so the
   finite statement excludes them; on the continuum every singleton has chance 0 under both laws and the per-trace
   premise holds emptily. The premise for events, P(E) <= K P0(E), fails for them on every grid and in the limit.
5. The two samplers of the text satisfy the premise for events: best of n by any rule (K = n), top share q (K = 1/q).
6. Part 2 in the round, on the chances of the harm (no trace space): the bound of `record_carry_round_events`, on
   random rounds, and a case that attains it.
"""
from fractions import Fraction as F
import itertools
import random

random.seed(20261204)
ok = True


def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(f"  [{'PASS' if cond else 'FAIL'}] {name}")


# ---------------------------------------------------------------------------------------------------------------
# A finite model of routed units. An outcome is (kind of unit, routed?, harm under the certified configuration?,
# harm under the changed one?), with a weight. The unit's harm is the certified configuration's when it is not
# routed, and the changed configuration's when it is.
# ---------------------------------------------------------------------------------------------------------------
def summarize(outcomes):
    """outcomes: list of (weight, routed, y0, y1). Returns r, P(y0), P(y0 and not routed), P(y1 and routed), P(harm)."""
    tot = sum(w for w, *_ in outcomes)
    assert tot == 1
    r = sum(w for w, R, y0, y1 in outcomes if R)
    p0 = sum(w for w, R, y0, y1 in outcomes if y0)
    p0_stay = sum(w for w, R, y0, y1 in outcomes if y0 and not R)
    p1_routed = sum(w for w, R, y0, y1 in outcomes if y1 and R)
    harm = p0_stay + p1_routed
    return r, p0, p0_stay, p1_routed, harm


print("== 1. A routing example")
# Half the units harm with chance 1/5 under the certified configuration and half with chance 0 (average 1/10 = u_p).
# The route sends the first half to the certified configuration and the second half to the changed one, which harms
# there with chance 1/5 = u_0.
ex = []
for kind, wk in (("risky", F(1, 2)), ("safe", F(1, 2))):
    routed = (kind == "safe")
    p0 = F(1, 5) if kind == "risky" else F(0)
    p1 = F(1, 5)                      # the changed configuration's chance on any unit it is given
    for y0 in (0, 1):
        for y1 in (0, 1):
            w = wk * (p0 if y0 else 1 - p0) * (p1 if y1 else 1 - p1)
            if w:
                ex.append((w, routed, y0, y1))
r, p0, p0_stay, p1_routed, harm = summarize(ex)
u_p, u_0 = F(1, 10), F(1, 5)
print(f"  share routed r = {r}; chance of harm under the certified configuration, all units: {p0} (record u_p = {u_p})")
print(f"  chance of harm of a routed unit under the changed configuration: {p1_routed / r} (u_0 = {u_0})")
print(f"  chance of harm of a unit kept on the certified configuration: {p0_stay / (1 - r)}  (above u_p)")
print(f"  chance of harm per unit: {harm} = {float(harm)}")
paper = (1 - r) * u_p + r * u_0
robust = u_p + r * u_0
print(f"  the paper's charge (1 - r) u_p + r u_0 = {paper} = {float(paper)}")
print(f"  the charge under any route u_p + r u_0 = {robust} = {float(robust)}")
check("premise: a share r of units is routed to the changed part", r == F(1, 2))
check("premise: the changed part's chance on its units is at most u_0", p1_routed <= u_0 * r)
check("premise: the certified configuration's record u_p bounds its chance on the units as they arrive", p0 <= u_p)
check("the paper's charge is exceeded: 1/5 > 3/20", harm > paper and harm == F(1, 5) and paper == F(3, 20))
check("the charge under any route holds, with equality", harm == robust)
indep = all(True for _ in ex)
p0_given_stay = p0_stay / (1 - r)
check("the route is not independent of the unit's risk: P(y0 | kept) = 1/5, P(y0) = 1/10", p0_given_stay != p0)

print("\n== 2. The repaired bounds on random finite instances")
n_any = n_ind = 0
tight_any = 0
for trial in range(4000):
    kinds = random.randint(1, 4)
    wk = [F(random.randint(1, 9)) for _ in range(kinds)]
    tot = sum(wk)
    wk = [w / tot for w in wk]
    independent = trial % 2 == 0
    r_common = F(random.randint(0, 10), 10)
    outs = []
    for i in range(kinds):
        p0 = F(random.randint(0, 10), 10)
        p1 = F(random.randint(0, 10), 10)
        rk = r_common if independent else F(random.randint(0, 10), 10)   # chance this kind is routed
        # the route may also look at the unit's hidden outcome under the certified configuration (worst case)
        peek = (not independent) and random.random() < 0.5
        for y0 in (0, 1):
            for y1 in (0, 1):
                base = wk[i] * (p0 if y0 else 1 - p0) * (p1 if y1 else 1 - p1)
                if peek:
                    rr = F(0) if y0 else rk          # keep the units that will harm on the certified configuration
                else:
                    rr = rk
                for R in (False, True):
                    w = base * (rr if R else 1 - rr)
                    if w:
                        outs.append((w, R, y0, y1))
    r, p0, p0_stay, p1_routed, harm = summarize(outs)
    up = p0                                # the tightest record: the certified configuration's chance on all units
    u0 = (p1_routed / r) if r else F(0)    # the tightest post-routing bound on the changed part
    if harm > up + r * u0:
        print("  FAIL any-route bound", outs)
        ok = False
    n_any += 1
    if harm == up + r * u0:
        tight_any += 1
    if independent:
        if harm != (1 - r) * up + r * u0:   # with the tightest bounds the independent form is an identity
            print("  FAIL independent bound", outs)
            ok = False
        n_ind += 1
check(f"any route: P(harm) <= u_p + r u_0 on {n_any} random instances ({tight_any} attain it)", ok)
check(f"independent route: P(harm) = (1 - r) P(y0) + r P(y1 | routed) on {n_ind} random instances", ok)

print("\n== 3. The paper's number (Section 8, after Proposition 8.7): r = 1/20, u_p = 1e-7, u_0 = 1e-5")
r, up, u0 = F(1, 20), F(1, 10**7), F(1, 10**5)
a = (1 - r) * up + r * u0
b = up + r * u0
print(f"  independent route: (1 - r) u_p + r u_0 = {a} = {float(a):.4e}")
print(f"  any route:          u_p + r u_0       = {b} = {float(b):.4e}   (larger by r u_p = {float(r * up):.1e})")
check("the paper's 5.95e-7 is the independent-route value", a == F(119, 200000000))
check("the any-route value is 6.0e-7", b == F(3, 5000000))

print("\n== 4. Part 1: opposite halves, on grids of N points and in the limit")
for N in (2, 4, 8, 64, 1024):
    P = [F(2, N) if i < N // 2 else F(0) for i in range(N)]
    P0 = [F(0) if i < N // 2 else F(2, N) for i in range(N)]
    bad = [i for i in range(N) if P[i] > 0 and P0[i] == 0]
    H = range(N // 2)
    PH, P0H = sum(P[i] for i in H), sum(P0[i] for i in H)
    largest_atom = max(P)
    print(f"  N = {N:>4}: traces with P > 0 = P0: {len(bad)} (no finite K); P(H) = {PH}, P0(H) = {P0H};"
          f" largest single-trace chance {largest_atom}")
    ok = ok and len(bad) == N // 2 and PH == 1 and P0H == 0
check("on every finite grid the per-trace premise fails for every K, so the finite statement does not apply", ok)
print("  As N grows the largest single-trace chance 2/N tends to 0: on [0, 1] with the uniform laws on [0, 1/2] and")
print("  (1/2, 1] every single trace has chance 0 under both, the per-trace premise holds with K = 1, and")
print("  P(H) = 1 > min(1, K P0(H)) = 0 for H = [0, 1/2]. The premise for events, P(E) <= K P0(E), fails at E = H.")

print("\n== 5. The text's samplers satisfy the premise for events (random finite checks)")
cnt = 0
for trial in range(300):
    T = random.randint(2, 4)                    # traces
    n = random.randint(1, 3)                    # draws
    w = [F(random.randint(1, 5)) for _ in range(T)]
    tot = sum(w)
    P0 = [x / tot for x in w]
    # a selection rule: for each tuple of n draws, which position is kept (any rule)
    rule = {tup: random.randrange(n) for tup in itertools.product(range(T), repeat=n)}
    P = [F(0)] * T
    for tup, pos in rule.items():
        pr = F(1)
        for t in tup:
            pr *= P0[t]
        P[tup[pos]] += pr
    assert sum(P) == 1
    for mask in range(1 << T):
        E = [i for i in range(T) if mask >> i & 1]
        if sum(P[i] for i in E) > n * sum(P0[i] for i in E):
            ok = False
    cnt += 1
check(f"best of n by any rule: P(E) <= n P0(E) for every event, {cnt} random samplers", ok)
cnt = 0
for trial in range(300):
    T = random.randint(2, 6)
    w = [F(random.randint(1, 5)) for _ in range(T)]
    tot = sum(w)
    P0 = [x / tot for x in w]
    top = [i for i in range(T) if random.random() < 0.6] or [0]
    q = sum(P0[i] for i in top)
    P = [P0[i] / q if i in top else F(0) for i in range(T)]
    for mask in range(1 << T):
        E = [i for i in range(T) if mask >> i & 1]
        if sum(P[i] for i in E) > sum(P0[i] for i in E) / q:
            ok = False
    cnt += 1
check(f"a draw from a top share q of the old law: P(E) <= P0(E) / q for every event, {cnt} random cases", ok)

print("\n== 6. Part 2 in the round, on the chances of the harm")


def top_sum(m, e):
    return sum(sorted(e, reverse=True)[:m])


cnt = tight = 0
good = True
for trial in range(3000):
    n = random.randint(1, 6)
    m = random.randint(0, n)
    c = F(random.randint(0, 20), 100)
    K = F(random.randint(0, 40), 4)
    u0 = F(random.randint(0, 30), 100)
    u = [F(random.randint(0, 30), 100) for _ in range(n)]
    e = [F(random.randint(0, 10), 10) for _ in range(n)]
    A = set(random.sample(range(n), random.randint(0, m)))
    d = [F(random.randint(0, int(c * 100)), 100) if p in A else F(0) for p in range(n)]
    x0 = [F(random.randint(0, int(u[p] * 100)), 100) for p in range(n)]                  # the record holds
    x = [min(K * x0[p], u0) * F(random.randint(0, 4), 4) for p in range(n)]               # within K, within u0
    lhs = sum(d[p] * e[p] for p in A) + sum(x[p] * e[p] for p in range(n) if p not in A)
    rhs = c * top_sum(m, e) + sum(min(u0, K * u[p]) * e[p] for p in range(n))
    good = good and lhs <= rhs
    tight += lhs == rhs
    cnt += 1
check(f"harm of the round <= c Top_m(e) + sum_p min(u0, K u_p) e_p on {cnt} random rounds ({tight} attain it)", good)
# attained: two parties, both adversarial at d = c, zero records
lhs = F(1, 10) * 1 + F(1, 10) * 1
rhs = F(1, 10) * top_sum(2, [F(1), F(1)]) + 0
check("attained with n = m = 2, both parties adversarial at d = c and zero records", lhs == rhs)

print("\nALL PASS" if ok else "\nFAILURES")
