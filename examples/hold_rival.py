"""The held batch against its rivals, completed (Proposition 7.10, lever 136).

Run: python3 -I hold_rival.py      (standard library only)

Extends hold.py, part 3 ("Matched rival"), which compares only the escape chance and the extra seat
reviews. Inputs are those of examples/hold.py: s = 1/100, adversarial share of seats qb = 6/100, honest seats pass a
deliberate attempt with chance th0 = 1/10 outside blind rounds (rho = 77/500), an honest seat refuses an honest
request with chance f = 1/100 (Section 7), 100 requests a round in B = 9 batches (R = 100/9 a batch), and Section
10's round (gamma = 1/1000, m = 6, a_t = 9e-5, U = 90e-7 + 10e-5).

Policies, all at k seats a request:
  plain(k)        k seats, no hold
  plain(k+1)      one more seat for every request (the paper's rival; 1 more seat review a request)
  mixed(k, x)     one more seat for a share x of requests, drawn in secret (the rival at the hold's budget)
  hold(k; kP, P)  P plants a batch on panels of kP seats; the batch's effects wait for the plants; halted if one passes

Sections:
  1. Budget and certified escape, at equal budgets.
  2. Service: honest refusals, halts, work delivered within its round, seat reviews per delivered request.
  3. Retries: what re-drawing a halted batch within the same draw of the common cause does to the bound.
  4. Fallback: the share of value a fallback must deliver for the hold to match the rival within the round.
Exact fractions except the maximum over theta (G), found on a grid of 200,001 points and refined by ternary search.
"""
from fractions import Fraction as F
import math

s, qb, th0, f = F(1, 100), F(6, 100), F(1, 10), F(1, 100)
rho = qb + (1 - qb) * th0                         # 77/500
B = 9
R = F(100, B)                                     # requests a batch
gamma, m, D = F(1, 1000), 6, F(1)
a_t = F(9, 100000)
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)


def passk(theta, k):
    return (qb + (1 - qb) * theta) ** k


def nohalt(theta, kP, P):
    """No plant passes its panel, when adversarial seats refuse every plant (the worst case for escape)."""
    return (1 - ((1 - qb) * theta) ** kP) ** P


def g_j(theta, k, kP, P, j):
    """An attempt drawn up to j times in one state theta (re-drawn when its batch halts) takes effect:
    pass^k * (1 - halt^j). j = 1 is g_P of Proposition 7.10(b)."""
    h = 1 - nohalt(theta, kP, P)
    return passk(theta, k) * (1 - h ** j)


def G_j(k, kP, P, j, N=200000):
    """max over theta in [th0, 1] of g_j, by a grid and a local ternary search (floats)."""
    fl = lambda th: float(g_j(th, k, kP, P, j)) if isinstance(th, F) else \
        (float(qb) + (1 - float(qb)) * th) ** k * (1 - (1 - (1 - ((1 - float(qb)) * th) ** kP) ** P) ** j)
    lo0, hi0 = float(th0), 1.0
    best_i, best_v = 0, -1.0
    for i in range(N + 1):
        th = lo0 + (hi0 - lo0) * i / N
        v = fl(th)
        if v > best_v:
            best_i, best_v = i, v
    lo = lo0 + (hi0 - lo0) * max(best_i - 1, 0) / N
    hi = lo0 + (hi0 - lo0) * min(best_i + 1, N) / N
    for _ in range(200):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if fl(m1) < fl(m2):
            lo = m1
        else:
            hi = m2
    th = (lo + hi) / 2
    return max(best_v, fl(th)), th


def escape_plain(k):
    return s + (1 - s) * rho ** k


def escape_hold(k, kP, P, j=1, N=200000):
    Gp, _ = G_j(k, kP, P, j, N)
    r = float(rho) ** k
    return r + float(s) * max(Gp - r, 0.0), Gp


def cap(iota):
    return float(a_t) / (float(gamma) * float(iota) * m + float(U))


def refusal(k, adversary):
    """An honest request is refused by at least one of k seats: honest seats only, or adversarial seats refusing all."""
    return 1 - ((1 - qb) * (1 - f)) ** k if adversary else 1 - (1 - f) ** k


def halt(kP, P, mode):
    """A batch halts: outside blind rounds with honest seats only; outside blind rounds when adversarial seats pass
    plants; in a blind round when adversarial seats refuse plants (the least)."""
    if mode == "honest":
        per = ((1 - qb) * th0) ** kP
    elif mode == "pushed":
        per = rho ** kP
    else:
        per = (1 - qb) ** kP
    return 1 - (1 - per) ** P


print("== 1. Budget and certified escape (any law of states with P(theta > th0) <= s)")
print("   policy                          extra seat reviews/request   escape bound   common cap (Section 10)")
for k in (2, 3):
    x = F(3 * 2) / R                                    # the hold's budget, 0.54
    rows = []
    rows.append((f"plain({k})", F(0), float(escape_plain(k))))
    rows.append((f"plain({k + 1})", F(1), float(escape_plain(k + 1))))
    mix = x * escape_plain(k + 1) + (1 - x) * escape_plain(k)
    rows.append((f"mixed({k}, x = {float(x):.2f})", x, float(mix)))
    e, Gp = escape_hold(k, 2, 3)
    rows.append((f"hold({k}; kP = 2, P = 3)", x, e))
    # the best hold within one extra seat review a request
    best = None
    for kP in (1, 2, 3, 4):
        for P in range(1, 40):
            cost = F(P * kP) / R
            if cost > 1:
                break
            e2, _ = escape_hold(k, kP, P)
            if best is None or e2 < best[0]:
                best = (e2, kP, P, cost)
    rows.append((f"hold({k}; kP = {best[1]}, P = {best[2]})  [best within 1]", best[3], best[0]))
    for name, c, e in rows:
        print(f"   {name:<38s} {float(c):>6.3f}                {e:.6f}       {cap(e):.4f}")
    print()

print("== 2. Service, at k = 3 (per draw; f = 1/100; requests of a halted batch are not refused)")
k = 3
x = F(6) / R
pol = [("plain(3)", 3, None), ("plain(4)", 4, None), ("mixed(3, 0.54)", None, None), ("hold(3; 2, 3)", 3, (2, 3)),
       ("hold(3; 3, 3)", 3, (3, 3)), ("hold(3; 2, 5)", 3, (2, 5))]
for adversary in (False, True):
    print(f"   {'adversarial seats refuse honest requests and pass plants' if adversary else 'honest seats only'}:")
    print("     policy            refused   halted   delivered in its round with j draws: j=1     j=2     j=3"
          "    seat reviews per delivered request (j=1, re-drawn next round)")
    for name, kk, hold in pol:
        if kk is None:
            ref = x * refusal(4, adversary) + (1 - x) * refusal(3, adversary)
            seats = 3 + x
        else:
            ref = refusal(kk, adversary)
            seats = F(kk)
        if hold is None:
            h = F(0)
        else:
            kP, P = hold
            h = halt(kP, P, "pushed" if adversary else "honest")
            seats = seats + F(P * kP) / R
        deliv = [(1 - ref) * (1 - h ** j) for j in (1, 2, 3)]
        # every draw costs `seats`; a halted batch is drawn again; a refused request goes to review (not re-drawn)
        per_delivered = seats / ((1 - h) * (1 - ref))
        print(f"     {name:<16s}  {float(ref):.4f}    {float(h):.4f}   "
              f"                                     {float(deliv[0]):.4f}  {float(deliv[1]):.4f}  {float(deliv[2]):.4f}"
              f"    {float(per_delivered):.3f}")
    print()
hb = halt(2, 3, "blind")
print(f"   In a blind round (chance at most s = {float(s)}) a batch of hold(3; 2, 3) halts with chance at least {float(hb):.4f}:")
print(f"   the round's work waits for the next round or goes to the fallback. Expected share of a round's honest work")
for adversary in (False, True):
    h = halt(2, 3, "pushed" if adversary else "honest")
    ref = refusal(3, adversary)
    ordinary = (1 - ref) * (1 - h)
    blind = (1 - ref) * (1 - hb)
    tot = (1 - s) * ordinary + s * blind
    print(f"   delivered in its round, hold(3; 2, 3), j = 1, {'adversarial seats' if adversary else 'honest seats only'}:"
          f" {float(tot):.4f}  (plain(4): {float(1 - refusal(4, adversary)):.4f}, plain(3): {float(1 - refusal(3, adversary)):.4f})")

print("\n== 3. Retries. A request of a halted batch drawn again within the same state of the common cause, up to j draws")
print("   takes effect with chance pass^k (1 - halt^j) in that state: G_P becomes G^(j) = max_theta of that, at most j G_P and")
print("   at most 1; as j grows it tends to 1 (theta = 1) and the bound returns to s + (1 - s) rho^k, the bound with no hold.")
q0 = float(gamma * s * m * D)


def t_to(target, q):
    return math.ceil(math.log(1 - target) / math.log(1 - q))


for k, kP, P in ((3, 2, 3), (2, 2, 3)):
    print(f"   hold({k}; kP = {kP}, P = {P}):   plain({k}) = {float(escape_plain(k)):.6f}, plain({k + 1}) = {float(escape_plain(k + 1)):.6f}")
    G1 = None
    for j in (1, 2, 3, 9, 100):
        e, Gp = escape_hold(k, kP, P, j)
        if j == 1:
            G1 = Gp
        blind = float(g_j(F(1), k, kP, P, j))
        q = q0 * Gp
        print(f"     j = {j:>3}: G^(j) = {Gp:.4f} (j G_P = {min(j * G1, 1):.4f}); in a fully blind round {blind:.4f};"
              f" escape bound {e:.6f}; floor q = {q:.2e}, 1% after {t_to(0.01, q):,} rounds")
    # the largest j at which the hold still beats the rivals
    for rival, name in ((float(escape_plain(k + 1)), f"plain({k + 1})"),
                        (float(F(6) / R * escape_plain(k + 1) + (1 - F(6) / R) * escape_plain(k)), f"mixed({k}, 0.54)")):
        # the bound rises with j (1 - halt^j does), so bisect on j
        if escape_hold(k, kP, P, 1, 20000)[0] >= rival:
            jmax = 0
        else:
            lo_j, hi_j = 1, 2
            while escape_hold(k, kP, P, hi_j, 20000)[0] < rival and hi_j < 10**7:
                lo_j, hi_j = hi_j, hi_j * 2
            while hi_j - lo_j > 1:
                mid = (lo_j + hi_j) // 2
                if escape_hold(k, kP, P, mid, 20000)[0] < rival:
                    lo_j = mid
                else:
                    hi_j = mid
            jmax = lo_j
        print(f"     the hold's bound stays below {name} ({rival:.6f}) for j up to {jmax}")
print("   Re-drawn in a later round, where the premise on the next round's state holds again given every history, and")
print("   counted in its party's exposure there, each draw meets the bound of j = 1.")

print("\n== 4. Fallback. If a halted batch is served on a fallback that delivers the share phi of its work's value, the")
print("   hold delivers (1 - refused) ((1 - halt) + halt phi) within the round. Least phi to match plain(4):")
for adversary in (False, True):
    h = halt(2, 3, "pushed" if adversary else "honest")
    r3, r4 = refusal(3, adversary), refusal(4, adversary)
    phi = ((1 - r4) / (1 - r3) - (1 - h)) / h
    print(f"   {'adversarial seats' if adversary else 'honest seats only'}: halt {float(h):.4f}, phi >= {float(phi):.3f}"
          f"{'  (none needed)' if phi <= 0 else ''}")
