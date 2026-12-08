"""Veil.Guarantee.guarantee_with_removal and Proposition 7.20: the guarantee with removal (Section 10) when the
bounds hold only while the certificate holds, its eta/(eta+kappa) form, and a deposit shared by two identities.

Run: python3 -I guarantee_stopped.py        (standard library only; exact fractions; fixed seed)

The model is the package's (Veil.Ledger, Veil.Removal): a process on a finite alphabet, histories newest first,
harmWithin and failWithin as defined there (the first harm, the first failure of G, end the count).

1. The released theorem's premises ask the ratio and the lives bound at EVERY reachable history. An instance in which
   they hold while the certificate has held, and fail after it has failed, is outside the theorem.
2. The stopped statement (GuaranteeStopped_Statements.lean, `guarantee_with_removal_stopped`): premises only at
   histories where the certificate has held throughout (`certHeld`), the lives bound also through the round in which
   it fails. Checked on random processes by exhaustive enumeration.
3. Control: with the lives bound asked only where the certificate has held, the conclusion fails.
4. The form eta/(eta+kappa) (`guarantee_one_identity_per_deposit`): one race per deposit, a union over deposits, the
   ledger for the rest, the certificate's failure charged once. Checked on random processes.
5. A deposit that backs two identities at once: each attempt meets the premise of Proposition 7.19, the adversary can
   forfeit one deposit, and it harms with chance 51/100 > eta/kappa = 3/7 > eta/(eta+kappa) = 3/10.
"""
from fractions import Fraction as F
import itertools
import random

random.seed(20261204)
OK = True


def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print(f"  [{'PASS' if cond else 'FAIL'}] {name}")


class Proc:
    """A process on alphabet range(A); law[h] is a tuple of A fractions summing to 1; h is a tuple, newest first."""

    def __init__(self, A, T, law):
        self.A, self.T, self.law = A, T, law

    def reach(self):
        """All reachable histories of length <= T, with their probabilities."""
        out = {(): F(1)}
        frontier = [()]
        for _ in range(self.T):
            nxt = []
            for h in frontier:
                for x in range(self.A):
                    p = self.law[h][x]
                    if p > 0:
                        out[(x,) + h] = out[h] * p
                        nxt.append((x,) + h)
            frontier = nxt
        return out


def random_proc(A, T):
    law = {}
    for n in range(T + 1):
        for h in itertools.product(range(A), repeat=n):
            w = [F(random.choice([0, 1, 1, 2, 3])) for _ in range(A)]
            if sum(w) == 0:
                w[0] = F(1)
            tot = sum(w)
            law[h] = tuple(x / tot for x in w)
    return Proc(A, T, law)


def harm_within(P, harm, n, h):
    if n == 0:
        return F(0)
    return sum(P.law[h][x] * (F(1) if harm(h, x) else harm_within(P, harm, n - 1, (x,) + h)) for x in range(P.A))


def fail_within(P, G, n, h):
    if n == 0:
        return F(0)
    return sum(P.law[h][x] * (fail_within(P, G, n - 1, (x,) + h) if G((x,) + h) else F(1)) for x in range(P.A))


def cert_held(G, h):
    """G holds at h and at every earlier history (every suffix of h, the empty history included)."""
    return all(G(h[i:]) for i in range(len(h) + 1))


def catches_along(nc, h):
    return sum(nc(h[i + 1:], h[i]) for i in range(len(h)))


def expect(P, h, f):
    return sum(P.law[h][x] * f(h, x) for x in range(P.A))


# ---------------------------------------------------------------------------------------------------------------
print("== 1. An instance outside the released theorem: the ratio holds only while the certificate holds")
# Two rounds, outcomes 0 (quiet), 1 (catch), 2 (harm of the removal-backed class), 3 (certificate fails, quiet).
law1 = {(): (F(6, 10), F(2, 10), F(1, 10), F(1, 10))}
for x in range(4):
    law1[(x,)] = (F(6, 10), F(2, 10), F(1, 10), F(1, 10)) if x != 3 else (F(1, 2), F(0), F(1, 2), F(0))
for h in itertools.product(range(4), repeat=2):
    law1[h] = (F(1), F(0), F(0), F(0))
P1 = Proc(4, 2, law1)
G1 = lambda h: 3 not in h
harm1 = lambda h, x: x == 2
nh1 = lambda h, x: F(1) if x == 2 else F(0)
nc1 = lambda h, x: F(1) if x == 1 else F(0)
eta, kappa = F(1, 10), F(2, 10)
for h in [(), (0,), (3,)]:
    lhs, rhs = kappa * expect(P1, h, nh1), eta * expect(P1, h, nc1)
    print(f"  history {h}: certificate {'holds' if cert_held(G1, h) else 'has failed'};"
          f" kappa E[harms] = {lhs}, eta E[catches] = {rhs}: ratio premise {'holds' if lhs <= rhs else 'FAILS'}")
check("the ratio premise holds at every history where the certificate has held", all(
    kappa * expect(P1, h, nh1) <= eta * expect(P1, h, nc1) for h in P1.reach() if len(h) < 2 and cert_held(G1, h)))
check("it fails after the certificate has failed, so `hratio` of the released theorem does not hold",
      kappa * expect(P1, (3,), nh1) > eta * expect(P1, (3,), nc1))
lhs = harm_within(P1, harm1, 2, ())
fw = fail_within(P1, G1, 2, ())
M0 = max(catches_along(nc1, h) for h in P1.reach() if cert_held(G1, h[1:]) or len(h) == 0)
print(f"  chance of a harm within 2 rounds: {lhs} = {float(lhs):.4f}; chance the certificate fails: {fw};"
      f" lives (most catches through the failing round): {M0}; bound fail + lives * eta/kappa = {fw + M0 * eta / kappa}")
check("the stopped statement's conclusion holds here", lhs <= fw + M0 * eta / kappa)

# ---------------------------------------------------------------------------------------------------------------
print("\n== 2. The stopped statement on random processes")
n_inst = n_used = 0
slack_min = None
for trial in range(3000):
    A = random.choice([2, 3])
    T = random.choice([1, 2, 3])
    P = random_proc(A, T)
    hs = [h for n in range(T + 1) for h in itertools.product(range(A), repeat=n)]
    Gt = {h: (len(h) == 0 or random.random() < 0.75) for h in hs}
    G = lambda h: Gt[h]
    pairs = [(h, x) for h in hs if len(h) < T for x in range(A)]
    h1 = {k: random.random() < 0.25 for k in pairs}
    h2 = {k: random.random() < 0.25 for k in pairs}
    nhv = {k: (F(random.choice([1, 2])) if h1[k] else F(random.choice([0, 0, 1]))) for k in pairs}
    ncv = {k: F(random.choice([0, 1, 1, 2])) for k in pairs}
    harm_1 = lambda h, x: h1[(h, x)]
    harm_2 = lambda h, x: h2[(h, x)]
    nh = lambda h, x: nhv[(h, x)]
    nc = lambda h, x: ncv[(h, x)]
    R = P.reach()
    held = [h for h in R if cert_held(G, h)]
    # allotments: exactly the next round's chance of a harm of the second kind; the allowance: the most spent on a path
    a = {h: expect(P, h, lambda hh, x: F(1) if harm_2(hh, x) else F(0)) for h in hs if len(h) < T}
    spent = lambda h: sum(a[h[i + 1:]] for i in range(len(h)))
    L0 = max(spent(h) + a[h] for h in held if len(h) < T)
    # rates: kappa_t = 1, eta_t the largest ratio E[harms]/E[catches] at held histories of length t
    eta_t, feasible = [], True
    for t in range(T):
        best = F(0)
        for h in held:
            if len(h) != t:
                continue
            eh, ec = expect(P, h, nh), expect(P, h, nc)
            if eh > 0 and ec == 0:
                feasible = False
            elif ec > 0:
                best = max(best, eh / ec)
        eta_t.append(best)
    n_inst += 1
    if not feasible:
        continue
    rho = max(eta_t) if eta_t else F(0)
    lam = [F(random.choice([0, 0, 1])) for _ in range(T + 1)]
    need = [catches_along(nc, h) - sum(lam[:len(h)]) for h in R if len(h) >= 1 and cert_held(G, h[1:])]
    M0 = max([F(0)] + need)
    both = lambda h, x: harm_1(h, x) or harm_2(h, x)
    lhs = harm_within(P, both, T, ())
    rhs = fail_within(P, G, T, ()) + (M0 + sum(lam[:T])) * rho + L0
    n_used += 1
    if lhs > rhs:
        OK = False
        print("  COUNTEREXAMPLE", A, T)
    slack_min = rhs - lhs if slack_min is None else min(slack_min, rhs - lhs)
check(f"harm <= fail + (M0 + sum lam) rho + L0 on {n_used} of {n_inst} random instances (the rest had no finite rate);"
      f" least slack {slack_min}", OK and n_used > 1000)

# ---------------------------------------------------------------------------------------------------------------
print("\n== 3. Control: the lives bound asked only where the certificate has held")
# One round. Outcome 0: a harm of the removal-backed class (chance 1/2). Outcome 1: the certificate fails and 1000
# catches are counted (chance 1/1000). Outcome 2: quiet.
P3 = Proc(3, 1, {(): (F(1, 2), F(1, 1000), F(499, 1000))})
G3 = lambda h: 1 not in h
nh3 = lambda h, x: F(1) if x == 0 else F(0)
nc3 = lambda h, x: F(1000) if x == 1 else F(0)
eh, ec = expect(P3, (), nh3), expect(P3, (), nc3)
rho3 = eh / ec
lives_on_held = max(catches_along(nc3, h) for h in P3.reach() if cert_held(G3, h))
lives_through = max(catches_along(nc3, h) for h in P3.reach())
lhs = harm_within(P3, lambda h, x: x == 0, 1, ())
fw = fail_within(P3, G3, 1, ())
print(f"  E[harms] = {eh}, E[catches] = {ec}, so eta/kappa = {rho3}; catches on histories where the certificate held: {lives_on_held};"
      f" through the failing round: {lives_through}")
print(f"  chance of a harm {lhs}; fail + lives_on_held * rho = {fw + lives_on_held * rho3}; fail + lives_through * rho = {fw + lives_through * rho3}")
check("with lives counted only where the certificate held the bound fails: 1/2 > 1/1000", lhs > fw + lives_on_held * rho3)
check("with lives counted through the failing round it holds", lhs <= fw + lives_through * rho3)

# ---------------------------------------------------------------------------------------------------------------
print("\n== 4. The form eta/(eta+kappa): one race for each deposit, on random processes")


def forfeited(caught, h):
    return any(caught(h[i + 1:], h[i]) for i in range(len(h)))


n_inst = n_used = 0
slack_min = None
for trial in range(3000):
    A = random.choice([2, 3])
    T = random.choice([1, 2, 3])
    C = random.choice([1, 2, 3])                    # deposits (chains)
    P = random_proc(A, T)
    hs = [h for n in range(T + 1) for h in itertools.product(range(A), repeat=n)]
    Gt = {h: (len(h) == 0 or random.random() < 0.8) for h in hs}
    G = lambda h: Gt[h]
    pairs = [(h, x) for h in hs if len(h) < T for x in range(A)]
    hc = {(c, k): random.random() < 0.25 for c in range(C) for k in pairs}
    cc = {(c, k): random.random() < 0.5 for c in range(C) for k in pairs}
    h2 = {k: random.random() < 0.2 for k in pairs}
    R = P.reach()
    held = [h for h in R if cert_held(G, h)]
    harm_c = [(lambda h, x, c=c: hc[(c, (h, x))]) for c in range(C)]
    caught_c = [(lambda h, x, c=c: cc[(c, (h, x))]) for c in range(C)]
    harm_2 = lambda h, x: h2[(h, x)]
    a = {h: expect(P, h, lambda hh, x: F(1) if harm_2(hh, x) else F(0)) for h in hs if len(h) < T}
    spent = lambda h: sum(a[h[i + 1:]] for i in range(len(h)))
    L0 = max(spent(h) + a[h] for h in held if len(h) < T)
    # eta_t with kappa_t = 1: the largest H/C over held histories of length t and deposits not yet forfeited
    eta_t, feasible = [], True
    for t in range(T):
        best = F(0)
        for h in held:
            if len(h) != t:
                continue
            for c in range(C):
                if forfeited(caught_c[c], h):
                    continue
                H = expect(P, h, lambda hh, x: F(1) if harm_c[c](hh, x) else F(0))
                Cc = expect(P, h, lambda hh, x: F(1) if (not harm_c[c](hh, x)) and caught_c[c](hh, x) else F(0))
                if H > 0 and Cc == 0:
                    feasible = False
                elif Cc > 0:
                    best = max(best, H / Cc)
        eta_t.append(best)
    n_inst += 1
    if not feasible:
        continue
    rho = max(e / (e + 1) for e in eta_t) if eta_t else F(0)
    alive_harm = lambda h, x: any((not forfeited(caught_c[c], h)) and harm_c[c](h, x) for c in range(C))
    both = lambda h, x: alive_harm(h, x) or harm_2(h, x)
    lhs = harm_within(P, both, T, ())
    rhs = fail_within(P, G, T, ()) + C * rho + L0
    n_used += 1
    if lhs > rhs:
        OK = False
        print("  COUNTEREXAMPLE", A, T, C)
    slack_min = rhs - lhs if slack_min is None else min(slack_min, rhs - lhs)
check(f"harm <= fail + (deposits) rho + L0 with rho = max eta_t/(eta_t + kappa_t), on {n_used} of {n_inst} random instances;"
      f" least slack {slack_min}", OK and n_used > 1000)
# tightness: one deposit, constant chances, a long horizon
eta, kappa = F(3, 100), F(7, 10)
val = F(0)
alive = F(1)
for t in range(60):
    val += alive * eta
    alive *= (1 - eta - kappa)
print(f"  one deposit, each attempt harms with chance {eta} and is caught with chance {kappa}: harm within 60 attempts"
      f" {float(val):.10f}; eta/(eta+kappa) = {float(eta / (eta + kappa)):.10f}; eta/kappa = {float(eta / kappa):.10f}")
check("the race bound is approached and eta/kappa is not", eta / (eta + kappa) - val < F(1, 10**9) and eta / kappa > val)

# ---------------------------------------------------------------------------------------------------------------
print("\n== 5. One deposit backing two identities at once")
eta, kappa = F(3, 10), F(7, 10)
# one round; each identity's attempt harms with chance eta and otherwise ends in a finding; the two are independent
outcomes = {}
for o1 in ("harm", "caught"):
    for o2 in ("harm", "caught"):
        outcomes[(o1, o2)] = (eta if o1 == "harm" else kappa) * (eta if o2 == "harm" else kappa)
assert sum(outcomes.values()) == 1
H1 = sum(p for (o1, o2), p in outcomes.items() if o1 == "harm")
C1 = sum(p for (o1, o2), p in outcomes.items() if o1 == "caught")
harm = sum(p for (o1, o2), p in outcomes.items() if "harm" in (o1, o2))
removals = sum(p * [o1, o2].count("caught") for (o1, o2), p in outcomes.items())
forfeits = sum(p for (o1, o2), p in outcomes.items() if "caught" in (o1, o2))
harms = sum(p * [o1, o2].count("harm") for (o1, o2), p in outcomes.items())
print(f"  each attempt: H = {H1}, C = {C1}, kappa H = {kappa * H1} <= eta C = {eta * C1} (the premise of Proposition 7.19)")
print(f"  deposits the adversary can forfeit: 1; expected harms {harms}, expected removals {removals}, expected forfeits {forfeits}")
print(f"  chance of a harm: {harm} = {float(harm)};  M eta/kappa = {eta / kappa} = {float(eta / kappa):.4f};"
      f"  M eta/(eta+kappa) = {eta / (eta + kappa)}")
check("each attempt meets the race premise", kappa * H1 <= eta * C1)
check("the chance of a harm exceeds M eta/kappa with M = 1 deposit", harm > eta / kappa)
check("counting lives as removals (2) restores it: 2 eta/kappa", harm <= 2 * eta / kappa)
check("the round's ratio with forfeits as catches is 0.6/0.91, above eta/kappa", harms / forfeits > eta / kappa)

print("\nALL PASS" if OK else "\nFAILURES")
