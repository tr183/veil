"""Levers 105, 115 (and pool sculpting): holds and exclusions that shrink the eligible pool.
Run: python3 -I pool.py

Inputs are the paper's (Section 7's worked example and its draws example; Section 10's round; Section 9.4,
"The hold at referral"):
n = 100 parties, one seat each in the base example, the adversary holds A = 6 seats; s = 1/100, d = 9/10 (honest miss
1/10), f = 1/100 (honest wrongful refusal), gamma = 1/1000, k = 2 authorizers, allotment a = 9e-5, records 90 at 1e-7
and 10 at 1e-5. Adversarial seats veto every honest request they sit on; every refusal is referred (pi_H = 1) or
referral reads evidence (pi_H = 1/100); a trial lasts 5 rounds; an honest party files one request a round.

Question: if a party held at referral loses its seats in the pools while held, framing shrinks the honest part of the
pool, and the adversary's share per draw rises from A/N' to A/(N' - h), with h the honest seats held. Since a larger
share means more vetoes and so more holds, iterate to the fixed point. Compare with the rule that a hold leaves a
party's seats in the pools (the share stays A/N')."""
from fractions import Fraction as F

s, d, f, g = 0.01, 0.9, 0.01, 0.001
a = 9e-5
U = 90 * 1e-7 + 10 * 1e-5
n, m = 100, 6
trial = 5


def iota(q, k):
    rho = q + (1 - q) * (1 - d)
    return s + (1 - s) * rho ** k


def cap(q, k):
    c = g * iota(q, k)
    return a / (c * m + U)


def held_share(q, k, piH, form="renewal"):
    """Share of rounds an honest party is held. 'paper': 1 - (1 - r)^d (0.51), a form that lets
    a held party be referred again while held (kept for comparison; Section 9.4 uses 'renewal'). 'renewal': a held
    party files nothing, so it alternates between free spells of mean 1/r rounds and holds of d rounds:
    d r / (1 + d r) (0.40, the figure of Section 9.4, "The hold at referral")."""
    fA = q + (1 - q) * f                  # an adversarial seat refuses every honest request
    psi = 1 - (1 - fA) ** k               # an honest request refused
    r = psi * piH                         # referred in a free round
    if form == "paper":
        return 1 - (1 - r) ** trial
    return trial * r / (1 + trial * r)


def least_k(q, target=0.015):
    for k in range(1, 60):
        if iota(q, k) <= target:
            return k
    return None


def fixed_point(A, H, seats_per_unit, k, piH, form="renewal", iters=2000):
    """Honest units hold H seats in all; a held unit's seats leave the pool while it is held."""
    q = A / (A + H)
    for _ in range(iters):
        h = held_share(q, k, piH, form)
        q_new = A / (A + H * (1 - h))
        if abs(q_new - q) < 1e-15:
            break
        q = q_new
    return q, held_share(q, k, piH, form)


print("== Base example: one seat per party, A = 6 of 100 (q = 6/100)")
q0 = 6 / 100
print(f"seats kept while held: q = {q0:.4f}, iota(k=2) = {iota(q0, 2):.6f}, cap = {cap(q0, 2):.4f}, "
      f"work = {100 * cap(q0, 2):.2f}, least k for 0.015 = {least_k(q0)}")
for form in ("paper", "renewal"):
    print(f"  held share of a framed honest party ({form} form): every refusal referred "
          f"{held_share(q0, 2, 1, form):.4f}; referral reads evidence {held_share(q0, 2, 0.01, form):.4f}")
for form in ("renewal", "paper"):
    for piH, label in ((1, "every refusal referred"), (0.01, "referral reads evidence")):
        q, h = fixed_point(6, 94, 1, 2, piH, form)
        print(f"seats removed while held ({form}), {label}: fixed point q = {q:.4f}, held share {h:.4f}; "
              f"iota(k=2) = {iota(q, 2):.6f} ({iota(q, 2) / iota(q0, 2):.2f}x); cap = {cap(q, 2):.4f}, "
              f"work = {100 * cap(q, 2):.2f}; least k for 0.015 = {least_k(q)}")
        h1 = held_share(q0, 2, piH, form)
        q1 = 6 / (6 + 94 * (1 - h1))
        print(f"    one pass without feedback: q = {q1:.4f}, iota(k=2) = {iota(q1, 2):.6f}, cap = {cap(q1, 2):.4f}")

print("\n== Caps example: six units of five seats and a room of two, 32 of the 95 seats left after the requester's five")
A, Np = 32, 95
qc = A / Np
kc = least_k(qc)
print(f"seats kept while held: q = {qc:.4f}, least k for 0.015 = {kc}, "
      f"honest action refused by at least one = {1 - (1 - (qc + (1 - qc) * f)) ** kc:.4f}")
for piH, label in ((1, "every refusal referred"), (0.01, "referral reads evidence")):
    q, h = fixed_point(A, Np - A, 5, kc, piH)
    print(f"seats removed while held (renewal), {label}, k = {kc}: fixed point q = {q:.4f}, held share {h:.4f}, "
          f"iota = {iota(q, kc):.4f} against target 0.015; least k for 0.015 = {least_k(q)}")

print("\n== Exact share per draw after h honest seats are held (Proposition 7.3's q_k = A/(N' - h - k + 1))")
for h in (0, 10, 30, 47, 60):
    qk = F(6, 100 - h - 2 + 1)
    print(f"  A = 6, N' = 100, k = 2, h = {h:>2}: q_k = {qk} = {float(qk):.4f}")
