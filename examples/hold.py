"""Levers 129, 130, 136, 142: a batch held for its plants (Proposition 7.17), on veil's worked inputs.

Inputs are those of the worked example (Section 7, with its draws example after Proposition 7.2; Section 10's round):
s = 1/100, adversarial share of seats qbar = 6/100, honest authorizers pass a deliberate attempt (miss it) with
chance 1/10, so rho_A = qbar + (1-qbar)/10 = 77/500; gamma = 1/1000, m = 6, n = 100, D = 1, a_t = 9e-5,
records U = 90e-7 + 10e-5. Run: python3 -I hold.py
"""
from fractions import Fraction as F
import math

s, qb, th0 = F(1, 100), F(6, 100), F(1, 10)       # blind chance, adversarial share, honest pass outside blind rounds
rho = qb + (1 - qb) * th0                          # 77/500
gamma, m, n, D = F(1, 1000), 6, 100, F(1)
a_t = F(9, 100000)
U = 90 * F(1, 10**7) + 10 * F(1, 10**5)

def g(theta, k, kP, P):
    """Escape and no halt in a state where honest seats pass with chance theta (adversarial seats pass the attempt
    and refuse every plant): (qb+(1-qb)theta)^k * (1-((1-qb)theta)^kP)^P."""
    return (qb + (1 - qb) * theta) ** k * (1 - ((1 - qb) * theta) ** kP) ** P

def G(k, kP, P, grid=None):
    """sup of g over grey and blind states, theta in [th0, 1]. log g is concave in theta (its derivative is a
    decreasing term minus an increasing one), so a ternary search finds the maximum; the endpoints are checked."""
    a, b = float(qb), float(th0)
    f = lambda th: (a + (1 - a) * th) ** k * (1 - ((1 - a) * th) ** kP) ** P
    lo, hi = b, 1.0
    for _ in range(200):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(m1) < f(m2):
            lo = m1
        else:
            hi = m2
    cands = [(f(b), b), (f(1.0), 1.0), (f((lo + hi) / 2), (lo + hi) / 2)]
    return max(cands)

def escape_plain(k):
    return s + (1 - s) * rho ** k

def escape_two_point(k, kP, P):
    """Two-point law theta in {th0, 1}: exact under the premises."""
    return s * g(F(1), k, kP, P) + (1 - s) * g(th0, k, kP, P)

def escape_grey(k, kP, P):
    """Any law with P(theta > th0) <= s: s * G_P + (1-s) * rho^k (hold factor dropped in ordinary states)."""
    Gp, _ = G(k, kP, P)
    return float(s) * Gp + (1 - float(s)) * float(rho) ** k

def false_halt(kP, P, adversary_pushes):
    per = rho ** kP if adversary_pushes else ((1 - qb) * th0) ** kP
    return 1 - (1 - per) ** P

def cap(iota):
    c = gamma * F(iota) if isinstance(iota, F) else float(gamma) * iota
    return float(a_t) / (float(c) * m + float(U))

print("== 1. Escape chance at the worked inputs (Proposition 7.1 form, independent draws)")
for k in (2, 3, 4):
    print(f"  k = {k}: without a hold s + (1-s) rho^k = {float(escape_plain(k)):.6f}")
print()
rows = []
for k in (2, 3):
    for kP in (1, 2, 3):
        for P in (1, 3, 10, 30):
            e2 = float(escape_two_point(k, kP, P))
            eg = escape_grey(k, kP, P)
            Gp, arg = G(k, kP, P)
            fh0 = float(false_halt(kP, P, False))
            fh1 = float(false_halt(kP, P, True))
            rows.append((k, kP, P, e2, eg, Gp, arg, fh0, fh1))
print("  k  kP   P   two-point   any law(s*G+..)   G_P     argmax   false halts (honest / adversary pushes)")
for r in rows:
    print(f"  {r[0]}  {r[1]}  {r[2]:>3}   {r[3]:.6f}    {r[4]:.6f}        {r[5]:.5f}  {r[6]:.3f}    {r[7]:.4f} / {r[8]:.4f}")

print("\n== 2. The blind-round floor s becomes s*G_P (any state law), s*(1-(1-qb)^kP)^P (fully blind rounds only)")
for k, kP in ((2, 2), (3, 3), (3, 2)):
    for P in (3, 10, 30, 100):
        Gp, _ = G(k, kP, P)
        full = float((1 - (1 - qb) ** kP) ** P)
        print(f"  k = {k}, kP = {kP}, P = {P:>3}: G_P = {Gp:.5f}  floor s*G_P = {float(s)*Gp:.3e}"
              f"   fully blind only: s*{full:.3e} = {float(s)*full:.3e}")

print("\n== 3. Matched rival (lever 136): the same seat reviews spent on one more authorizer per request")
R = F(100, 9)                                   # requests per batch: 100 a round in 9 batches (Section 7, "Configurations re-drawn by batch")
for k in (2, 3):
    for kP, P in sorted({(2, 3), (k, 3)}):
        hold = escape_grey(k, kP, P)
        extra = float(P * kP / R)                   # seat reviews per request the plants add
        print(f"  k = {k}, hold P = {P} plants of kP = {kP} seats: escape (any law) {hold:.6f}, extra reviews/request {extra:.3f};"
              f"  rival k = {k+1} without hold: {float(escape_plain(k+1)):.6f}, extra reviews/request 1")

print("\n== 4. The round's common cap theta* = a_t/(c m + U), c = gamma*iota (Section 10, after Proposition 10.1)")
print(f"  no hold: k = 2 cap {cap(escape_plain(2)):.4f} (paper 0.290); k = 3 cap {cap(escape_plain(3)):.4f}")
for k in (2, 3):
    for kP, P in ((2, 3), (2, 10), (k, 3)):
        e = escape_grey(k, kP, P)
        print(f"  hold k = {k}, kP = {kP}, P = {P}: iota {e:.6f}, cap {cap(e):.4f}")

print("\n== 5. Floor of Proposition 10.8, q = gamma*s*m*D, and the time it buys (examples/horizon.py form)")
def t_to(target, q):
    return math.ceil(math.log(1 - target) / math.log(1 - q))
q0 = float(gamma * s * m * D)
print(f"  no hold: q = {q0:.3e}: 1% at {t_to(0.01, q0):,}, 10% at {t_to(0.1, q0):,}, 50% at {t_to(0.5, q0):,} rounds")
for k, kP, P in ((2, 2, 3), (3, 2, 3), (3, 2, 10), (3, 2, 30)):
    Gp, _ = G(k, kP, P)
    q = q0 * Gp
    print(f"  hold (k={k}, kP={kP}, P={P}): G_P = {Gp:.4f}, q = {q:.3e}: 1% at {t_to(0.01, q):,},"
          f" 10% at {t_to(0.1, q):,}, 50% at {t_to(0.5, q):,} rounds")

print("\n== 6. How far plants can push the floor within a budget of false halts (honest seats only, k = 3)")
print("  P is the most plants per batch whose false halts stay within h; G_P the floor factor at that P.")
for h in (0.05, 0.10):
    for kP in (2, 3, 4, 5):
        per = float(((1 - qb) * th0) ** kP)
        P = int(math.floor(math.log(1 - h) / math.log(1 - per)))
        if P < 1:
            continue
        Gp, arg = G(3, kP, P)
        push = 1 - (1 - float(rho) ** kP) ** P
        print(f"  h = {h:.2f}, kP = {kP}: P = {P:>6}, G_P = {Gp:.3e} (argmax theta {arg:.3f}), floor s*G_P = {float(s)*Gp:.2e},"
              f" escape (any law) {float(s)*Gp + (1-float(s))*float(rho)**3:.6f}; halts if the adversary's seats pass plants {push:.3f};"
              f" floor q = {q0*Gp:.3e}, worst case 1% at {t_to(0.01, q0*Gp):,} rounds")
print(f"  limit as kP and P grow (false halts held at h): grey and blind rounds no worse than ordinary ones, escape -> rho^3 = {float(rho)**3:.6f}")

print("\n== 7. What evidence certifies: the top moment counts plants (Proposition 7.17(c))")
for ds in (F(1, 6000), F(1, 8000)):
    for N in (100, 900):
        base = 1 - float(ds) ** (1 / N)
        print(f"  delta_s = {ds}, N = {N} independent draws, none passed: s-type bound {base:.5f};"
              + "  with P+1 plants a batch: " + ", ".join(f"P={P}: {base/(P+1):.2e}" for P in (3, 10, 30)))
