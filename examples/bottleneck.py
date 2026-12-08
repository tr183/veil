"""Worked numbers for Sections 12 and 13 (building the bottleneck; attacks through the defenses).

Every number quoted in those sections comes from this script's output. Run with python3 -I; no third-party packages.
"""
from fractions import Fraction as F
from math import comb, log, ceil, floor


def z(Q, N):
    """Harmful level of a quorum Q among N seats: min(2Q - N, N - Q + 1), natural subtraction."""
    return min(max(2 * Q - N, 0), N - Q + 1)


print("== Quorums (Proposition 12.6) ==")
N = 100
best = max(range(N + 1), key=lambda Q: (z(Q, N), -Q))
print(f"N = {N}: best quorum Q = {best}, harmful level z = {z(best, N)}; z(67) = {z(67, N)}, z(51) = {z(51, N)}")
for f in (1, 2, 3, 33):
    n = 3 * f + 1
    print(f"f = {f}: N = 3f+1 = {n}, Q = N - f = {n - f}, z = {z(n - f, n)}; N = 3f gives best z = "
          f"{max(z(Q, 3 * f) for Q in range(3 * f + 1))}")
for N_, Q_ in ((100, 51), (100, 67), (100, 75), (100, 90)):
    print(f"N = {N_}, Q = {Q_}: conflicting entries need {max(2 * Q_ - N_, 0)}, blocking needs {N_ - Q_ + 1}")

print("\n== Seats under several counts; the jurisdiction condition (Proposition 12.8) ==")
zN, R, cap, m_fronts = 34, 2, 5, 6
print(f"check of the cap: {m_fronts} units at cap {cap} plus room {R} = {m_fronts * cap + R} < {zN}: "
      f"{m_fronts * cap + R < zN}; with cap 6: {m_fronts * 6 + R}")
for mS in (1, 2, 3):
    cS = (zN - 1 - R) // mS
    units = ceil((N - R) / cS)
    print(f"{mS} state(s) together, no fronts: each jurisdiction hosts at most {cS} seats; "
          f"at least {units} jurisdictions host seats")
cS_fronts = (zN - 1 - R - m_fronts * cap)
print(f"one state that also fields {m_fronts} fronts at cap {cap} abroad: at most {cS_fronts} seat(s) per jurisdiction")
print(f"Pilz et al. (2025): US about 75%, China about 15% of the performance in their dataset; "
      f"a share of 75% hosts 75 seats of 100, against at most {(zN - 1 - R)} allowed")

print("\n== Catch-up of an outsider (Proposition 12.10) ==")
for phi, zeta in ((0.05, 0.3), (0.01, 0.3), (0.05, 0.1), (0.2, 0.3), (0.05, 1.0)):
    tc = log((1 - phi) / phi) / log(1 + zeta)
    t = ceil(tc)
    print(f"share {phi}, edge {zeta}: crossing time {tc:.2f}, first whole generation {t}; "
          f"check: phi(1+zeta)^{t - 1} = {phi * (1 + zeta) ** (t - 1):.4f}, ^{t} = {phi * (1 + zeta) ** t:.4f} "
          f"against 1 - phi = {1 - phi}")

print("\n== Lock window (Proposition 9.7) ==")
for lam, pL in ((0.02, 0.95), (0.09, 0.95), (0.05, 0.95), (0.02, 0.99), (0.1, 0.95)):
    zt = 1 - pL
    H = ceil(log(1 / zt) / (-log(1 - lam)))
    Hs = ceil(log(1 / zt) / lam)
    print(f"lambda {lam}, reach {pL}: least window {H} (check {(1 - lam) ** H:.5f} <= {zt:.2f}, "
          f"{(1 - lam) ** (H - 1):.5f} at {H - 1}); simple bound {Hs}")
w, la, lb = 0.25, 0.3, 0.02
first = w * la + (1 - w) * lb
H32 = ceil(log(1 / 0.05) / (-log(1 - first)))
left = lambda H: w * (1 - la) ** H + (1 - w) * (1 - lb) ** H
Hmix = next(H for H in range(1, 10000) if left(H) <= 0.05)
print(f"mixture w = {w}, rates {la} and {lb}: first round surfaces {first:.3f}; the window set at that rate is {H32}, "
      f"after which {left(H32):.3f} are still unsurfaced; the least window that meets 5% is {Hmix}")
for p0, lam in ((0.1, 0.02),):
    for H in (20, 50, 149):
        print(f"caught while locked, p0 = {p0}, lambda = {lam}, H = {H}: at least {p0 + (1 - p0) * (1 - (1 - lam) ** H):.3f}")

print("\n== Review under a flood (Proposition 13.1) ==")
bh, rh, mq, q0, q1, Om, T = 20, 10, 6, 5, 1, 20, 1
Y0, Y1 = bh + mq * q0, rh + mq * q1
print(f"Y0 = {Y0}, Y1 = {Y1}, Omega = {Om}, T = {T}: backlog at most {Y0 + Y1 * T}, wait at most {T + Y0 / Om}")
# Check on random arrival patterns that meet the burst-and-rate bound (a token bucket), against the slowest service
# the premise allows: nothing in the first T rounds of each busy period, Omega a round after that.
import random
random.seed(7)
worst_q, worst_bound_gap = 0.0, float("inf")
for trial in range(3000):
    Q, tokens, busy = 0.0, float(Y0), 0
    for t in range(300):
        if t > 0:
            tokens = min(float(Y0), tokens + Y1)
        a = random.choice([0.0, tokens, random.random() * tokens])
        tokens -= a
        Q += a                       # arrivals of round t
        worst_q = max(worst_q, Q)
        if Q > 0:
            served = Om if busy >= T else 0
            busy += 1
            Q = max(0.0, Q - served)
        if Q == 0:
            busy = 0
print(f"simulated peak backlog against the slowest allowed service: {worst_q:.1f} (bound {Y0 + Y1 * T})")

print("\n== Planted cases for judges (Proposition 13.8) ==")
for g, L, r, e in ((1, 100, 0, 0), (1, 100, F(1, 2), 0), (1, 100, 0, 10)):
    thr = F(g + e) / (F(g + e) + (1 - F(r)) * (L - e))
    print(f"g = {g}, L = {L}, r = {r}, e = {e}: plants must exceed {thr} = {float(thr):.4f}")

print("\n== Inputs to a successor (Proposition 13.10) ==")
eps2, n1, ds, M = 0.01, 100, 0.99, 10 ** 8
print(f"share bound: m q + psi <= {eps2 * n1 / ((1 - ds) * M):.3g} of the {M:.0e} input units "
      f"(i.e. at most {eps2 * n1 / (1 - ds):.0f} units from the coalition and newcomers together)")

print("\n== Outcomes that need several roles (Proposition 13.14) ==")
for S, Nn, k in ((32, 100, 4), (6, 20, 4), (6, 20, 3)):
    exact = F(comb(S, k), comb(Nn, k))
    print(f"S = {S} of N = {Nn}, k = {k}: C(S,k)/C(N,k) = {float(exact):.4f}, (S/N)^k = {(S / Nn) ** k:.4f}")

print("\n== Gambles near the end, and the floor (Propositions 9.8 and 9.9) ==")
pw, G, pc, Ah, Af = F(3, 10), 10, F(1, 5), 0, 0
Psi = pw * G + (1 - pw - pc) * Af - Ah
print(f"Psi = {Psi}; region: what it can lose below {Psi / pc}")
b, v = 5, 1
print(f"deposit {b}, later service worth {v} a round: the last {ceil((Psi / pc - b) / v)} rounds")
for x0 in (0, 2, 6):
    print(f"exit paying {x0}: floor {pw * (G - x0) / pc - x0}")
Yh, ch, ph = 10, 2, F(1, 2)
print(f"exit may pay at most Y_h - c_h/p_h = {Yh - ch / ph}")
