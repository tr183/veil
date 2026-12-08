"""Holds, freezes and the quorums of Section 12 (Proposition 12.6; the example after Proposition 12.8).
Run: python3 -I quorum_hold.py

A function held by N = 100 seats with a two-thirds quorum Q = 67; a coalition of six units at a cap of 5 and a room
of 2 holds 32 seats. h honest seats cast no vote (held, if a hold removed seats, or frozen, Proposition 7.10).
(a) Quorum fixed in seats: the coalition blocks every entry from N - Q + 1 - h seats; two conflicting entries need
    2Q - N + h coalition seats (each needs Q approvals, honest voters approve at most one, and only N - h - c vote).
(b) Quorum recomputed as two thirds of the N - h seats left: Proposition 12.6 on N - h seats.
Also the authorizer pool of Section 12: 32 adversarial of the 95 seats left after the requester's five, with h
honest seats removed."""
from fractions import Fraction as F
from math import ceil

N, Q, coal = 100, 67, 32
print("coalition", coal, "seats; N =", N, "Q =", Q, "harmful level z =", min(2 * Q - N, N - Q + 1))
for h in (0, 1, 2, 5, 10):
    blk, cnf = N - Q + 1 - h, 2 * Q - N + h
    Np = N - h
    Qp = ceil(F(2 * Np, 3))
    zp = min(2 * Qp - Np, Np - Qp + 1)
    print(f"h = {h:>2} silent honest seats: (a) Q fixed: blocks from {blk} ({'BLOCKS' if coal >= blk else 'no'}), "
          f"two conflicting entries from {cnf} ({'yes' if coal >= cnf else 'no'}); "
          f"(b) Q recomputed = {Qp} of {Np}: conflicting from {2 * Qp - Np}, blocks from {Np - Qp + 1}, z = {zp} "
          f"({'HARMFUL' if coal >= zp else 'below'})")
print("authorizer pool, 32 adversarial of 95:")
for h in (0, 5, 10, 20):
    print(f"  {h:>2} honest seats removed: q = 32/{95 - h} = {32 / (95 - h):.4f}")
