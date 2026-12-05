"""Requalification on a calendar (levers 1 and 11). Run: python3 -I requalify.py

A configuration changes under the bounded, logged rule of Section 13; a rise in its hazard may come with no change the
measure of change sees (mimicry in time, Section 11). If each qualification of the whole system, held every T_q rounds
whatever has changed, finds such a rise with chance at least d_q given the past, the rise stays unseen beyond j
qualifications with chance at most (1 - d_q)^j, so beyond j*T_q rounds after it began plus at most T_q. The least j with
(1 - d_q)^j <= z is ceil(ln(1/z)/(-ln(1 - d_q))) (the arithmetic of Veil.lock_iff, Proposition 9.7).
A trigger computed from the changes the party makes is one the party controls: a rise that comes with no counted change
never reaches it, and then the chance of a check is 0 however long the rise lasts.
"""
import math

for dq in (0.5, 0.2):
    for z in (1 / 20, 1 / 100):
        j = math.ceil(math.log(1 / z) / -math.log(1 - dq))
        for Tq in (10, 50):
            print(f"d_q = {dq}, z = {z:.3f}: {j} qualifications; with T_q = {Tq}, unseen beyond {j * Tq} rounds "
                  f"(+ up to {Tq} before the first) with chance <= {(1 - dq) ** j:.4f}")
print()
dq, Tq = 0.5, 50
print(f"d_q = 1/2, T_q = 50: unseen beyond 4 qualifications (200 rounds) with chance {(1 - dq) ** 4}")
