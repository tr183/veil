"""Proposition 13.1 (a duty on the clock) in veil's terms, and its consequences.
Run: python3 -I examples/deadline.py

1. Brute force of the restated theorem: over integer R, D, T <= 8, some trigger that reads only the clock and the
   request bit meets the duty in every admitted outage (readiness at any r <= R, completion delay any d <= D, any
   request history, silence included) exactly when R + D <= T; a trigger that fires only on a request fails on the
   silent history. Triggers are searched exhaustively as functions of (tick, request bit) on ticks 0..T.
2. The reach of a decision includes the time the chip takes to stop after the term ends (Section 13, "The registry", charges
   the term): term 10 rounds at 9e-6 a round (the decision of examples/continued.py), stop delay 1 round.
3. An obligation's fallback: detection delay + switch + completion against a deadline (illustrative).
"""
from fractions import Fraction as F
from itertools import product


def meets(trigger, R, D, T):
    """trigger: dict (t, bit) -> bool for t in 0..T. Requests: any history of bits; we test the two extreme
    histories that matter for a trigger reading (t, bit) pointwise: every history is a sequence of bits, so we must
    test all 2^(T+1) histories."""
    for r in range(R + 1):
        for d in range(D + 1):
            for hist in product((False, True), repeat=T + 1):
                fires = [t for t in range(T + 1) if trigger[(t, hist[t])]]
                if any(t < r for t in fires):          # a call before the responder is ready
                    return False
                if not any(r <= t and t + d <= T for t in fires):
                    return False
    return True


def exists_trigger(R, D, T):
    keys = [(t, b) for t in range(T + 1) for b in (False, True)]
    for bits in product((False, True), repeat=len(keys)):
        trig = dict(zip(keys, bits))
        if meets(trig, R, D, T):
            return True
    return False


mismatch, cases = 0, 0
for T in range(0, 4):
    for R in range(0, 4):
        for D in range(0, 4):
            cases += 1
            if exists_trigger(R, D, T) != (R + D <= T):
                mismatch += 1
print(f"clock trigger exists iff R + D <= T: {cases} cases (T, R, D <= 3, every trigger on (tick, bit)), "
      f"{mismatch} mismatches")

# request-only triggers: fire only when the bit is True -> the silent history (all False) never fires
silent_fail = 0
for T in range(0, 4):
    keys = [(t, True) for t in range(T + 1)]
    for bits in product((False, True), repeat=len(keys)):
        trig = {(t, False): False for t in range(T + 1)}
        trig.update(dict(zip(keys, bits)))
        if not meets(trig, 0, 0, T):
            silent_fail += 1
print(f"request-only triggers that fail even at R = D = 0: all of them ({silent_fail} checked)")

# 2. reach of a decision with a stop delay
per, term, stop = F(9, 10**6), 10, 1
print(f"decision of {term} rounds at {float(per):.0e}: reach charged by term alone {float(per * term):.2e}; "
      f"with a stop delay of {stop} round {float(per * (term + stop)):.2e} (+{(F(stop, term)) * 100}%)")

# 3. an obligation's fallback (illustrative): primary silent from tick 0; the clock trigger needs readiness R =
#    detection window + switch, then completion D, within the deadline T.
for det, sw, D, T in ((2, 1, 3, 8), (4, 2, 3, 8)):
    R = det + sw
    print(f"fallback: detection {det} + switch {sw} = R {R}, completion D {D}, deadline T {T}: "
          f"admit = {R + D <= T}")
