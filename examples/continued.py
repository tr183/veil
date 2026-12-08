"""Worked numbers for Proposition 5.3 (continued control), Proposition 12.11 (quorums that lose seats), service through
a pause, and participation. Run: python3 -I continued.py

NEW inputs, illustrative only:
  upgrade: allowance left 1/10, nothing outstanding; a decision that carries 1/25 in each of three rounds;
  rising bound: a decision of 10 rounds reserved at 9e-6 a round; the certified bound doubles after 5 rounds;
  quorums: Section 12's 100 seats, two-thirds quorum (67), coalition of 32 seats (Proposition 12.8's example);
  fallback: capacity 10 units a round; two services that each need 6 in the same outage;
  participation: each provider gains 2 for every provider that adopts a safeguard; adopting costs the adopter 3.
"""
from fractions import Fraction as F


def kernel(outstanding, allowance):
    """Proposition 5.1 part 4: (r, L) is viable iff the outstanding reach fits."""
    return sum(outstanding) <= allowance


def admits(outstanding, decision, allowance):
    """Proposition 5.1 part 4: admitting d keeps viability iff r + d fits."""
    return sum(outstanding) + sum(decision) <= allowance


# ---------------------------------------------------------------- the upgrade
L = F(1, 10)
d = [F(1, 25)] * 3
print("upgrade: allowance", L, "; first-round hazard", d[0], "passes the round's own check:", d[0] <= L)
print("  reach", sum(d), "fits:", admits([], d, L), "; left after its first round", L - d[0],
      "; still owed", sum(d[1:]), "; viable after the first round:", kernel(d[1:], L - d[0]))

# ---------------------------------------------------------------- a bound that rises during the term
per, term, rise_at = F(9, 10**6), 10, 5
reserved = per * term
carried = per * rise_at + 2 * per * (term - rise_at)
print(f"rising bound: reserved {float(reserved):.2e}, carried {float(carried):.2e}, "
      f"carried/reserved = {carried / reserved}")


# ---------------------------------------------------------------- quorums that lose seats
def live_after(N, Q, f, x):
    """Proposition 12.11 part 1: live after any x losses with f withholding iff Q + x + f <= N."""
    return Q + x + f <= N


def seats_needed(f, x):
    """Proposition 12.11 part 2: least N with a quorum that is safe against f and live after x losses."""
    return 3 * f + 2 * x + 1


N, Q, f = 100, 67, 32
print("quorums: N", N, "Q", Q, "coalition", f, "; harmful level min(2Q-N, N-Q+1) =", min(2 * Q - N, N - Q + 1))
print("  live after losing 1 more seat:", live_after(N, Q, f, 1), "; after 2:", live_after(N, Q, f, 2))
print("  some quorum among 100 tolerates 32 captured and 2 lost:",
      any(f + N < 2 * q and live_after(N, q, f, 2) for q in range(N + 1)), "; seats needed:", seats_needed(f, 2))
print("  seats needed for 32 captured and 15 lost:", seats_needed(f, 15))
print("  one state's 31 seats cut off: live with no coalition:", live_after(N, Q, 0, 31),
      "; with the coalition of 32 withholding as well:", live_after(N, Q, f, 31))

# ---------------------------------------------------------------- shared fallback
cap, needs = 10, [6, 6]
print("fallback: capacity", cap, "; each fits alone:", all(n <= cap for n in needs),
      "; as copies each sees", cap, "; together need", sum(needs), "> capacity:", sum(needs) > cap)
free = cap
for i, n in enumerate(needs, 1):
    ok = n <= free
    free -= n if ok else 0
    print(f"  reservation {i} of {n}: {'admitted' if ok else 'refused at admission'}; free after {free}")


# ---------------------------------------------------------------- participation
def payoff(me, other):
    return 2 * (me + other) - 3 * me


for other in (0, 1):
    print(f"participation: other adopts={other}: adopting changes my payoff by {payoff(1, other) - payoff(0, other)}")
print("  both adopt", payoff(1, 1), "each; neither", payoff(0, 0), "each")
