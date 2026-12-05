"""Lever 183 (adoption conditional on verified coverage) in veil's terms. Run: python3 -I examples/participation.py

veil's example (Section 11, "What continued control still needs"; numbers from examples/continued.py): two providers;
each gains 2 for every provider that
adopts a safeguard; adopting costs the adopter 3. Unconditional adoption is dominated. A conditional commitment
("I adopt if both commit by the deadline; otherwise no one adopts and nothing is paid") changes the game.
"""
from itertools import product

gain, cost = 2, 3


def payoff_uncond(me, other):
    return gain * (me + other) - cost * me


print("unconditional: adopt vs not, by the other's choice:",
      [(o, payoff_uncond(1, o), payoff_uncond(0, o)) for o in (0, 1)])


def payoff_cond(me, other):  # me, other in {commit, stay out}
    adopt = me and other
    return gain * (2 if adopt else 0) - (cost if adopt else 0)


for me, other in product((0, 1), repeat=2):
    print(f"conditional: I {'commit' if me else 'stay out'}, other {'commits' if other else 'stays out'}: "
          f"my payoff {payoff_cond(me, other)}")
eq = [(a, b) for a, b in product((0, 1), repeat=2)
      if payoff_cond(a, b) >= payoff_cond(1 - a, b) and payoff_cond(b, a) >= payoff_cond(1 - b, a)]
print("pure equilibria of the conditional game:", eq, "; committing is weakly dominant:",
      all(payoff_cond(1, o) >= payoff_cond(0, o) for o in (0, 1)))
