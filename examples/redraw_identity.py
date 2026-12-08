"""Proposition 7.15(1) as a bound and as an equality; a wrongful-finding bound per identity.

Exact fractions. Extends examples/resample.py (the redraw numbers) and the per-identity lines of Section 10's
the exit rule; it replaces neither. Run: python3 -I examples/redraw_identity.py > examples/redraw_identity.out
"""
from fractions import Fraction as F
import itertools
import random

random.seed(20261204)


def escape(p):
    """Chance that at least one of the independent draws passes (the protocol executes a passing draw whenever one
    passes), by enumeration of the pass patterns."""
    tot = F(0)
    for om in itertools.product((False, True), repeat=len(p)):
        if any(om):
            w = F(1)
            for pi, o in zip(p, om):
                w *= pi if o else 1 - pi
            tot += w
    return tot


print("== A. Proposition 7.15(1): draws that never pass")
iota = F(1, 10)
p = [F(0), F(0)]
print(f"two independent draws that never pass: each passes with chance {p[0]} <= iota = {iota} (the premise holds);")
print(f"  escape chance {escape(p)}; the proposition's value 1-(1-iota)^2 = {1 - (1 - iota) ** 2}")
assert escape(p) == 0 and 1 - (1 - iota) ** 2 == F(19, 100)

print("\n== B. The bound, and equality exactly when every draw passes with chance iota")
bad_le = bad_eq = bad_closed = 0
N = 3000
for _ in range(N):
    r = random.randint(0, 4)
    io = F(random.randint(0, 19), 20)                       # iota < 1
    p = [io * F(random.randint(0, 4), 4) for _ in range(r + 1)]   # p_i <= iota, some equal to iota
    e = escape(p)
    prod = F(1)
    for pi in p:
        prod *= 1 - pi
    if e != 1 - prod:
        bad_closed += 1
    top = 1 - (1 - io) ** (r + 1)
    if e > top:
        bad_le += 1
    if (e == top) != all(pi == io for pi in p):
        bad_eq += 1
print(f"{N} random instances (1 to 5 draws): escape = 1 - prod(1-p_i) failed {bad_closed} times;")
print(f"  escape <= 1-(1-iota)^(r+1) failed {bad_le} times; 'equal iff every p_i = iota' failed {bad_eq} times")
# at iota = 1 the characterization fails: one certain pass is enough
print(f"  at iota = 1: p = (1, 0) escapes with chance {escape([F(1), F(0)])} = 1-(1-1)^2 = {1 - (1 - F(1)) ** 2}, with p_2 < iota")

print("\n== C. The worked numbers (examples/resample.py)")
s, rhoA = F(1, 100), F(77, 500)
iota2 = s + (1 - s) * rhoA ** 2
e3 = 1 - (1 - iota2) ** 3
print(f"iota = {float(iota2):.6f}, two redraws: 1-(1-iota)^3 = {float(e3):.4f}, {float(e3 / iota2):.2f} times iota;")
print("  this is the escape chance when every draw passes with chance exactly iota, and an upper bound otherwise.")

print("\n== D. A bound per identity is not a bound per person")
w, J = F(1376, 10**7), 50
eps_id = w * J
print(f"a trial's wrongful chance w = {float(w):.3e}, cap J = {J}: one identity's bound w J = {eps_id} = {float(eps_id):.5f}")
for j in (1, 2, 5, 27):
    ind = 1 - (1 - eps_id) ** j
    print(f"  {j:>2} identities in turn: union bound {float(j * eps_id):.4f}; independent identities {float(ind):.4f}")
window = F(10000) / (F(50) / (1 - ((1 - F(6, 100)) * (1 - F(1, 100))) ** 2))
print(f"  framed party, every refusal referred: window J/psi = {float(F(50) / (1 - ((1 - F(6, 100)) * (1 - F(1, 100))) ** 2)):.1f} rounds,"
      f" so 10,000 rounds are {float(window):.1f} windows: the 27th identity is in use")
bad = 0
for _ in range(2000):
    e = F(random.randint(1, 99), 100)
    j = random.randint(2, 30)
    v = 1 - (1 - e) ** j
    if not (e < v <= j * e):
        bad += 1
print(f"2,000 random (eps, j >= 2): eps < 1-(1-eps)^j <= j eps failed {bad} times")
rate = w * F(199, 10000)
print(f"what holds per person is a rate: at most w r_H a round ({float(rate):.3e} with every refusal referred), whatever the cap")
