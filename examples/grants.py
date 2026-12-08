"""Proposition 12.5 (grants made at once) in veil's terms. Run: python3 -I examples/grants.py

State after concurrent grants from one recorded state: what each branch (grantor) has consumed since the checkpoint,
a vector over branches. Merge: pointwise max (each branch only adds to its own entry; a branch's entry seen on two
paths is one entry, never added twice). This is a grow-only counter.
 - copied rule: each branch admits while its own consumption is within the whole free amount B it saw;
 - divided rule: branch i admits while its consumption is within its share b_i, with sum b_i <= B.
Checks: (1) the merge-tree criterion (every merge tree safe iff leaves safe and merges of reachable safe states
safe) on small instances by closure; (2) the divided rule is safe under every merge, the copied rule is not;
(3) veil's numbers: allowance 1/10 free (examples/continued.py's upgrade), two grants of reach 3/50 each; the
fallback of 10 units with two services of 6 (Section 12, "Service through a pause"); the quorum's margin for lost seats
(N = 100, Q = 67, coalition 32: Q + x + f <= N gives x <= 1, Proposition 12.11 and its example) and two seats withdrawn at once.
"""
from fractions import Fraction as F
from itertools import product


def closure(leaves, merge):
    """All states generated from the leaves by finitely many merges (finite here since merge is max)."""
    S = set(leaves)
    while True:
        new = {merge(a, b) for a in S for b in S} - S
        if not new:
            return S
        S |= new


def pmax(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def leaves_for(rule, nb, levels, B, shares):
    out = []
    for i in range(nb):
        for v in levels:
            s = tuple(v if j == i else 0 for j in range(nb))
            if rule == 'copied' and v <= B:
                out.append(s)
            if rule == 'divided' and v <= shares[i]:
                out.append(s)
    return out


safe = lambda B: (lambda s: sum(s) <= B)
levels = [F(k, 10) for k in range(0, 11)]
B = F(1)
for nb in (2, 3):
    shares = [B / nb] * nb
    for rule in ('copied', 'divided'):
        L = leaves_for(rule, nb, levels, B, shares)
        G = closure(L, pmax)
        all_safe = all(safe(B)(s) for s in G)
        leaves_safe = all(safe(B)(s) for s in L)
        pair_ok = all(safe(B)(pmax(a, b)) for a in G for b in G if safe(B)(a) and safe(B)(b))
        crit = leaves_safe and pair_ok
        worst = max(sum(s) for s in G)
        print(f"{nb} branches, {rule:7s}: generated {len(G):4d} states, all within B: {all_safe}; "
              f"criterion (leaves safe and safe pairs merge safe): {crit}; agree: {all_safe == crit}; "
              f"largest total {worst}")

# random small instances of the general criterion with arbitrary merge tables
import random
random.seed(19)
agree = 0
for trial in range(2000):
    n = random.randint(2, 5)
    table = [[random.randrange(n) for _ in range(n)] for _ in range(n)]
    merge = lambda a, b, t=table: t[a][b]
    leaves = random.sample(range(n), random.randint(1, n))
    good = set(random.sample(range(n), random.randint(0, n)))
    G = closure(leaves, merge)
    lhs = all(s in good for s in G)
    rhs = all(s in good for s in leaves) and all(merge(a, b) in good for a in G for b in G if a in good and b in good)
    agree += (lhs == rhs)
print(f"merge-tree criterion on 2000 random merge tables: {agree} agree")

# veil's numbers
free = F(1, 10)
g = F(3, 50)
print(f"allowance: free {free}; two grants of reach {g} each, each within what it saw: {g <= free}; together "
      f"{2 * g} > {free}: {2 * g > free}; divided shares {free / 2} each: each grant fits {g <= free / 2}")
cap, need = 10, 6
print(f"fallback: capacity {cap}; two services of {need} admitted at once against the whole capacity: "
      f"total {2 * need} > {cap}: {2 * need > cap}")
N, Q, f = 100, 67, 32
margin = N - Q - f
print(f"quorum: N {N}, Q {Q}, coalition {f}: margin for lost seats {margin}; two seats withdrawn at once, each "
      f"seeing margin {margin}: lost {2}, live = {Q + 2 + f <= N}; margin divided: at most {margin} withdrawal(s) "
      f"granted in all")
