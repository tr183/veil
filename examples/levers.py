"""Numbers for levers 58-99. Run: python3 -I levers.py  (standard library only; exact where possible).

Inputs are veil's worked example (Sections 7-10; examples/round.py, entry.py):
n = 100 parties, m = 6 adversarial units, gamma = 1/1000, s = 1/100, q = 6/100, d = 9/10, allotment a = 9/100000,
records 90 at u = 1e-7 and 10 at u = 1e-5, demand 1.
"""
from fractions import Fraction as F
from math import comb, log, floor, ceil

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rho = q + (1 - q) * (1 - d)
n, m = 100, 6
a = F(9, 100000)
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)


def iota_k(k):
    return s + (1 - s) * rho ** k


def cap(c, U_, sigma=F(0)):
    """Common cap with a lineage share sigma (Prop 6.3 form): a / (c(1-sigma)m + U + c sigma n)."""
    return a / (c * (1 - sigma) * m + U_ + c * sigma * n)


print('=== A. The stake window (Proposition 9.5), on Section 9.3\'s pass/fail example')
Fg, Fs, cost = F(2, 100), F(10, 100), F(1)
print('care charged', Fg, ', shortcut', Fs, ', care costs', cost, ': least stake', cost / (Fs - Fg))
# rates known only in boxes: care in [1%,3%], shortcut in [8%,12%]; the worst corner sets the stake
worst = max(cost / (fs - fg) for fg in (F(1, 100), F(3, 100)) for fs in (F(8, 100), F(12, 100)))
print('rates in boxes [1%,3%] and [8%,12%]: least stake', worst)
Y = F(10)  # value of releasing a sound successor to the developer (illustrative, = Section 9.4's task pay of 10)
print('withholding (never charged, worth 0): stake must stay below b(care)/F(care) =', (Y - cost) / Fg,
      'when releasing is worth', Y, 'before care\'s cost')
print('with the rates in those boxes, the stake must stay below', min((Y - cost) / fg for fg in (F(1, 100), F(3, 100))),
      '(care charged at most 3%)')
theta_star = 1 - Fg / Fs
print('no stake works once concealment at no more than care\'s cost removes a share >=', theta_star,
      'of a defective successor\'s charges')
for dd in (F(1, 10), F(1, 2), F(9, 10)):
    for M in (1, 4):
        th = 1 / sum((1 - dd) ** (-j) for j in range(M + 1))
        print(f'  decoys: d = {dd}, M = {M}: concealment removes at most theta = {float(th):.4f}'
              f' (< 1/(M+1) = {1 / (M + 1):.4f})')

print()
print('=== B. When a stake\'s gain reaches the certificate (Section 10, step 1 split; delta = 1/1000)')
delta = F(1, 1000)
for p in (1, 100):
    dp = delta / (2 * p * (p + 1))
    for up in (F(5, 10**7), F(1, 10**7)):
        N = log(1 / float(dp)) / (-log(1 - float(up)))
        print(f'party {p}: delta_p = {float(dp):.3e}; clean exposure to certify u = {float(up):.0e}: {N:.3e} units;'
              f' at the cap 0.2904 a round: {N / 0.2904:.3e} rounds')
# Section 9.3's example (k = 3, m = 6): G = c m; true hazard at the same work
c3 = g * iota_k(3)
G = c3 * m
for U1, U2 in ((n * F(5, 10**6), n * F(5, 10**7)),):
    w1 = n * a / (G + U1)
    theta1 = a / (G + U1)
    h_same = (G + U2) * theta1
    print('Section 9.3 example: work', round(float(w1), 1), 'at u = 5e-6; the same work at u = 5e-7 has round hazard',
          f'{float(h_same):.3e}', 'against the allotment', float(a), ': share', round(float(h_same / a), 4))

print()
print('=== C. A deposit backing several open projects (lever 66)')
for others, pj in ((99, F(1, 10)), (9, F(1, 10)), (99, F(1, 100))):
    print(f'{others} other projects each charged with chance {pj}: the deposit deters in one project'
          f' {float((1 - pj) ** others):.3e} of itself')

print()
print('=== D. A report rule (Proposition 9.10) on Section 9.4\'s example')
pw, Gv, pc, A_, Fv = F(3, 10), F(10), F(1, 5), F(0), F(0)
Psi = pw * Gv + (1 - pw - pc) * Fv - A_
print('Psi =', Psi, '; the floor that closes the region with no exit pay:', Psi / pc)
for r in (F(1), F(2)):
    left = Psi / pc - r
    print(f'after a report costing {r}, {left} remains at stake: the route gains {Psi - pc * left} unless the floor is refilled')
S, gcreate = F(15), F(2)
print('single party, full sanction S =', S, ', gain from creating a fault', gcreate, ': a report cost r works for',
      'g < r < p_cc S, which needs p_cc >', gcreate / S, '=', round(float(gcreate / S), 4))
for r in (F(3), F(6)):
    thr = (r + S) / (2 * S)
    print(f'two parties answerable for one defect, weighing jointly, r = {r}: they conceal whenever p_cc < {thr}'
          f' = {float(thr):.3f}')

print()
print('=== E. Ancestry from several lineages (Proposition 6.6) in Section 10\'s round (k = 2)')
c2 = g * iota_k(2)
theta_star = cap(c2, U)
print('theta* with no lineage term =', round(float(theta_star), 4))
for L in (5, 20, 100):
    for mL in (1, 2):
        for r in (1, 2, 3):
            if r > L - mL:
                continue
            sig = 1 - F(comb(L - mL, r), comb(L, r))
            cp = cap(c2, U, sig)
            print(f'L = {L:>3}, m_L = {mL}, r = {r}: share controlled {float(sig):.4f}'
                  f' (union bound {r * mL / L:.4f}, 1-(1-m/L)^r = {1 - (1 - mL / L) ** r:.4f}); cap {float(cp):.4f};'
                  f' work {float(n * cp):.2f}')
# Diversity floor (lever 82): least L with cap >= 0.9 theta*, one adversarial lineage, r = 1 and r = 2
for r in (1, 2):
    for frac in (F(9, 10), F(95, 100)):
        L = r + 1
        while cap(c2, U, 1 - F(comb(L - 1, r), comb(L, r))) < frac * theta_star:
            L += 1
        print(f'least number of lineages with the cap within {float(1 - frac):.0%} of theta*, m_L = 1, r = {r}: L = {L}'
              f' (cap {float(cap(c2, U, 1 - F(comb(L - 1, r), comb(L, r)))):.4f})')

print()
print('=== F. Terms for check configurations (Proposition 7.16), k = 2, Section 10\'s round')
iota2 = iota_k(2)
print('iota at k = 2:', float(iota2), '; cap', round(float(cap(g * iota2, U)), 4))
for ell in (F(1, 10**4), F(1, 10**3)):
    for Tc in (10, 100, 1000, 10000):
        pl = 1 - (1 - ell) ** Tc
        io = iota2 + pl * (1 - iota2)
        cp = cap(g * io, U)
        print(f'leak chance {float(ell):.0e}/round, term {Tc:>5} rounds: leaked by the end <= {float(pl):.4f}'
              f' (l*T = {float(ell * Tc):.4f}); escape {float(io):.4f}; cap {float(cp):.4f}; work {float(n * cp):.2f}')

print()
print('=== G. Liability passed to a branch (lever 84) and a freeze (lever 88)')
w = F(1376, 10**7)
for B in (10, 50):
    print(f'branch of {B}: each member wrongly charged per branch trial with chance {1 - (1 - float(w)) ** B:.4e}'
          f' (eps_W = 0.01 allows {0.01 / (1 - (1 - float(w)) ** B):.2f} such trials)')
for p in (F(1, 1000),):
    for N in (100, 693, 1000, 5000):
        print(f'whole-branch sanction, each descendant triggers with chance {p}: branch survives {N} descendants with'
              f' chance {float((1 - p) ** N):.4f}')

print()
print('=== H. A stake split among members (lever 75): ten members, skipping saves 0.1 each, failure 0.02 + 0.008 j')
per_member = F(1, 10) / F(8, 1000)
print('stake each member must bear:', per_member, '; a stake of 12.5 split equally gives each', F(125, 100),
      '< ', per_member, ': each skips')

print()
print('=== I. What a score reveals (lever 61/68): n two-answer items, one score per submission')
for k in (8, 100):
    print(f'{k} items: {k + 1} submissions reveal every answer; each score carries at most log2({k + 1}) = '
          f'{log(k + 1, 2):.3f} bits')
