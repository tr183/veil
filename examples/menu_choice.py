"""The catalog's Sections 3.1 to 3.4: the conditional menu's worked numbers. Run: python3 -I menu_choice.py
Exact fractions, standard library only. Every number the appendix text uses is printed here. Charges are certified
upper bounds in chances per million of at least one severe harm over one stated period; service is useful work
completed on time per 100 arrivals; review is reviewer-minutes per 100 arrivals. All inputs are illustrative and
stipulated, not estimates."""
from fractions import Fraction as F

PM = 10**6


def show(x):
    return str(x) if x.denominator == 1 else f'{x} = {float(x):.6g}'


print('== 3.1 two checks on the same harm ==')
p1, p2 = F(1, 10), F(1, 10)
print('each check misses at most', show(p1), 'and', show(p2))
print('joint miss bound from the two marginals alone (the smaller):', show(min(p1, p2)))
print('joint miss bound if the second misses at most 1/10 of what the first misses:', show(p1 * F(1, 10)))

print('\n== 3.2 a certificate, a change of certificates, a causal difference ==')
rival_up, cand_up = F(140), F(92)
cand_act, rival_act = F(90), F(10)
assert cand_act <= cand_up and rival_act <= rival_up
print('certificates: rival', rival_up, 'candidate', cand_up, '; change of certificates', rival_up - cand_up)
print('actual chances consistent with both certificates: candidate', cand_act, 'rival', rival_act,
      '; candidate minus rival', cand_act - rival_act)
eps, alpha = F(100, PM), F(50, PM)
b = (eps - alpha) / (1 - alpha)
assert b + (1 - b) * alpha == eps
print('selection: tolerance', eps * PM, 'per million, joint failure', alpha * PM,
      'per million -> conditional budget (eps-alpha)/(1-alpha) =', show(b * PM), 'per million')
print('  the additive charge b + alpha at that budget:', show((b + alpha) * PM), 'per million (>= b+(1-b)alpha =',
      show((b + (1 - b) * alpha) * PM), ')')
print('  the ledger\'s additive charge (Section 10) asks b <= eps - alpha =', show((eps - alpha) * PM), 'per million')
tail = F(5, 1000)
print('a 0.5% failure chance is', tail * PM, 'per million')

print('\n== 3.3 what stake would have to achieve ==')
tol, other, repeat_simple = F(100), F(60), F(80)
need = tol - other
print('tolerance', tol, '; other charges', other, '; repeat charge under the simpler policy', repeat_simple)
print('total under the simpler policy', other + repeat_simple)
print('repeat charge needed <=', need, '; as a share of the simpler policy\'s:', show(need / repeat_simple))
qualified = F(32)
print('qualified repeat charge', qualified, '-> total', other + qualified, '; share', show(qualified / repeat_simple))
print('change of certificates', other + repeat_simple - (other + qualified))
other_hi = F(75)
print('other charges', other_hi, '-> total', other_hi + qualified, '; repeat charge needed <=', tol - other_hi,
      '; share', show((tol - other_hi) / repeat_simple))
rival = F(98)
print('against a rival certified at', rival, 'with more service: stake is strictly lower iff other <', rival - qualified,
      '; meets the tolerance iff other <=', tol - qualified)
pairs = [(F(60), F(45, 100)), (F(75), F(25, 100))]
tots = [c + q * repeat_simple for c, q in pairs]
corner = max(c for c, _ in pairs) + max(q for _, q in pairs) * repeat_simple
print('coupled pairs (other, share):', [(str(c), str(q)) for c, q in pairs], '-> totals', [str(t) for t in tots],
      '; worst', max(tots), '; corner of separate worsts', corner)

print('\n== 3.4 two rules on one menu ==')
rows = [('Simpler configuration', 80, 60, 96, 60),
        ('Narrower permissions', 40, 58, 95, 80),
        ('Stake-backed re-entry restriction', 32, 60, 92, 90),
        ('Both', 28, 75, 90, 99)]
service_level, review_budget = 90, 100
print('tolerance', tol, '; service level', service_level, '; review budget', review_budget)
ok = []
for name, rep, oth, srv, mins in rows:
    tot = rep + oth
    meets = tot <= tol and srv >= service_level and mins <= review_budget
    print(f'  {name:36s} repeat {rep:3d} other {oth:3d} total {tot:4d} service {srv:3d} review {mins:3d} '
          f'{"meets all three" if meets else "fails"}')
    if meets:
        ok.append((name, tot, srv))
runnable = [(n, r + o, s) for n, r, o, s, m in rows if m <= review_budget]
lh = min(runnable, key=lambda t: (t[1], -t[2]))
print('least-hazard rule (least certified total within the review budget, service breaks ties):', lh[0], lh[1])
lh_ok = min(ok, key=lambda t: (t[1], -t[2]))
print('  the same among configurations meeting all three:', lh_ok[0], lh_ok[1])
cs = max(ok, key=lambda t: (t[2], -t[1]))
print('ceiling, then most service:', cs[0], 'service', cs[2], 'total', cs[1])
