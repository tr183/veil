"""Whether a trial inside one pool identifies a change (Proposition S10.5), in the paper's own
model. Exact fractions. Run: python3 -I rollout_identification.py

1. A two-law example: baseline harm chance 1/50 a request; at rollout share r shared waiting adds r/50 to
   every request and the safeguard takes 1/100 off each protected one; a second law takes a further 3/200 off at
   full coverage only.
2. The same in the paper's model (Section 7, after Proposition 7.12; examples/spillover.py, part B). Worked round:
   s = 1/100, qbar = 6/100, two authorizers, honest miss chance 1/10 at the present load l0. A change adds a third
   authorizer to the half of every party's exposure that lies in one class. Applied to a share r of that class's
   requests it raises the load on the shared seats to l0 (1 + r/4). The escape chance of a request with k
   authorizers when honest seats miss with chance x is iota_k(x) = s + (1 - s)(qbar + (1 - qbar) x)^k, and the
   round's deliberate hazard per unit of exposure and of gamma is
        h(r, x) = (1/2) [ r iota_3(x) + (1 - r) iota_2(x) ] + (1/2) iota_2(x).
   Three laws of the honest miss chance x as a function of load:
        A   1/10 at every load (no load response);
        B   1/10 up to the load of r = 1/2, and 1/5 at the load of r = 1 (an overload);
        C   (1/10) (l/l0)^2 (the model of spillover.py with eta = 2).
3. The price of work whose fate is not known: with a_k the share of pool-rounds with a known event under plan k and
   m_k the share unresolved, p_1 - p_0 <= a_1 + m_1 - a_0; checked on random instances.
4. Following refused work in two phases: the bounds on lambda_H, and a design at the worked target.
"""
from fractions import Fraction as F
from math import log, ceil
import random

print('1. A two-law example')


def ref_harm(assign, bonus=F(0)):
    share = F(sum(assign), len(assign))
    return [F(1, 50) + share / 50 - F(z, 100) - (bonus if (z and share == 1) else 0) for z in assign]


off, half, on = ref_harm((0, 0)), ref_harm((1, 0)), ref_harm((1, 1))
print(f'   all off: {off[0]} a request; half: protected {half[0]}, unprotected {half[1]}; all on: {on[0]}')
print(f'   protected minus unprotected at half rollout: {half[0] - half[1]}; all on minus all off: {on[0] - off[0]}')
bonus = F(3, 200)
same = all(ref_harm(z) == ref_harm(z, bonus) for z in ((0, 0), (1, 0), (0, 1)))
on2 = ref_harm((1, 1), bonus)
print(f'   second law (a further {bonus} off at full coverage only): same chances at 0% and 50%: {same};'
      f' all on {on2[0]}, all on minus all off: {on2[0] - off[0]}')
print(f'   one shock per pool (a request is harmed when U < its chance): any harm all off {max(off)}, all on {max(on)}'
      f' (first law), {max(on2)} (second law)')

print('\n2. The paper\'s model: a third authorizer on the half of exposure in one class, rolled out to a share r of it')
s, q, x0 = F(1, 100), F(6, 100), F(1, 10)


def iota(k, x):
    return s + (1 - s) * (q + (1 - q) * x) ** k


def h(r, x):
    return F(1, 2) * (r * iota(3, x) + (1 - r) * iota(2, x)) + F(1, 2) * iota(2, x)


def load(r):
    return 1 + r / 4                      # in units of l0


laws = {
    'A': lambda l: x0,
    'B': lambda l: x0 if l <= load(F(1, 2)) else F(1, 5),
    'C': lambda l: x0 * l ** 2,
}
base = h(F(0), x0)
print(f'   plan in force (r = 0): hazard per unit of exposure and of gamma {float(base):.6f} (= iota_2 = 0.0335)')
for name, law in laws.items():
    xh, x1 = law(load(F(1, 2))), law(load(F(1)))
    prot, unprot = iota(3, xh), iota(2, xh)
    full = h(F(1), x1)
    print(f'   law {name}: honest miss at the load of r = 1/2: {float(xh):.6f}, of r = 1: {float(x1):.6f}')
    print(f'      inside the pool at r = 1/2: escape of a request with the third authorizer {float(prot):.6f}, without'
          f' {float(unprot):.6f}; difference {float(prot - unprot):+.6f}')
    print(f'      the change at its full extent against the plan in force: {float(full):.6f} - {float(base):.6f} ='
          f' {float(full - base):+.6f} ({"lowers" if full < base else "raises"} the hazard)')
agree = all(laws['A'](load(F(i, 100))) == laws['B'](load(F(i, 100))) for i in range(0, 51))
print(f'   laws A and B give the same miss chance at every load up to that of r = 1/2: {agree}; so every record of a'
      f' trial at shares up to 1/2 has the same law under both (Proposition 7.12(1)), and the full change')
print(f'   lowers the hazard under A ({float(h(F(1), laws["A"](load(F(1)))) - base):+.6f}) and raises it under B'
      f' ({float(h(F(1), laws["B"](load(F(1)))) - base):+.6f})')
# the honest miss at the full load above which the full change raises the hazard
lo, hi = F(1, 10), F(1)
for _ in range(60):
    mid = (lo + hi) / 2
    if h(F(1), mid) < base:
        lo = mid
    else:
        hi = mid
print(f'   the full change raises the hazard once the honest miss chance at its load exceeds {float(hi):.4f}'
      f' (examples/spillover.py, part B: 0.1478, eta = 1.75)')

print('\n3. Unresolved work at the worst case: p_1 - p_0 <= a_1 + m_1 - a_0')
rnd = random.Random(20261204)
bad = 0
for _ in range(20000):
    a0, a1 = F(rnd.randint(0, 50), 100), F(rnd.randint(0, 50), 100)
    m0, m1 = F(rnd.randint(0, 50), 100), F(rnd.randint(0, 50), 100)
    p0 = a0 + m0 * F(rnd.randint(0, 10), 10)      # any share of the unresolved had the event
    p1 = a1 + m1 * F(rnd.randint(0, 10), 10)
    if p1 - p0 > a1 + m1 - a0:
        bad += 1
print(f'   20000 random instances: violations {bad}; equality when every unresolved pool-round under the change had the'
      ' event and none under the plan in force')
a0, a1, m1 = F(30, 1000), F(20, 1000), F(15, 1000)
print(f'   example: known events {a0} under the plan in force and {a1} under the change, {m1} of the change\'s'
      f' pool-rounds unresolved: the difference is at most {a1 + m1 - a0}; the change is shown to lower the chance'
      f' only while the unresolved share is below {a0 - a1}')

print('\n4. Following refused work in two phases')
print('   first phase: a share a of refused units is seen to run elsewhere, a share v is not resolved;')
print('   second phase, on a random part of the unresolved: a share a2 is seen to run elsewhere, a share v2 is still')
print('   unresolved. Then a + v a2 <= lambda_H <= a + v (a2 + v2); without the second phase a <= lambda_H <= a + v.')
bad = 0
for _ in range(20000):
    n = 1000
    a_ = rnd.randint(0, 200)
    v_ = rnd.randint(0, 400)
    a2_ = rnd.randint(0, v_)
    v2_ = rnd.randint(0, v_ - a2_)
    hidden = rnd.randint(0, v2_)                    # of those never resolved, the number that ran elsewhere
    lam = F(a_ + a2_ + hidden, n)
    a, v = F(a_, n), F(v_, n)
    a2, v2 = (F(a2_, v_), F(v2_, v_)) if v_ else (F(0), F(0))
    if not (a + v * a2 <= lam <= a + v * (a2 + v2)):
        bad += 1
print(f'   20000 random populations (second phase applied to every unresolved unit): violations {bad}')
ds = F(1, 6000)
target = F(3095, 10 ** 6)                 # examples/displace.out: 0.003095, printed as 0.0031 in Section 10
n_full = ceil(log(1 / ds) / -log(1 - float(target)))
print(f'   worked target lambda_H < {float(target)} (Section 10, k = 2; 0.0031 in the text): {n_full:,} refusals, every'
      ' one resolved, none run elsewhere (examples/displace.py: 2,807)')
for v, v2 in ((F(1, 5), F(0)), (F(1, 5), F(1, 100)), (F(1, 5), F(1, 20))):
    print(f'   first phase leaves {v} unresolved: the bound cannot go below {float(v):.3f} however many are followed;'
          f' tracing a random part of them, with {v2} of the traced still unresolved, leaves {float(v * v2):.4f}'
          f' ({"below" if v * v2 < target else "not below"} the target)')
# a design with sampling error: W = 1{ran elsewhere in phase 1} + 1{unresolved in phase 1} 1{traced} (1/f)
# 1{ran elsewhere or still unresolved in phase 2}; E[W] = a + v (a2 + v2); f W lies in [0, 1].
for f in (F(1), F(1, 2), F(1, 4)):
    n = 1
    lo, hi = 1, 10 ** 7
    while lo < hi:
        mid = (lo + hi) // 2
        if (1 - float(ds) ** (1 / mid)) / float(f) <= float(target):
            hi = mid
        else:
            lo = mid + 1
    print(f'   tracing a random share f = {f} of the unresolved, with no unit seen elsewhere or left unresolved:'
          f' {lo:,} refusals certify lambda_H < {float(target)} at delta_s; with v = 1/5, {ceil(lo * float(f) / 5):,} traces')
