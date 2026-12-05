"""Exact checks for Section 9: V6 is the deposit (Propositions 9.1 and 9.2), V7 restriction (Proposition 9.3), V8
incentives (Proposition 9.4). Run: python3 -I deposit_checks.py
Statements checked by random exact instances (fractions); square roots only where the relaxation needs them, and
there the AM-GM step is checked exactly in squared form. Worked examples use examples/worked.py's inputs; new inputs
(beta, nu, outside options, hazards) are illustrative and labeled so."""
from fractions import Fraction as F
import math, random

random.seed(20261204)
floor = math.floor   # exact on Fractions


def rnd(lo, hi, den=97):
    return F(random.randint(int(lo * den), int(hi * den)), den)


def nfloor(x):  # Nat.floor
    return max(0, floor(x))


bad = []
# ---------- V6 ----------
for _ in range(20000):
    beta, b = rnd(0, 20), rnd(F(1, 97), 10)
    J = random.randint(0, 30)
    # fronts_le_iff
    if (nfloor(beta / b) <= J) != (beta / (J + 1) < b):
        bad.append(('fronts_le_iff', beta, b, J))
    # least_deposit_lt
    if not (beta / (nfloor(beta / b) + 1) < b):
        bad.append(('least_deposit_lt', beta, b))
    A, dem = rnd(F(1, 97), 20), rnd(F(1, 97), 5)
    c = rnd(F(1, 97), 8)
    j = nfloor(beta / b)
    lhs = dem <= A / (j + c)
    if c <= A / dem:
        rhs = beta / (nfloor(A / dem - c) + 1) < b
        if lhs != rhs:
            bad.append(('full_service_iff', A, dem, c, beta, b))
    else:
        if not (A / (j + c) < dem):
            bad.append(('no_full_service', A, dem, c, beta, b))
    nu = rnd(0, 3)
    netAt = lambda jj: min(dem, A / (jj + c)) - nu * (beta / (jj + 1))
    if not (min(dem, A / (j + c)) - nu * b <= netAt(j)):
        bad.append(('net_le_netAt', A, dem, c, beta, nu, b))
    # relaxed_le_exact
    if not (A / (beta / b + c) <= A / (j + c)):
        bad.append(('relaxed_le_exact',))

# netAt_approached: the construction b = beta/(j+1) + t with t small
for _ in range(3000):
    beta, A, dem, c, nu = rnd(F(1, 97), 20), rnd(F(1, 97), 20), rnd(F(1, 97), 5), rnd(F(1, 97), 8), rnd(0, 3)
    j, eta = random.randint(0, 40), rnd(F(1, 97), 1)
    t = beta / ((j + 1) * (j + 2))          # keeps floor(beta/b) = j
    if nu > 0:
        t = min(t, eta / (2 * nu))
    b = beta / (j + 1) + t
    ok = nfloor(beta / b) == j and (min(dem, A / (j + c)) - nu * (beta / (j + 1)) - eta
                                    < min(dem, A / (nfloor(beta / b) + c)) - nu * b)
    if not ok:
        bad.append(('netAt_approached', beta, j, b))

# capital limit w: affordable_counts_iff, netAt_approached_capped, and the best affordable count = max(floor(beta/w), j*)
for _ in range(3000):
    beta, w = rnd(F(1, 97), 20), rnd(F(1, 97), 10)
    j = random.randint(0, 60)
    jw = nfloor(beta / w)
    # witness for the forward direction: b = w if j == 0 else min(w, beta/j)
    if jw <= j:
        bb = w if j == 0 else min(w, beta / j)
        if not (0 < bb <= w and nfloor(beta / bb) == j):
            bad.append(('affordable witness', beta, w, j))
    # converse: any b in (0, w] has floor(beta/b) >= jw
    bb = w * rnd(F(1, 97), 1)
    if nfloor(beta / bb) < jw:
        bad.append(('affordable converse', beta, w, bb))
    A, dem, c, nu, eta = rnd(F(1, 97), 20), rnd(F(1, 97), 5), rnd(1, 8), rnd(0, 3), rnd(F(1, 97), 1)
    if jw <= j:
        t = min(beta / ((j + 1) * (j + 2)), (w - beta / (j + 1)))
        if nu > 0: t = min(t, eta / (2 * nu))
        bb = beta / (j + 1) + t
        net = min(dem, A / (nfloor(beta / bb) + c)) - nu * bb
        if not (0 < bb <= w and nfloor(beta / bb) == j and min(dem, A / (j + c)) - nu * (beta / (j + 1)) - eta < net):
            bad.append(('netAt_approached_capped', beta, w, j))
    # best affordable count
    netAt = lambda jj: min(dem, A / (jj + c)) - nu * (beta / (jj + 1))
    vals = [netAt(jj) for jj in range(400)]
    jstar = next(i for i in range(399) if not vals[i] < vals[i + 1]) if any(not vals[i] < vals[i + 1] for i in range(399)) else None
    if jstar is not None and jw < 399:
        best_aff = max(range(jw, 400), key=lambda jj: (vals[jj], -jj))
        if vals[best_aff] != vals[max(jw, jstar)]:
            bad.append(('best affordable', beta, w, A, dem, c, nu, jw, jstar, best_aff))

# netFree step iff, and unimodality for c >= 1
for _ in range(3000):
    A, beta, nu = rnd(0, 20), rnd(0, 20), rnd(0, 3)
    c = rnd(1, 9)
    nf = lambda jj: A / (jj + c) - nu * (beta / (jj + 1))
    signs = []
    for jj in range(60):
        step_ok = nf(jj) <= nf(jj + 1)
        if step_ok != (A * ((jj + 1) * (jj + 2)) <= nu * beta * ((jj + c) * (jj + c + 1))):
            bad.append(('netFree_step_iff', A, beta, nu, c, jj))
        signs.append(nf(jj) < nf(jj + 1))
    # once a step is not up, no later step is up
    first_not_up = next((i for i, s in enumerate(signs) if not s), None)
    if first_not_up is not None and any(signs[first_not_up:]):
        bad.append(('steps_up_before', A, beta, nu, c))

# relaxation: c*g = A + nu*beta - (nu*y + A*beta/y), y = beta + c*b; and (nu*y + A*beta/y)^2 >= 4*A*nu*beta
for _ in range(5000):
    A, beta, nu, c, b = rnd(F(1, 97), 20), rnd(F(1, 97), 20), rnd(F(1, 97), 3), rnd(F(1, 97), 8), rnd(0, 30)
    g = A * b / (beta + c * b) - nu * b
    y = beta + c * b
    if c * g != A + nu * beta - (nu * y + A * beta / y):
        bad.append(('relaxed identity',))
    if (nu * y + A * beta / y) ** 2 < 4 * A * nu * beta:
        bad.append(('AM-GM',))
    if A <= nu * beta and g > 0:
        bad.append(('relaxed_nonpos', A, beta, nu, c, b))
print('V6 exact checks, failures:', len(bad), bad[:3])

# ---------- V7 ----------
bad7 = []
for _ in range(20000):
    p1, p2, h1, h2, ho = rnd(0, 1), rnd(0, 1), rnd(0, 5), rnd(0, 5), rnd(0, 9)
    H = lambda p, h: (1 - p) * h + p * ho
    if H(p2, h2) - H(p1, h1) != (p2 - p1) * (ho - h1) - (1 - p2) * (h1 - h2):
        bad7.append('identity')
    if (H(p1, h1) < H(p2, h2)) != ((1 - p2) * (h1 - h2) < (p2 - p1) * (ho - h1)):
        bad7.append('iff')
for _ in range(2000):
    n = 12
    dem = [rnd(0, 3) for _ in range(n)]
    o = [rnd(0, 3) for _ in range(n)]
    t1 = rnd(0, 3); t2 = t1 - rnd(0, 2)
    L1 = {p for p in range(n) if min(dem[p], t1) < o[p]}
    L2 = {p for p in range(n) if min(dem[p], t2) < o[p]}
    if not L1 <= L2 or sum(dem[p] for p in L1) > sum(dem[p] for p in L2):
        bad7.append('leavers')
print('V7 exact checks, failures:', len(bad7))

# ---------- V8 ----------
bad8 = []
for _ in range(20000):
    n, a, G, U = rnd(0, 200), rnd(0, 1), rnd(F(1, 97), 3), rnd(0, 3)
    U2 = U * rnd(0, 1)
    gain = n * a / (G + U2) - n * a / (G + U)
    if n * a / (G + U) > n * a / G: bad8.append('le_deliberate')
    if gain != n / (G + U2) * (a / (G + U) * (U - U2)): bad8.append('gain_eq')
    if gain > n / G * (a / (G + U) * (U - U2)): bad8.append('gain_le')
for _ in range(2000):
    T = list(range(random.randint(1, 8)))
    f = {t: rnd(0, 5) for t in T}
    t0 = max(T, key=lambda t: f[t])
    g = {t: (f[t] if t == t0 else rnd(0, 5)) for t in T}
    if max(f.values()) > max(g.values()): bad8.append('worst_case')
print('V8 exact checks, failures:', len(bad8))

# ---------- worked examples ----------
print('\n== V6 worked example (inputs of examples/worked.py; beta = 1 is the unit of capital; nu illustrative) ==')
n, dem = 100, F(1)
gamma, s, q, d, f = F(1, 1000), F(1, 100), F(6, 100), F(9, 10), F(1, 100)
eps, delta, T = F(1, 100), F(1, 1000), 100
a = (eps - delta) / T
rhoA = q + (1 - q) * (1 - d)
xi, U = 0, F(0)
beta = F(1)
print(f'allotment a = {a}, rho_A = {rhoA}')
print(' k  escape      A=a/(g*iota)  c   J=floor(A/dem-c)  least deposit beta/(J+1)  honest served (1-f)^k')
for k in range(1, 7):
    iota = s + (1 - s) * rhoA ** k
    A = a / (gamma * iota)
    c = xi + 1 + U / (gamma * iota)
    if c <= A / dem:
        J = nfloor(A / dem - c)
        dep = beta / (J + 1)
        print(f' {k}  {float(iota):.6f}  {float(A):9.4f}   {float(c):.0f}   {J:3d}               > {str(dep):>5} = {float(dep):.4f}           {float((1 - f) ** k):.4f}')
    else:
        print(f' {k}  {float(iota):.6f}  {float(A):9.4f}   {float(c):.0f}   none: A/dem < c, no deposit gives full service')

print('\n== V6 exact rule vs relaxation (no demand bound), beta = 1 ==')
def best_exact(A, c, beta, nu, jmax=10000):
    vals = [(A / (j + c) - nu * (beta / (j + 1)), j) for j in range(jmax)]
    return max(vals)
for (A, c, nu) in [(F(2688, 1000), F(1), F(1, 10)), (F(6610, 1000), F(1), F(1, 10)),
                   (F(6610, 1000), F(5), F(1, 10)), (F(6610, 1000), F(5), F(1)), (F(20), F(3), F(1, 2))]:
    v, j = best_exact(A, c, beta, nu)
    Af, cf, nuf = float(A), float(c), float(nu)
    if nu * beta <= A:
        bstar = (math.sqrt(Af * float(beta) / nuf) - float(beta)) / cf
        relax = (math.sqrt(Af) - math.sqrt(nuf * float(beta))) ** 2 / cf
    else:
        bstar, relax = 0.0, 0.0
    # the relaxation restricted to b <= beta (above beta the exact count is already 0)
    bc = min(bstar, float(beta))
    relax_c = Af * bc / (float(beta) + cf * bc) - nuf * bc
    print(f'A={Af:.3f} c={cf:.0f} nu*beta={nuf:.2f}: exact sup {float(v):.4f} at j={j} (deposit just above '
          f'{float(beta/(j+1)):.4f});  relaxed max {relax:.4f} at b*={bstar:.4f} (ratio {relax/float(v):.3f}); '
          f'relaxed on [0, beta]: {relax_c:.4f} at {bc:.4f}')

print('\n== V7 example (illustrative hazards per unit of honest work) ==')
h1, h2 = F(10, 10**7), F(8, 10**7)     # inside hazard falls from 1.0e-6 to 0.8e-6 per unit
ho = F(50, 10**7)                       # outside: 5.0e-6 per unit
for p1, p2 in [(F(0), F(5, 100)), (F(0), F(10, 100)), (F(0), F(2, 100))]:
    dH = (p2 - p1) * (ho - h1) - (1 - p2) * (h1 - h2)
    print(f'leaving share {float(p1)} -> {float(p2)}: change in hazard per unit {float(dH):+.3e} '
          f'({"raises" if dH > 0 else "lowers"}); break-even share {float((h1-h2)/(ho-h1+h1-h2)):.4f}')

print('\n== V8 example (inputs of worked.py at k = 3; U illustrative) ==')
k = 3
iota = s + (1 - s) * rhoA ** k
m = 6
G = gamma * iota * m
for u in [F(0), F(1, 10**6), F(5, 10**6)]:
    Utot = n * u
    W = n * a / (G + Utot)
    print(f'u per party per unit {float(u):.1e}: G={float(G):.3e}, U={float(Utot):.1e}: work at common cap '
          f'{float(W):.2f} (cap {float(W/n):.4f}), ceiling n*a/G {float(n*a/G):.2f}')
u, u2 = F(5, 10**6), F(5, 10**7)
gain = n * a / (G + n * u2) - n * a / (G + n * u)
print(f'stake lowering u from {float(u):.1e} to {float(u2):.1e}: work gain {float(gain):.2f} units; bound n/G*(a/(G+U))*(U-U\') = '
      f'{float(n / G * (a / (G + n*u) * (n*u - n*u2))):.2f}')
