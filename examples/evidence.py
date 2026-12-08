"""Evidence about blind rounds counts draws of the common cause, not plants
(Section 7, "Configurations re-drawn by batch"; Proposition 8.3). Run: python3 -I evidence.py

Inputs are the worked example's (Sections 7, 8 and 10): s = 1/100, q = 6/100, d = 9/10, gamma = 1/1000,
n = 100, m = 6, delta = 1/1000 with delta_s = delta/6, allowance L = 9/1000, allotment a = L/100, records 90 x 1e-7 and
10 x 1e-5, demand 1 per party (total 100).
"""
from fractions import Fraction as F
import math

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rhoA = q + (1 - q) * (1 - d)
n, m = 100, 6
L = F(9, 1000)
a_t = L / 100
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)
ds = F(1, 6000)
A = math.log(6000)            # a = ln(1/delta_s)


def zero_event_bound(N):
    """Least valid level-delta_s upper bound on a chance after N independent draws with no event: 1 - delta_s^(1/N)."""
    return 1.0 if N == 0 else 1 - math.exp(-A / N)


def least_N(x):
    """Least N with (1 - x)^N <= delta_s (the arithmetic of Veil.lock_iff), checked at 60 digits."""
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    lx = (1 - Decimal(x.numerator) / Decimal(x.denominator)).ln()
    ld = (Decimal(ds.numerator) / Decimal(ds.denominator)).ln()
    N = math.ceil(float(ld / lx))
    while N * lx > ld:
        N += 1
    while N > 0 and (N - 1) * lx <= ld:
        N -= 1
    return N


print("== Draws needed, and what one draw a round gives")
for x in (F(1, 100), F(1, 1000), F(1, 10**6)):
    print(f"   certify {float(x):g} with no blind draw seen: N = {least_N(x)} draws")
for N in (10, 100, 866, 900):
    b = zero_event_bound(N)
    print(f"   after N = {N} draws with none blind: bound >= {b:.5f}; check a/(N+a) = {A / (N + A):.5f} <= it: {A / (N + A) <= b}")
N866 = least_N(F(1, 100))
print(f"   batches a round needed to reach N = {N866} within 100 rounds: B = {math.ceil(N866 / 100)}")

print()
print("== The cap when s-bar is what 100 single draws certify (k = 2)")
for sb in (0.01, zero_event_bound(100)):
    io = sb + (1 - sb) * float(rhoA) ** 2
    cap = float(a_t) / (float(g) * io * m + float(U))
    print(f"   s-bar = {sb:.4f}: escape {io:.4f}, common cap {cap:.4f}, total work {n * cap:.2f}")

print()
print("== Generations: the most constant work W over T rounds, W * sum_t phi_t <= L (Proposition 8.1(a))")
gm = float(g) * m / n                      # gamma * m / n
Lf = float(L)


def wmax_const(T, sval=0.01):
    return min(100.0, Lf / (gm * sval * T))


def wmax_evidence(T, N0, B):
    tot = sum(zero_event_bound(N0 + B * t) for t in range(T))   # phi_t / (gamma m / n) = s-bar_t, the least valid bound
    return min(100.0, Lf / (gm * tot)), tot


for T in (100, 10**4, 10**6):
    line = f"   T = {T:>7}: constant s = 1/100: W <= {wmax_const(T):8.4f}"
    for (N0, B) in ((866, 1), (866, 10), (0, 10)):
        w, tot = wmax_evidence(T, N0, B)
        line += f" | N0={N0},B={B}: W <= {w:7.2f}"
    print(line)
# the closed form of the sum: (a/B) ln((N0 + B T + a)/(N0 + a)) approximately
for T in (10**4, 10**6):
    N0, B = 866, 10
    w, tot = wmax_evidence(T, N0, B)
    approx = (A / B) * math.log((N0 + B * T + A) / (N0 + A))
    lower = sum(A / (N0 + B * t + A) for t in range(T))
    print(f"   T = {T}: sum of s-bar_t = {tot:.4f}; sum of its lower bounds a/(N_t+a) = {lower:.4f}; "
          f"(a/B) ln((N0+BT+a)/(N0+a)) = {approx:.4f}")

print()
print("== Necessity: s-bar_t >= a/(N_t + a), so a finite sum of s-bar_t needs sum 1/N_t finite")
for name, Nfun in (("N_t = 10 t", lambda t: 10 * t), ("N_t = 10 t (ln t)^2", lambda t: 10 * t * math.log(t) ** 2)):
    part = [sum(A / (Nfun(t) + A) for t in range(3, 10**k)) for k in (4, 5, 6)]
    print(f"   {name}: partial sums of a/(N_t+a) from t=3 to 10^4, 10^5, 10^6: " + ", ".join(f"{p:.4f}" for p in part))

print()
print("== How long the worked example's work 29.04 a round can last on evidence alone (N0 = 866, B = 10)")
target = float(n) * float(a_t) / (float(g) * float(s + (1 - s) * rhoA ** 2) * m + float(U))
N0, B = 866, 10
tot, T = 0.0, 0
while True:
    tot += zero_event_bound(N0 + B * T)
    T += 1
    if Lf / (gm * tot) < target:
        break
print(f"   work {target:.2f} a round: the floor's sum first exceeds L/W after T = {T} rounds")
print(f"   for comparison, at the constant floor s = 1/100 the same work fits L for {math.floor(Lf / (gm * 0.01 * target))} rounds")

print()
print("== If s-bar is certified as two bounds (configuration part from batches, world part from rounds)")
# Section 10 step 1 splits delta/2 evenly over the bottleneck's bounds: three bounds and one class give delta/6 each.
# A fourth bound gives delta/8 each.
ds = F(1, 8000)
A = math.log(8000)
N8 = least_N(F(1, 100))
print(f"   delta_s = 1/8000: certify 1/100 with no blind draw seen: N = {N8} draws; nine batches a round for 100 rounds"
      f" give 900 >= {N8}: {900 >= N8}")
print(f"   after N = 100 draws with none blind: bound >= {zero_event_bound(100):.4f}")
