"""Pooled rewards, the best rule on the count solved exactly (Section 9.3; companion of pooled_levers.py).
Run: python3 -I examples/pooled_lp_exact.py   (standard library only)

The linear program of pooled_levers.py: minimize B over rules w_0..w_N in [0, B] such that care on every candidate
is a best choice, (P_N - P_k) . w >= N - k for every k < N, where P_k is the law of the failures when k of the N
candidates get care (failure 1/10 without care, 2/100 with it). scipy's HiGHS (pooled_levers.py) finds the basis:
the rule pays B on fewer than t failures, a share x of B on exactly t, nothing on more, and the binding constraints
are k = 0 and k = N - 1 (t = 2 for N = 40, t = 3 for N = 80). Here the basis is solved in exact rationals and
certified: the primal point is checked against every constraint, and a dual point (y_0, y_{N-1}) >= 0 with
c_j = y_0 (P_N - P_0)_j + y_{N-1} (P_N - P_{N-1})_j >= 0 for j < t, <= 0 for j >= t, and sum_{j<t} c_j = 1 has
the same objective y_0 N + y_{N-1}, so by weak duality no rule needs a smaller fund. Veil.EntryII.pooled_lp_40 and
pooled_lp_80 check the same certificate in Lean.
"""
from fractions import Fraction as F
from math import comb


def law(N, k):
    a = [F(comb(k, i)) * F(2, 100) ** i * F(98, 100) ** (k - i) for i in range(k + 1)]
    b = [F(comb(N - k, i)) * F(1, 10) ** i * F(9, 10) ** (N - k - i) for i in range(N - k + 1)]
    c = [F(0)] * (N + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def solve(N, t):
    L = [law(N, k) for k in range(N + 1)]
    d = [[L[N][j] - L[k][j] for j in range(N + 1)] for k in range(N)]
    S = {k: sum(d[k][:t]) for k in (0, N - 1)}
    # B S_k + x B d_kt = N - k for k = 0, N - 1; unknowns B and u = x B
    a11, a12, b1 = S[0], d[0][t], F(N)
    a21, a22, b2 = S[N - 1], d[N - 1][t], F(1)
    det = a11 * a22 - a12 * a21
    B = (b1 * a22 - a12 * b2) / det
    u = (a11 * b2 - b1 * a21) / det
    w = [B] * t + [u] + [F(0)] * (N - t)
    assert 0 <= u <= B
    for k in range(N):
        assert sum(d[k][j] * w[j] for j in range(N + 1)) >= N - k, k
    # dual: y0 d_0t + y1 d_{N-1,t} = 0 and sum_{j<t} (y0 d_0j + y1 d_{N-1,j}) = 1
    # solve [[a12, a22], [a11, a21]] (y0, y1) = (0, 1)
    m11, m12, m21, m22 = a12, a22, a11, a21
    dd = m11 * m22 - m12 * m21
    y0 = (0 * m22 - m12 * 1) / dd
    y1 = (m11 * 1 - 0 * m21) / dd
    assert y0 >= 0 and y1 >= 0
    c = [y0 * d[0][j] + y1 * d[N - 1][j] for j in range(N + 1)]
    assert all(c[j] >= 0 for j in range(t)) and all(c[j] <= 0 for j in range(t, N + 1))
    assert sum(c[:t]) == 1
    assert y0 * N + y1 == B
    return B, u / B, y0, y1


for N, t in ((40, 2), (80, 3)):
    B, x, y0, y1 = solve(N, t)
    print(f'N = {N}: least fund B = {float(B):.10f} (exact rational, {len(str(B.numerator))}-digit numerator, '
          f'{len(str(B.denominator))}-digit denominator); rule pays B on fewer than {t} failures, '
          f'{float(x):.6f} B on {t}; dual y_0 = {float(y0):.6f}, y_{N - 1} = {float(y1):.6f}; certified')
