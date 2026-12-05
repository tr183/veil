"""Pooled rewards (lever 74; Section 9.3, after Proposition 9.5). Run: python3 -I pooled_levers.py
(needs numpy and scipy)

N candidates; care on a candidate costs 1 and lowers its chance of a failed assessment from 0.10 to 0.02; outcomes
independent; the developer chooses for all candidates at once. A rule pays w(j) in [0, B] on j failures. The smallest B
at which care on every candidate is a best choice:
  - a separate reward for each candidate: 12.5 N;
  - paid only if none fails: B = max_k (N - k) / (P_N(0) - P_k(0));
  - best rule on the number of failures: a linear program in (w, B).
P_k is the law of the failures when k candidates get care. A shared blind round of chance s, in which no failure is
found whatever the care, multiplies each fund by 1/(1 - s) (checked at s = 5% for the last column).
"""
import numpy as np
from scipy.optimize import linprog
from scipy.stats import binom


def law(N, k, pg=0.02, pn=0.10):
    a = binom.pmf(np.arange(k + 1), k, pg)
    b = binom.pmf(np.arange(N - k + 1), N - k, pn)
    return np.convolve(a, b)  # length N + 1


def best_rule(N, s=0.0):
    PN = law(N, N)
    # variables: w_0..w_N, B ; minimize B
    nv = N + 2
    A_ub, b_ub = [], []
    for k in range(N):
        Pk = law(N, k)
        # (1-s)(E_N w - E_k w) >= N - k  ->  -(1-s)(PN - Pk) . w <= -(N - k)
        row = np.zeros(nv)
        row[:N + 1] = -(1 - s) * (PN - Pk)
        A_ub.append(row)
        b_ub.append(-(N - k))
    for j in range(N + 1):  # w_j - B <= 0
        row = np.zeros(nv)
        row[j] = 1
        row[-1] = -1
        A_ub.append(row)
        b_ub.append(0)
    cobj = np.zeros(nv)
    cobj[-1] = 1
    res = linprog(cobj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(0, None)] * nv, method='highs')
    return res.fun, float(PN @ res.x[:N + 1])


def none_fails(N):
    P0N = law(N, N)[0]
    B = max((N - k) / (P0N - law(N, k)[0]) for k in range(N))
    return B, B * P0N


print('N | separate | only if none fails (fund, mean paid) | best rule on the count (fund, mean paid)')
for N in (1, 10, 20, 40, 80):
    B2, m2 = none_fails(N)
    B3, m3 = best_rule(N)
    print(f'{N:>2} | {12.5 * N:8.1f} | {B2:8.1f}, {m2:6.1f} | {B3:8.1f}, {m3:6.1f}')
B3s, _ = best_rule(80, s=0.05)
print(f'N = 80, shared blind round s = 5%: best rule fund {B3s:.1f} (= {best_rule(80)[0]:.1f}/(1 - 0.05) = '
      f'{best_rule(80)[0] / 0.95:.1f})')
