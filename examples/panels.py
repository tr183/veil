"""Panel sizes of Section 7 under three charge sequences. Run: python3 -I examples/panels.py
A wrongful finding needs all k judges wrong, each independently with chance q_J; trial j is charged eps_W * g_j with
sum_j g_j <= 1; the least panel meeting the charge is k_j = ceil(ln(1/(eps_W g_j)) / ln(1/q_J))."""
import math

q, eps = 0.25, 0.01
N = 2_000_000
Z = sum(1 / ((j + 1) * math.log(j + 1) ** 2) for j in range(1, N)) + 1 / math.log(N + 1)  # tail by the integral
seqs = {
    '1/(j(j+1))': lambda j: 1 / (j * (j + 1)),
    '6/(pi^2 j^2)': lambda j: 6 / (math.pi ** 2 * j * j),
    '1/(Z (j+1) ln^2(j+1))': lambda j: 1 / (Z * (j + 1) * math.log(j + 1) ** 2),
}
def k(g):
    return math.ceil(math.log(1 / (eps * g)) / math.log(1 / q))
print('Z ~', round(Z, 3))
js = (1, 10, 100, 10**3, 10**4, 10**6, 10**9)
print('j'.ljust(24), *[str(j).rjust(10) for j in js])
for name, g in seqs.items():
    print(name.ljust(24), *[str(k(g(j))).rjust(10) for j in js])

# Proposition 7.11 (Section 7): judges wrong together with chance s_J per trial.
from fractions import Fraction as F
sJ, epsW, qJ = F(1, 10**6), F(1, 100), F(1, 4)
print('\ncommon cause s_J =', sJ, ', eps_W =', epsW, ', q_J =', qJ)
print('union-bound cap eps_W/s_J =', epsW / sJ)
J = 0
while epsW / ((J + 1) * (J + 2)) >= sJ:
    J += 1
print('decaying charges eps_W/(j(j+1)) stay >= s_J for the first', J, 'trials (sqrt(eps_W/s_J) ~', round(math.sqrt(epsW / sJ)), ')')
ind = math.log(1 - float(epsW)) / math.log(1 - float(sJ))
print('independent trials: cap log(1-eps)/log(1-s) ~', round(ind, 1))
# even charges of 2 s_J: J = eps_W/(2 s_J) trials, panels with (1 - s_J) q^k <= s_J
k = 0
while (1 - sJ) * qJ ** k > sJ:
    k += 1
print('even charges 2 s_J:', epsW / (2 * sJ), 'trials, each with a panel of', k, 'judges; per-trial chance <=', float(sJ + (1 - sJ) * qJ ** k))
