"""Search that does not pass the bottleneck (Propositions 7.14 and 7.15). Run: python3 -I search.py

Inputs are the worked example's (Sections 7 and 10): s = 1/100, q = 6/100, d = 9/10, gamma = 1/1000,
n = 100, m = 6, allotment a = (9/1000)/100, records 90 x 1e-7 and 10 x 1e-5, horizon T = 100. Exact fractions where
the quantity is rational; floats only for logarithms and powers with non-integer exponents.
"""
from fractions import Fraction as F
import math

s, q, d, g = F(1, 100), F(6, 100), F(9, 10), F(1, 1000)
rhoA = q + (1 - q) * (1 - d)
n, m, T = 100, 6, 100
a = F(9, 1000) / 100
L = F(9, 1000)
u = [F(1, 10**7)] * 90 + [F(1, 10**5)] * 10
U = sum(u)


def iota(k):
    return s + (1 - s) * rhoA ** k


def least_Q(rho, z):
    """Least integer Q with (1 - rho)^Q <= z (the arithmetic of Veil.lock_iff), checked exactly."""
    Q = math.ceil(math.log(1 / z) / (-math.log(1 - rho)))
    # exact check of the boundary with fractions
    while (1 - F(rho)) ** Q > F(z):
        Q += 1
    while Q > 0 and (1 - F(rho)) ** (Q - 1) <= F(z):
        Q -= 1
    return Q


def cap(c):
    return a / (c * m + U)


print("== Offline search against an exact copy of the checks")
for k in (2, 3):
    i = iota(k)
    print(f"k = {k}: escape of a random attempt iota = {i} = {float(i):.6f}")
    for z in (F(1, 20), F(1, 100)):
        Q = least_Q(i, z)
        print(f"   candidates for a passing one with chance >= {float(1 - z):.2f}: Q = {Q}"
              f"  ((1-iota)^Q = {float((1 - i) ** Q):.5f})")
print(f"at the blind-round floor alone (iota -> s = 1/100): Q = {least_Q(s, F(1, 20))} for 0.95")

print()
print("== What the certificate says and what happens, k = 2")
i2 = iota(2)
c_cert = g * i2
th = cap(c_cert)
print(f"certified c = gamma*iota = {float(c_cert):.4e}; common cap theta* = {th} ~ {float(th):.4f}; work {float(n * th):.2f}")
# an adversary with an exact copy submits only attempts that pass: escape 1 per attempt
haz_true = g * 1 * m * th                       # deliberate term per round with every adversarial party at the cap
haz_cert = c_cert * m * th
print(f"deliberate hazard per round: certified {float(haz_cert):.4e}, with an exact copy {float(haz_true):.4e}"
      f" (factor {float(haz_true / haz_cert):.2f} = 1/iota)")
p_true = 1 - (1 - float(haz_true)) ** T
print(f"chance of a harm within T = {T} rounds, adversary attempting every round with an exact copy: {p_true:.4f}"
      f"  (the ledger's bound L = {float(L)})")
# the cap the certificate should have given, if it measured the selected attempts' escape (tau = 1)
for tau in (i2, F(1, 10), F(1, 2), F(1)):
    c = g * max(i2, tau)
    print(f"   transfer rate tau = {float(tau):.4f}: cap {float(cap(c)):.4f}, total work {float(n * cap(c)):.2f}")

print()
print("== The same search through the bottleneck (each candidate is a debited attempt), k = 2")
# Section 7's removal example (examples/removal.py): r = 0.7219 when every refusal is referred
r = 0.7219
kappa = (1 - float(i2)) * r
eta = float(g * i2)                  # theta = 1
print(f"kappa = {kappa:.4f}, eta = {eta:.4e}: harm per life before removal at most eta/(eta+kappa) = {eta / (eta + kappa):.3e}")

print()
print("== Evidence cited, as ratios")
# Kutasov et al. (2025), Table 1: safety 0.89 default, 0.17 when the agent recreates the monitor's prompt.
# Their safety is a race p_aud/(p_aud + p_win): the ratio of unaudited success to audit per attempt is (1-S)/S.
for S in (0.89, 0.81, 0.17):
    print(f"   safety {S}: (1 - S)/S = {(1 - S) / S:.3f}")
print(f"   ratio of ratios, recreation vs default: {((1 - 0.17) / 0.17) / ((1 - 0.89) / 0.89):.1f}")
# Zou et al. (2023), Table 2 (arXiv:2307.15043v2): attack success rate (%) over 388 behaviors on closed models.
# "Behavior + GCG, Vicuna & Guanacos" is one suffix per behavior (one attempt); "+ Ensemble" counts a behavior as
# broken if any of several suffixes works (several attempts), so only the first row is a per-attempt transfer rate.
# PaLM-2 was sampled 8 times per behavior and counted broken if any sample was harmful, so it is left out here.
rows = {"GPT-3.5": (1.8, 47.4, 86.6), "GPT-4": (8.0, 29.1, 46.9), "Claude-1": (0.0, 37.6, 47.9),
        "Claude-2": (0.0, 1.8, 2.1)}
for k_, (base, one, ens) in rows.items():
    print(f"   {k_}: request alone {base}%, one transferred suffix {one}%, any of several {ens}%")
lo = min(v[1] for k_, v in rows.items() if k_ != "Claude-2")
hi = max(v[1] for v in rows.values())
print(f"   one suffix, three of four closed models: {lo}% to {hi}%; the fourth: {rows['Claude-2'][1]}%")
