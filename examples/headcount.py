"""Lever 161 (head count / one repeated test as independent support): what counting plants of one round as separate
draws costs, on veil's worked inputs (Section 7, worked example and "Configurations re-drawn by batch").
Run: python3 -I headcount.py"""
from fractions import Fraction as F
import math

gamma, m, a = F(1, 1000), 6, F(9, 100000)
U = F(90, 10**7) + F(10, 10**5)          # Section 10's U = 90e-7 + 10e-5
q, d = F(6, 100), F(9, 10)
rho = q + (1 - q) * (1 - d)               # 77/500
delta_s = F(1, 6000)

def escape(sbar, k=2):
    return sbar + (1 - sbar) * rho ** k

def cap(iota):
    return a / (gamma * iota * m + U)

N_true = 100                               # 100 rounds, one configuration a round: 100 draws of the common cause
bound_true = 1 - math.exp(math.log(float(delta_s)) / N_true)
print(f"rho_A = {rho} = {float(rho)}")
print(f"least valid bound on s-bar after {N_true} draws at delta_s = 1/6000: {bound_true:.4f}")
c_claim, c_true = cap(F(1, 100) + (1 - F(1, 100)) * rho ** 2), cap(F(bound_true).limit_denominator(10**9) + (1 - F(bound_true).limit_denominator(10**9)) * rho ** 2)
print(f"escape at k = 2: claimed (s = 1/100) {float(escape(F(1,100))):.6f}; valid {bound_true + (1-bound_true)*float(rho**2):.5f}")
print(f"common cap: claimed {float(c_claim):.4f}; valid {float(c_true):.4f}")
print(f"serving the claimed cap spends {float(c_claim / c_true):.3f} times the allotment on the valid bound")
