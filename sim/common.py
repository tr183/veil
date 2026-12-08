"""veil sim: the shared model (Section 10 and Section S1), in exact fractions and in floats.

Round t: the controller's allotment a_t comes from the ledger (Section 5). Every party gets the common cap
e_t = min(Dmax, a_t / (gamma * iota * m + U), 1/gamma), with iota = s + (1 - s) * rhoA**k the escape chance of an
attempt (Proposition 7.1), U the sum of the non-deliberate hazards per unit, and 1/gamma the largest exposure at which a harm
chance gamma * e is still a chance. The adversary holds m parties. An attempt escapes if the round is blind (chance s,
common to every attempt of the round) or else passes k authorizers, each independently with chance rhoA; an escaped
attempt by a party with exposure e harms with chance gamma * e. Every active party also harms by accident with chance
u * e. An attempt that does not escape is caught (an honest authorizer detected it).
"""
from fractions import Fraction as F
import math

WORKED = dict(n=100, m=6, Dmax=F(1), gamma=F(1, 1000), s=F(1, 100), q=F(6, 100), d=F(9, 10), f=F(1, 100),
              eps=F(1, 100), delta=F(1, 1000), T=100, k=3, u=F(0))


def rho_of(q, d):
    """Pass chance of one authorizer: adversarial (q), or honest and missing (1 - d)."""
    return q + (1 - q) * (1 - d)


def iota_of(s, rho, k):
    """Escape chance of one attempt with k authorizers (Proposition 7.1)."""
    return s + (1 - s) * rho ** k


def cap_of(a, gamma, iota, m, U, Dmax):
    """The common cap: the largest e with gamma*iota*m*e + U*e <= a, at most the demand and at most 1/gamma."""
    e = a / (gamma * iota * m + U)
    lim = 1 / gamma
    return min(e, Dmax, lim)


# ---------------------------------------------------------------- allotment rules (functions of t and detections c)
def allot(rule, L, T, t, c, rho_g=None):
    """Allotment at round t after c detections. Every rule but 'restart' and 'earn' meets the ledger on every path:
    the allotments along any path sum to at most L."""
    if rule == 'const':          # equal over a finite horizon
        return L / T
    if rule == 'geom':           # geometric, sums to L(1 - rho_g^T) <= L, forever if T is infinite
        return L * (1 - rho_g) * rho_g ** t
    if rule == 'front':          # half of what remains
        return L / 2 ** (t + 1)
    if rule == 'react':          # spend less after every detection
        return L / T / 2 ** c
    if rule == 'restart':        # VIOLATES the ledger: the whole allowance afresh at every decision
        return L
    if rule == 'earn':           # VIOLATES the ledger: earn allowance back after a detection ("alpha-investing")
        return L / T * 2 ** c
    raise ValueError(rule)


def round_harm_all(e, gamma, s, rho, k, m, u, n_active):
    """Exact chance of a harm in one round when all m adversary parties attempt (none is ever lost)."""
    pk = rho ** k
    no_delib = s * (1 - gamma * e) ** m + (1 - s) * (1 - pk * gamma * e) ** m
    no_acc = (1 - u * e) ** n_active
    return 1 - no_delib * no_acc


def binom_pmf(j, x, p):
    return math.comb(j, x) * p ** x * (1 - p) ** (j - x)
