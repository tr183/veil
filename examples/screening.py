"""Cases that reach a decision: what screening does to the measured error (Section 11).
Run: python3 -I screening.py      (standard library; exact fractions)

1. The panel's wrongful chance w when the honest cases that reach a panel are selected: by honest authorizers' errors,
   and by adversarial seats that refuse at will (Section 7, after Proposition 7.1, and "Refusals go to review") and so
   choose which honest requests are referred. Inputs: eps_W = 1/100 and Jbar = 50 trials (Section 7, removal worked example).
2. The catch chance kappa = (1 - iota) pi_A g (Section 7, "Removal on incrimination") when interception and the panel's
   power are not independent across kinds of attempt: the product of marginals against the joint chance, and the least-incriminating class.
3. The wrongful-finding budget eps_W* = w J_beta(T) (cf. Proposition 7.15(a)) when adversarial seats refuse at will:
   the refusal chance of an honest request rises from 0.0199 to 0.1340 (k = 2), as the paper's own framing window uses
   (Section 7, removal worked example: 2,513 rounds, or 373 when adversarial authorizers frame; 50/0.1340 = 373), and w rises by the selection of section 1.
"""
from fractions import Fraction as F


def f(x, k=4):
    return f'{float(x):.{k}g}'


print('== 1. Wrongful findings on the honest cases that reach a panel')
epsW, Jbar = F(1, 100), 50
charge = epsW / Jbar
# two classes of honest request: ordinary, and suspicious-looking (shares 9/10 and 1/10)
share = {'ordinary': F(9, 10), 'suspicious': F(1, 10)}
w = {'ordinary': F(1, 10 ** 4), 'suspicious': F(1, 10 ** 3)}
refuse_honest = {'ordinary': F(1, 100), 'suspicious': F(1, 10)}       # an honest authorizer's refusal chance by class
avg_planted = sum(share[c] * w[c] for c in share)
print(f' charge per trial eps_W/Jbar = {f(charge)}')
print(f' w measured on planted honest cases drawn like all honest requests: {f(avg_planted)} (meets the charge: '
      f'{avg_planted <= charge})')
# honest authorizers' refusals select suspicious-looking cases
ref = {c: share[c] * refuse_honest[c] for c in share}
post = sum(ref[c] * w[c] for c in share) / sum(ref.values())
print(f' w on the cases honest authorizers' + "'" + f' refusals send to a panel: {f(post)} (meets the charge: {post <= charge});'
      f' lifetime over {Jbar} trials up to {f(Jbar * post)} against eps_W = {f(epsW)}')
# adversarial seats refusing at will pick the class with the largest w
adv = max(w.values())
print(f' w when adversarial seats choose which honest requests are refused: {f(adv)}; lifetime over {Jbar} trials up to'
      f' {f(Jbar * adv)}, {f(Jbar * adv / epsW, 3)} times eps_W')
print(' So w is certified per class of honest request, and the largest bound is used, as the least detectable class'
      ' governs pi_j (Section 7, "Classes"); a class is defined by what the authorizers and review see.')

print('\n== 2. The catch chance: product of marginals against the joint chance')
# two kinds of attempt, equally common: obvious (authorizers intercept 0.99, panel finds 0.95), subtle (0.5, 0.2)
kinds = {'obvious': (F(1, 2), F(99, 100), F(95, 100)), 'subtle': (F(1, 2), F(1, 2), F(1, 5))}
inter = sum(p * a for p, a, g in kinds.values())
g_all = sum(p * g for p, a, g in kinds.values())                    # power on planted guilty cases drawn like attempts
g_obv = kinds['obvious'][2]                                          # power on planted guilty cases that are obvious
joint = sum(p * a * g for p, a, g in kinds.values())                # chance an attempt is intercepted and found
print(f' interception {f(inter)}; panel power on guilty cases drawn like attempts {f(g_all)}, on obvious ones {f(g_obv)}')
print(f' product with the first: {f(inter * g_all)}; with the second: {f(inter * g_obv)}; joint (end to end): {f(joint)}')
print(f' per kind, end to end: obvious {f(kinds["obvious"][1] * kinds["obvious"][2])}, subtle'
      f' {f(kinds["subtle"][1] * kinds["subtle"][2])}: the subtle kind governs (Section 10, the conditions after Proposition 10.5), at {f(kinds["subtle"][1] * kinds["subtle"][2])}')
print(' The product can be above or below the joint chance; planted attempts run through interception, referral and'
      ' trial measure kappa per class directly, with no independence between the stages.')

print('\n== 3. The wrongful-finding budget eps_W* = w J_beta(T) (cf. Proposition 7.15(a)), when seats refuse at will')
from math import exp, lgamma, log, log1p


def j_beta(T, p, beta):
    """Least J with P(N > J) <= beta for N ~ binomial(T, p) (exact sum of the pmf)."""
    tail, J = 1.0, -1
    while tail > beta:
        J += 1
        tail -= exp(lgamma(T + 1) - lgamma(J + 1) - lgamma(T - J + 1) + J * log(p) + (T - J) * log1p(-p))
    return J


f_h, q = 0.01, 0.06            # honest authorizer's refusal chance; adversary's seat share q-bar (Section 7 worked example)
beta = 1e-3
for k in (2, 3):
    psi = 1 - (1 - f_h) ** k                      # Section 7: honest authorizers only
    psi_q = 1 - (1 - (q + (1 - q) * f_h)) ** k    # a seat refuses if adversarial (at will) or honest and wrong
    print(f' k = {k}: refusal chance of an honest request {psi:.4f} (Section 7) against {psi_q:.4f} with adversarial seats'
          f' refusing (per-seat 0.0694, as the worked example of Section 7 uses)')
    for T in (100, 1000, 10000):
        J0, J1 = j_beta(T, psi, beta), j_beta(T, psi_q, beta)
        print(f'   T = {T:>6,}: J_beta {J0:>4} -> {J1:>5}; eps_W* at w = 1.376e-4: {1.376e-4 * J0:.3g} -> {1.376e-4 * J1:.3g};'
              f' at the selected-class w = 1e-3: {1e-3 * J1:.3g}')
print(' Every refusal referred; beta = 1e-3. The adversary sets both factors of eps_W*: through its seats it raises the'
      ' number of trials an honest party faces, and by choosing which honest requests to refuse it raises w per trial.')
