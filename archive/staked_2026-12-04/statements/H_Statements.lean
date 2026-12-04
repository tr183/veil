/-
Upside study, round 4 (H): care against concealment under the final design. STATEMENTS ONLY, written before any
proof (3 December 2026). Each is reread against the claim it serves as a separate step (out/H_REREAD.txt) before any
proof is written. The proofs go in H_Rules.lean, which must repeat every statement verbatim.

Reading guide. A released option o is a line b_o - F_o * V in the stake's range V: b_o its value at V = 0 (work credit,
reward credit, quality credit, less its cost), F_o the chance that it is charged. Withholding is the line 0 - 0 * V.
Lean has no probability here: laws, independence and expectations are in the text (H_ROUND4.md, section 2).

Map to the text (H_ROUND4.md / H_TEXT_BLOCKS.md):
  Proposition 23: care_beats_iff, care_unique_iff, lower_bound_iff, upper_bound_iff, blocked, vertex,
                  affine_factor, exp_factor
  Proposition 24: gap_formula, theta_iff, unremovable, screening, selection_limit, copy_without_requirement,
                  copy_blocks
  Proposition 25: charge_monotone
  Proposition 26: period_escape_anti, escape_pow_anti, audits_help, detect_mono, reward_shift
  Proposition 27: cara_ge, cara_strict_mono, cara_sign, cara_withhold
  Proposition 28: arm_contrasts, keep_rule, payoff_free_arm
-/
import Mathlib

namespace H4

open Finset

-- (1) Proposition 23: care's line is above o's line at V exactly when (F_o - F_g) V exceeds o's head start b_o - b_g.
theorem care_beats_iff (bg bo Fg Fo V : ℝ) :
    bo - Fo * V < bg - Fg * V ↔ bo - bg < (Fo - Fg) * V

-- (2) Proposition 23: over any finite set of options, care g is the unique best choice exactly when it beats every
-- other option in the sense of (1).
theorem care_unique_iff {ι : Type*} (b F : ι → ℝ) (g : ι) (V : ℝ) :
    (∀ o, o ≠ g → b o - F o * V < b g - F g * V) ↔ (∀ o, o ≠ g → b o - b g < (F o - F g) * V)

-- (3) Proposition 23: an option charged more often than care (t > 0) gives a lower bound on V.
theorem lower_bound_iff (t s V : ℝ) (ht : 0 < t) : s < t * V ↔ s / t < V

-- (4) Proposition 23: an option charged less often than care (t < 0), withholding included, gives an upper bound on V.
theorem upper_bound_iff (t s V : ℝ) (ht : t < 0) : s < t * V ↔ V < s / t

-- (5) Proposition 23: an option charged exactly as often as care, with a head start s >= 0, is never beaten.
theorem blocked (t s V : ℝ) (ht : t = 0) (hs : 0 ≤ s) : ¬ (s < t * V)

-- (6) Proposition 23 (b): the vertex lemma. As a function of one route's level x in [0, 1], the payoff is
-- a + b x + K * (product of escape factors), with K = mu V >= 0 and each factor convex, nondecreasing and nonnegative
-- on [0, 1]; its largest value on [0, 1] is at x = 0 or x = 1.
theorem vertex (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hconv : ∀ i, ConvexOn ℝ (Set.Icc (0:ℝ) 1) (f i))
    (hmono : ∀ i, MonotoneOn (f i) (Set.Icc (0:ℝ) 1))
    (hnn : ∀ i, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f i x)
    (a b K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    a + b * x + K * ∏ i ∈ Finset.range n, f i x
      ≤ max (a + b * 0 + K * ∏ i ∈ Finset.range n, f i 0) (a + b * 1 + K * ∏ i ∈ Finset.range n, f i 1)

-- (7) Proposition 23 (b): a release-time escape factor 1 - d(1 - s x)(...) is affine in x with a nonnegative slope.
theorem affine_factor (c d : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => d + c * x) ∧ MonotoneOn (fun x => d + c * x) (Set.Icc (0:ℝ) 1)

-- (8) Proposition 23 (b): the in-use escape factor under partial dormancy, Q^(1 - x) = exp((-log Q) x + log Q), is
-- exp(c x + d) with c >= 0: convex, nondecreasing, positive.
theorem exp_factor (c d : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => Real.exp (c * x + d)) ∧
      MonotoneOn (fun x => Real.exp (c * x + d)) (Set.Icc (0:ℝ) 1) ∧ ∀ x, 0 < Real.exp (c * x + d)

-- (9) Proposition 24: the gap in charge chances between an option with defect rate muA, charged when defective with
-- chance piA, and care (mug, pi0), with false charges eps on sound successors.
theorem gap_formula (muA piA mug pi0 eps : ℝ) :
    (muA * piA + (1 - muA) * eps) - (mug * pi0 + (1 - mug) * eps) = muA * (piA - eps) - mug * (pi0 - eps)

-- (10) Proposition 24: with no false charges and piA = pi0 (1 - theta), the gap is positive exactly when
-- theta < 1 - mug / muA.
theorem theta_iff (muA mug pi0 θ : ℝ) (hpi : 0 < pi0) (hmu : 0 < muA) :
    0 < muA * (pi0 * (1 - θ)) - mug * pi0 ↔ θ < 1 - mug / muA

-- (11) Proposition 24: if the detection p that no route removes satisfies muA (p - eps) > mug (1 - eps), every route
-- set leaves a positive gap.
theorem unremovable (muA mug piA pi0 p eps : ℝ) (hp : p ≤ piA) (hpi0 : pi0 ≤ 1)
    (hmug : 0 ≤ mug) (hmuA : 0 ≤ muA) (h : mug * (1 - eps) < muA * (p - eps)) :
    0 < muA * (piA - eps) - mug * (pi0 - eps)

-- (12) Proposition 24: screening on a signal of detection dV never raises the defect rate of the one released.
theorem screening (μ dV : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hd0 : 0 ≤ dV) (hd1 : dV ≤ 1) (hlt : μ * dV < 1) :
    μ * (1 - dV) / (1 - μ * dV) ≤ μ

-- (13) Proposition 24: with n candidates, the chance of a charge is (1 - z^n) y + z^n y': z the chance that a
-- candidate fails what the parent sees, y the charge chance of the one released when some candidate passes, y' >= y
-- the charge chance of the one released when none passes. It is at least its limit y.
theorem selection_limit (y y' z : ℝ) (n : ℕ) (hz0 : 0 ≤ z) (hy : y ≤ y') :
    y ≤ (1 - z ^ n) * y + z ^ n * y'

-- (14) Proposition 24: without the work requirement, a copy earns J(1 - gw) and the credit phi R and is charged with
-- eps; care beats it exactly when (Fg - eps) V < gw J + Rq - Delta, and the credit R cancels.
theorem copy_without_requirement (J gw φ R Δ Rq Fg eps V : ℝ) :
    J * (1 - gw) + φ * R - eps * V < J + φ * R - Δ + Rq - Fg * V ↔ (Fg - eps) * V < gw * J + Rq - Δ

-- (15) Proposition 24: so if the new work and the quality credit do not cover care's cost, no V >= 0 makes care beat
-- the copy (when care is charged at least as often as a copy).
theorem copy_blocks (J gw φ R Δ Rq Fg eps V : ℝ) (hV : 0 ≤ V) (hF : eps ≤ Fg) (hw : gw * J + Rq ≤ Δ) :
    ¬ (J * (1 - gw) + φ * R - eps * V < J + φ * R - Δ + Rq - Fg * V)

-- (16) Proposition 25: as V rises, the charge chance of the best option never rises. If option a is at least as good
-- as option a' at V, and a' at least as good as a at V' > V, then F_{a'} <= F_a.
theorem charge_monotone (ba Fa bb Fb V V' : ℝ) (hV : V < V')
    (h1 : bb - Fb * V ≤ ba - Fa * V) (h2 : ba - Fa * V' ≤ bb - Fb * V') : Fb ≤ Fa

-- (17) Proposition 26: the per-period escape (1 - lam) x falls as the rate lam rises (x the audit factor in [0, 1]).
theorem period_escape_anti (lam lam' x : ℝ) (hx0 : 0 ≤ x) (hl : lam ≤ lam') :
    (1 - lam') * x ≤ (1 - lam) * x

-- (18) Proposition 26: escape over H periods, q^H, falls as q falls and as H grows (q in [0, 1]).
theorem escape_pow_anti (q q' : ℝ) (H H' : ℕ) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) (hH : H ≤ H') :
    q ^ H' ≤ q' ^ H

-- (19) Proposition 26: audits never lower detection in use: ((1 - lam)(1 - a))^H <= (1 - lam)^H for a, lam in [0, 1].
theorem audits_help (lam a : ℝ) (H : ℕ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((1 - lam) * (1 - a)) ^ H ≤ (1 - lam) ^ H

-- (20) Proposition 26: the chance that a defect is charged, 1 - (1 - D) Q, rises with release detection D and falls
-- with the escape in use Q.
theorem detect_mono (D D' Q Q' : ℝ) (hD : D ≤ D') (hD1 : D' ≤ 1) (hQ0 : 0 ≤ Q') (hQ : Q' ≤ Q) :
    1 - (1 - D) * Q ≤ 1 - (1 - D') * Q'

-- (21) Proposition 26: moving delta of the range from the loss L to the credit R, at the same V, raises the value of a
-- careful release by exactly phi delta, so the bound that withholding sets moves up.
theorem reward_shift (J φ R Δ Rq Fg L D δ : ℝ) :
    (J + φ * (R + δ) - Δ + Rq - Fg * ((L - φ * δ) + φ * ((R + δ) + D)))
      - (J + φ * R - Δ + Rq - Fg * (L + φ * (R + D))) = φ * δ

-- (22) Proposition 27: risk aversion (CARA, r > 0) never makes a charge chance F weigh less than F V.
theorem cara_ge (r F V : ℝ) (hr : 0 < r) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    F * V ≤ Real.log (1 + F * (Real.exp (r * V) - 1)) / r

-- (23) Proposition 27: under CARA the weight of a charge rises strictly with its chance (V > 0).
theorem cara_strict_mono (r V F F' : ℝ) (hr : 0 < r) (hV : 0 < V) (hF0 : 0 ≤ F) (hFF : F < F') :
    Real.log (1 + F * (Real.exp (r * V) - 1)) / r < Real.log (1 + F' * (Real.exp (r * V) - 1)) / r

-- (24) Proposition 27: so the sign of a gap in charge chances is the same for a risk-averse parent.
theorem cara_sign (r V F F' : ℝ) (hr : 0 < r) (hV : 0 < V) (hF0 : 0 ≤ F) (hF'0 : 0 ≤ F') :
    Real.log (1 + F * (Real.exp (r * V) - 1)) / r < Real.log (1 + F' * (Real.exp (r * V) - 1)) / r ↔ F < F'

-- (25) Proposition 27: a careful release that beats withholding for a CARA parent beats it for a risk-neutral one;
-- risk aversion only moves the withholding bound down.
theorem cara_withhold (b r F V : ℝ) (hr : 0 < r) (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (h : 0 < b - Real.log (1 + F * (Real.exp (r * V) - 1)) / r) : 0 < b - F * V

-- (26) Proposition 28: in the linear response model y0 + w I n + (1 - w) p + o v + u l (I the pull of an
-- instruction, n = 1 when the arm's text asks for care, p the payoff channel's pull, v = 1 for a review announced
-- with its consequence left open, l = 1 when a loss is announced), the arms' contrasts: rule only against no loss gives
-- w I; stake against lottery (same instruction, a loss announced in both) gives (1 - w) P; announced review against no
-- loss gives o; stake against rule only gives (1 - w) P + u.
theorem arm_contrasts (y0 w I o u P : ℝ) :
    let Y := fun (n p v l : ℝ) => y0 + w * I * n + (1 - w) * p + o * v + u * l
    Y 1 0 0 0 - Y 0 0 0 0 = w * I ∧ Y 1 P 0 1 - Y 1 0 0 1 = (1 - w) * P ∧
      Y 0 0 1 0 - Y 0 0 0 0 = o ∧ Y 1 P 0 1 - Y 1 0 0 0 = (1 - w) * P + u

-- (27) Proposition 28: the rule for keeping the stake. With v > 0 the value of one unit of effect, a lower bound LB on
-- the stake's effect over the rule-only arm justifies the extra cost Cs - Cr exactly when LB >= (Cs - Cr) / v.
theorem keep_rule (v LB Cs Cr : ℝ) (hv : 0 < v) : Cs - Cr ≤ v * LB ↔ (Cs - Cr) / v ≤ LB

-- (28) Proposition 28: an arm that adds the same amount kappa to every option's payoff (kappa = 0 for a rule with no
-- consequence or a review that leads to nothing) leaves every best choice of a payoff-weighing parent unchanged.
theorem payoff_free_arm {ι : Type*} (b F : ι → ℝ) (V κ : ℝ) (o : ι) :
    (∀ o', b o' - F o' * V ≤ b o - F o * V) ↔ (∀ o', b o' - F o' * V + κ ≤ b o - F o * V + κ)

end H4
