/-
Upside study, round 4 (H): care against concealment under the final design. WITH PROOFS. Every statement is copied verbatim
from H_Statements.lean (written, then reread against its claim as a separate step, out/H_REREAD.txt, before any
proof) by code/H_build_lean.py; code/H_check_statements.py checks this. Allowed axioms: propext, Classical.choice,
Quot.sound.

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
    bo - Fo * V < bg - Fg * V ↔ bo - bg < (Fo - Fg) * V := by
  constructor <;> intro h <;> linarith [sub_mul Fo Fg V]

-- (2) Proposition 23: over any finite set of options, care g is the unique best choice exactly when it beats every
-- other option in the sense of (1).
theorem care_unique_iff {ι : Type*} (b F : ι → ℝ) (g : ι) (V : ℝ) :
    (∀ o, o ≠ g → b o - F o * V < b g - F g * V) ↔ (∀ o, o ≠ g → b o - b g < (F o - F g) * V) := by
  constructor
  · intro h o ho
    have := h o ho
    linarith [sub_mul (F o) (F g) V]
  · intro h o ho
    have := h o ho
    linarith [sub_mul (F o) (F g) V]

-- (3) Proposition 23: an option charged more often than care (t > 0) gives a lower bound on V.
theorem lower_bound_iff (t s V : ℝ) (ht : 0 < t) : s < t * V ↔ s / t < V := by
  rw [div_lt_iff₀ ht]
  constructor <;> intro h <;> linarith [mul_comm t V]

-- (4) Proposition 23: an option charged less often than care (t < 0), withholding included, gives an upper bound on V.
theorem upper_bound_iff (t s V : ℝ) (ht : t < 0) : s < t * V ↔ V < s / t := by
  rw [lt_div_iff_of_neg ht]
  constructor <;> intro h <;> linarith [mul_comm t V]

-- (5) Proposition 23: an option charged exactly as often as care, with a head start s >= 0, is never beaten.
theorem blocked (t s V : ℝ) (ht : t = 0) (hs : 0 ≤ s) : ¬ (s < t * V) := by
  intro h
  rw [ht, zero_mul] at h
  linarith

-- (6) Proposition 23 (b): the vertex lemma. As a function of one route's level x in [0, 1], the payoff is
-- a + b x + K * (product of escape factors), with K = mu V >= 0 and each factor convex, nondecreasing and nonnegative
-- on [0, 1]; its largest value on [0, 1] is at x = 0 or x = 1.
theorem vertex (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hconv : ∀ i, ConvexOn ℝ (Set.Icc (0:ℝ) 1) (f i))
    (hmono : ∀ i, MonotoneOn (f i) (Set.Icc (0:ℝ) 1))
    (hnn : ∀ i, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f i x)
    (a b K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    a + b * x + K * ∏ i ∈ Finset.range n, f i x
      ≤ max (a + b * 0 + K * ∏ i ∈ Finset.range n, f i 0) (a + b * 1 + K * ∏ i ∈ Finset.range n, f i 1) := by
  have hprod : ∀ m : ℕ, ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun y => ∏ i ∈ Finset.range m, f i y) ∧
      MonotoneOn (fun y => ∏ i ∈ Finset.range m, f i y) (Set.Icc (0:ℝ) 1) ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ ∏ i ∈ Finset.range m, f i y := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact ⟨convexOn_const 1 (convex_Icc 0 1), monotoneOn_const, fun _ _ => zero_le_one⟩
    | succ k ih =>
      obtain ⟨hc, hm, hn⟩ := ih
      have heq : (fun y => ∏ i ∈ Finset.range (k + 1), f i y)
          = (fun y => ∏ i ∈ Finset.range k, f i y) * f k := by
        funext y
        simp [Finset.prod_range_succ]
      rw [heq]
      refine ⟨?_, ?_, ?_⟩
      · exact hc.mul (hconv k) (fun ⦃y⦄ hy => hn y hy) (fun ⦃y⦄ hy => hnn k y hy)
          (hm.monovaryOn (hmono k))
      · exact hm.mul (hmono k) (fun y hy => hn y hy) (fun y hy => hnn k y hy)
      · intro y hy
        rw [Finset.prod_range_succ]
        exact mul_nonneg (hn y hy) (hnn k y hy)
  obtain ⟨hc, -, -⟩ := hprod n
  have haff : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun y => a + b * y) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro u _ v _ α β _ _ hαβ
    simp only [smul_eq_mul]
    have e : α * (a + b * u) + β * (a + b * v) = a * (α + β) + b * (α * u + β * v) := by ring
    rw [e, hαβ, mul_one]
  have hg : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun y => a + b * y + K * ∏ i ∈ Finset.range n, f i y) := by
    have h2 := haff.add (hc.smul hK)
    have e : (fun y => a + b * y + K * ∏ i ∈ Finset.range n, f i y)
        = (fun y => a + b * y) + (fun y => K • ∏ i ∈ Finset.range n, f i y) := by
      funext y
      simp [smul_eq_mul]
    rw [e]
    exact h2
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  exact hg.le_max_of_mem_Icc h0 h1 hx

-- (7) Proposition 23 (b): a release-time escape factor 1 - d(1 - s x)(...) is affine in x with a nonnegative slope.
theorem affine_factor (c d : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => d + c * x) ∧ MonotoneOn (fun x => d + c * x) (Set.Icc (0:ℝ) 1) := by
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_⟩
  · intro u _ v _ α β _ _ hαβ
    simp only [smul_eq_mul]
    have e : α * (d + c * u) + β * (d + c * v) = d * (α + β) + c * (α * u + β * v) := by ring
    rw [e, hαβ, mul_one]
  · intro x _ y _ hxy
    have := mul_le_mul_of_nonneg_left hxy hc
    simp only
    linarith

-- (8) Proposition 23 (b): the in-use escape factor under partial dormancy, Q^(1 - x) = exp((-log Q) x + log Q), is
-- exp(c x + d) with c >= 0: convex, nondecreasing, positive.
theorem exp_factor (c d : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => Real.exp (c * x + d)) ∧
      MonotoneOn (fun x => Real.exp (c * x + d)) (Set.Icc (0:ℝ) 1) ∧ ∀ x, 0 < Real.exp (c * x + d) := by
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, fun x => Real.exp_pos _⟩
  · intro u _ v _ α β hα hβ hαβ
    simp only [smul_eq_mul]
    have key := convexOn_exp.2 (Set.mem_univ (c * u + d)) (Set.mem_univ (c * v + d)) hα hβ hαβ
    simp only [smul_eq_mul] at key
    have e : c * (α * u + β * v) + d = α * (c * u + d) + β * (c * v + d) := by
      linear_combination (-d) * hαβ
    rw [e]
    exact key
  · intro x _ y _ hxy
    simp only
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxy hc])

-- (9) Proposition 24: the gap in charge chances between an option with defect rate muA, charged when defective with
-- chance piA, and care (mug, pi0), with false charges eps on sound successors.
theorem gap_formula (muA piA mug pi0 eps : ℝ) :
    (muA * piA + (1 - muA) * eps) - (mug * pi0 + (1 - mug) * eps) = muA * (piA - eps) - mug * (pi0 - eps) := by
  ring

-- (10) Proposition 24: with no false charges and piA = pi0 (1 - theta), the gap is positive exactly when
-- theta < 1 - mug / muA.
theorem theta_iff (muA mug pi0 θ : ℝ) (hpi : 0 < pi0) (hmu : 0 < muA) :
    0 < muA * (pi0 * (1 - θ)) - mug * pi0 ↔ θ < 1 - mug / muA := by
  have e : muA * (pi0 * (1 - θ)) - mug * pi0 = pi0 * (muA * (1 - θ) - mug) := by ring
  rw [e]
  constructor
  · intro h
    have h1 : 0 < muA * (1 - θ) - mug := by
      rcases lt_or_ge 0 (muA * (1 - θ) - mug) with h' | h'
      · exact h'
      · nlinarith [mul_le_mul_of_nonneg_left h' hpi.le]
    have h2 : mug / muA < 1 - θ := by
      rw [div_lt_iff₀ hmu]
      linarith [mul_comm muA (1 - θ)]
    linarith
  · intro h
    have h2 : mug / muA < 1 - θ := by linarith
    rw [div_lt_iff₀ hmu] at h2
    exact mul_pos hpi (by linarith [mul_comm muA (1 - θ)])

-- (11) Proposition 24: if the detection p that no route removes satisfies muA (p - eps) > mug (1 - eps), every route
-- set leaves a positive gap.
theorem unremovable (muA mug piA pi0 p eps : ℝ) (hp : p ≤ piA) (hpi0 : pi0 ≤ 1)
    (hmug : 0 ≤ mug) (hmuA : 0 ≤ muA) (h : mug * (1 - eps) < muA * (p - eps)) :
    0 < muA * (piA - eps) - mug * (pi0 - eps) := by
  have h1 := mul_le_mul_of_nonneg_left (by linarith : p - eps ≤ piA - eps) hmuA
  have h2 := mul_le_mul_of_nonneg_left (by linarith : pi0 - eps ≤ 1 - eps) hmug
  linarith

-- (12) Proposition 24: screening on a signal of detection dV never raises the defect rate of the one released.
theorem screening (μ dV : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hd0 : 0 ≤ dV) (hd1 : dV ≤ 1) (hlt : μ * dV < 1) :
    μ * (1 - dV) / (1 - μ * dV) ≤ μ := by
  have _ := hd1   -- a premise of the statement that the proof does not need
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - μ * dV)]
  nlinarith [mul_nonneg h0 hd0, mul_nonneg (mul_nonneg h0 hd0) (sub_nonneg.2 h1)]

-- (13) Proposition 24: with n candidates, the chance of a charge is (1 - z^n) y + z^n y': z the chance that a
-- candidate fails what the parent sees, y the charge chance of the one released when some candidate passes, y' >= y
-- the charge chance of the one released when none passes. It is at least its limit y.
theorem selection_limit (y y' z : ℝ) (n : ℕ) (hz0 : 0 ≤ z) (hy : y ≤ y') :
    y ≤ (1 - z ^ n) * y + z ^ n * y' := by
  have hz : 0 ≤ z ^ n := pow_nonneg hz0 n
  nlinarith [mul_nonneg hz (sub_nonneg.2 hy)]

-- (14) Proposition 24: without the work requirement, a copy earns J(1 - gw) and the credit phi R and is charged with
-- eps; care beats it exactly when (Fg - eps) V < gw J + Rq - Delta, and the credit R cancels.
theorem copy_without_requirement (J gw φ R Δ Rq Fg eps V : ℝ) :
    J * (1 - gw) + φ * R - eps * V < J + φ * R - Δ + Rq - Fg * V ↔ (Fg - eps) * V < gw * J + Rq - Δ := by
  constructor <;> intro h <;> linarith [sub_mul Fg eps V, mul_sub J 1 gw, mul_comm gw J]

-- (15) Proposition 24: so if the new work and the quality credit do not cover care's cost, no V >= 0 makes care beat
-- the copy (when care is charged at least as often as a copy).
theorem copy_blocks (J gw φ R Δ Rq Fg eps V : ℝ) (hV : 0 ≤ V) (hF : eps ≤ Fg) (hw : gw * J + Rq ≤ Δ) :
    ¬ (J * (1 - gw) + φ * R - eps * V < J + φ * R - Δ + Rq - Fg * V) := by
  intro h
  nlinarith [mul_nonneg (sub_nonneg.2 hF) hV, mul_sub J 1 gw, mul_comm gw J]

-- (16) Proposition 25: as V rises, the charge chance of the best option never rises. If option a is at least as good
-- as option a' at V, and a' at least as good as a at V' > V, then F_{a'} <= F_a.
theorem charge_monotone (ba Fa bb Fb V V' : ℝ) (hV : V < V')
    (h1 : bb - Fb * V ≤ ba - Fa * V) (h2 : ba - Fa * V' ≤ bb - Fb * V') : Fb ≤ Fa := by
  by_contra hc
  have hc' : Fa < Fb := not_le.mp hc
  nlinarith [mul_pos (sub_pos.2 hc') (sub_pos.2 hV)]

-- (17) Proposition 26: the per-period escape (1 - lam) x falls as the rate lam rises (x the audit factor in [0, 1]).
theorem period_escape_anti (lam lam' x : ℝ) (hx0 : 0 ≤ x) (hl : lam ≤ lam') :
    (1 - lam') * x ≤ (1 - lam) * x := by
  exact mul_le_mul_of_nonneg_right (by linarith) hx0

-- (18) Proposition 26: escape over H periods, q^H, falls as q falls and as H grows (q in [0, 1]).
theorem escape_pow_anti (q q' : ℝ) (H H' : ℕ) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) (hH : H ≤ H') :
    q ^ H' ≤ q' ^ H := by
  calc q ^ H' ≤ q ^ H := pow_le_pow_of_le_one hq0 (le_trans hqq hq1) hH
    _ ≤ q' ^ H := pow_le_pow_left₀ hq0 hqq H

-- (19) Proposition 26: audits never lower detection in use: ((1 - lam)(1 - a))^H <= (1 - lam)^H for a, lam in [0, 1].
theorem audits_help (lam a : ℝ) (H : ℕ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((1 - lam) * (1 - a)) ^ H ≤ (1 - lam) ^ H := by
  have _ := hl0   -- a premise of the statement that the proof does not need
  apply pow_le_pow_left₀
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) ha0]

-- (20) Proposition 26: the chance that a defect is charged, 1 - (1 - D) Q, rises with release detection D and falls
-- with the escape in use Q.
theorem detect_mono (D D' Q Q' : ℝ) (hD : D ≤ D') (hD1 : D' ≤ 1) (hQ0 : 0 ≤ Q') (hQ : Q' ≤ Q) :
    1 - (1 - D) * Q ≤ 1 - (1 - D') * Q' := by
  have := mul_le_mul (by linarith : 1 - D' ≤ 1 - D) hQ hQ0 (by linarith : (0:ℝ) ≤ 1 - D)
  linarith

-- (21) Proposition 26: moving delta of the range from the loss L to the credit R, at the same V, raises the value of a
-- careful release by exactly phi delta, so the bound that withholding sets moves up.
theorem reward_shift (J φ R Δ Rq Fg L D δ : ℝ) :
    (J + φ * (R + δ) - Δ + Rq - Fg * ((L - φ * δ) + φ * ((R + δ) + D)))
      - (J + φ * R - Δ + Rq - Fg * (L + φ * (R + D))) = φ * δ := by
  ring

-- (22) Proposition 27: risk aversion (CARA, r > 0) never makes a charge chance F weigh less than F V.
theorem cara_ge (r F V : ℝ) (hr : 0 < r) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    F * V ≤ Real.log (1 + F * (Real.exp (r * V) - 1)) / r := by
  have hc := convexOn_exp.2 (Set.mem_univ (r * V)) (Set.mem_univ 0) hF0 (by linarith : (0:ℝ) ≤ 1 - F)
    (by ring : F + (1 - F) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have hconv : Real.exp (F * (r * V)) ≤ 1 + F * (Real.exp (r * V) - 1) := by linarith
  have hpos : 0 < 1 + F * (Real.exp (r * V) - 1) := lt_of_lt_of_le (Real.exp_pos _) hconv
  have hlog : F * (r * V) ≤ Real.log (1 + F * (Real.exp (r * V) - 1)) := by
    rw [← Real.exp_le_exp, Real.exp_log hpos]
    exact hconv
  rw [le_div_iff₀ hr]
  linarith [show F * V * r = F * (r * V) by ring]

-- (23) Proposition 27: under CARA the weight of a charge rises strictly with its chance (V > 0).
theorem cara_strict_mono (r V F F' : ℝ) (hr : 0 < r) (hV : 0 < V) (hF0 : 0 ≤ F) (hFF : F < F') :
    Real.log (1 + F * (Real.exp (r * V) - 1)) / r < Real.log (1 + F' * (Real.exp (r * V) - 1)) / r := by
  have hE : 1 < Real.exp (r * V) := Real.one_lt_exp_iff.mpr (mul_pos hr hV)
  have h1 : 0 < 1 + F * (Real.exp (r * V) - 1) := by
    nlinarith [mul_nonneg hF0 (le_of_lt (sub_pos.2 hE))]
  have h2 : 1 + F * (Real.exp (r * V) - 1) < 1 + F' * (Real.exp (r * V) - 1) := by
    nlinarith [mul_lt_mul_of_pos_right hFF (sub_pos.2 hE)]
  exact div_lt_div_of_pos_right (Real.log_lt_log h1 h2) hr

-- (24) Proposition 27: so the sign of a gap in charge chances is the same for a risk-averse parent.
theorem cara_sign (r V F F' : ℝ) (hr : 0 < r) (hV : 0 < V) (hF0 : 0 ≤ F) (hF'0 : 0 ≤ F') :
    Real.log (1 + F * (Real.exp (r * V) - 1)) / r < Real.log (1 + F' * (Real.exp (r * V) - 1)) / r ↔ F < F' := by
  constructor
  · intro h
    by_contra hc
    have hc' : F' ≤ F := not_lt.mp hc
    rcases eq_or_lt_of_le hc' with heq | hlt
    · rw [heq] at h
      exact lt_irrefl _ h
    · have := cara_strict_mono r V F' F hr hV hF'0 hlt
      linarith
  · intro h
    exact cara_strict_mono r V F F' hr hV hF0 h

-- (25) Proposition 27: a careful release that beats withholding for a CARA parent beats it for a risk-neutral one;
-- risk aversion only moves the withholding bound down.
theorem cara_withhold (b r F V : ℝ) (hr : 0 < r) (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (h : 0 < b - Real.log (1 + F * (Real.exp (r * V) - 1)) / r) : 0 < b - F * V := by
  have := cara_ge r F V hr hF0 hF1
  linarith

-- (26) Proposition 28: in the linear response model y0 + w I n + (1 - w) p + o v + u l (I the pull of an
-- instruction, n = 1 when the arm's text asks for care, p the payoff channel's pull, v = 1 for a review announced
-- with its consequence left open, l = 1 when a loss is announced), the arms' contrasts: rule only against no loss gives
-- w I; stake against lottery (same instruction, a loss announced in both) gives (1 - w) P; announced review against no
-- loss gives o; stake against rule only gives (1 - w) P + u.
theorem arm_contrasts (y0 w I o u P : ℝ) :
    let Y := fun (n p v l : ℝ) => y0 + w * I * n + (1 - w) * p + o * v + u * l
    Y 1 0 0 0 - Y 0 0 0 0 = w * I ∧ Y 1 P 0 1 - Y 1 0 0 1 = (1 - w) * P ∧
      Y 0 0 1 0 - Y 0 0 0 0 = o ∧ Y 1 P 0 1 - Y 1 0 0 0 = (1 - w) * P + u := by
  intro Y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Y]; ring)

-- (27) Proposition 28: the rule for keeping the stake. With v > 0 the value of one unit of effect, a lower bound LB on
-- the stake's effect over the rule-only arm justifies the extra cost Cs - Cr exactly when LB >= (Cs - Cr) / v.
theorem keep_rule (v LB Cs Cr : ℝ) (hv : 0 < v) : Cs - Cr ≤ v * LB ↔ (Cs - Cr) / v ≤ LB := by
  rw [div_le_iff₀ hv]
  constructor <;> intro h <;> linarith [mul_comm v LB]

-- (28) Proposition 28: an arm that adds the same amount kappa to every option's payoff (kappa = 0 for a rule with no
-- consequence or a review that leads to nothing) leaves every best choice of a payoff-weighing parent unchanged.
theorem payoff_free_arm {ι : Type*} (b F : ι → ℝ) (V κ : ℝ) (o : ι) :
    (∀ o', b o' - F o' * V ≤ b o - F o * V) ↔ (∀ o', b o' - F o' * V + κ ≤ b o - F o * V + κ) := by
  constructor
  · intro h o'
    have := h o'
    linarith
  · intro h o'
    have := h o'
    linarith

end H4

#print axioms H4.care_beats_iff
#print axioms H4.care_unique_iff
#print axioms H4.lower_bound_iff
#print axioms H4.upper_bound_iff
#print axioms H4.blocked
#print axioms H4.vertex
#print axioms H4.affine_factor
#print axioms H4.exp_factor
#print axioms H4.gap_formula
#print axioms H4.theta_iff
#print axioms H4.unremovable
#print axioms H4.screening
#print axioms H4.selection_limit
#print axioms H4.copy_without_requirement
#print axioms H4.copy_blocks
#print axioms H4.charge_monotone
#print axioms H4.period_escape_anti
#print axioms H4.escape_pow_anti
#print axioms H4.audits_help
#print axioms H4.detect_mono
#print axioms H4.reward_shift
#print axioms H4.cara_ge
#print axioms H4.cara_strict_mono
#print axioms H4.cara_sign
#print axioms H4.cara_withhold
#print axioms H4.arm_contrasts
#print axioms H4.keep_rule
#print axioms H4.payoff_free_arm
