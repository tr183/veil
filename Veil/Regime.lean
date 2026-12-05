/-
veil: unnumbered mathematics of the regime (Section 10). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Regime_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
The certified hazard is `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`). Not stated here: the block
"Where the tolerance comes from" (Proposition 10.6, the least-hazard rule and its numbers), the numbered propositions, which are
in other modules, and the least point of the confidence level's bound, which the blind read held back and this release
leaves out.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Regime

open Veil

section Reservation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A reservation and the round's allotment cover the round.** For `c ≥ 0`, if the round's new exposure `e'` is within
the allotment `a` and a decision's reserved exposure `e''` within the reservation `r`, then their sum is within `a + r`:
`C(e' + e'') ≤ C(e') + C(e'')`, since `Top_m` is subadditive. -/
theorem reservation_covers (m : ℕ) (c a r : ℝ) (u e' e'' : ι → ℝ) (hc : 0 ≤ c)
    (h1 : hazard m c u e' ≤ a) (h2 : hazard m c u e'' ≤ r) :
    hazard m c u (e' + e'') ≤ a + r := by
  have hsum : hazard m c u (e' + e'') =
      c * topSum m (fun p => e' p + e'' p) + ∑ p, u p * (e' p + e'' p) := rfl
  have h1' : c * topSum m e' + ∑ p, u p * e' p ≤ a := h1
  have h2' : c * topSum m e'' + ∑ p, u p * e'' p ≤ r := h2
  have h3 : ∑ p, u p * (e' p + e'' p) = ∑ p, u p * e' p + ∑ p, u p * e'' p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h4 := mul_le_mul_of_nonneg_left (topSum_add_le m e' e'') hc
  rw [hsum, h3]
  linarith

end Reservation

/-- **The price of the floor is the price of fairness.** With the largest total work `a·R*` and the common cap's total
`n·a/(c·m + U)` (for `a > 0`, `c·m + U > 0`, `R* > 0`), the share of the largest total that the common cap gives up is
`1 − n/((c·m + U)·R*)`, which is `ϖ*` of Proposition 10.2. -/
theorem price_of_fairness_share (n a cm U R : ℝ) (ha : 0 < a) (hcm : 0 < cm + U) (hR : 0 < R) :
    1 - (n * a / (cm + U)) / (a * R) = 1 - n / ((cm + U) * R) := by
  have key : n * a / (cm + U) / (a * R) = n / ((cm + U) * R) := by
    rw [div_div, div_eq_div_iff (mul_pos hcm (mul_pos ha hR)).ne' (mul_pos hcm hR).ne']
    ring
  rw [key]

/-- **With equal records the price of the floor is zero.** With every record equal to `u ≥ 0` (`U = n·u`), `c > 0` and
`0 < m ≤ n`, the work per unit of hazard of the `k` best records, `k/(c·min(m, k) + k·u)`, is largest at `k = n` among
`1 ≤ k ≤ n`, so `R* = n/(c·m + n·u)` and `ϖ* = 1 − n/((c·m + U)·R*) = 0`: the common cap already buys the most work per
unit of hazard. -/
theorem price_zero_equal_records (n m : ℕ) (c u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hm0 : 0 < m) (hm : m ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) / (c * (min m k : ℕ) + k * u) ≤ n / (c * m + n * u)) ∧
      1 - (n : ℝ) / ((c * m + n * u) * (n / (c * m + n * u))) = 0 := by
  have hn0 : 0 < n := lt_of_lt_of_le hm0 hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  have hden : 0 < c * m + n * u := by
    have h1 := mul_pos hc hmR
    have h2 := mul_nonneg hnR.le hu
    linarith
  refine ⟨?_, ?_⟩
  · intro k hk1 hkn
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hknR : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    have hmin1 : (1 : ℝ) ≤ ((min m k : ℕ) : ℝ) := by
      have h : 1 ≤ min m k := le_min hm0 hk1
      exact_mod_cast h
    have hdk : 0 < c * ((min m k : ℕ) : ℝ) + k * u := by
      have h1 := mul_pos hc (lt_of_lt_of_le one_pos hmin1)
      have h2 := mul_nonneg (le_trans zero_le_one hkR) hu
      linarith
    rw [div_le_div_iff₀ hdk hden]
    rcases le_total m k with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (mul_nonneg hc.le hmR.le) (sub_nonneg.mpr hknR)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg hc.le (le_trans zero_le_one hkR)) (sub_nonneg.mpr hmn)]
  · have h1 : (c * m + n * u) * (n / (c * m + n * u)) = n := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hden.ne']
    rw [h1, div_self hnR.ne', sub_self]

/-- **The zero-pass bound and its logarithm (The confidence level).** With no passes in `n > 0` plants, the bound on the
blind-round chance at level `δ > 0` split six ways, `1 − (δ/6)^{1/n}`, is at most `ln(6/δ)/n`. -/
theorem zero_pass_bound_le_log (δ : ℝ) (n : ℕ) (hδ : 0 < δ) (hn : 0 < n) :
    1 - (δ / 6) ^ ((1 : ℝ) / n) ≤ Real.log (6 / δ) / n := by
  have hb : 0 < δ / 6 := by positivity
  have hy : 0 < (δ / 6) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hb _
  have h1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hb] at h1
  have h2 : Real.log (6 / δ) = -Real.log (δ / 6) := by
    rw [← Real.log_inv, inv_div]
  have h3 : -Real.log (δ / 6) / n = -(1 / (n : ℝ) * Real.log (δ / 6)) := by ring
  rw [h2, h3]
  linarith

/-- **What a report needs.** A report of `T > 0` rounds within a lifetime target `L` at level `δ` needs a least hazard
`h` with `T·h + δ ≤ L`, that is `h ≤ (L − δ)/T`; for `100` rounds within `1/100` at `δ = 1/1000` that is `9 × 10⁻⁵`. -/
theorem report_needs (T L δ h : ℝ) (hT : 0 < T) :
    (T * h + δ ≤ L ↔ h ≤ (L - δ) / T) ∧ ((1 / 100 : ℝ) - 1 / 1000) / 100 = 9 / 100000 := by
  refine ⟨?_, by norm_num⟩
  rw [le_div_iff₀ hT]
  constructor <;> intro h' <;> nlinarith

/-- (helper) `(1 − q)^t = exp(t·log(1 − q))` for `q < 1`. -/
theorem pow_eq_exp (q : ℝ) (t : ℕ) (hq : q < 1) :
    (1 - q) ^ t = Real.exp (t * Real.log (1 - q)) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- (helper) `exp(−log 2) = 1/2`. -/
theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- (helper) If `log(1 − q) ≤ −L` and `t·L` is at least an upper bound of `log 2`, then
`exp(t·log(1 − q)) ≤ 1/2`. (Stated with `exp`: an application whose type is `_ < _` between a real power with an
exponent in the tens of thousands and a numeral runs into the elaborator's recursion limit.) -/
theorem exp_le_half (q L : ℝ) (t : ℕ) (hL : Real.log (1 - q) ≤ -L)
    (h : (0.6931471808 : ℝ) ≤ t * L) : Real.exp (t * Real.log (1 - q)) ≤ 1 / 2 := by
  rw [← exp_neg_log_two]
  apply Real.exp_le_exp.mpr
  have h2 := Real.log_two_lt_d9
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left hL ht]

/-- (helper) If `t·q/(1 − q)` is at most a lower bound of `log 2`, then `1/2 < exp(t·log(1 − q))`
(`log(1 − q) ≥ −q/(1 − q)`). -/
theorem half_lt_exp (q : ℝ) (t : ℕ) (hq : q < 1) (h : (t : ℝ) * (q / (1 - q)) ≤ 0.6931471803) :
    1 / 2 < Real.exp (t * Real.log (1 - q)) := by
  have hpos : 0 < 1 - q := by linarith
  have hlog : -(q / (1 - q)) ≤ Real.log (1 - q) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h3 := mul_inv_cancel₀ hpos.ne'
    have h2 : 1 - (1 - q)⁻¹ = -(q / (1 - q)) := by
      rw [div_eq_mul_inv]
      linear_combination (-1 : ℝ) * h3
    linarith
  rw [← exp_neg_log_two]
  apply Real.exp_lt_exp.mpr
  have h2 := Real.log_two_gt_d9
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left hlog ht]

/-- (helper) First order: `log(1 − q) ≤ −q` for `q < 1`. -/
theorem log_one_sub_le (q : ℝ) (hq : q < 1) : Real.log (1 - q) ≤ -q := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - q by linarith)
  linarith

/-- (helper) Second order: `log(1 − q) ≤ −(q + q²/2 − q³/(1 − q))` for `0 ≤ q < 1`. -/
theorem log_one_sub_le2 (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    Real.log (1 - q) ≤ -(q + q ^ 2 / 2 - q ^ 3 / (1 - q)) := by
  have habs : |q| = q := abs_of_nonneg hq0
  have h := Real.abs_log_sub_add_sum_range_le (x := q) (by rw [habs]; exact hq) 2
  rw [habs] at h
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith

/-- **A fixed cut of potency only buys time, worked.** A persistent unit's floor of `10⁻⁵` a round reaches `50%` at
`69,315` rounds, at `693,147` with a tenth of the potency and at `6,931,472` with a hundredth: in each case the least
`t` with `(1 − q)^t ≤ 1/2`. -/
theorem worked_fixed_cut :
    ((1 - 1 / 10 ^ 5 : ℝ) ^ 69315 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 5) ^ 69314) ∧
      ((1 - 1 / 10 ^ 6 : ℝ) ^ 693147 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 6) ^ 693146) ∧
      ((1 - 1 / 10 ^ 7 : ℝ) ^ 6931472 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 7) ^ 6931471) := by
  rw [pow_eq_exp (1 / 10 ^ 5) 69315 (by norm_num), pow_eq_exp (1 / 10 ^ 5) 69314 (by norm_num),
    pow_eq_exp (1 / 10 ^ 6) 693147 (by norm_num), pow_eq_exp (1 / 10 ^ 6) 693146 (by norm_num),
    pow_eq_exp (1 / 10 ^ 7) 6931472 (by norm_num), pow_eq_exp (1 / 10 ^ 7) 6931471 (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact exp_le_half _ _ _ (log_one_sub_le _ (by norm_num)) (by norm_num)
  · exact half_lt_exp _ _ (by norm_num) (by norm_num)
  · exact exp_le_half _ _ _ (log_one_sub_le2 _ (by norm_num) (by norm_num)) (by norm_num)
  · exact half_lt_exp _ _ (by norm_num) (by norm_num)
  · exact exp_le_half _ _ _ (log_one_sub_le _ (by norm_num)) (by norm_num)
  · exact half_lt_exp _ _ (by norm_num) (by norm_num)

/-- **What the lines cost the honest, worked.** A term that ends at rate `τ = 1/100` gives an expected tenure of
`1/τ = 100` rounds; with `20` lineages each replaced at that rate and each replacement harmful with chance `10⁻⁴`,
entries run at `2 × 10⁻⁵` a round; weeding at `1/100` a round leaves an honest unit in place for `100` rounds with
chance `(99/100)^100`, which is `0.366`. -/
theorem worked_turnover :
    (1 : ℝ) / (1 / 100) = 100 ∧ (20 : ℝ) * (1 / 100) * (1 / 10 ^ 4) = 2 / 10 ^ 5 ∧
      |(99 / 100 : ℝ) ^ 100 - 366 / 1000| ≤ 1 / 2000 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]
  constructor <;> norm_num

end Veil.Regime
