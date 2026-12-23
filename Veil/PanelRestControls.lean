/-
veil: release 57, negative controls for `Veil.PanelRest` (Propositions 7.24, 7.26, 8.9(b), 8.10(c), and 8.11). PROOFS,
23 December 2026.
The statements are those of statements/PanelRestControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PanelRest

/-!
# Veil.PanelRestControls: what the closed forms rest on

1. `price_needed`: with free seats no number of them is least (Proposition 7.24(c)).
2. `independence_needed`: two seats that pass together pass with the chance of one (Proposition 7.26).
3. `continuous_time_lasts_longer`: a charge can last forever in continuous time and not round by round
   (Proposition 8.9(b)): the two conditions differ.
4. `floor_can_pause`: a floor below a multiple of `ζ^t` need not fall in every round (Proposition 8.10(c)).
5. `margin_is_not_a_cut`: a term can be the one to lower at the margin and not for a large cut (Proposition 8.11).
-/

open MeasureTheory ProbabilityTheory
open Veil.Advise (oplus)
open Veil.Menu2 (escape)

namespace Veil.PanelRestControls

/-- **The price of a seat must be positive (control for `bestSeats_least`).** At price `0`, with `V > 0`, `s̄ < 1`, and
`0 < ρ < 1`, every further seat lowers the cost, so no number is least. -/
theorem price_needed {V s r : ℝ} (hV : 0 < V) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    V * escape s r (k + 1) + 0 * ((k + 1 : ℕ) : ℝ) < V * escape s r k + 0 * (k : ℝ) := by
  have h1 := Formulas.seat_gain s r k
  have h2 : 0 < (1 - s) * (1 - r) * r ^ k := mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hr0 k)
  nlinarith [mul_pos hV h2]

/-- **The seats must be drawn independently (control for `strata_pass`).** On a fair coin let two seats pass on the
same side. Each passes with chance `1/2 = 0 ⊕ (1 − 1/2)`, and both do with chance `1/2`, not `1/4`. -/
theorem independence_needed :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (P : Fin 2 → Set Bool),
      (∀ i, μ.real (P i) ≤ oplus 0 (1 - 1 / 2)) ∧ μ.real (⋂ i, P i) = 1 / 2 ∧
        oplus ((∑ _i : Fin 2, (0 : ℝ)) / Fintype.card (Fin 2)) (1 - 1 / 2) ^ Fintype.card (Fin 2) = 1 / 4 := by
  have h1 : IsProbabilityMeasure
      ((2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false : Measure Bool) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have h2 : ((2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false : Measure Bool).real
      {true} = 1 / 2 := by
    simp [measureReal_def]
  refine ⟨_, h1, fun _ => {true}, fun i => ?_, ?_, ?_⟩
  · rw [h2]; norm_num [Advise.oplus]
  · rw [Set.iInter_const, h2]
  · norm_num [Advise.oplus]

/-- **Continuous time lasts longer (control for `lasts_forever_continuous`).** At `ζ = 1/2` and `T₀ = L/C = 3/2` the
charge lasts forever in continuous time, and round by round it does not. -/
theorem continuous_time_lasts_longer :
    (1 ≤ (3 / 2 : ℝ) / 1 * Real.log (1 / (1 / 2))) ∧
      ¬ ∀ T : ℕ, ∑ t ∈ Finset.range T, (1 : ℝ) * (1 / 2) ^ t ≤ 3 / 2 := by
  refine ⟨?_, fun h => ?_⟩
  · have h1 := Real.log_two_gt_d9
    rw [one_div_one_div]; linarith
  · have h1 := h 3
    norm_num [Finset.sum_range_succ] at h1

/-- **The fall need not come in every round (control for `each_term_falls_fixed`).** The floor `(1/4)^⌊t/2⌋` stays at
most `2 (1/2)^t` and does not fall from round `0` to round `1`. -/
theorem floor_can_pause :
    (∀ t : ℕ, (1 / 4 : ℝ) ^ (t / 2) ≤ 2 * (1 / 2) ^ t) ∧ (1 / 4 : ℝ) ^ (1 / 2) = (1 / 4 : ℝ) ^ (0 / 2) := by
  refine ⟨fun t => ?_, by norm_num⟩
  have h1 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [h1, ← pow_mul]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h2 : 2 * (t / 2) = t := by omega
    rw [h2]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]
  · have h2 : t = 2 * (t / 2) + 1 := by omega
    have h3 : (1 / 2 : ℝ) ^ t = (1 / 2) ^ (2 * (t / 2)) * (1 / 2) := by conv_lhs => rw [h2, pow_succ]
    rw [h3]; linarith

/-- **The margin does not decide a large cut (control for `margin_condition` and `cut_condition`).** With `s̄ = 1/2`,
`k = 2`, and a seat term `x = 2/5`, `x` is above `s̄/(k (1 − s̄) + s̄) = 1/3`, so at the margin `ρ_A` is the term to
lower; removing a whole term (`r = 1`) lowers the escape chance by `1/5` through `ρ_A` and by `3/10` through `s̄`. -/
theorem margin_is_not_a_cut :
    (1 / 2 : ℝ) / (2 * (1 - 1 / 2) + 1 / 2) < 2 / 5 ∧
      (1 - 1 / 2 : ℝ) * (2 / 5) * (1 - (1 - 1) ^ 2) = 1 / 5 ∧ (1 : ℝ) * (1 / 2) * (1 - 2 / 5) = 3 / 10 := by
  norm_num

end Veil.PanelRestControls
