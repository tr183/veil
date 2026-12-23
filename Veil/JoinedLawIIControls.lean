/-
veil: release 55, negative controls for `Veil.JoinedLawII` (Section 11). PROOFS, 22 December 2026.
The statements are those of statements/JoinedLawIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JoinedLawII

/-!
# Veil.JoinedLawIIControls: negative controls for `Veil.JoinedLawII`

Each control shows that a premise of `Veil.JoinedLawII` is needed: a floor under the common cause; recovery in failed
rounds, if falling work is to settle; a chance of another failure below 1 in the closed form of the mean wait; and a
world in which a failure lasts forever.
-/

open MeasureTheory Filter Finset
open scoped ENNReal
open Veil.JoinedLawII

namespace Veil.JoinedLawIIControls

/-- **`common_cause` needs its floor.** If the chance of another failure falls like `2^(-t)`, the sum of Proposition
11.24(c) with `N = 2` is finite although `p t = 1` in every round. -/
theorem common_cause_needs_floor :
    (Summable fun t : ℕ => (1 : ℝ) * ((1 / 2 : ℝ) ^ t) ^ (2 - 1)) ∧ ¬ Summable fun _ : ℕ => (1 : ℝ) := by
  refine ⟨by simpa using summable_geometric_two, fun h => ?_⟩
  exact one_ne_zero ((summable_const_iff _).1 h)

/-- **`falling_dose_settles` needs recovery in failed rounds.** The gate is down in every round, each failure adds
`1 / ln t`, which tends to zero, and nothing recovers. The level passes every threshold. -/
theorem falling_dose_needs_recovery :
    ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t : ℕ, X (t + 1) = (1 - 0) * X t + 1 / Real.log t) ∧ ∀ x, ∃ t, x < X t := by
  have h0 : ∀ t : ℕ, 0 ≤ 1 / Real.log t := fun t => one_div_nonneg.2 (Real.log_natCast_nonneg t)
  have hns : ¬ Summable fun t : ℕ => 1 / Real.log t := by
    intro hs
    refine Real.not_summable_one_div_natCast (Summable.of_norm_bounded_eventually_nat hs ?_)
    filter_upwards [eventually_ge_atTop 2] with t ht
    have h1 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h2 : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le h2 ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hns
  refine ⟨fun t => ∑ s ∈ range t, 1 / Real.log s, by simp, fun t => ?_, fun x => ?_⟩
  · simp only [sum_range_succ]; ring
  · exact (h1.eventually_gt_atTop x).exists

/-- **The closed form needs `r < 1`.** If a failure always lasts another round, `r = 1`, the mean wait for three failures
in a row is `1/p + 2`, by `mean_wait`. At `r = 1` Lean reads `(1 - r ^ 2) / (1 - r)` as `0 / 0 = 0`, and the closed form
of `mean_wait_real` gives `1/p`. -/
theorem closed_form_needs_r_below_one :
    ((1 / (1 / 2) + ∑ i ∈ range 2, (1 : ℝ) ^ i) / 1 ^ 2 : ℝ) = 4 ∧
      ((1 / (1 / 2) + (1 - 1 ^ (3 - 1)) / (1 - 1)) / 1 ^ (3 - 1) : ℝ) = 2 := by
  constructor <;> norm_num

/-- **`no_finite_bound_from_record` needs a world in which a failure lasts forever.** If in the one world a failure lasts
five rounds, the bound `5` is right for certain, and it is finite. -/
theorem length_needs_an_endless_world :
    (Measure.dirac ()) {_y : Unit | (5 : ℕ∞) < 5} = 0 ∧ (Measure.dirac ()) {_y : Unit | (5 : ℕ∞) < ⊤} = 1 := by
  constructor
  · simp
  · have h : (5 : ℕ∞) < ⊤ := by exact_mod_cast ENat.natCast_lt_top 5
    rw [show {_y : Unit | (5 : ℕ∞) < ⊤} = Set.univ by ext; simp [h], measure_univ]

end Veil.JoinedLawIIControls
