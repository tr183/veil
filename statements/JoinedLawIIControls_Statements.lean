/-
veil: release 55, negative controls for `Veil.JoinedLawII` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/JoinedLawIIControls.lean` repeats every statement word for word. Helper lemmas carry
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
  sorry

/-- **`falling_dose_settles` needs recovery in failed rounds.** The gate is down in every round, each failure adds
`1 / ln t`, which tends to zero, and nothing recovers. The level passes every threshold. -/
theorem falling_dose_needs_recovery :
    ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t : ℕ, X (t + 1) = (1 - 0) * X t + 1 / Real.log t) ∧ ∀ x, ∃ t, x < X t := by
  sorry

/-- **The closed form needs `r < 1`.** If a failure always lasts another round, `r = 1`, the mean wait for three failures
in a row is `1/p + 2`, by `mean_wait`. At `r = 1` Lean reads `(1 - r ^ 2) / (1 - r)` as `0 / 0 = 0`, and the closed form
of `mean_wait_real` gives `1/p`. -/
theorem closed_form_needs_r_below_one :
    ((1 / (1 / 2) + ∑ i ∈ range 2, (1 : ℝ) ^ i) / 1 ^ 2 : ℝ) = 4 ∧
      ((1 / (1 / 2) + (1 - 1 ^ (3 - 1)) / (1 - 1)) / 1 ^ (3 - 1) : ℝ) = 2 := by
  sorry

/-- **`no_finite_bound_from_record` needs a world in which a failure lasts forever.** If in the one world a failure lasts
five rounds, the bound `5` is right for certain, and it is finite. -/
theorem length_needs_an_endless_world :
    (Measure.dirac ()) {_y : Unit | (5 : ℕ∞) < 5} = 0 ∧ (Measure.dirac ()) {_y : Unit | (5 : ℕ∞) < ⊤} = 1 := by
  sorry

end Veil.JoinedLawIIControls
