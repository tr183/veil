/-
veil: release 55, negative controls for `Veil.HiddenFields` (Section 12). PROOFS, 22 December 2026.
The statements are those of statements/HiddenFieldsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.HiddenFields

/-!
# Veil.HiddenFieldsControls: negative controls for `Veil.HiddenFields`

Each control shows that a term or a premise of `Veil.HiddenFields` is needed: the charge for an entry whose hidden
figures fail; a finite sum of failures over an endless horizon; and both ends of the range for the threshold of an
opening, read with the signers of an entry as the holders.
-/

open MeasureTheory
open scoped ENNReal
open Veil.HiddenFields

namespace Veil.HiddenFieldsControls

/-- **Failed fields must be charged.** The chance of a harm while the hidden figures are right is `0`; but they are never
right, and the harm is certain. Without `η` the bound would be `0`. -/
theorem failed_fields_must_be_charged :
    ∃ harm good : Set Unit, (Measure.dirac ()).real (harm ∩ good) = 0 ∧ (Measure.dirac ()).real goodᶜ = 1 ∧
      (Measure.dirac ()).real harm = 1 := by
  refine ⟨Set.univ, ∅, by simp, by simp, by simp⟩

/-- **`failures_add` needs a finite sum.** If the entry of every round may fail with chance `1`, the sum of the chances is
not finite, and Lean gives it the value `0`; yet some entry fails for certain. A failure chance that is the same in
every round is no `η` over an endless horizon. -/
theorem failures_need_a_finite_sum :
    (∀ _t : ℕ, (Measure.dirac ()).real (∅ : Set Unit)ᶜ ≤ 1) ∧ ∑' _t : ℕ, (1 : ℝ) = 0 ∧
      (Measure.dirac ()).real (⋃ _t : ℕ, (∅ : Set Unit)ᶜ) = 1 := by
  refine ⟨fun _ => by simp, tsum_eq_zero_of_not_summable fun h => ?_, by simp⟩
  exact one_ne_zero ((summable_const_iff _).1 h)

/-- **A threshold of `f` or less can be read by the captured.** With five signers, two of them captured, and the
threshold `2`, the two can read. -/
theorem threshold_too_low : ∃ T : Finset (Fin 5), T.card ≤ 2 ∧ 2 ≤ T.card := by
  exact ⟨{0, 1}, by decide, by decide⟩

/-- **A threshold above `Q - f` can be blocked by the captured.** With five signers, two of them captured, and the
threshold `4`, the other three cannot read. -/
theorem threshold_too_high : ∃ T : Finset (Fin 5), T.card ≤ 2 ∧ ¬ 4 ≤ Tᶜ.card := by
  exact ⟨{0, 1}, by decide, by decide⟩

/-- **The holders are the signers, not the seats.** With seven seats and two captured the thresholds `4` and `5` would
serve if all seven were sure to hold shares. Only the five signers of an entry are; with them as the holders neither
serves. -/
theorem seats_are_not_holders :
    (∀ k : ℕ, k = 4 ∨ k = 5 → 2 + 1 ≤ k ∧ k + 2 ≤ 7) ∧ ∀ k : ℕ, k = 4 ∨ k = 5 → ¬ (2 + 1 ≤ k ∧ k + 2 ≤ 5) := by
  constructor <;> intro k hk <;> omega

end Veil.HiddenFieldsControls
