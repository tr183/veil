/-
veil: release 55, negative controls for `Veil.Substitution` (Section 12). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/SubstitutionControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Substitution

/-!
# Veil.SubstitutionControls: negative controls for `Veil.Substitution`

Each control drops a premise of Proposition 12.21: that only admitted work runs, for the bound with no term beyond the
checks; that a call is checked with the stated chance given every past; and that a finding ends the gateway.
-/

open MeasureTheory Finset
open scoped ENNReal
open Veil.Substitution

namespace Veil.SubstitutionControls

/-- (definition) One fair coin. -/
noncomputable def fair : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- (helper) The chance that the coin shows `b`. -/
theorem fair_eq (b : Bool) : fair {ω | ω = b} = 1 / 2 := by
  sorry

/-- **`harm_le_all_checked` needs all that runs to be admitted.** Nothing is admitted, and one unit runs, which escapes
and harms for certain. With the checks at `ι = 0` the bound would be `0`. -/
theorem checked_bound_needs_admission :
    (1 : ℝ) * 0 * amount (fun _ : Unit => 1) ∅ = 0 ∧
      (Measure.dirac ()).real (⋃ u : Unit, {_ω : Unit | u ∈ (univ : Finset Unit)} ∩ Set.univ ∩ Set.univ) = 1 := by
  sorry

/-- **`life_exposure_le` needs the chance of a check given every past.** One fair coin decides once whether every call is
checked against its own votes. Each call, taken alone, is found with chance `1/2`, and a finding ends the gateway; yet
with chance `1/2` nothing is ever found, and the expected unvoted exposure is infinite, not `2`. -/
theorem life_needs_every_past :
    ∃ up found : ℕ → Set Bool, (∀ n, fair (found n) = 1 / 2) ∧
      (∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ found n → ω ∉ up k) ∧
      ∫⁻ ω, ∑' n, (up n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂fair = ⊤ := by
  sorry

/-- **A finding must end the gateway.** Every unvoted call is found for certain, `r = 1`, and the gateway runs on. The
unvoted exposure has no bound. -/
theorem finding_must_end :
    (∀ _n : ℕ, (Measure.dirac ()) (Set.univ : Set Unit) = 1) ∧
      ∫⁻ ω, ∑' _n : ℕ, (Set.univ : Set Unit).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(Measure.dirac ()) = ⊤ := by
  sorry

end Veil.SubstitutionControls
