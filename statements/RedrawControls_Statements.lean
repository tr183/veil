/-
veil: negative controls for `Veil.Redraw`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/RedrawControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Redraw

open scoped BigOperators

namespace Veil.RedrawControls

open Veil.Redraw

/-- **Control for `redraw_eq_iff_attained`: `ῑ < 1`.** At `ῑ = 1`, two draws that pass with chances `1` and `0`
escape with chance `1 = 1 − (1 − 1)^2`, and the second draw does not pass with chance `ῑ`. -/
theorem redraw_iff_needs_iota_lt_one :
    ¬ ∀ (p : Fin (1 + 1) → ℝ) (ι : ℝ), (∀ i, p i ≤ ι) →
      (∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - (1 - ι) ^ (1 + 1) ↔ ∀ i, p i = ι) := by
  sorry

/-- **Control for `redraw_eq_iff_attained`: every draw passes with chance at most `ῑ`.** At `ῑ = 1/2`, draws that
pass with chances `3/4` and `0` escape with chance `3/4 = 1 − (1/2)^2`, and neither passes with chance `ῑ`. -/
theorem redraw_iff_needs_bound :
    ¬ ∀ (p : Fin (1 + 1) → ℝ) (ι : ℝ), ι < 1 →
      (∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - (1 - ι) ^ (1 + 1) ↔ ∀ i, p i = ι) := by
  sorry

/-- **Control for `renewal_exceeds_budget`: at least two identities.** One identity is found against with chance
`ε`, not more. -/
theorem renewal_needs_two_identities :
    ¬ ∀ (ε : ℝ) (j : ℕ), 0 < ε → ε < 1 → 1 ≤ j → ε < 1 - (1 - ε) ^ j := by
  sorry

/-- **Control for `renewal_exceeds_budget`: `ε < 1`.** At `ε = 1` two identities give `1`, not more than `ε`. -/
theorem renewal_needs_eps_lt_one :
    ¬ ∀ (ε : ℝ) (j : ℕ), 0 < ε → 2 ≤ j → ε < 1 - (1 - ε) ^ j := by
  sorry

/-- **Control for `renewal_exceeds_budget`: `ε > 0`.** At `ε = 0` two identities give `0`. -/
theorem renewal_needs_eps_pos :
    ¬ ∀ (ε : ℝ) (j : ℕ), ε < 1 → 2 ≤ j → ε < 1 - (1 - ε) ^ j := by
  sorry

end Veil.RedrawControls
