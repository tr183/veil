/-
veil: negative controls for `Veil.Redraw`. PROOFS, 4 December 2026.
The statements are those of statements/RedrawControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro h
  have h1 := (h ![1, 0] 1 (fun i => by fin_cases i <;> simp)).mp (by
    rw [escape_eq]
    simp [Fin.prod_univ_two]) 1
  simp at h1

/-- **Control for `redraw_eq_iff_attained`: every draw passes with chance at most `ῑ`.** At `ῑ = 1/2`, draws that
pass with chances `3/4` and `0` escape with chance `3/4 = 1 − (1/2)^2`, and neither passes with chance `ῑ`. -/
theorem redraw_iff_needs_bound :
    ¬ ∀ (p : Fin (1 + 1) → ℝ) (ι : ℝ), ι < 1 →
      (∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - (1 - ι) ^ (1 + 1) ↔ ∀ i, p i = ι) := by
  intro h
  have h1 := (h ![3 / 4, 0] (1 / 2) (by norm_num)).mp (by
    rw [escape_eq]
    norm_num [Fin.prod_univ_succ]) 1
  norm_num at h1

/-- **Control for `renewal_exceeds_budget`: at least two identities.** One identity is found against with chance
`ε`, not more. -/
theorem renewal_needs_two_identities :
    ¬ ∀ (ε : ℝ) (j : ℕ), 0 < ε → ε < 1 → 1 ≤ j → ε < 1 - (1 - ε) ^ j := by
  intro h
  have h1 := h (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  norm_num at h1

/-- **Control for `renewal_exceeds_budget`: `ε < 1`.** At `ε = 1` two identities give `1`, not more than `ε`. -/
theorem renewal_needs_eps_lt_one :
    ¬ ∀ (ε : ℝ) (j : ℕ), 0 < ε → 2 ≤ j → ε < 1 - (1 - ε) ^ j := by
  intro h
  have h1 := h 1 2 one_pos le_rfl
  norm_num at h1

/-- **Control for `renewal_exceeds_budget`: `ε > 0`.** At `ε = 0` two identities give `0`. -/
theorem renewal_needs_eps_pos :
    ¬ ∀ (ε : ℝ) (j : ℕ), ε < 1 → 2 ≤ j → ε < 1 - (1 - ε) ^ j := by
  intro h
  have h1 := h 0 2 one_pos le_rfl
  norm_num at h1

end Veil.RedrawControls
