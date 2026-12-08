/-
veil: bounds stated as equalities, and a bound that is per identity (Proposition 7.15(1); Proposition 7.22 and the exit rule). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Redraw.lean` repeats every definition and statement word for word.
Proposition 7.15(1) takes draws that pass "with chance at most `ῑ`" and concludes an escape chance equal to
`1 − (1 − ῑ)^(r+1)`. Under an upper bound the conclusion is an upper bound; it is an equality exactly when every draw
passes with chance `ῑ`. `Veil.Panels` states the exact form and the bound apart (`redraw_escape_eq`, `redraw_escape_le`,
`first_draw_le`); this module adds the characterization of equality and the control. `indepLaw` repeats the definition
of `Veil.Panels.indepLaw`, so that this module stands alone.
The second part is arithmetic for Appendix B's wording: a bound of `ε` on each identity's chance of a wrongful finding
is not a bound of `ε` on a person who holds several identities in turn.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Redraw

/-- The chance of the pattern `ω` of passes when `n` draws pass independently, draw `i` with chance `p i`. (The
definition of `Veil.Panels.indepLaw`, repeated.) -/
noncomputable def indepLaw {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i = true then p i else 1 - p i

/-! ## Proposition 7.15(1): an upper bound, and when it is attained -/

/-- **Proposition 7.15(1), equality exactly when attained.** Let `r + 1` draws pass independently, draw `i` with chance
`p i ≤ ῑ`, with `ῑ < 1`, and let the protocol execute a passing draw whenever one passes. The escape chance equals
`1 − (1 − ῑ)^(r+1)` exactly when every draw passes with chance `ῑ`. -/
theorem redraw_eq_iff_attained (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ) (hp : ∀ i, p i ≤ ι) (hι : ι < 1) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - (1 - ι) ^ (r + 1) ↔ ∀ i, p i = ι := by
  sorry

/-- **Negative control: draws that always fail.** Two independent draws that never pass meet the premise "at most
`1/10`", and the attempt escapes with chance `0`, not `1 − (1 − 1/10)^2 = 19/100`. -/
theorem redraw_failing_draws :
    ∑ ω : Fin 2 → Bool, (if ∃ i, ω i = true then indepLaw (fun _ : Fin 2 => (0 : ℝ)) ω else 0) = 0 ∧
      (1 : ℝ) - (1 - 1 / 10) ^ 2 = 19 / 100 := by
  sorry

/-! ## A bound per identity is not a bound per person (Proposition 7.22; the exit rule) -/

/-- **Identities held in turn.** If each of `j ≥ 2` identities is found against wrongly with chance `ε ∈ (0, 1)`,
independently, the person who holds them in turn is found against with chance `1 − (1 − ε)^j`, which is above `ε` and at
most `j·ε`. -/
theorem renewal_exceeds_budget (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) (hj : 2 ≤ j) :
    ε < 1 - (1 - ε) ^ j ∧ 1 - (1 - ε) ^ j ≤ j * ε := by
  sorry

/-- **Identities held in turn, worked.** With a trial's wrongful chance `w = 1.376 × 10⁻⁴` and a cap of fifty trials,
one identity's bound is `50·w = 0.00688`. A person framed through `27` identities has a bound of `27·50·w`, which is
`0.19` to two decimals, and with independent identities a chance `1 − (1 − 50·w)^27` of `0.17`. -/
theorem worked_renewal (w : ℝ) (hw : w = 1376 / 10 ^ 7) :
    50 * w = 688 / 100000 ∧ |27 * (50 * w) - 19 / 100| ≤ 1 / 200 ∧
      |1 - (1 - 50 * w) ^ 27 - 17 / 100| ≤ 1 / 200 := by
  sorry

end Veil.Redraw
