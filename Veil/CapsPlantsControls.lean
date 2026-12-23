/-
veil: release 55, negative controls for `Veil.CapsPlants` (Section 10). PROOFS, 22 December 2026.
The statements are those of statements/CapsPlantsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.CapsPlants

/-!
# Veil.CapsPlantsControls: negative controls for `Veil.CapsPlants`

Each control shows that a premise or a distinction of `Veil.CapsPlants` is needed: a floor of at most 1, two seats, a
strict side of the turn, and a pass chance strictly between 0 and 1. `crossing_two_seats` and `crossing_either_sign`,
in `Veil.CapsPlants`, show that the sign needs the whole improvement on one side of the turn.
-/

open Veil.CapsPlants

namespace Veil.CapsPlantsControls

/-- **`charge_substitutes` needs a floor of at most `1`.** With two seats and `q = u = 1/10` taken to `0`, below the turn,
caps and plants are substitutes; with the impossible floor `s = 2` the charge would turn the sign around. -/
theorem charge_needs_floor :
    0 < cross (panel 2) (1 / 10) 0 (1 / 10) 0 ∧
      cross (fun q u => charge 1 2 q u 2) (1 / 10) 0 (1 / 10) 0 < 0 := by
  constructor
  · rw [example_two_seats]; norm_num
  · unfold cross charge panel oplus; norm_num

/-- **One seat is not two.** The same improvement with one seat: complements, `-1/100`, and not substitutes. -/
theorem substitutes_need_two_seats : cross (panel 1) (1 / 10) 0 (1 / 10) 0 = -(1 / 100) := by
  rw [one_seat]; norm_num

/-- **`small_improvements` needs the strict side of the turn.** At `q = 1/4` and `u = 1/3` two seats pass with the chance
`1/2`, exactly the turn. However small `ε` is, some improvements of at most `ε` are strictly substitutes. -/
theorem small_needs_strict_side :
    oplus (1 / 4) (1 / 3) = 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ∃ q' u' : ℝ, 0 ≤ q' ∧ q' < 1 / 4 ∧ 1 / 4 - ε ≤ q' ∧ 0 ≤ u' ∧
      u' < 1 / 3 ∧ 1 / 3 - ε ≤ u' ∧ 0 < cross (panel 2) (1 / 4) q' (1 / 3) u' := by
  have h : oplus (1 / 4) (1 / 3) = 1 / 2 := by unfold oplus; norm_num
  refine ⟨h, fun ε hε => ?_⟩
  have h1 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have h2 : min ε (1 / 4) ≤ ε := min_le_left _ _
  have h3 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  refine ⟨1 / 4 - min ε (1 / 4), 1 / 3 - min ε (1 / 4), by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, ?_⟩
  exact caps_plants_substitutes_strict (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by rw [h]; norm_num)

/-- **Added seats remove strictly less only between the ends.** At `ρ = 1` no seat removes anything, and at `ρ = 0` no seat
after the first does: each added seat then removes as much as the last, nothing. -/
theorem seat_returns_need_interior :
    ((1 : ℝ) * oplus 0 (1 ^ 1) - 1 * oplus 0 (1 ^ 2) = 0 ∧ (1 : ℝ) * oplus 0 (1 ^ 2) - 1 * oplus 0 (1 ^ 3) = 0) ∧
      ((1 : ℝ) * oplus 0 (0 ^ 1) - 1 * oplus 0 (0 ^ 2) = 0 ∧ (1 : ℝ) * oplus 0 (0 ^ 2) - 1 * oplus 0 (0 ^ 3) = 0) := by
  unfold oplus; norm_num

end Veil.CapsPlantsControls
