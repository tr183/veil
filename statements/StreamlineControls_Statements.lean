/-
veil: negative controls for `Veil.Streamline`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/StreamlineControls.lean` repeats every definition and statement
word for word.
Its helper lemmas are not stated here.
This file was made from the proof file by replacing each proof with `sorry`.
Each control shows with a counterexample that a premise `Veil.Streamline` keeps carries weight: dropping it as well
makes the statement false.
-/

import Mathlib
import Veil.Defenses
import Veil.Streamline

open scoped BigOperators

namespace Veil.StreamlineControls

/-- **The floor of Proposition 10.8(a) needs `q ≤ 1`** (`Veil.Streamline.survival_floor_no_hq0` keeps it). With
`q = 3`, `S 0 = 1` and `S t = 5·(−2)^t` for `t ≥ 1`, every step `S (t + 1) ≤ (1 − q)·S t` holds, yet
`S 2 = 20 > 4 = (1 − q)^2`. -/
theorem survival_floor_needs_q_le_one :
    ¬ ∀ (S : ℕ → ℝ) (q : ℝ), S 0 ≤ 1 → (∀ t, S (t + 1) ≤ (1 - q) * S t) → ∀ t, S t ≤ (1 - q) ^ t := by
  sorry

/-- **Proposition 14.6 cannot drop both `0 < p` and `0 ≤ r`** (`Veil.Streamline.plants_iff_no_hp0` keeps `0 ≤ r`,
`Veil.plants_iff_no_hr0` keeps `0 < p`). With `p = −1`, `r = −3`, `g = e = 0` and `L = 1`, the "chance" that an
unrecognized case is planted is `2`, so the wrong decision is worth `−2 < 0`, but the threshold `0` is not below `p`. -/
theorem plants_iff_needs_p_pos_or_r_nonneg :
    ¬ ∀ p r g e L : ℝ, p < 1 → r < 1 → 0 ≤ g → 0 ≤ e → e < L →
      ((1 - Veil.plantPosterior p r) * g - Veil.plantPosterior p r * L < -e ↔
        (g + e) / ((g + e) + (1 - r) * (L - e)) < p) := by
  sorry

/-- **Proposition 14.1's wait needs admitted work never negative** (`Veil.Streamline.wait_le_no_hc_hY1_hT` keeps
`ha`). Without it the statement is false: the counterexample of `Veil.wait_le_false` (admissions `1, −1, 0, …`, no
review) meets every remaining premise. -/
theorem wait_le_needs_ha : ¬ (∀ (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ),
    Q 0 = 0 → (∀ j, Q (j + 1) = Q j + a j - c j) → (∀ j, 0 ≤ Q j) →
    (∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s)) →
    (∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j) →
    0 < Ω → Y1 ≤ Ω →
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j) := by
  sorry

end Veil.StreamlineControls
