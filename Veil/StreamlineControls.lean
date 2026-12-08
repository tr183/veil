/-
veil: negative controls for `Veil.Streamline`. PROOFS, 5 December 2026.
The statements are those of statements/StreamlineControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro H
  have h := H (fun t => if t = 0 then 1 else 5 * (-2) ^ t) 3 (by simp) ?_ 2
  · norm_num at h
  · intro t
    rcases t with _ | t
    · norm_num
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      apply le_of_eq
      ring

/-- **Proposition 13.8 cannot drop both `0 < p` and `0 ≤ r`** (`Veil.Streamline.plants_iff_no_hp0` keeps `0 ≤ r`,
`Veil.plants_iff_no_hr0` keeps `0 < p`). With `p = −1`, `r = −3`, `g = e = 0` and `L = 1`, the "chance" that an
unrecognized case is planted is `2`, so the wrong decision is worth `−2 < 0`, but the threshold `0` is not below `p`. -/
theorem plants_iff_needs_p_pos_or_r_nonneg :
    ¬ ∀ p r g e L : ℝ, p < 1 → r < 1 → 0 ≤ g → 0 ≤ e → e < L →
      ((1 - Veil.plantPosterior p r) * g - Veil.plantPosterior p r * L < -e ↔
        (g + e) / ((g + e) + (1 - r) * (L - e)) < p) := by
  intro H
  have h := H (-1) (-3) 0 0 1 (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
  norm_num [Veil.plantPosterior] at h

/-- **Proposition 13.1's wait needs admitted work never negative** (`Veil.Streamline.wait_le_no_hc_hY1_hT` keeps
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
  intro H
  exact Veil.wait_le_false fun a c Q Y0 Y1 Ω T hQ0 hQ hQnn _ harr hserv hΩ0 _ hΩ _ =>
    H a c Q Y0 Y1 Ω T hQ0 hQ hQnn harr hserv hΩ0 hΩ

end Veil.StreamlineControls
