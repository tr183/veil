/-
veil: release 56, negative controls for `Veil.StandingHold` (Proposition 12.12(1)). PROOFS, 23 December 2026.
The statements are those of statements/StandingHoldControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StandingHold

/-!
# Veil.StandingHoldControls: what the counts of Proposition 12.12(1) rest on

1. `rule_needed`: without the rule on the seats that approved the hold, the count of part 1(b) fails.
2. `lost_before_needed`: the higher count holds only for seats lost before the hold was made.
-/

open Finset
open Veil.StandingHold

namespace Veil.StandingHoldControls

/-- **The rule is needed (control for Proposition 12.12(1)(b)).** With `N = 100` and `Q = 67`, the same `67` seats
approve the hold and then the release, and only `10` of them are captured: every other premise holds, and the count
`34` does not. -/
theorem rule_needed : ∃ C H R : Finset ℕ, C ⊆ range 100 ∧ H ⊆ range 100 ∧ R ⊆ range 100 ∧ 67 ≤ H.card ∧
    67 ≤ R.card ∧ C.card = 10 ∧ ¬ (2 * 67 - 100 : ℤ) ≤ C.card := by
  exact ⟨range 10, range 67, range 67, range_subset_range.2 (by norm_num), range_subset_range.2 (by norm_num),
    range_subset_range.2 (by norm_num), by simp, by simp, by simp, by simp⟩

/-- **The higher count needs seats lost before the hold (control for Proposition 12.12(1)(b)).** With `N = 100`, `Q =
67`, and two seats lost after they approved the hold, `34` captured seats have a release pass within the rule, below
`36`. -/
theorem lost_before_needed : ∃ X C H R : Finset ℕ, X ⊆ range 100 ∧ C ⊆ range 100 ∧ H ⊆ range 100 ∧ R ⊆ range 100 ∧
    Disjoint X C ∧ X ⊆ H ∧ Disjoint X R ∧ 67 ≤ H.card ∧ 67 ≤ R.card ∧ H ∩ R ⊆ C ∧ X.card = 2 ∧ C.card = 34 ∧
      ¬ (2 * 67 - 100 + X.card : ℤ) ≤ C.card := by
  obtain ⟨X, C, H, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    count_attained 100 67 2 (by norm_num) (by norm_num)
  exact ⟨X, C, H, R, h1, h2, h3, h4, h5, h12, h6, h9.ge, h10.ge, h7, h8, h11, by rw [h8, h11]; norm_num⟩

end Veil.StandingHoldControls
