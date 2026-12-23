/-
veil: release 55, negative controls for `Veil.RemovalDebit` (Section 10). PROOFS, 22 December 2026.
The statements are those of statements/RemovalDebitControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.RemovalDebit

/-!
# Veil.RemovalDebitControls: negative controls for `Veil.RemovalDebit`

Each control drops a premise of Proposition 10.5(3) on numbers: removal must not raise the hazard per unit; the debit
must fit the allowance; and the allowance must be below the deposits. `uncharged_excess_unsound`, in
`Veil.RemovalDebit`, shows that the exposure above the level bought must be charged.
-/

open Veil.RemovalDebit

namespace Veil.RemovalDebitControls

/-- **`level_ge_iff` needs removal not to raise the hazard per unit.** With `DR = 2` and `D0 = 1`, no debit, and a bought
level of `1`, the bought level is as high as the ledger-only level, and removal's level is `1/2`. -/
theorem level_needs_less_hazard :
    ¬ (1 - 0 / 1 : ℝ) * (1 / 1) ≤ min 1 ((1 - 0 / 1) * 1 / 2) ∧ (1 - 0 / 1 : ℝ) * (1 / 1) ≤ 1 := by
  constructor <;> norm_num

/-- **`level_ge_iff` needs a debit within the allowance.** With `x = 2` and `L = 1` the allotment left is `-1`; with
`DR = 1/2`, `D0 = 1`, and the bought level `0`, the right side holds and the left side fails. -/
theorem level_needs_debit_within :
    ¬ (1 - 2 / 1 : ℝ) * (1 / 1) ≤ min 0 ((1 - 2 / 1) * 1 / (1 / 2)) ∧ (1 - 2 / 1 : ℝ) * (1 / 1) ≤ 0 := by
  constructor <;> norm_num

/-- **`debit_ge_iff` needs an allowance below the deposits.** With `M = 1` deposit and an allowance of `2`, the debit
`3/2` is past the least debit; but it is more than the deposits can bear, the level it "buys" is `-3`, and the claim
of part 3 fails. -/
theorem debit_needs_deposits :
    leastDebit 1 1 1 2 1 ≤ 3 / 2 ∧ levelBought 1 1 1 (3 / 2) = -3 ∧
      ¬ (1 - 3 / 2 / 2 : ℝ) * 1 ≤ levelBought 1 1 1 (3 / 2) := by
  have h2 : levelBought 1 1 1 (3 / 2) = -3 := by unfold levelBought; norm_num
  have h : ∀ s : ℝ, 0 ≤ s → 2 * (1 * 1 * 1 * 2) / (1 * 1 * (1 + 2) + 1 * 2 + s) ≤ (3 / 2 : ℝ) := fun s hs => by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact ⟨h _ (Real.sqrt_nonneg _), h2, by rw [h2]; norm_num⟩

end Veil.RemovalDebitControls
