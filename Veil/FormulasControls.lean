/-
veil: release 52, negative controls for `Veil.Formulas` (Sections 7, 8, and 10). PROOFS, 9 December 2026.
The statements are those of statements/FormulasControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Formulas

/-!
# Veil.FormulasControls: negative controls for `Veil.Formulas`

Each control shows that a premise or a distinction the statements of `Veil.Formulas` rely on is needed: dropping it
gives a false conclusion on a concrete case. A potency does not pass inside `⊕`; seats that pass together do not pass
with chance `ρ^k`; the forever condition is a knife-edge; the threshold of `best_seats` is needed; the additive ledger's
overcharge is not zero; and a static forecast fails under growth. Each checks the arithmetic of its stated example.
-/

open scoped BigOperators
open Finset
open Veil.Advise (oplus)
open Veil.Menu2 (escape)
open Veil.Formulas

namespace Veil.FormulasControls

noncomputable section

/-- **`⊕` does not commute with scaling.** A potency does not pass inside `⊕`: `γ (a ⊕ b) ≠ (γ a) ⊕ (γ b)` at
`γ = 1/2`, `a = b = 1` (`1/2` against `3/4`). So `γ ῑ E` is charged on the escape chance as a whole, never term by
term through `⊕`. -/
theorem oplus_not_scaling : (1 / 2 : ℝ) * oplus 1 1 ≠ oplus (1 / 2) (1 / 2) := by
  unfold oplus; norm_num

/-- **The power `k` is the formula's one independence premise.** If the seats pass together, each with chance `ρ`
(the pass indicator `θ ∈ {0, 1}` with `P(θ = 1) = ρ`), all `k` pass with chance `E[θ^k] = ρ`, not `ρ^k`: at
`ρ = 1/2`, `k = 2`, `1/2 > 1/4`. -/
theorem seats_need_independence :
    (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2) * 0 ^ 2 > (1 / 2 : ℝ) ^ 2 := by
  norm_num

/-- **Forever is a knife-edge.** Charges `1, 1/2, 1/4, …` fit the allowance `2` for every horizon, the condition
`C ≤ (1 − ζ) L` holding with equality, while the allowance `1999/1000` is overspent by round `11`. -/
theorem forever_knife_edge :
    (∀ T : ℕ, ∑ t ∈ range T, (1 : ℝ) * (1 / 2) ^ t ≤ 2) ∧
    ¬ (∑ t ∈ range 11, (1 : ℝ) * (1 / 2) ^ t ≤ 1999 / 1000) := by
  constructor
  · exact (decay_forever_iff (C := 1) (L := 2) (ζ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

/-- **The threshold condition of `best_seats` is needed.** At `V = 1000`, `κ = 1`, `s = 0`, `ρ = 1/2`, no seats
costs `1000` and one seat `501`: zero seats is not best when the first seat's gain, `500`, is worth more than its
price. -/
theorem best_seats_needs_threshold :
    1000 * escape 0 (1 / 2) 1 + 1 * ((1 : ℕ) : ℝ) < 1000 * escape 0 (1 / 2) 0 + 1 * ((0 : ℕ) : ℝ) := by
  unfold escape; norm_num

/-- **The additive ledger's overcharge is second order, not zero.** Two independent harms of chance `1/10` each:
the sum `2/10` exceeds the chance of either, `19/100`, by `1/100`, half the bound `(2/10)²/2 = 2/100`. -/
theorem overcharge_positive :
    (1 / 10 : ℝ) + 1 / 10 - oplus (1 / 10) (1 / 10) = 1 / 100 ∧ ((1 / 10 : ℝ) + 1 / 10) ^ 2 / 2 = 2 / 100 := by
  unfold oplus; constructor <;> norm_num

/-- **Growth defeats a static forecast.** With charges growing by `2` a round from `1`, the allowance `R₀ = 7` lasts
`3` rounds (`1 + 2 + 4 = 7`), not `7`: the fourth round would bring the total to `15`. -/
theorem growth_shortens :
    (∑ t ∈ range 3, (1 : ℝ) * 2 ^ t ≤ 7) ∧ ¬ (∑ t ∈ range 4, (1 : ℝ) * 2 ^ t ≤ 7) := by
  constructor <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num

end

end Veil.FormulasControls
