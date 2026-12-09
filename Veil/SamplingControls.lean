/-
veil: negative controls for `Veil.Sampling`. PROOFS, 9 December 2026.
The statements are those of statements/SamplingControls_Statements.lean, word for word. The statements file was
made from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a
build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Sampling

open scoped BigOperators

namespace Veil.SamplingControls

/-- **Control for `draw_mixed_chances_le`: pass chances must be nonnegative.** With values `−1, −1, 2` on three
seats and `k = 3`, the mean of the products is `2`, above the cube `0` of their mean. -/
theorem draw_needs_nonneg :
    ¬ (∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3, ∏ i ∈ T, (![-1, -1, 2] : Fin 3 → ℝ) i) /
        ((Fintype.card (Fin 3)).choose 3 : ℝ) ≤
      ((∑ i, (![-1, -1, 2] : Fin 3 → ℝ) i) / Fintype.card (Fin 3)) ^ 3 := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
  rw [h]
  simp [Fin.prod_univ_three, Fin.sum_univ_three]
  norm_num

end Veil.SamplingControls
