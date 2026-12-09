/-
veil: negative controls for `Veil.Safeguards`. STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/SafeguardsControls.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Safeguards

open scoped BigOperators

namespace Veil.SafeguardsControls

open Veil

/-- **Control for `split_level`: a law needs nonnegative weights.** With weight `−1` on one point, where both of two
certificates fail, each fails with "chance" `−1 ≤ −1`, and the selected one fails with `−1`, above the sum `−2`. -/
theorem split_level_needs_nonneg :
    Rest.massOf (fun _ : Unit => (-1 : ℝ)) (fun _ => (true : Bool) = true) ≤ -1 ∧
      ¬ Rest.massOf (fun _ : Unit => (-1 : ℝ)) (fun _ => (true : Bool) = true) ≤ ∑ _k : Fin 2, (-1 : ℝ) := by
  sorry

/-- **Control for `fresh_evidence`: the selection data need a law of total `1`.** With weight `2` on the one data
point and a certificate failing with chance `1 ≤ 1` on the fresh evidence, the product gives `2`, above `1`. -/
theorem fresh_needs_law :
    Rest.massOf (fun _ : Unit => (1 : ℝ)) (fun _ => (true : Bool) = true) ≤ 1 ∧
      ¬ Rest.massOf (fun _ : Unit × Unit => (2 : ℝ) * 1) (fun _ => (true : Bool) = true) ≤ 1 := by
  sorry

/-- **Control for `timely_needs_cover`: an asset pays no deadline before it can be collected.** Without that
condition, assets of `2` collectable from time `1` "pay" both remedies, yet they do not cover the remedy due at
deadline `0`. -/
theorem timely_needs_order :
    ∃ x : ℕ → ℕ → ℝ, (∀ s t, 0 ≤ x s t) ∧
      (∀ s < 2, ∑ t ∈ Finset.range 2, x s t ≤ (if s = 1 then (2 : ℝ) else 0)) ∧
      (∀ t < 2, ∑ s ∈ Finset.range 2, x s t = 1) ∧
      ¬ ∑ _u ∈ Finset.range 1, (1 : ℝ) ≤ ∑ s ∈ Finset.range 1, (if s = 1 then (2 : ℝ) else 0) := by
  sorry

/-- **Control for `disagreement_error_rate`: a law needs nonnegative weights.** With weight `−1` on one pair whose
verdicts differ and are both wrong, half the disagreement, `−1/2`, exceeds the error rate `−1`. -/
theorem disagreement_needs_nonneg :
    ¬ Rest.massOf (fun _ : Unit => (-1 : ℝ)) (fun _ => (1 : ℕ) ≠ 2) / 2 ≤
      (Rest.massOf (fun _ : Unit => (-1 : ℝ)) (fun _ => (1 : ℕ) ≠ 0) +
        Rest.massOf (fun _ : Unit => (-1 : ℝ)) (fun _ => (2 : ℕ) ≠ 0)) / 2 := by
  sorry

/-- **Control for `payload_records`: the payload must be recoverable.** An encoding of one-bit payloads into no records
exists, but it is not injective, and `1 ≤ 0` fails. -/
theorem payload_needs_injective :
    ∃ enc : (Fin 1 → Bool) → (Fin 0 → Fin (2 ^ 0)), ¬ Function.Injective enc ∧ ¬ (1 ≤ 0 * 0) := by
  sorry

end Veil.SafeguardsControls
