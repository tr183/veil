/-
veil: release 55, negative controls for `Veil.AdvicePlans` (Section 10). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdvicePlansControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdvicePlans

/-!
# Veil.AdvicePlansControls: negative controls for `Veil.AdvicePlans`

Each control shows that a premise of `Veil.AdvicePlans` is needed: a positive factor; an added term that no safeguard
moves; a least plan; and amounts that are not negative. `regret_needs_one`, in `Veil.AdvicePlans`, shows that
`K̲ ≤ 1 ≤ K̄` is needed.
-/

open Finset
open Veil.AdvicePlans

namespace Veil.AdvicePlansControls

/-- **`advised_mul` needs a positive factor.** The configuration `true` has the hazard `1` and `false` has `0`. Scaled by
`0` the two tie, and `true` is advised; it is not advised before. -/
theorem scale_needs_positive :
    Advised univ (fun σ : Bool => (0 : ℝ) * (if σ then 1 else 0)) true ∧
      ¬ Advised univ (fun σ : Bool => if σ then (1 : ℝ) else 0) true := by
  sorry

/-- **`advised_add_const` needs the same term at every configuration.** With the hazards `1` and `0`, adding `2` to the
second only turns the advice around. -/
theorem added_term_must_not_move :
    Advised univ (fun σ : Bool => (if σ then (1 : ℝ) else 0) + if σ then 0 else 2) true ∧
      ¬ Advised univ (fun σ : Bool => if σ then (1 : ℝ) else 0) true := by
  sorry

/-- **Some plan must have the least hazard.** Among plans `n = 0, 1, 2, …` with the hazard `1 / (n + 1)`, the least over
plans is `0`, and no plan has it. -/
theorem least_plan_needs_compactness :
    ¬ HasLeast (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  sorry

/-- **`potency_premise` needs amounts that are not negative.** One class with the amount `-1`, the true potency `1`, and
the estimate `1/2`, within the factors `1` and `2`: the lower bound `-1/2` is above the value `-1`. -/
theorem potency_premise_needs_nonneg :
    ((1 : ℝ) * (1 / 2) ≤ 1 ∧ (1 : ℝ) ≤ 2 * (1 / 2)) ∧ ¬ (1 : ℝ) * (1 / 2 * -1 + 0) ≤ 1 * -1 + 0 := by
  sorry

end Veil.AdvicePlansControls
