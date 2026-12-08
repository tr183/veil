/-
veil: negative controls for `Veil.Review5`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review5Controls.lean` repeats every statement word for word. This file
was made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of `Veil.Review5` dropped, or
its conclusion changed to a form a reader might expect.
-/
import Veil.Review5

open scoped BigOperators

namespace Veil.Review5Controls

open Veil Veil.Review5

/-- `slack_sealed`'s last part needs `c = γῑ > 0`: at `γ = 0` with one party of unit demand and no own hazard, the
plan that serves it in full is within the slack `0`. -/
theorem zero_slack_needs_c_pos :
    ¬ ∀ e ∈ slackSet 1 (0 : ℝ) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0, ∀ p, e p = 0 := by
  sorry

/-- `slack_sealed` needs the outside sealed: in the round of Proposition 10.12(c), at the slack `1/20`, no common cap
lies within the slack. -/
theorem common_cap_needs_sealed :
    ¬ ∃ θ, (fun p => min (exD p) θ) ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD (1 / 20) := by
  sorry

/-- `pooled_potency_bound` needs the potency read at the pooled scale: for `P(z) = z²`, the ratio `P(1)/1 = 1` read at
one party's exposure `1` does not bound `P` on `(0, 2]`, the scale two parties pool. -/
theorem one_party_potency_not_pooled :
    ¬ ∀ z : ℝ, 0 < z → z ≤ 2 → z ^ 2 ≤ ((1 : ℝ) ^ 2 / 1) * z := by
  sorry

/-- `proj_absorbing` needs a rule that is `0` on a window of zeros: under the rule `φ ≡ 1`, a party that executed
nothing is projected at `1` again. -/
theorem absorbing_needs_zero_rule :
    ¬ ∀ t : ℕ, projNext 1 (fun _ _ => 1) (fun _ => 0) t = 0 := by
  sorry

/-- `topSum_weighted_ge` does not hold with `1` in place of the number of resources: with `m = 1`, parties `(1, 0)`
and `(0, 1)` and unit potencies, the sum of the per-resource terms exceeds the weighted `Top_1`. -/
theorem weighted_split_not_exact :
    ¬ ∑ r : Fin 2, (1 : ℝ) * topSum 1 (fun p : Fin 2 => (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) p r) ≤
      topSum 1 (fun p : Fin 2 => ∑ r : Fin 2, (1 : ℝ) * ![![1, 0], ![0, 1]] p r) := by
  sorry

/-- `vertex_test` needs convexity in each resource: some `P` passes at every vertex of `[0, 2]²` and fails inside. -/
theorem vertex_test_needs_convex :
    ¬ ∀ P : (Fin 2 → ℝ) → ℝ, (∀ v : Fin 2 → ℝ, (∀ r, v r = 0 ∨ v r = 2) → P v ≤ ∑ r, 1 / 2 * v r) →
      ∀ z : Fin 2 → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ 2) → P z ≤ ∑ r, 1 / 2 * z r := by
  sorry

/-- `bundle_cap_pool`: a cap on each party's bundle does not remove the pooled product for `m ≥ 2`: at `m = 2`, one
party holding each resource pools a product of `1`. -/
theorem bundle_cap_not_zero : ¬ ∀ j ≤ 2, j * (2 - j) = 0 := by
  sorry

/-- `bilinear_coeff` needs the corner: with `κ = 1`, `X̄ = Ȳ = 1`, `γ_y = 0` and `γ_x = 1/2 < κȲ`, the bound fails at
`(1, 1)`. -/
theorem bilinear_needs_corner :
    ¬ ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 1 * x * y ≤ 1 / 2 * x + 0 * y := by
  sorry

end Veil.Review5Controls
