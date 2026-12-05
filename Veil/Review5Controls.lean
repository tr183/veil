/-
veil: negative controls for `Veil.Review5`. PROOFS, 5 December 2026.
The statements are those of statements/Review5Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Review5

open scoped BigOperators

namespace Veil.Review5Controls

open Veil Veil.Review5

/-- `slack_sealed`'s last part needs `c = γῑ > 0`: at `γ = 0` with one party of unit demand and no own hazard, the
plan that serves it in full is within the slack `0`. -/
theorem zero_slack_needs_c_pos :
    ¬ ∀ e ∈ slackSet 1 (0 : ℝ) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0, ∀ p, e p = 0 := by
  intro H
  have hH : ∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ (fun _ => (1 : ℝ)) p) →
      riskHazard 1 (0 : ℝ) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e =
        0 + hazard 1 0 (fun _ => 0) e := by
    intro e _
    rw [zero_add, hazard_sealed 1 0 1 _ _ _ _ e (by norm_num) fun _ => rfl, zero_mul]
  have hin : (fun _ : Fin 1 => (1 : ℝ)) ∈
      slackSet 1 (0 : ℝ) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 := by
    refine (affine_slack_iff 1 0 1 0 0 0 _ _ _ _ (fun _ => 0) le_rfl (fun _ => le_rfl) (fun _ => zero_le_one)
      hH _).2 ⟨fun p => ⟨zero_le_one, le_rfl⟩, ?_⟩
    unfold hazard; simp
  have := H _ hin 0
  norm_num at this

/-- `slack_sealed` needs the outside sealed: in the round of Proposition 10.22(c), at the slack `1/20`, no common cap
lies within the slack. -/
theorem common_cap_needs_sealed :
    ¬ ∃ θ, (fun p => min (exD p) θ) ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD (1 / 20) := by
  rintro ⟨θ, hθ⟩
  exact (slack_open_not_cap (1 / 20) (by norm_num) (by norm_num)).2.2.2 θ hθ

/-- `pooled_potency_bound` needs the potency read at the pooled scale: for `P(z) = z²`, the ratio `P(1)/1 = 1` read at
one party's exposure `1` does not bound `P` on `(0, 2]`, the scale two parties pool. -/
theorem one_party_potency_not_pooled :
    ¬ ∀ z : ℝ, 0 < z → z ≤ 2 → z ^ 2 ≤ ((1 : ℝ) ^ 2 / 1) * z := by
  intro H
  have := H 2 (by norm_num) le_rfl
  norm_num at this

/-- `proj_absorbing` needs a rule that is `0` on a window of zeros: under the rule `φ ≡ 1`, a party that executed
nothing is projected at `1` again. -/
theorem absorbing_needs_zero_rule :
    ¬ ∀ t : ℕ, projNext 1 (fun _ _ => 1) (fun _ => 0) t = 0 := by
  intro H
  have := H 0
  simp [projNext] at this

/-- `topSum_weighted_ge` does not hold with `1` in place of the number of resources: with `m = 1`, parties `(1, 0)`
and `(0, 1)` and unit potencies, the sum of the per-resource terms exceeds the weighted `Top_1`. -/
theorem weighted_split_not_exact :
    ¬ ∑ r : Fin 2, (1 : ℝ) * topSum 1 (fun p : Fin 2 => (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) p r) ≤
      topSum 1 (fun p : Fin 2 => ∑ r : Fin 2, (1 : ℝ) * ![![1, 0], ![0, 1]] p r) := by
  rw [worked_vector_gap.1, worked_vector_gap.2]
  norm_num

/-- `vertex_test` needs convexity in each resource: some `P` passes at every vertex of `[0, 2]²` and fails inside. -/
theorem vertex_test_needs_convex :
    ¬ ∀ P : (Fin 2 → ℝ) → ℝ, (∀ v : Fin 2 → ℝ, (∀ r, v r = 0 ∨ v r = 2) → P v ≤ ∑ r, 1 / 2 * v r) →
      ∀ z : Fin 2 → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ 2) → P z ≤ ∑ r, 1 / 2 * z r := by
  intro H
  have h := H (fun v => if 1 ≤ v 0 + v 1 then 1 else 0) vertex_test_needs_convexity.1 ![1 / 2, 1 / 2]
    (fun r => by fin_cases r <;> norm_num)
  linarith [vertex_test_needs_convexity.2]

/-- `bundle_cap_pool`: a cap on each party's bundle does not remove the pooled product for `m ≥ 2`: at `m = 2`, one
party holding each resource pools a product of `1`. -/
theorem bundle_cap_not_zero : ¬ ∀ j ≤ 2, j * (2 - j) = 0 := by
  intro H
  have := H 1 (by norm_num)
  norm_num at this

/-- `bilinear_coeff` needs the corner: with `κ = 1`, `X̄ = Ȳ = 1`, `γ_y = 0` and `γ_x = 1/2 < κȲ`, the bound fails at
`(1, 1)`. -/
theorem bilinear_needs_corner :
    ¬ ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 1 * x * y ≤ 1 / 2 * x + 0 * y := by
  intro H
  have := H 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
  norm_num at this

end Veil.Review5Controls
