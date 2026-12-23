/-
veil: release 57, negative controls for `Veil.SharesApart` (Propositions 10.7 and 10.9, and "How many authorizers").
PROOFS, 23 December 2026.
The statements are those of statements/SharesApartControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.SharesApart

/-!
# Veil.SharesApartControls: what the statements on unequal shares rest on

1. `every_party_must_gain`: "How many authorizers" fails with `λ̄ U° > U` alone; every party must have `λ̄ u°_p ≥ u_p`.
2. `refusals_must_leave_room`: at `f̄_v = 1` the refusing condition no longer reads the same with `ũ` and with `u`.
3. `own_inequality_must_cover_the_entry`: for serving in full, `λ_q u°_q > ũ_q` alone does not do against the adversary
   that the rule assumes, though `λ_q > ῑ`; it does in Proposition 10.7(c) for the milder one.
4. `strict_needs_a_change_of_own_hazard`: where the own hazards are equal, withdrawing service can leave the total as
   it is.
5. `escape_chance_at_most_one`: 10.7(e) for the assumed adversary asks `ῑ ≤ 1`.
6. `refusals_break_custody`: Proposition 10.9(d)'s parenthesis is needed: at `ῑ > 1 − f̄_v` custody alone can make
   refusal the least plan.
-/

open Veil.Install
open Veil.AssumedAdversary
open Veil.SharesApart

namespace Veil.SharesApartControls

/-- **Every party must be riskier outside (control for "How many authorizers").** Two parties, one held; `γ = 1`,
`s = 0`, `ρ_A = 1/4`, `f = 1/2`, share `1`, `u = (1, 0)`, and `u° = (0, 2)`. Then `λ̄ U° − U = 1 > 0` and
`0 < f < 1 − ρ_A`, and the test holds at `k = 0`, but the first authorizer raises the total from `2` to `9/4`, since
what the refused work of the second party adds is not offset by the first party's. -/
theorem every_party_must_gain :
    let u : Fin 2 → ℝ := ![1, 0]
    let uo : Fin 2 → ℝ := ![0, 2]
    ∑ p, u p < 1 * ∑ p, uo p ∧
      (1 / 2 : ℝ) * (1 - 1 / 2) ^ 0 * (1 * ∑ p, uo p - ∑ p, u p) <
          ((1 : ℕ) : ℝ) * 1 * (1 - 0) * (1 - 1 / 4) * (1 / 4) ^ 0 ∧
        servedTotal 1 1 0 (1 / 4) (1 / 2) 1 u uo 0 = 2 ∧ servedTotal 1 1 0 (1 / 4) (1 / 2) 1 u uo 1 = 9 / 4 := by
  intro u uo
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [u, uo, Fin.sum_univ_two]
  · simp [u, uo, Fin.sum_univ_two]; norm_num
  · rw [(served_closed 1 (by simp) 1 0 (1 / 4) (1 / 2) 1 u uo 0).1]
    simp [u, uo, Fin.sum_univ_two]; norm_num
  · rw [(served_closed 1 (by simp) 1 0 (1 / 4) (1 / 2) 1 u uo 1).1]
    simp [u, uo, Fin.sum_univ_two]; norm_num

/-- **The conditions differ at `f̄_v = 1` (control for `conditions_read_alike`).** With `u = 1`, `u° = 2`, and share `1`
the refusing condition holds with `ũ = 2` and fails with `u`. -/
theorem refusals_must_leave_room :
    (1 : ℝ) * 2 ≤ ownHazard 1 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 2) 0 ∧ ¬ (1 : ℝ) * 2 ≤ 1 := by
  unfold ownHazard; norm_num

/-- (helper) One party, unit demand: the total against the adversary that the rule assumes. -/
theorem one_party (g ib fv l u uo x : ℝ) :
    assumedHazard 1 g ib fv (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => 1) (fun _ => x) =
      g * (l + ib * (1 - l) * x) + ((u + fv * max (l * uo - u) 0) * x + l * uo * (1 - x)) := by
  unfold assumedHazard ownHazard
  rw [blind_topSum_const 1 _ (by simp)]
  simp

/-- **The own hazard's gain must cover what serving adds to the adversary's entry (control for `serve_strict` and
`least_plan_serves`).** One party, unit demand, `γ = 1`, `ῑ = 1/4`, `λ = 1/2 > ῑ`, `u = 0`, `u° = 1/8`: `λ u° > u`, and
serving in full raises the total from `9/16` to `5/8`. -/
theorem own_inequality_must_cover_the_entry :
    let H : ℝ → ℝ := fun x =>
      assumedHazard 1 1 (1 / 4) 0 (fun _ : Fin 1 => 1 / 2) (fun _ => 0) (fun _ => 1 / 8) (fun _ => 1) (fun _ => x)
    (0 : ℝ) < 1 / 2 * (1 / 8) ∧ H 0 = 9 / 16 ∧ H 1 = 5 / 8 := by
  intro H
  simp only [H, one_party]
  norm_num

/-- **The strict form needs a strict inequality (control for `refuse_strict` and `least_plan_refuses`).** One party at
share `1` with equal own hazards: withdrawing its service leaves the total as it is, and every plan is least. -/
theorem strict_needs_a_change_of_own_hazard :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      LeastPlan 1 1 (1 / 4) 0 (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => x) := by
  intro x hx
  refine ⟨⟨fun _ => hx.1, fun _ => hx.2⟩, fun e _ => ?_⟩
  have h1 : e = fun _ => e 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [h1, one_party, one_party]
  norm_num

/-- **The escape chance is at most one (control for `assumed_rises` and `least_assumed_rises`).** With one party served
in full, `γ = 1`, no own hazard, and a number `ῑ = 2` that is no chance, raising the share from `0` to `1` lowers the
total from `2` to `1`. -/
theorem escape_chance_at_most_one :
    let H : ℝ → ℝ := fun l =>
      assumedHazard 1 1 2 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    H 0 = 2 ∧ H 1 = 1 := by
  intro H
  simp only [H, one_party]
  norm_num

/-- **The parenthesis of Proposition 10.9(d) is needed (control for `custody_alone_with_refusals`).** One party, unit
demand, `γ = 1`, `ῑ = 3/4`, `u = 0`, `u° = u + γ = 1`, `λ_H = 1`, and the checks refuse half of honest work, so that `ῑ
≤ 1` and `ῑ > 1 − f̄_v`. Once custody has taken the adversary's share to `0`, refusing costs `1` and serving `5/4`. -/
theorem refusals_break_custody :
    let H : ℝ → ℝ := fun x => riskHazard2 1 1 (3 / 4) (fun _ : Fin 1 => 0) (fun _ => 1)
      (ownHazard (1 / 2) (fun _ => 1) (fun _ => 0) fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => x)
    H 0 = 1 ∧ H 1 = 5 / 4 := by
  intro H
  have h2 : ∀ x : ℝ, Install.topSum 1 (fun _ : Fin 1 => (1 : ℝ) * (3 / 4 * x + 0 * (1 - x))) =
      3 / 4 * x := fun x => by rw [blind_topSum_const 1 _ (by simp)]; simp
  simp only [H, riskHazard2, ownHazard, h2, Finset.univ_unique, Finset.sum_singleton]
  norm_num

end Veil.SharesApartControls
