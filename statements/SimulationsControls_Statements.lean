/-
veil: negative controls for `Veil.Simulations`. STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/SimulationsControls.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Simulations

open scoped BigOperators

namespace Veil.SimulationsControls

open Veil

/-- **Control for `work_above_breaks_iff`: `L > 0` is needed.** At `L = −1`, `ε = 1`, `ζ = 1/2`, `φ₀ = 1` and `T = 2`
the cumulative hazard `−3/2` does not exceed `L`, while `ζ^2 = 1/4 < ε/(1 + ε) = 1/2`. -/
theorem breaks_needs_L_pos :
    ¬ ((-1 : ℝ) < ∑ t ∈ Finset.range 2, (1 : ℝ) * (1 / 2) ^ t * ((1 + 1) * (-1 * (1 - 1 / 2) / 1)) ↔
      (1 / 2 : ℝ) ^ 2 < 1 / (1 + 1)) := by
  sorry

/-- **Control for `seer_harms_surely`: blind rounds are needed.** With no blind rounds (`s = 0`), an adversary that
attacks only in blind rounds never attacks, and its chance of a harm stays `0` at every horizon. -/
theorem seer_needs_blind :
    ¬ ∃ T : ℕ, (1 / 2 : ℝ) < harmWithin (InBrief.everyRound (0 * (1 / 2)) (by norm_num) (by norm_num))
      (fun _ x => x) T [] := by
  sorry

/-- **Control for `steered_escape_certain`: at least `k` seats are needed.** An adversary holding no seat cannot steer
its attempt to one of its own. -/
theorem steered_needs_seats :
    ¬ ∃ σ : Fin 1 → Fin 1, Function.Injective σ ∧ (∀ j, σ j ∈ (∅ : Finset (Fin 1))) ∧
      ∏ j, (if σ j ∈ (∅ : Finset (Fin 1)) then (1 : ℝ) else 1 / 2) = 1 := by
  sorry

/-- **Control for `joint_pass_le`: a law needs nonnegative weights.** With weight `1` on `true` and `−1` on
`false`, the "chance" of both events is `1`, above the `0` of the first. -/
theorem joint_pass_needs_nonneg :
    ¬ Rest.massOf (fun x : Bool => if x then (1 : ℝ) else -1) (fun x => True ∧ x = true) ≤
      Rest.massOf (fun x : Bool => if x then (1 : ℝ) else -1) (fun _ => True) := by
  sorry

end Veil.SimulationsControls
