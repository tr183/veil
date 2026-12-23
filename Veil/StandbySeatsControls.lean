/-
veil: release 55, negative controls for `Veil.StandbySeats` (Section 12). PROOFS, 22 December 2026.
The statements are those of statements/StandbySeatsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StandbySeats

/-!
# Veil.StandbySeatsControls: negative controls for `Veil.StandbySeats`

Each control drops a premise of Proposition 12.15(3) on a registry of two or three names and one count: a start within
the caps; standbys of one seat each; and the room in the bound. In `Veil.StandbySeats`, `entry_needs_room` and
`return_needs_rule` do the same for a passed entry and for a rebuilt seat, and `version4_rule_counterexample` for
version 4's rule.
-/

open Finset
open scoped BigOperators
open Veil.StandbySeats

namespace Veil.StandbySeatsControls

/-- **The start must be within the caps.** One unit of cap `1` holds two seats from the start. No event need occur: the
coalition holds `2` seats, past `1 · 1 + 0 = 1`. -/
theorem standby_needs_a_start :
    let u : Fin 1 → Fin 2 → Fin 1 := fun _ _ => 0
    ¬ WithinCaps u (fun _ => 1) (fun _ => 1) 0 ∅ {0, 1} ∧ 1 * 1 + 0 < ∑ _i ∈ ({0, 1} : Finset (Fin 2)), 1 := by
  unfold WithinCaps unitSeats newSeats
  decide

/-- **A standby must hold one seat.** One unit has the cap `2` and holds one seat, so it is below its cap and the rule
admits a standby. If that standby holds two seats, the unit then holds `3`. -/
theorem standby_needs_one_seat :
    let u : Fin 1 → Fin 2 → Fin 1 := fun _ _ => 0
    let h : Fin 2 → ℕ := ![1, 2]
    WithinCaps u h (fun _ => 2) 0 ∅ {0} ∧ Admits u h (fun _ => 2) 0 ∅ {0} 1 ∧
      ¬ WithinCaps u h (fun _ => 2) 0 ∅ {0, 1} := by
  unfold WithinCaps Admits unitSeats newSeats
  decide

/-- **The room belongs in the bound.** One newcomer sits, within a room of `1`. A coalition of that newcomer alone lies in
no established unit, and holds one seat: more than `0`, and exactly the room. -/
theorem room_belongs_in_bound :
    let u : Fin 1 → Fin 1 → Fin 1 := fun _ _ => 0
    WithinCaps u (fun _ => 1) (fun _ => 1) 1 {0} {0} ∧ 0 * 1 < ∑ _i ∈ ({0} : Finset (Fin 1)), 1 ∧
      ∑ _i ∈ ({0} : Finset (Fin 1)), 1 ≤ 0 * 1 + 1 := by
  unfold WithinCaps unitSeats newSeats
  decide

end Veil.StandbySeatsControls
