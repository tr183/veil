/-
veil: negative controls for `Veil.Panels4`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Panels4Controls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample from the paper's examples. Its docstring names the instance.
-/
import Mathlib
import Veil.Panels3
import Veil.Panels4

open scoped BigOperators

namespace Veil.Panels4Controls

open Veil.Panels4

/-- **The draw is not uniform over the registered pool** (`examples/standby_pool.py` part B). Eight registered
standbys, three skipped at their caps, two marked: the skip rule brings a marked standby with chance `2/5`, the share
of the eligible pool, not `2/8`, the share of the registered pool; a statement of Proposition 13.15(4) over the
registered pool fails. -/
theorem skip_not_registered_share :
    markedChance (P := 8) {0, 1, 2, 3, 4} {0, 1} = 2 / 5 ∧ markedChance (P := 8) {0, 1, 2, 3, 4} {0, 1} ≠ 2 / 8 := by
  sorry

set_option maxRecDepth 100000 in
/-- **The skipped standbys raise the chance** (`examples/relief_deadline.py`). Two at once both marked: `2/245` from
all `50` registered, below `5/248` from the `32` eligible; the registered-pool figure understates the chance. -/
theorem registered_figure_understates : hypTail 2 50 5 0 2 < hypTail 2 32 5 0 2 := by
  sorry

set_option maxRecDepth 100000 in
/-- **One filling does not bound a sequence with silencing** (`examples/standby_pool.py` part D). Among `32` eligible
with at most two at once, the dynamic program's adversary reaches two marked at once with chance `5737/25172` over
six appointments, above one filling's `5/248` (part 5(a)); the sequence needs part 5(b). -/
theorem one_filling_not_sequence : hypTail 2 32 5 0 2 < resampleV 2 2 6 5 27 0 0 := by
  sorry

/-- **The joint reserve needs outages that occur together** (`examples/joint_reserve.py`). The reserve `10` that
covers the two obligations `(2, 8)` and `(8, 2)` when they meet the same outage does not cover them when each may
meet a different one (outage `(1, 0)` charges `8 + 8`): Proposition 13.16(4)'s premise on `S` carries weight. -/
theorem joint_needs_common_outage :
    JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) := by
  sorry

/-- **A slot for each outage is not a slot for the class** (Proposition 13.17(4)). One obligation, two outages that
the rule cannot tell apart, served by slot `0` in the first and slot `1` in the second: each outage has an
assignment, and no slot committed before the outage shows itself serves both. -/
theorem class_needs_intersection :
    (∀ s : Fin 2, ∃ f : Unit → Fin 2, Function.Injective f ∧ ∀ i, f i ∈ ({s} : Finset (Fin 2))) ∧
    ¬ ∃ f : Unit → Fin 2, Function.Injective f ∧ ∀ s ∈ (Finset.univ : Finset (Fin 2)), ∀ i,
      f i ∈ ({s} : Finset (Fin 2)) := by
  sorry

end Veil.Panels4Controls
