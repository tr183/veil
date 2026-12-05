/-
veil: negative controls for `Veil.Panels4`. PROOFS, 5 December 2026.
The statements are those of statements/Panels4Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  have h : markedChance (P := 8) {0, 1, 2, 3, 4} {0, 1} = 2 / 5 := by
    rw [marked_eq _ _ ⟨0, by decide⟩]
    norm_num [show ({0, 1, 2, 3, 4} ∩ {0, 1} : Finset (Fin 8)) = {0, 1} by decide]
  exact ⟨h, by rw [h]; norm_num⟩

set_option maxRecDepth 100000 in
/-- **The skipped standbys raise the chance** (`examples/relief_deadline.py`). Two at once both marked: `2/245` from
all `50` registered, below `5/248` from the `32` eligible; the registered-pool figure understates the chance. -/
theorem registered_figure_understates : hypTail 2 50 5 0 2 < hypTail 2 32 5 0 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **One filling does not bound a sequence with silencing** (`examples/standby_pool.py` part D). Among `32` eligible
with at most two at once, the dynamic program's adversary reaches two marked at once with chance `5737/25172` over
six appointments, above one filling's `5/248` (part 5(a)); the sequence needs part 5(b). -/
theorem one_filling_not_sequence : hypTail 2 32 5 0 2 < resampleV 2 2 6 5 27 0 0 := by
  decide +kernel

/-- **The joint reserve needs outages that occur together** (`examples/joint_reserve.py`). The reserve `10` that
covers the two obligations `(2, 8)` and `(8, 2)` when they meet the same outage does not cover them when each may
meet a different one (outage `(1, 0)` charges `8 + 8`): Proposition 13.16(4)'s premise on `S` carries weight. -/
theorem joint_needs_common_outage :
    JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) := by
  refine ⟨worked_joint_reserve.2.1, fun h => ?_⟩
  have := (h ![1, 0]).2
  simp [Fin.sum_univ_two, Veil.Panels3.exV2] at this
  norm_num at this

/-- **A slot for each outage is not a slot for the class** (Proposition 13.17(4)). One obligation, two outages that
the rule cannot tell apart, served by slot `0` in the first and slot `1` in the second: each outage has an
assignment, and no slot committed before the outage shows itself serves both. -/
theorem class_needs_intersection :
    (∀ s : Fin 2, ∃ f : Unit → Fin 2, Function.Injective f ∧ ∀ i, f i ∈ ({s} : Finset (Fin 2))) ∧
    ¬ ∃ f : Unit → Fin 2, Function.Injective f ∧ ∀ s ∈ (Finset.univ : Finset (Fin 2)), ∀ i,
      f i ∈ ({s} : Finset (Fin 2)) := by
  refine ⟨fun s => ⟨fun _ => s, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self s⟩, ?_⟩
  rintro ⟨f, -, h⟩
  have h0 := h 0 (Finset.mem_univ _) ()
  have h1 := h 1 (Finset.mem_univ _) ()
  rw [Finset.mem_singleton] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

end Veil.Panels4Controls
