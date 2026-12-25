/-
veil: how hard a computation is, part 5: the same classes for Turing machines, and the one premise that carries the
results over. PROOFS, 24 December 2026.
The statements are those of statements/TuringLink_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.GateHardness

/-!
# Veil.TuringLink: from counted programs to Turing machines

`ByMachine f` says that some machine of Mathlib's model of a Turing machine (`Turing.FinTM2`, finitely many stacks)
computes `f` within a number of steps polynomial in the length of its input (`Turing.TM2ComputableInPolyTime`), data
being written as bits by `code`, one bit for each leaf and node. `InP`, `InNP`, `NPHard`, and `NPComplete` of
`Veil.PolyTime` at the class `ByMachine` are the textbook classes, word for word.

`MachinesAgree` says that the maps computed in polynomial time by machines are those computed in polynomial time by
the programs of `Veil.PolyTime`. It is standard: each construct of a program is a pass or two over its data on a
machine, and a machine with a polynomial clock is run by nested loops, its stacks being lists (Jones 1997, for a
language of the same kind). **It is a premise here, not proved.** It says nothing about gates, formulas, or graphs, and
nothing about NP. Mathlib asks only the alphabet of the input's stack to be finite. That adds no power: a machine has
finitely many finite statements and finitely many internal states, so it pushes only finitely many symbols. Under
`MachinesAgree` a theorem about programs is one about machines (`byMachine_eq`), and the theorems below restate
Proposition 4.4 so, each with two premises: the textbook theorem, about Turing machines, and `MachinesAgree`.
-/

open Veil.PolyTime Veil.HardProblems Veil.GateHardness

namespace Veil.TuringLink

/-- (definition) Data as bits: `0` for a leaf, `1` for a node, followed by its left part and its right part. -/
def code : Datum → List Bool
  | .leaf => [false]
  | .node l r => true :: (code l ++ code r)

/-- **The code has one bit for each leaf and node**, so sizes are lengths. -/
theorem length_code (x : Datum) : (code x).length = x.size := by
  induction x with
  | leaf => rfl
  | node l r hl hr => simp only [code, Datum.size, List.length_cons, List.length_append, hl, hr]

/-- (helper) -/
theorem code_append_inj (x : Datum) : ∀ (y : Datum) (u v : List Bool), code x ++ u = code y ++ v → x = y ∧ u = v := by
  induction x with
  | leaf =>
    intro y u v h
    cases y with
    | leaf => simpa [code] using h
    | node l r => simp [code] at h
  | node l r hl hr =>
    intro y u v h
    cases y with
    | leaf => simp [code] at h
    | node l' r' =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := hl _ _ _ h
      obtain ⟨h3, h4⟩ := hr _ _ _ h2
      exact ⟨by rw [h1, h3], h4⟩

/-- **Different data have different codes.** -/
theorem code_injective : Function.Injective code := by
  exact fun x y h =>
    (code_append_inj x y [] [] (by simpa using h)).1

/-- (definition) **Polynomial time on Turing machines**, in Mathlib's sense. -/
def ByMachine (f : Datum → Datum) : Prop := Nonempty (Turing.TM2ComputableInPolyTime code code f)

/-- (definition) **The link between the two models**: the same maps are computed in polynomial time by the programs of
`Veil.PolyTime` and by Turing machines. A premise of what follows. -/
def MachinesAgree : Prop := ∀ f, ByMachine f ↔ InPolyTime f

/-- **Under the link the two classes of maps are one**, so a theorem about programs is one about machines. -/
theorem byMachine_eq (link : MachinesAgree) : ByMachine = InPolyTime := by
  exact funext fun f => propext (link f)

/-- **Proposition 4.4(2) for Turing machines.** -/
theorem gate_npComplete (link : MachinesAgree) (threeSat_hard : NPHard ByMachine (lang ThreeSat)) :
    NPComplete ByMachine (lang GateExists) := by
  rw [byMachine_eq link] at *; exact GateHardness.gate_npComplete threeSat_hard

/-- **Proposition 4.4(4), polynomial time, for Turing machines.** -/
theorem gate_twoTwo_inP (link : MachinesAgree) (twoSat_inP : InP ByMachine (lang TwoSat)) :
    InP ByMachine (lang fun p => TwoTwo p ∧ GateExists p) := by
  rw [byMachine_eq link] at *; exact GateHardness.gate_twoTwo_inP twoSat_inP

/-- **Proposition 4.4(5), first case, for Turing machines.** -/
theorem gate_twoThree_npComplete (link : MachinesAgree) (threeSat_hard : NPHard ByMachine (lang ThreeSat)) :
    NPComplete ByMachine (lang fun p => TwoThree p ∧ GateExists p) := by
  rw [byMachine_eq link] at *; exact GateHardness.gate_twoThree_npComplete threeSat_hard

/-- **Proposition 4.4(5), second case, for Turing machines.** -/
theorem gate_threeTwo_npComplete (link : MachinesAgree)
    (threeColorable_hard : NPHard ByMachine (lang ThreeColorable)) :
    NPComplete ByMachine (lang fun p => ThreeTwo p ∧ GateExists p) := by
  rw [byMachine_eq link] at *; exact GateHardness.gate_threeTwo_npComplete threeColorable_hard

end Veil.TuringLink
