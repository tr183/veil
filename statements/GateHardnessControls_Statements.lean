/-
veil: how hard a computation is, negative controls for `Veil.GateHardness`, `Veil.TuringLink`, and `Veil.GateSort`
(Proposition 4.4). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/GateHardnessControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.GateHardness
import Veil.TuringLink
import Veil.GateSort

/-!
# Veil.GateHardnessControls: the questions have both answers, and the premises are used

* `gate_both`, `narrow_both`, `short_both`: the question, and its narrow cases of parts 4 and 5, have instances with a
  gate and instances without. So none of them is hard, or easy, for want of either.
* `three_routes_outside`, `three_observations_outside`: the instances that the two maps of part 5 make can lie outside
  part 4's bounds, each by one bound alone; within both, part 4's test applies.
* `map_checks_width`: without its check of the clauses the map from 3-satisfiability would answer yes on a formula that
  is not an instance.
* `premise_at_all_maps`: over the class of all maps, with no bound on time, hardness needs no premise: the premise and
  the conclusion speak of the bound.
* `id_byMachine`, `code_short`: the class of Turing machines is not empty, and its code is as short as the data.
* `unsorted_look`: looking up by halving is wrong on a list that is not sorted, so the sort in part 3 is needed.
* `sepTest_both`: the test of part 3 answers yes and no.
-/

open Veil.PolyTime Veil.HardProblems Veil.GateHardness

namespace Veil.GateHardnessControls

/-- (definition) A veto-capable visit. -/
def at' (o : Datum) : Visit Datum := ⟨o, true⟩

/-- (definition) Two observations. -/
def u : Datum := Datum.leaf
/-- (definition) -/
def v : Datum := Datum.yes
/-- (definition) A third. -/
def w : Datum := Datum.node Datum.yes Datum.leaf

/-- (definition) One task that a route showing `u` or one showing `v` serves; the route showing `u` is prohibited. -/
def open' : Routes := ([[[at' u], [at' v]]], [[at' u]])

/-- (definition) The same with the route showing `v` prohibited too. -/
def shut : Routes := ([[[at' u], [at' v]]], [[at' u], [at' v]])

/-- **The question has both answers.** -/
theorem gate_both : GateExists open' ∧ ¬ GateExists shut := by
  sorry

/-- (helper) -/
theorem veto_one (o : Datum) : (Gates2.vetoObs [at' o]).length = 1 := by
  sorry

/-- **So have its cases in parts 4 and 5 with two routes a task.** -/
theorem narrow_both : ((TwoTwo open' ∧ GateExists open') ∧ TwoTwo shut ∧ ¬ GateExists shut) ∧
    TwoThree open' ∧ TwoThree shut := by
  sorry

/-- **And the case of three routes of one visit.** -/
theorem short_both : (ThreeTwo open' ∧ GateExists open') ∧ ThreeTwo shut ∧ ¬ GateExists shut := by
  sorry

/-- **Two bounds, first.** Three routes to a task, of one visit each, and prohibited routes of at most two observations:
within the second case of part 5 and outside part 4. -/
theorem three_routes_outside : ThreeTwo ([[[at' u], [at' v], [at' w]]], [[at' u]]) ∧
    ¬ TwoTwo ([[[at' u], [at' v], [at' w]]], [[at' u]]) := by
  sorry

/-- **Two bounds, second.** Two routes to a task and a prohibited route of three observations: within the first case of
part 5 and outside part 4. -/
theorem three_observations_outside : TwoThree ([[[at' u], [at' v]]], [[at' u, at' v, at' w]]) ∧
    ¬ TwoTwo ([[[at' u], [at' v]]], [[at' u, at' v, at' w]]) := by
  sorry

/-- (definition) The map of part 2 without its check that clauses have at most three literals. -/
def unchecked (φ : Formula) : Routes :=
  (φ.flatMap fun C => C.map fun l => [[⟨lit l.1 true, true⟩], [⟨lit l.1 false, true⟩]],
    φ.map fun C => C.map fun l => ⟨lit l.1 (!l.2), true⟩)

/-- **The check in the map is needed.** One clause of four different literals is no yes-instance, and without the check
its image has a gate. -/
theorem map_checks_width :
    let φ : Formula := [[(u, true), (v, true), (w, true), (Datum.node u v, true)]]
    ¬ ThreeSat φ ∧ GateExists (unchecked φ) ∧ ¬ GateExists (ofFormula φ) := by
  sorry

/-- **The premise speaks of the bound on time.** Over the class of all maps the question is NP-hard with no premise. -/
theorem premise_at_all_maps : NPHard (fun _ => True) (lang GateExists) := by
  sorry

/-- **A Turing machine computes the identity in polynomial time**, as a program does. -/
theorem id_byMachine : TuringLink.ByMachine (fun x => x) ∧ InPolyTime fun x => x := by
  sorry

/-- The code of a tree and its size agree, on an example. -/
theorem code_short : TuringLink.code w = [true, true, false, false, false] ∧ w.size = 5 := by
  sorry

/-- **The sort in part 3 is needed.** On the list `2, 1, 0` looking `0` up by halving does not find it. -/
theorem unsorted_look : (GateSort.look 0 3 [2, 1, 0]).run GateSort.byOrder = false ∧ (0 : ℕ) ∈ [2, 1, 0] := by
  sorry

/-- **The test of part 3 gives both answers**: with `1` shown by a required route, a prohibited route that shows `2` is
stopped and one that shows `1` is not; and an observation at a visit that is not veto-capable is no help. -/
theorem sepTest_both :
    (GateSort.sepTest [[⟨1, true⟩]] [[⟨1, true⟩, ⟨2, true⟩]]).run (GateSort.byOrder (O := ℕ)) = true ∧
      (GateSort.sepTest [[⟨1, true⟩]] [[⟨1, true⟩]]).run (GateSort.byOrder (O := ℕ)) = false ∧
        (GateSort.sepTest [[⟨1, true⟩]] [[⟨1, true⟩, ⟨2, false⟩]]).run (GateSort.byOrder (O := ℕ)) = false := by
  sorry

end Veil.GateHardnessControls
