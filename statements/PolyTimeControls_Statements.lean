/-
veil: how hard a computation is, negative controls for `Veil.PolyTime` and `Veil.HardProblems`. STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/PolyTimeControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems

/-!
# Veil.PolyTimeControls: the definitions say something

* Polynomial time is a real bound: a program can take exponential time (`bush_time`), and the map it computes is
  computed by no program in polynomial time (`bush_not_polyTime`).
* NP-hardness is a real property: a problem with no yes-instance, or no no-instance, does not have it, over any class
  of maps with a constant map (`empty_not_npHard`, `full_not_npHard`); and the bound on the maps is what gives it
  content, for over the class of all maps every problem with a yes and a no is NP-hard and P = NP
  (`all_maps_hard`, `all_maps_pEqNP`).
* The textbook problems have yes-instances and no-instances (`threeSat_both`, `twoSat_both`, `threeColorable_both`,
  `hasCover_both`, `hasClique_both`), so no premise that one of them is NP-hard fails for want of either; and the bound
  of three literals is part of the question (`fourth_literal`).
* Numbers are in unary (`number_size`), so a bound in the size of the input is a bound in the numbers too.
-/

open Veil.PolyTime Veil.HardProblems

namespace Veil.PolyTimeControls

/-! ## 1. Polynomial time -/

/-- (definition) The full tree of a given depth. -/
def bush : ℕ → Datum
  | 0 => Datum.leaf
  | n + 1 => Datum.node (bush n) (bush n)

/-- (helper) -/
theorem size_bush (n : ℕ) : 2 ^ n ≤ (bush n).size := by
  sorry

/-- (definition) The program that pairs its state with itself, once for each leaf and node of its input. -/
def bushProg : Prog := .comp (.loop (.pair .id .id)) (.pair .id .leaf)

/-- **The program returns the full tree whose depth is the size of its input.** -/
theorem bushProg_eval (x : Datum) : bushProg.eval x = bush x.size := by
  sorry

/-- (helper) No polynomial is above `2 ^ n` at every `n`. -/
theorem no_poly_above (P : Polynomial ℕ) : ∃ n, P.eval n < 2 ^ n := by
  sorry

/-- (helper) A tree of size `2 n + 1`. -/
theorem size_row (n : ℕ) : (Datum.ofItems (List.replicate n Datum.leaf)).size = 2 * n + 1 := by
  sorry

/-- (helper) -/
theorem bush_not_polyBdd : ¬ PolyBdd fun x => (bush x.size).size := by
  sorry

/-- **A program can take more than polynomial time.** -/
theorem bush_time : ¬ PolyBdd bushProg.time := by
  sorry

/-- **And a map can be computed and have no program that runs in polynomial time.** -/
theorem bush_not_polyTime : (∃ p : Prog, ∀ x, p.eval x = bush x.size) ∧ ¬ InPolyTime fun x => bush x.size := by
  sorry

/-- **Numbers are in unary**: a tree read as the number `n` has more than `n` leaves and nodes. -/
theorem number_size (x : Datum) : (read x : ℕ) < x.size := by
  sorry

/-! ## 2. The classes -/

/-- (helper) -/
theorem const_inNP (b : Prop) : InNP InPolyTime {_x | b} := by
  sorry

/-- **A problem with no yes-instance is not NP-hard.** -/
theorem empty_not_npHard : ¬ NPHard InPolyTime ∅ := by
  sorry

/-- **Nor is one with no no-instance.** -/
theorem full_not_npHard : ¬ NPHard InPolyTime Set.univ := by
  sorry

/-- **The bound on the maps is what hardness is about.** Over the class of all maps every problem with a yes and a no is
NP-hard. -/
theorem all_maps_hard {L : Set Datum} {a b : Datum} (ha : a ∈ L) (hb : b ∉ L) : NPHard (fun _ => True) L := by
  sorry

/-- **And P = NP.** -/
theorem all_maps_pEqNP : PEqNP (fun _ => True) := by
  sorry

/-! ## 3. The textbook problems have both answers -/

/-- (definition) Three names. -/
def a : Datum := Datum.leaf
/-- (definition) -/
def b : Datum := Datum.yes
/-- (definition) -/
def c : Datum := Datum.node Datum.yes Datum.leaf
/-- (definition) A fourth. -/
def d : Datum := Datum.node Datum.leaf Datum.yes

/-- `(a ∨ b) ∧ ¬ a` holds for some values; `a ∧ ¬ a` for none. -/
theorem threeSat_both : ThreeSat [[(a, true), (b, true)], [(a, false)]] ∧ ¬ ThreeSat [[(a, true)], [(a, false)]] := by
  sorry

/-- The same for 2-satisfiability. -/
theorem twoSat_both : TwoSat [[(a, true), (b, true)], [(a, false)]] ∧ ¬ TwoSat [[(a, true)], [(a, false)]] := by
  sorry

/-- **The bound of three literals is part of the question.** A clause of four literals is satisfiable, and is not a
yes-instance. -/
theorem fourth_literal : Satisfiable [[(a, true), (b, true), (c, true), (d, true)]] ∧
    ¬ ThreeSat [[(a, true), (b, true), (c, true), (d, true)]] := by
  sorry

/-- (definition) The triangle. -/
def triangle : Graph := ([a, b, c], [(a, b), (b, c), (a, c)])

/-- (definition) The complete graph on four vertices. -/
def four : Graph := ([a, b, c, d], [(a, b), (b, c), (a, c), (a, d), (b, d), (c, d)])

/-- (helper) -/
theorem triangle_graph : IsGraph triangle := by
  sorry

/-- (helper) -/
theorem four_graph : IsGraph four := by
  sorry

/-- The triangle is 3-colorable, and the complete graph on four vertices is not. -/
theorem threeColorable_both : ThreeColorable triangle ∧ ¬ ThreeColorable four := by
  sorry

/-- Two vertices cover the triangle, and one does not. -/
theorem hasCover_both : HasCover (triangle, 2) ∧ ¬ HasCover (triangle, 1) := by
  sorry

/-- The triangle has a clique of three vertices, and none of four. -/
theorem hasClique_both : HasClique (triangle, 3) ∧ ¬ HasClique (triangle, 4) := by
  sorry

end Veil.PolyTimeControls
