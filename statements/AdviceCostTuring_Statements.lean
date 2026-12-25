/-
veil: what the hardness of the advice costs, part 9: the same for Turing machines (Proposition 10.33(c) and (d)).
STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostTuring.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.TuringLink
import Veil.AdviceCostTools
import Veil.AdviceCostTables
import Veil.AdviceCost
import Veil.AdviceCostSearch
import Veil.AdviceCostTerms
import Veil.AdviceCostChecker

/-!
# Veil.AdviceCostTuring: Proposition 10.33 for Turing machines

The main theorems of `Veil.AdviceCost`, `Veil.AdviceCostTerms`, and `Veil.AdviceCostChecker`, with polynomial time in
Mathlib's sense (`Veil.TuringLink.ByMachine`). Each has the premise `MachinesAgree` of `Veil.TuringLink`, that programs and
machines compute the same maps in polynomial time, which is standard and not proved. The two on what no algorithm does
have one more, a textbook theorem about Turing machines: vertex cover is NP-hard.
-/

open Veil.PolyTime Veil.HardProblems Veil.TuringLink Veil.AdviceCost

namespace Veil.AdviceCostTuring

/-- **The scheme and the approximate Pareto set for Turing machines**, where each term appears once. -/
theorem scheme_and_list (link : MachinesAgree) :
    (∃ A : Ask → Config, FnC ByMachine A ∧ IsScheme (fun _ T => T.route.Once) A) ∧
      ∃ A : (Circ × ℕ) × ℕ → List Config, FnC ByMachine A ∧ IsList (fun _ T => T.route.Once) A := by
  sorry

/-- **Neither on every circumstance unless P = NP, for Turing machines.** -/
theorem nowhere_near (link : MachinesAgree) (cover_hard : NPHard ByMachine (lang HasCover)) (hne : ¬ PEqNP ByMachine) :
    (¬ ∃ A : Ask → Config, FnC ByMachine A ∧ IsScheme (fun _ _ => True) A) ∧
      ¬ ∃ A : (Circ × ℕ) × ℕ → List Config, FnC ByMachine A ∧ IsList (fun _ _ => True) A := by
  sorry

/-- **The search for a fixed number of moved terms, for Turing machines.** -/
theorem one_term_search (link : MachinesAgree) (m : ℕ) : ∃ A : OfferQuest → List (List ℕ), FnC ByMachine A ∧
    ∀ x T Us, OfferAsks x T Us → x.1.1.1.1.length ≤ m → (A x = [] ↔ ¬ ∃ P, SetFeasible x Us P) ∧ ∀ l ∈ A x,
      SetFeasible x Us l.toFinset ∧ (∀ j ∈ l, ∀ k ∈ l, (level x.1.1.1 j).1 = (level x.1.1.1 k).1 → j = k) ∧
        ∀ P, SetFeasible x Us P → setBound x.1.1.1 T l.toFinset ≤ setBound x.1.1.1 T P := by
  sorry

/-- **The checker runs in polynomial time on a Turing machine.** Its soundness, `Veil.AdviceCost.checker_sound`, speaks of no
machine. -/
theorem checker_byMachine (link : MachinesAgree) : FnC ByMachine accepts := by
  sorry

end Veil.AdviceCostTuring
