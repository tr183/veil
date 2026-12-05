/-
veil: negative controls for `Veil.Gates2`. STATEMENTS, 5 December 2026.
The statements are those of statements/Gates2Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a small instance. Its docstring names the instance.
-/
import Veil.Gate
import Veil.Gates
import Veil.Gates2

open scoped BigOperators

namespace Veil.Gates2Controls

open Veil Veil.Gates2

/-- **The width premise carries weight.** A prohibited route showing three observations `0`, `1`, `2` at veto-capable
visits gives a clause of three literals: without the bound of part 4 the formula is not 2-SAT. -/
theorem width_needs_premise :
    ∃ C ∈ twoRouteCNF (n := 0) (fun _ _ => ([] : List (Visit ℕ))) (fun _ => true)
      [[⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩]], 2 < C.length := by
  sorry

/-- **The route clauses `(¬[r] ∨ z_o)` carry weight.** One task with the one route `[⟨0, veto⟩]`, prohibited route
`[⟨0, veto⟩]`: no gate exists, yet the unit clause `(x_0)` and the prohibition's clause `(¬z_0)` alone are
satisfiable. -/
theorem route_clauses_needed :
    (¬ ∃ g : ℕ → Bool, GateFor (n := 1) (fun _ _ => [⟨0, true⟩]) (fun _ => false) [[⟨0, true⟩]] g) ∧
      ∃ σ : Var 1 ℕ → Bool, Sat σ [[(Var.task 0, true)], [(Var.obs 0, false)]] := by
  sorry

/-- **The unit clause of a one-route task carries weight.** One task with only the route `[⟨0, veto⟩]` (its second
slot `[⟨1, veto⟩]` unused), prohibited route `[⟨0, veto⟩]`: no gate exists, yet the formula without the unit clause
`(x_0)`, here the clauses `(¬x_0 ∨ z_0)`, `(x_0 ∨ z_1)` and `(¬z_0)`, is satisfiable, by the unused route. -/
theorem unit_clause_needed :
    (¬ ∃ g : ℕ → Bool, GateFor (n := 1) (fun _ b => if b then [⟨0, true⟩] else [⟨1, true⟩]) (fun _ => false)
        [[⟨0, true⟩]] g) ∧
      ∃ σ : Var 1 ℕ → Bool, Sat σ [[(Var.task 0, false), (Var.obs 0, true)], [(Var.task 0, true), (Var.obs 1, true)],
        [(Var.obs 0, false)]] := by
  sorry

/-- **Part 5's coloring instance can have no gate.** For the complete graph on four vertices (`K4`, which has no
proper 3-coloring) no public gate passes a route of every vertex's task and stops every edge's prohibited routes. -/
theorem K4_no_gate :
    ¬ ∃ g : Fin 4 × Fin 3 → Bool, (∀ u, ∃ k, passes g [⟨(u, k), true⟩] = true) ∧
        ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → ∀ k, passes g [⟨(u, k), true⟩, ⟨(v, k), true⟩] = false := by
  sorry

end Veil.Gates2Controls
