/-
veil: negative controls for `Veil.Gates`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/GatesControls.lean` repeats every statement word for word.
Each control states, as a negation, that a nearby claim is false: a premise of the matching statement dropped, or its
conclusion changed to a form a reader might expect. Each is a true statement (a counterexample exists, named in its
docstring) and must be provable; the nearby claim itself must not be.
-/
import Veil.Gates

open scoped BigOperators

namespace Veil.GatesControls

open Veil Veil.Gates

/-- **Control for `clause_passes_minimal_iff`: the gate must be the minimal one.** The gate that permits everything
passes the clause route of `C = [(0, true)]` although `σ = true` makes its literal true. -/
theorem clause_needs_minimal_gate :
    ¬ ∀ (σ : Fin 1 → Bool) (C : List (Fin 1 × Bool)),
      passes (fun _ => true) (clauseRoute C) = true ↔ ∀ l ∈ C, σ l.1 ≠ l.2 := by
  sorry

/-- **Control for `gate_exists_iff_sat`: one route per task, not both.** If every task's two routes must both pass
(every required route kept), no gate stops the clause route of `[(0, true)]`, though the formula is satisfiable. -/
theorem both_routes_kept_not_sat :
    ¬ ∀ (clauses : List (List (Fin 1 × Bool))),
      (∃ g : Fin 1 × Bool → Bool,
        (∀ i, passes g [⟨(i, true), true⟩] = true ∧ passes g [⟨(i, false), true⟩] = true) ∧
          ∀ C ∈ clauses, passes g (clauseRoute C) = false) ↔
        ∃ σ : Fin 1 → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2 := by
  sorry

/-- **Control for `two_gates_suffice`: one gate does not suffice.** One route of mass `1` (useful and harmful) through
one veto-capable visit; the gates "permit" and "refuse" mixed half and half serve `1/2`, and no single gate does. -/
theorem one_gate_not_enough :
    ¬ ∀ (routes : Finset (List (Visit Unit))) (wU wH : List (Visit Unit) → ℝ) (gs : Bool → Unit → Bool)
      (μ : Bool → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
      ∃ μ' : Bool → ℝ, (∀ i, 0 ≤ μ' i) ∧ ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ 1 ∧
        massPassed routes wU μ' gs = massPassed routes wU μ gs ∧
        massPassed routes wH μ' gs ≤ massPassed routes wH μ gs := by
  sorry

/-- **Control for `per_visit_not_mixture`: `p < 1` is needed.** At `p = 1` the gate that permits everything passes
both routes with chance `1 = 1^2`. -/
theorem per_visit_needs_p_lt_one :
    ¬ ∀ (μ : Fin 1 → ℝ) (gs : Fin 1 → Unit → Bool) (p : ℝ), 0 < p → p ≤ 1 →
      ¬ (passProb μ gs [⟨(), true⟩] = p ∧ passProb μ gs [⟨(), true⟩, ⟨(), true⟩] = p ^ 2) := by
  sorry

/-- **Control for `count_visits`: history cannot stop a route that is a prefix of a required one.** With the required
route visiting twice and the prohibited one once, every gate on histories that passes the first passes the second
(its only visit shows the history of the required route's first visit). -/
theorem count_visits_not_prefix :
    ¬ ∃ g' : List Unit → Bool, passes g' (withHistory [⟨(), true⟩, ⟨(), true⟩]) = true ∧
      passes g' (withHistory [⟨(), true⟩]) = false := by
  sorry

end Veil.GatesControls
