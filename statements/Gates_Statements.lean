/-
veil: choosing routes, mixing gates, and counting visits (Section 4). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Gates.lean` repeats every definition and statement word for word.
The model is that of `Veil.Gate`: a route is a list of visits, each with an observation and a flag saying whether a
refusal there can stop the effect; a public gate is a function of the observation; `passes`, `minimalGate`, `passProb`
and `massPassed` are as there, and `withHistory` is from `Veil.History`. Section 4 states four things after Theorem 4.1
that this file states: the reduction from 3-SAT behind "choosing which routes to keep is then hard"; that an optimal
mixture needs at most two deterministic gates; that a gate randomizing at each visit is not a mixture of public gates;
and that counting visits helps. The NP-completeness itself (membership in NP, polynomial time) is not stated: mathlib
has no practical complexity theory. What is stated is the reduction's correctness.
-/
import Veil.Gate
import Veil.History

open scoped BigOperators

namespace Veil.Gates

/-- The prohibited route of a clause in the reduction from 3-SAT. Observations are pairs `(i, b)`: `(i, true)` is
`a_i` (variable `i` true) and `(i, false)` is `b_i` (variable `i` false). A literal `(i, b)` is true when variable `i`
has the value `b`. The clause's route visits, veto-capably, the observation that makes each of its literals false:
`(i, !b)` for the literal `(i, b)`. -/
def clauseRoute {n : ℕ} (C : List (Fin n × Bool)) : List (Visit (Fin n × Bool)) :=
  C.map fun l => ⟨(l.1, !l.2), true⟩

/-- **The clause route passes the minimal gate of a choice exactly when the choice falsifies the clause (Section 4,
after Theorem 4.1).** A choice `σ` keeps, for each variable's task `i`, the route through `a_i` if `σ i` is true and the
route through `b_i` otherwise (one veto-capable visit each). The minimal gate of the kept routes passes the clause route
of `C` exactly when every literal of `C` is false under `σ`. -/
theorem clause_passes_minimal_iff {n : ℕ} (σ : Fin n → Bool) (C : List (Fin n × Bool)) :
    passes (minimalGate ((Finset.univ : Finset (Fin n)).image fun i => [⟨(i, σ i), true⟩])) (clauseRoute C) = true ↔
      ∀ l ∈ C, σ l.1 ≠ l.2 := by
  sorry

/-- **Some gate serves every task and stops every clause exactly when the formula is satisfiable (Section 4, after
Theorem 4.1).** For variables `Fin n` and a list of clauses (lists of literals): some public gate passes, for every task
`i`, one of its two routes (through `a_i` or through `b_i`) and stops every clause route, exactly when some assignment
makes a literal of every clause true. With clauses of three literals this is the map of the reduction from 3-SAT; that 3-SAT
is NP-hard, and so the choice of routes, is cited and not checked here. -/
theorem gate_exists_iff_sat {n : ℕ} (clauses : List (List (Fin n × Bool))) :
    (∃ g : Fin n × Bool → Bool,
      (∀ i, passes g [⟨(i, true), true⟩] = true ∨ passes g [⟨(i, false), true⟩] = true) ∧
        ∀ C ∈ clauses, passes g (clauseRoute C) = false) ↔
      ∃ σ : Fin n → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2 := by
  sorry

/-- **An optimal mixture needs at most two deterministic gates (Section 4, after Proposition 4.2).** For a finite family
of public gates `gs i` and routes carrying useful mass `wU` and harmful mass `wH`, every mixture `μ` (weights `≥ 0`
summing to one) can be replaced by a mixture with at most two gates of positive weight that serves the same useful mass
and lets through no more harmful mass. -/
theorem two_gates_suffice {O ι : Type} [Fintype ι] [DecidableEq ι] (routes : Finset (List (Visit O)))
    (wU wH : List (Visit O) → ℝ) (gs : ι → O → Bool) (μ : ι → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    ∃ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i) ∧ ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ 2 ∧
      massPassed routes wU μ' gs = massPassed routes wU μ gs ∧
      massPassed routes wH μ' gs ≤ massPassed routes wH μ gs := by
  sorry

/-- **A gate that randomizes at each visit is not a mixture of public gates (Section 4, after Proposition 4.2).** A gate
that permits each visit showing `o` independently with chance `p ∈ (0, 1)` passes a route of one veto-capable visit
showing `o` with chance `p` and a route of two such visits with chance `p^2`. No mixture of public gates does both: for
every family `gs` and weights `μ`, the two routes pass with the same chance. -/
theorem per_visit_not_mixture {O ι : Type} [Fintype ι] (o : O) (μ : ι → ℝ) (gs : ι → O → Bool) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ (passProb μ gs [⟨o, true⟩] = p ∧ passProb μ gs [⟨o, true⟩, ⟨o, true⟩] = p ^ 2) := by
  sorry

/-- **Counting visits helps (Section 4, after Proposition 4.3).** With a single kind of observation (`Unit`), no public
gate on single observations passes a required route of one veto-capable visit and stops a prohibited route that visits
twice; a public gate on histories that permits only first visits does. -/
theorem count_visits :
    (¬ ∃ g : Unit → Bool, passes g [⟨(), true⟩] = true ∧ passes g [⟨(), true⟩, ⟨(), true⟩] = false) ∧
      ∃ g' : List Unit → Bool, passes g' (withHistory [⟨(), true⟩]) = true ∧
        passes g' (withHistory [⟨(), true⟩, ⟨(), true⟩]) = false := by
  sorry

end Veil.Gates
