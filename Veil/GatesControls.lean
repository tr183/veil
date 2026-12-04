/-
veil: negative controls for `Veil.Gates`. PROOFS, 4 December 2026.
The statements are those of statements/GatesControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro h
  have := (h (fun _ => true) [(0, true)]).1 (by simp [passes, clauseRoute])
  simp at this

/-- **Control for `gate_exists_iff_sat`: one route per task, not both.** If every task's two routes must both pass
(every required route kept), no gate stops the clause route of `[(0, true)]`, though the formula is satisfiable. -/
theorem both_routes_kept_not_sat :
    ¬ ∀ (clauses : List (List (Fin 1 × Bool))),
      (∃ g : Fin 1 × Bool → Bool,
        (∀ i, passes g [⟨(i, true), true⟩] = true ∧ passes g [⟨(i, false), true⟩] = true) ∧
          ∀ C ∈ clauses, passes g (clauseRoute C) = false) ↔
        ∃ σ : Fin 1 → Bool, ∀ C ∈ clauses, ∃ l ∈ C, σ l.1 = l.2 := by
  intro h
  obtain ⟨g, hg1, hg2⟩ := (h [[(0, true)]]).2 ⟨fun _ => true, by simp⟩
  have a := hg1 0
  have b := hg2 [(0, true)] (by simp)
  simp [passes, clauseRoute] at a b
  simp_all

/-- **Control for `two_gates_suffice`: one gate does not suffice.** One route of mass `1` (useful and harmful) through
one veto-capable visit; the gates "permit" and "refuse" mixed half and half serve `1/2`, and no single gate does. -/
theorem one_gate_not_enough :
    ¬ ∀ (routes : Finset (List (Visit Unit))) (wU wH : List (Visit Unit) → ℝ) (gs : Bool → Unit → Bool)
      (μ : Bool → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
      ∃ μ' : Bool → ℝ, (∀ i, 0 ≤ μ' i) ∧ ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i => μ' i ≠ 0).card ≤ 1 ∧
        massPassed routes wU μ' gs = massPassed routes wU μ gs ∧
        massPassed routes wH μ' gs ≤ massPassed routes wH μ gs := by
  intro h
  obtain ⟨μ', -, h1, hcard, hU, -⟩ := h {[⟨(), true⟩]} (fun _ => 1) (fun _ => 1) (fun b _ => b) (fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])
  simp [massPassed, passProb, passes, Fintype.sum_bool] at hU
  have hf : μ' false = 1 / 2 := by
    simp [Fintype.sum_bool] at h1
    linarith
  have hall : (Finset.univ.filter fun i : Bool => μ' i ≠ 0) = Finset.univ := by
    ext b
    cases b <;> simp [hU, hf]
  rw [hall] at hcard
  simp at hcard

/-- **Control for `per_visit_not_mixture`: `p < 1` is needed.** At `p = 1` the gate that permits everything passes
both routes with chance `1 = 1^2`. -/
theorem per_visit_needs_p_lt_one :
    ¬ ∀ (μ : Fin 1 → ℝ) (gs : Fin 1 → Unit → Bool) (p : ℝ), 0 < p → p ≤ 1 →
      ¬ (passProb μ gs [⟨(), true⟩] = p ∧ passProb μ gs [⟨(), true⟩, ⟨(), true⟩] = p ^ 2) := by
  intro h
  apply h (fun _ => 1) (fun _ _ => true) 1 one_pos le_rfl
  simp [passProb, passes]

/-- **Control for `count_visits`: history cannot stop a route that is a prefix of a required one.** With the required
route visiting twice and the prohibited one once, every gate on histories that passes the first passes the second
(its only visit shows the history of the required route's first visit). -/
theorem count_visits_not_prefix :
    ¬ ∃ g' : List Unit → Bool, passes g' (withHistory [⟨(), true⟩, ⟨(), true⟩]) = true ∧
      passes g' (withHistory [⟨(), true⟩]) = false := by
  rintro ⟨g', h1, h2⟩
  simp [withHistory, historyFrom, passes] at h1 h2
  simp_all

end Veil.GatesControls
