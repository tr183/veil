/-
veil: release 56, negative controls for `Veil.AdviceHardness` (Proposition 10.32). PROOFS, 23 December 2026.
The statements are those of statements/AdviceHardnessControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviceHardness

/-!
# Veil.AdviceHardnessControls: what Proposition 10.32(b) and (e) rest on

1. `small_term_needed`: with terms that a safeguard hardly lowers, a small ratio tells nothing of a cover.
2. `falling_node_breaks_tables`: a node that falls in a child breaks the program of part (e).
-/

open Veil.AdviceHardness

namespace Veil.AdviceHardnessControls

/-- **A small term is needed (control for Proposition 10.32(b)).** One edge, budget one, and `ε = 1`: with nothing on,
the bound is within the factor `1` of the least, there is a cover within the budget, and the bound is not below one. -/
theorem small_term_needed : ∃ (E : Finset (Bool × Bool)) (A : Finset Bool), A.card ≤ 1 ∧
    (∀ S : Finset Bool, S.card ≤ 1 → edgeBound 1 E A ≤ 1 * edgeBound 1 E S) ∧
      (∃ S : Finset Bool, S.card ≤ 1 ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) ∧ ¬ edgeBound 1 E A < 1 := by
  have h1 : ∀ S : Finset Bool, edgeBound 1 {(true, false)} S = 1 := fun S => by simp [edgeBound, setTerm]
  exact ⟨{(true, false)}, ∅, by simp, fun S _ => by rw [h1, h1, one_mul], ⟨{true}, by simp, by simp⟩, by rw [h1]; simp⟩

/-- **A node must rise with each argument (control for Proposition 10.32(e)).** One part takes the value `0` or `1` at
no cost, the other `0`, and the node is `−x`. The parts' least values are `0` and `0`, and the node at them is not its
least, `−1`. -/
theorem falling_node_breaks_tables :
    IsLeast ((fun c : Bool => if c then (1 : ℝ) else 0) '' {_c | 0 ≤ 0}) 0 ∧
      IsLeast ((fun _c : Unit => (0 : ℝ)) '' {_c | 0 ≤ 0}) 0 ∧
        ¬ IsLeast ((fun c : Bool × Unit => -(if c.1 then (1 : ℝ) else 0)) '' {_c | 0 + 0 ≤ 0}) (-0) := by
  refine ⟨⟨⟨false, by simp, by simp⟩, ?_⟩, ⟨⟨(), by simp, rfl⟩, ?_⟩, fun h => ?_⟩
  · rintro _ ⟨c, -, rfl⟩
    cases c <;> simp
  · rintro _ ⟨c, -, rfl⟩; exact le_rfl
  · have h1 := h.2 ⟨(true, ()), by simp, rfl⟩
    norm_num at h1

end Veil.AdviceHardnessControls
