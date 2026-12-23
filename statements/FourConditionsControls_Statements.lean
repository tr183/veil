/-
veil: release 55, negative controls for `Veil.FourConditions` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/FourConditionsControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.FourConditions

/-!
# Veil.FourConditionsControls: negative controls for `Veil.FourConditions`

Each control drops one premise of a theorem in `Veil.FourConditions` and keeps the others: a round with more than `e`
of work; a residue left out of the sum; a level that grows by itself behind a gate that reads it; a share left of one,
which is no recovery; and a residue that comes late but is not counted. Section 5 of `Veil.FourConditions` has the
controls for the outside inflow, for coupled stocks, and for effects whose time of landing is not known.
-/

open Finset
open Veil.FourConditions

namespace Veil.FourConditionsControls

/-- **Condition (4) is needed.** One round does twice the work `e = 1`. Nothing is left after a round, `H = 1`, and
nothing comes from outside; the level is `2`, past the threshold `1 = e H`. -/
theorem needs_bounded_work :
    ∃ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k ∧ y s k ≤ 2 * (if k = 0 then 1 else 0)) ∧
      (∀ n, ∑ k ∈ range n, (if k = 0 then (1 : ℝ) else 0) ≤ 1) ∧ (0 : ℝ) + 1 * 1 ≤ 1 ∧
      fullLevel (fun _ => 0) y 0 = 2 := by
  sorry

/-- **Condition (2) must count every age.** A unit of work adds `1` in its round and `1` again in the next. If only the
first is counted, `H = 1` and work `e = 1` seem to fit the threshold `1`; the level in round `1` is `2`. -/
theorem needs_every_age :
    ∃ y : ℕ → ℕ → ℝ, (∀ s, y s 0 ≤ 1 * 1) ∧ (0 : ℝ) + 1 * 1 ≤ 1 ∧ fullLevel (fun _ => 0) y 1 = 2 := by
  sorry

/-- **A gate that reads the level needs a level that does not grow by itself.** The level doubles each round, and the
gate refuses everything; from the threshold `1` the level goes to `2`. -/
theorem gate_needs_no_growth :
    ∃ X : ℕ → ℝ, X 0 ≤ 1 ∧ (∀ t, X (t + 1) ≤ 2 * X t + if 2 * X t + 1 ≤ 1 then 1 else 0) ∧ 1 < X 1 := by
  sorry

/-- **`steady_summable` needs a share that goes.** With `h k = 1` at every age, `h (k + N) ≤ q h k` holds at `q = 1`,
for every `N`; the sum is not finite. -/
theorem steady_needs_a_share :
    (∀ N k : ℕ, (fun _ : ℕ => (1 : ℝ)) (k + N) ≤ 1 * (fun _ : ℕ => (1 : ℝ)) k) ∧ ¬ Summable fun _ : ℕ => (1 : ℝ) := by
  sorry

/-- **`gate_safe` needs a start and an outside that fit alone.** The gate refuses all work, and what comes from outside
is `2` in every round, past the threshold `1`. -/
theorem gate_needs_room_outside :
    admitted (fun _ => 1) (fun _ => 2) (fun _ => 1) 1 0 = 0 ∧ 1 < fullLevel (fun _ => 2) (fun _ _ => 0) 0 := by
  sorry

end Veil.FourConditionsControls
