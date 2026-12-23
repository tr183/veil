/-
veil: release 55, negative controls for `Veil.RecoveringIII` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RecoveringIIIControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.RecoveringIII

/-!
# Veil.RecoveringIIIControls: negative controls for `Veil.RecoveringIII`

Each control shows that a premise of a theorem in `Veil.RecoveringIII` is needed: a threshold above zero for constant
work; residues that never increase for the renewal schedule; work that falls more slowly than the level does, for a
finite first factor; the condition on `A` for the printed schedule; and independent doses for the exact order.
-/

open Filter Finset
open scoped Topology
open Veil.RecoveringIII

namespace Veil.RecoveringIIIControls

/-- **`constant_work_iff_uniform` needs a threshold above zero.** Everything recovers in every round, the most uniform
recovery there is; at the threshold `0` no positive work stands. -/
theorem constant_work_needs_threshold :
    (∀ _s : ℕ, ∏ _j ∈ range 1, (0 : ℝ) ≤ 0) ∧
      ¬ ∃ w : ℝ, 0 < w ∧ ∀ X : ℕ → ℝ, X 0 = 1 * w → (∀ t, X (t + 1) = 0 * X t + 1 * w) → ∀ t, X t ≤ 0 := by
  sorry

/-- **`renewal_order` needs residues that never increase.** If one unit of work leaves `2` a round later, the renewal
schedule asks for work `-1` in round `1`. -/
theorem renewal_needs_antitone : renewalWork (fun k => if k = 1 then 2 else 1) 1 = -1 := by
  sorry

/-- **The first factor needs a level that fades faster than the work falls.** With `r0 = β` every factor of the product
is `ψ 1`; at `ψ 1 = 2` the product passes `exp A` for every `A`. -/
theorem first_factor_needs_slower_fall (A : ℝ) : ∃ n : ℕ, Real.exp A < ∏ k ∈ range n, (2 : ℝ) ^ ((1 / 1 : ℝ) ^ k) := by
  sorry

/-- **The printed schedule needs the condition on `A`.** With `A = 0`, `ε = 1`, and `θ x = 1`, work falls from
`1 / ln 2` to `1 / ln 6` between the first two rounds, by more than half: `β = 1/2` is too large. -/
theorem printed_schedule_needs_A :
    ¬ (1 / 2 : ℝ) * (0 + Real.log (6 / 1)) ≤ 0 + Real.log (2 / 1) ∧
      ¬ ∀ t, 1 / 2 * printedWork 1 1 0 1 t ≤ printedWork 1 1 0 1 (t + 1) := by
  sorry

/-- **`exact_order` needs independence.** If one dose `V` serves all rounds, however large it is and whatever its law,
the harm `c / ln (t + 2) · V` falls below every threshold `x > 0` and stays there, for every constant `c`. So the level does
not pass `x` in infinitely many rounds, even where `c ≥ θ₀ x`. -/
theorem one_dose_settles (V c x : ℝ) (hx : 0 < x) : ∀ᶠ t : ℕ in atTop, c / Real.log ((t : ℝ) + 2) * V ≤ x := by
  sorry

end Veil.RecoveringIIIControls
