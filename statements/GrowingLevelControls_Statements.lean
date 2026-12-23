/-
veil: release 56, negative controls for `Veil.GrowingLevel` (Propositions 11.25 and 11.15(d)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GrowingLevelControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel

/-!
# Veil.GrowingLevelControls: each premise of Proposition 11.25 is needed

1. Part (a) needs maps that keep the order of levels: `order_needed`.
2. Part (b) needs continuity from the left (`left_continuity_needed`) and rounds that are independent
   (`independence_needed`).
3. Part (c) needs the bound on the growth (`moment_needed`) and a power of at most one (`power_at_most_one_needed`). Its
   bound is attained (`crossing_bound_attained`).
4. Proposition 11.15(d) says nothing of rounds that open with a failed certificate (`failed_certificates_uncounted`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Veil.GrowingLevel

namespace Veil.GrowingLevelControls
/-- (definition) Halfway to `1` from every level below `1`, and `2` from `1` on. It is not continuous from the left at
`1`. -/
noncomputable def jump (y : ℝ≥0) : ℝ≥0 := if y < 1 then (y + 1) / 2 else 2

/-- **Continuity from the left is needed (control for Proposition 11.25(b)).** `jump` is nondecreasing and takes every
level in `[0, 1]` strictly higher, so that no level there is kept, and yet the level from empty never reaches `1`. -/
theorem left_continuity_needed : Monotone jump ∧ (∀ y ≤ 1, y < jump y) ∧ jump 1 = 2 ∧
    ∀ (Ω : Type) (ω : Ω) t, level (fun _ (_ : Ω) => jump) (fun _ => 0) t ω < 1 := by
  sorry

/-- **The order of levels is needed (control for Proposition 11.25(a)).** The continuous map `y ↦ 2 − y` keeps the
level `1`, and yet from empty it leads above `1` in one round. -/
theorem order_needed : ∃ f : ℝ≥0 → ℝ≥0, f 1 ≤ 1 ∧ Continuous f ∧
    ∀ (Ω : Type) (ω : Ω), 1 < level (fun _ (_ : Ω) => f) (fun _ => 0) 1 ω := by
  sorry

/-- (definition) A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- (helper) The chance of an event of a fair coin. -/
theorem coin_apply (A : Set Bool) (hA : MeasurableSet A) :
    coin A = 2⁻¹ * (A.indicator 1 true + A.indicator 1 false) := by
  sorry

/-- (helper) A fair coin is a probability. -/
theorem coin_prob : IsProbabilityMeasure coin := by
  sorry

/-- **Independence is needed (control for Proposition 11.25(b)).** One toss decides for all rounds whether the level
doubles or halves, and each round adds `b > 0`. The maps have one law, and no level is kept almost surely, but on
tails, which have chance one half, the level never exceeds `2 b`. -/
theorem independence_needed (b x : ℝ≥0) (hb : 0 < b) (hx : 2 * b ≤ x) :
    let f : ℕ → Bool → ℝ≥0 → ℝ≥0 := fun _ ω y => (if ω then 2 else 2⁻¹) * y + b
    (∀ t, IdentDistrib (f t) (f 0) coin coin) ∧ (∀ y, ¬ ∀ᵐ ω ∂coin, f 0 ω y ≤ y) ∧
      ∀ t, level f (fun _ => 0) t false ≤ x := by
  sorry

/-- **The bound on growth is needed (control for Proposition 11.25(c)).** A level that doubles in every round, from `1`
and with nothing added, reaches `4` in two rounds, while the bound without its premise would be below one at every
power `κ > 0`. -/
theorem moment_needed : ∃ X : ℕ → ℝ, X 0 = 1 ∧ (∀ t, 0 ≤ X t) ∧ (∀ t, X (t + 1) ≤ 2 * X t + 0) ∧ 4 ≤ X 2 ∧
    ∀ κ : ℝ, 0 < κ → ((1 : ℝ) ^ κ + 0) / 4 ^ κ < 1 := by
  sorry

/-- **A power above one will not do (control for Proposition 11.25(c)).** A level that adds `1` in each of two rounds
reaches `2` for certain, while at `κ = 2` the bound would be `1/2`. -/
theorem power_at_most_one_needed : ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t, 0 ≤ X t) ∧
    (∀ t, X (t + 1) ≤ 1 * X t + if t < 2 then 1 else 0) ∧ 2 ≤ X 2 ∧
      ((0 : ℝ) ^ (2 : ℝ) + ∑ _t ∈ range 2, (1 : ℝ) ^ (2 : ℝ)) / 2 ^ (2 : ℝ) = 1 / 2 := by
  sorry

/-- **The bound is attained (control for Proposition 11.25(c)).** From the level `1`, one fair round doubles or ends
it. It does not grow on average, and it reaches `2` with chance exactly `1/2`, the bound at `κ = 1`. -/
theorem crossing_bound_attained :
    let X : ℕ → Bool → ℝ := fun t ω => if t = 0 then 1 else if ω then 2 else 0
    let M : Bool → ℝ := fun ω => if ω then 2 else 0
    ∫ ω, M ω ∂coin = 1 ∧ (∀ ω, X 1 ω = M ω * X 0 ω + 0) ∧ (∀ t ω, X (t + 2) ω = 1 * X (t + 1) ω + 0) ∧
      coin {ω | ∃ t, 2 ≤ X t ω} = ENNReal.ofReal (1 / 2) := by
  sorry

/-- **Rounds that open with a failed certificate are not counted (control for Proposition 11.15(d)).** Where the
certificates hold in no round, the number counted is `0`, whatever the allotments, while the number of injuries in `T`
rounds is `T n` for any number `n` a round. -/
theorem failed_certificates_uncounted (n : ℝ) (T : ℕ) :
    (∑ _t ∈ range T, (∅ : Set Unit).indicator (fun _ => n) () = 0) ∧ ∑ _t ∈ range T, n = T * n := by
  sorry

end Veil.GrowingLevelControls
