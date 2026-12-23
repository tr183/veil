/-
veil: release 57, negative controls for Veil.UnitsPersist (Proposition 10.19(a)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/UnitsPersistControls.lean` repeats every statement word for word.
Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.UnitsPersist

/-!
# Veil.UnitsPersistControls: what the premises of `Veil.UnitsPersist` are for

1. `fading_demand`: a unit whose demand fades meets the premises, and a harm is not certain: the floors must have no
   finite sum.
2. `finite_sum_no_guarantee`: with one opening closed in every round the floors are zero, and a harm is still certain,
   since all the work goes by the other route. A finite sum is needed and guarantees nothing.
3. `average_not_enough`: a harm of chance `1/2` in every round taken alone, and not given every history free of harm,
   leaves half a chance that none ever comes.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.UnitsPersistControls

open ThreeLinesII UnitsPersist

/-- (definition) A fair coin. -/
noncomputable def coin : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

/-- (helper) It is a law. -/
theorem coin_prob : IsProbabilityMeasure coin := by
  sorry

/-- (helper) Each side has chance one half. -/
theorem coin_side (b : Bool) : coin.real {b} = 1 / 2 := by
  sorry

/-- (definition) The history of a coin tossed in round `0`: nothing is known before the round, and all after it. -/
def tossed : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := Nat.casesOn t ⊥ fun _ => inferInstance
  mono' s t hst := by
    cases s with
    | zero => exact bot_le
    | succ s => cases t with
      | zero => exact absurd hst (Nat.not_succ_le_zero s)
      | succ t => exact le_rfl
  le' t := by
    cases t with
    | zero => exact bot_le
    | succ t => exact le_rfl

/-- (helper) Before the toss the chance of heads is one half. -/
theorem hazard_first (G : ℕ → Set Bool) (hG : G 0 = {true}) (ω : Bool) : hazard coin tossed G 0 ω = 1 / 2 := by
  sorry

/-- **Control: the floors must have no finite sum (Proposition 10.19(a)).** Potency, blind floor, and leak are `1` in
every round, and the unit asks for `1` in round `0` and nothing later. Half of it is served. Both floors hold given
every history, and a harm never comes with chance `1/2`: a demand that fades counts as an opening that closes. -/
theorem fading_demand :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (G : ℕ → Set Bool) (D : ℕ → ℝ) (e : ℕ → Bool → ℝ), (∀ t, MeasurableSet[F (t + 1)] (G t)) ∧ D 0 = 1 ∧
      (∀ t, 0 ≤ D t) ∧ (∀ t ω, 1 * 1 * e t ω ≤ hazard μ F G t ω) ∧ (∀ t ω, 1 * 1 * (D t - e t ω) ≤ hazard μ F G t ω) ∧
      μ.real {ω | ∀ t, ω ∉ G t} = 1 / 2 := by
  sorry

/-- **Control: a finite sum is no guarantee (Proposition 10.19(a)).** Nothing leaks (`λ = 0`), so every floor is zero.
All the work is served, the checks all miss, and a severe harm comes in every round. -/
theorem finite_sum_no_guarantee :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (G : ℕ → Set Unit) (e : ℕ → Unit → ℝ), (∀ t, MeasurableSet[F (t + 1)] (G t)) ∧
      (∀ t ω, 1 * 1 * e t ω ≤ hazard μ F G t ω) ∧ (∀ t ω, 1 * 0 * (1 - e t ω) ≤ hazard μ F G t ω) ∧
      twoRouteFloor 1 1 0 1 = 0 ∧ μ {ω | ∀ t, ω ∉ G t} = 0 := by
  sorry

/-- **Control: the floor must hold given every history (Proposition 10.19(a)).** One coin, drawn once, decides between
a harm in every round and none ever. In each round taken alone a harm has chance `1/2`, and none ever comes with
chance `1/2`. -/
theorem average_not_enough :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (G : ℕ → Set Bool), (∀ t, μ.real (G t) = 1 / 2) ∧
      μ.real {ω | ∀ t, ω ∉ G t} = 1 / 2 := by
  sorry

end Veil.UnitsPersistControls
