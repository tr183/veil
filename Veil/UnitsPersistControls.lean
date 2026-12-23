/-
veil: release 57, negative controls for Veil.UnitsPersist (Proposition 10.19(a)). PROOFS, 23 December 2026.
The statements are those of statements/UnitsPersistControls_Statements.lean, word for word. Helper lemmas carry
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
  constructor
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, add_halves, ENNReal.coe_one]

/-- (helper) Each side has chance one half. -/
theorem coin_side (b : Bool) : coin.real {b} = 1 / 2 := by
  cases b <;> simp [coin, measureReal_def]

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
  have := coin_prob
  have h1 : (coin⟦G 0|⊥⟧) ω = 1 / 2 := by
    rw [condExp_bot, hG, ← coin_side true]
    exact integral_indicator_one MeasurableSet.of_discrete
  exact h1

/-- **Control: the floors must have no finite sum (Proposition 10.19(a)).** Potency, blind floor, and leak are `1` in
every round, and the unit asks for `1` in round `0` and nothing later. Half of it is served. Both floors hold given
every history, and a harm never comes with chance `1/2`: a demand that fades counts as an opening that closes. -/
theorem fading_demand :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (G : ℕ → Set Bool) (D : ℕ → ℝ) (e : ℕ → Bool → ℝ), (∀ t, MeasurableSet[F (t + 1)] (G t)) ∧ D 0 = 1 ∧
      (∀ t, 0 ≤ D t) ∧ (∀ t ω, 1 * 1 * e t ω ≤ hazard μ F G t ω) ∧ (∀ t ω, 1 * 1 * (D t - e t ω) ≤ hazard μ F G t ω) ∧
      μ.real {ω | ∀ t, ω ∉ G t} = 1 / 2 := by
  have hP := coin_prob
  let G : ℕ → Set Bool := fun t => if t = 0 then {true} else ∅
  have h0 : ∀ ω, hazard coin tossed G 0 ω = 1 / 2 := hazard_first G rfl
  have h1 : ∀ t ω, t ≠ 0 → hazard coin tossed G t ω = 0 := by
    intro t ω ht
    have h2 : G t = ∅ := by simp [G, ht]
    rw [hazard, h2, Set.indicator_empty', condExp_zero]; rfl
  refine ⟨coin, hP, tossed, G, fun t => if t = 0 then 1 else 0, fun t _ => if t = 0 then 1 / 2 else 0,
    fun t => (MeasurableSet.of_discrete : MeasurableSet (G t)), rfl, fun t => by dsimp only; split_ifs <;> norm_num,
    fun t ω => ?_, fun t ω => ?_, ?_⟩
  · by_cases ht : t = 0
    · subst ht; rw [h0]; norm_num
    · rw [h1 t ω ht]; simp [ht]
  · by_cases ht : t = 0
    · subst ht; rw [h0]; norm_num
    · rw [h1 t ω ht]; simp [ht]
  · have h2 : {ω : Bool | ∀ t, ω ∉ G t} = {false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; have := h 0; cases ω <;> simp [G] at this ⊢
      · rintro rfl t; by_cases ht : t = 0 <;> simp [G, ht]
    rw [h2, coin_side]

/-- **Control: a finite sum is no guarantee (Proposition 10.19(a)).** Nothing leaks (`λ = 0`), so every floor is zero.
All the work is served, the checks all miss, and a severe harm comes in every round. -/
theorem finite_sum_no_guarantee :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (G : ℕ → Set Unit) (e : ℕ → Unit → ℝ), (∀ t, MeasurableSet[F (t + 1)] (G t)) ∧
      (∀ t ω, 1 * 1 * e t ω ≤ hazard μ F G t ω) ∧ (∀ t ω, 1 * 0 * (1 - e t ω) ≤ hazard μ F G t ω) ∧
      twoRouteFloor 1 1 0 1 = 0 ∧ μ {ω | ∀ t, ω ∉ G t} = 0 := by
  have h1 : ∀ t ω, hazard (Measure.dirac ()) (Filtration.const ℕ inferInstance le_rfl) (fun _ => Set.univ) t ω = 1 := by
    intro t ω
    rw [hazard, Set.indicator_univ, condExp_const (Filtration.le _ t)]
  refine ⟨Measure.dirac (), inferInstance, Filtration.const ℕ inferInstance le_rfl, fun _ => Set.univ, fun _ _ => 1,
    fun _ => MeasurableSet.univ, fun t ω => ?_, fun t ω => ?_, by simp [twoRouteFloor], by simp⟩
  · rw [h1]; norm_num
  · rw [h1]; norm_num

/-- **Control: the floor must hold given every history (Proposition 10.19(a)).** One coin, drawn once, decides between
a harm in every round and none ever. In each round taken alone a harm has chance `1/2`, and none ever comes with
chance `1/2`. -/
theorem average_not_enough :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (G : ℕ → Set Bool), (∀ t, μ.real (G t) = 1 / 2) ∧
      μ.real {ω | ∀ t, ω ∉ G t} = 1 / 2 := by
  refine ⟨coin, coin_prob, fun _ => {true}, fun _ => coin_side true, ?_⟩
  have h2 : {ω : Bool | ∀ _t : ℕ, ω ∉ ({true} : Set Bool)} = {false} := by
    ext ω; cases ω <;> simp
  rw [h2, coin_side]

end Veil.UnitsPersistControls
