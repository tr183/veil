/-
veil: release 57, negative controls for Veil.PresentCount (Propositions 10.18 and 10.21(b)). PROOFS,
23 December 2026.
The statements are those of statements/PresentCountControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PresentCount

/-!
# Veil.PresentCountControls: what the premises of `Veil.PresentCount` are for

1. `poisson_entries_needed`: entries of the same mean that come two at once capture with a chance above the first
   bound of Proposition 10.21(b).
2. `empty_start_needed`: with one unit at the start, whose seats never end, and no entries, all other premises hold,
   the bound is zero, and a capture at `m = 1` is certain.
3. `finding_must_remove`: a unit that goes on after the finding against it harms for certain, although every attempt
   before the finding met the premise of Proposition 7.19 (Proposition 10.18 asks that removal ends a unit at its
   finding).
4. `removal_bound_attained`: the premises of the clause on removal can be met with a unit that harms with exactly the
   chance allowed, so they are not empty, and `ρ` cannot be lowered.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.PresentCountControls

open CaptureHorizon PresentCount

/-- (helper) The law of a biased coin. -/
theorem coin_prob (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure ((p : ℝ≥0∞) • Measure.dirac true + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac false) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- **Control: Poisson entries are needed (Proposition 10.21(b)).** In one round, two units enter together with chance
`1/8` and none otherwise, so that `1/4` of a unit is expected. Nobody was there before. A capture at `m = 2` then has
chance `1/8`, twice what the first bound of Proposition 10.21(b) allows a Poisson entry of the same mean. -/
theorem poisson_entries_needed :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (B : Bool → ℕ), ∫ ω, (B ω : ℝ) ∂μ = 1 / 4 ∧
      μ.real {ω | 2 ≤ B ω} = 1 / 8 ∧ termsCharge 1 (fun _ => 1 / 4) 2 1 ≤ 1 / 16 := by
  refine ⟨((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 - 1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false,
    coin_prob _ (by rw [div_le_one (by norm_num)]; norm_num), fun ω => if ω then 2 else 0, ?_, ?_, ?_⟩
  · rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp))
        (Integrable.of_finite.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  · have h1 : {ω : Bool | 2 ≤ if ω then 2 else 0} = {true} := by ext ω; cases ω <;> simp
    rw [h1, measureReal_def]
    simp
  · have h1 := (terms_bounds (τ := 1) one_pos le_rfl (fun _ => 1 / 4) 2 (by norm_num) 1).1
    refine h1.trans (le_of_eq ?_)
    norm_num [present]

/-- **Control: no harmful unit at the start (Proposition 10.21(b)).** One unit sits from the start, its seats never
end (`τ = 0`), and nobody enters (`b = 0`). Every premise of `TermsEnd` but the first holds. The first bound for
`m = 1` is zero, and the unit holds its seats after every round. -/
theorem empty_start_needed :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (U K : ℕ → Unit → Finset ℕ) (B : ℕ → Unit → ℕ),
      (∀ t A, MeasurableSet[F t] {ω | U t ω = A}) ∧ (∀ t ω, K t ω ⊆ U t ω) ∧
      (∀ t A, ∀ᵐ ω ∂μ, A ⊆ U t ω →
        (μ⟦{ω | K t ω = A}|F t⟧) ω = (1 - (0 : ℝ≥0)) ^ #A * (0 : ℝ≥0) ^ (#(U t ω) - #A)) ∧
      (∀ t, HasLaw (B t) (poissonMeasure 0) μ) ∧
      (∀ t, Indep (F t ⊔ MeasurableSpace.comap (K t) ⊤) (MeasurableSpace.comap (B t) ⊤) μ) ∧
      (∀ t ω, #(U (t + 1) ω) = #(K t ω) + B t ω) ∧
      (∀ T, termsCharge 0 (fun _ => 0) 1 T = 0) ∧ ∀ t, μ {ω | 1 ≤ #(U (t + 1) ω)} = 1 := by
  refine ⟨Measure.dirac (), inferInstance, Filtration.const ℕ inferInstance le_rfl, fun _ _ => {0}, fun _ _ => {0},
    fun _ _ => 0, fun _ _ => MeasurableSet.of_discrete, fun _ _ => subset_rfl, fun t A => ?_, fun t => ?_,
    fun t => ?_, fun _ _ => rfl, fun T => ?_, fun t => ?_⟩
  · refine Eventually.of_forall fun ω hA => ?_
    have hA' : A ⊆ ({0} : Finset ℕ) := hA
    have h1 : (Measure.dirac ())⟦{_ω : Unit | ({0} : Finset ℕ) = A}|inferInstance⟧ =
        {_ω : Unit | ({0} : Finset ℕ) = A}.indicator fun _ => (1 : ℝ) :=
      condExp_of_stronglyMeasurable (m := inferInstance) le_rfl
        (stronglyMeasurable_const.indicator MeasurableSet.of_discrete) (Integrable.of_finite)
    have h2 : ((Measure.dirac ())⟦{_ω : Unit | ({0} : Finset ℕ) = A}|inferInstance⟧) ω =
        (1 - (0 : ℝ≥0)) ^ #A * (0 : ℝ≥0) ^ (#({0} : Finset ℕ) - #A) := by
      rw [h1]
      rcases Finset.subset_singleton_iff.1 hA' with rfl | rfl <;> simp
    exact h2
  · refine ⟨measurable_const.aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, poissonMeasure_singleton]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [hk.ne']
  · refine (Indep_iff _ _ _).2 fun s t _ _ => ?_
    by_cases h1 : () ∈ s <;> by_cases h2 : () ∈ t <;> simp [h1, h2]
  · simp [termsCharge]
  · simp

/-- **Control: the finding must end the unit (Proposition 10.18).** A unit is found in round `0`, and goes on: in
round `1` it harms. In every round in which it was present, not found, and had not harmed, its attempt met the premise
of Proposition 7.19 with `η = κ = 1`. It harms for certain, where the clause on removal allows a chance of `1/2`; and
it never harms while it is not yet removed. -/
theorem finding_must_remove :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (H C : ℕ → Set Unit), (∀ t, MeasurableSet[F (t + 1)] (H t)) ∧ (∀ t, MeasurableSet[F (t + 1)] (C t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ C s ∧ ω ∉ H s) → 1 * (μ⟦H t|F t⟧) ω ≤ 1 * (μ⟦C t \ H t|F t⟧) ω) ∧
      μ {ω | ∃ t, ω ∈ H t} = 1 ∧ μ (harmsUnremoved H C) = 0 := by
  refine ⟨Measure.dirac (), inferInstance, Filtration.const ℕ inferInstance le_rfl,
    fun t => if t = 1 then Set.univ else ∅, fun _ => Set.univ, fun _ => MeasurableSet.of_discrete,
    fun _ => MeasurableSet.of_discrete, fun t => ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h1 : ∀ A : Set Unit, (Measure.dirac ())⟦A|inferInstance⟧ = A.indicator fun _ => (1 : ℝ) := fun A =>
        condExp_of_stronglyMeasurable (m := inferInstance) le_rfl
          (stronglyMeasurable_const.indicator MeasurableSet.of_discrete) (Integrable.of_finite)
      refine Eventually.of_forall fun ω _ => ?_
      have h2 : (1 : ℝ) * ((Measure.dirac ())⟦(∅ : Set Unit)|inferInstance⟧) ω ≤
          1 * ((Measure.dirac ())⟦Set.univ \ (∅ : Set Unit)|inferInstance⟧) ω := by
        rw [h1, h1]; simp
      exact h2
    · exact Eventually.of_forall fun ω h => absurd (Set.mem_univ ω) (h 0 ht).1
  · have : {ω : Unit | ∃ t, ω ∈ (if t = 1 then Set.univ else ∅ : Set Unit)} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ⟨1, by simp⟩
    rw [this, measure_univ]
  · have : harmsUnremoved (fun t => if t = 1 then Set.univ else ∅) (fun _ => (Set.univ : Set Unit)) = ∅ := by
      ext ω
      simp only [harmsUnremoved, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_forall]
      intro t ht
      by_cases h : t = 1
      · subst h; exact ⟨0, one_pos, fun h => h (Set.mem_univ ω)⟩
      · simp [h] at ht
    rw [this, measure_empty]

/-- **Control: the bound is attained (Proposition 10.18).** A fair coin decides whether the one unit, in from the
start, harms or is removed in round `0`. All premises of `Veil.PresentCount.one_unit_le` hold with `η = κ = 1`, and
the unit harms before its removal with chance exactly `1/2 = η / (η + κ)`. -/
theorem removal_bound_attained :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (H C : ℕ → Set Bool), (∀ t, MeasurableSet[F (t + 1)] (H t)) ∧ (∀ t, MeasurableSet[F (t + 1)] (C t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ C s ∧ ω ∉ H s) → 1 * (μ⟦H t|F t⟧) ω ≤ 1 * (μ⟦C t \ H t|F t⟧) ω) ∧
      μ (harmsUnremoved H C) = ENNReal.ofReal (1 / (1 + 1)) := by
  set μ : Measure Bool := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 - 1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
    with hμ
  have hP : IsProbabilityMeasure μ := coin_prob _ (by rw [div_le_one (by norm_num)]; norm_num)
  let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t => Nat.casesOn t ⊥ fun _ => inferInstance
      mono' := fun s t hst => by
        cases s with
        | zero => exact bot_le
        | succ s => cases t with
          | zero => exact absurd hst (Nat.not_succ_le_zero s)
          | succ t => exact le_rfl
      le' := fun t => by cases t with
        | zero => exact bot_le
        | succ t => exact le_rfl }
  have hF : ∀ t A, MeasurableSet[F (t + 1)] A := fun t A =>
    (MeasurableSet.of_discrete : MeasurableSet A)
  have hval : ∀ b : Bool, μ.real {b} = 1 / 2 := by
    intro b
    cases b <;> simp [hμ, measureReal_def]
  refine ⟨μ, hP, F, fun t => if t = 0 then {true} else ∅, fun t => if t = 0 then {false} else ∅, fun t => hF t _,
    fun t => hF t _, fun t => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine Eventually.of_forall fun ω _ => ?_
      have h1 : ∀ A : Set Bool, (μ⟦A|⊥⟧) ω = μ.real A := fun A => by
        rw [condExp_bot]
        exact integral_indicator_one MeasurableSet.of_discrete
      have h2 : (1 : ℝ) * (μ⟦({true} : Set Bool)|⊥⟧) ω ≤ 1 * (μ⟦({false} : Set Bool) \ {true}|⊥⟧) ω := by
        have h3 : ({false} : Set Bool) \ {true} = {false} := by ext b; cases b <;> simp
        rw [h1, h3, h1, hval, hval]
      exact h2
    · refine Eventually.of_forall fun ω h => ?_
      have := h 0 ht
      cases ω <;> simp at this
  · have h1 : harmsUnremoved (fun t => if t = 0 then ({true} : Set Bool) else ∅)
        (fun t => if t = 0 then ({false} : Set Bool) else ∅) = {true} := by
      ext ω
      simp only [harmsUnremoved, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, h, _⟩
        by_cases ht : t = 0
        · simpa [ht] using h
        · simp [ht] at h
      · rintro rfl
        exact ⟨0, by simp, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
    rw [h1, ← ofReal_measureReal, hval]
    norm_num

end Veil.PresentCountControls
