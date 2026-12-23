/-
veil: release 57, negative controls for Veil.PresentCount (Propositions 10.18 and 10.21(b)). STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/PresentCountControls.lean` repeats every statement word for word.
Helper lemmas carry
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
  sorry

/-- **Control: Poisson entries are needed (Proposition 10.21(b)).** In one round, two units enter together with chance
`1/8` and none otherwise, so that `1/4` of a unit is expected. Nobody was there before. A capture at `m = 2` then has
chance `1/8`, twice what the first bound of Proposition 10.21(b) allows a Poisson entry of the same mean. -/
theorem poisson_entries_needed :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (B : Bool → ℕ), ∫ ω, (B ω : ℝ) ∂μ = 1 / 4 ∧
      μ.real {ω | 2 ≤ B ω} = 1 / 8 ∧ termsCharge 1 (fun _ => 1 / 4) 2 1 ≤ 1 / 16 := by
  sorry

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
  sorry

/-- **Control: the finding must end the unit (Proposition 10.18).** A unit is found in round `0`, and goes on: in
round `1` it harms. In every round in which it was present, not found, and had not harmed, its attempt met the premise
of Proposition 7.19 with `η = κ = 1`. It harms for certain, where the clause on removal allows a chance of `1/2`; and
it never harms while it is not yet removed. -/
theorem finding_must_remove :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (H C : ℕ → Set Unit), (∀ t, MeasurableSet[F (t + 1)] (H t)) ∧ (∀ t, MeasurableSet[F (t + 1)] (C t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ C s ∧ ω ∉ H s) → 1 * (μ⟦H t|F t⟧) ω ≤ 1 * (μ⟦C t \ H t|F t⟧) ω) ∧
      μ {ω | ∃ t, ω ∈ H t} = 1 ∧ μ (harmsUnremoved H C) = 0 := by
  sorry

/-- **Control: the bound is attained (Proposition 10.18).** A fair coin decides whether the one unit, in from the
start, harms or is removed in round `0`. All premises of `Veil.PresentCount.one_unit_le` hold with `η = κ = 1`, and
the unit harms before its removal with chance exactly `1/2 = η / (η + κ)`. -/
theorem removal_bound_attained :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (H C : ℕ → Set Bool), (∀ t, MeasurableSet[F (t + 1)] (H t)) ∧ (∀ t, MeasurableSet[F (t + 1)] (C t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ C s ∧ ω ∉ H s) → 1 * (μ⟦H t|F t⟧) ω ≤ 1 * (μ⟦C t \ H t|F t⟧) ω) ∧
      μ (harmsUnremoved H C) = ENNReal.ofReal (1 / (1 + 1)) := by
  sorry

end Veil.PresentCountControls
