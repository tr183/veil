/-
veil: release 56, negative controls for `Veil.ReleaseCharge` (Proposition 5.10). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ReleaseChargeControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ReleaseCharge

/-!
# Veil.ReleaseChargeControls: where the charge for a release is sharp, and why it is entered whole

1. `installments_not_enough`: charging `π` times each round's amount as the rounds come is not enough when the same
   allowance pays for other harm.
2. `disjoint_harms_attain`: harms that are disjoint given that the release is harmful attain `π Γ` when `Γ ≤ 1`.
3. `catch_attained`: the bound of a catch is attained when a finding ends the service at once. Without a finding harm is
   certain in the end (`Veil.BlindRaceControls.tests_never_blind`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.BlindRace

namespace Veil.ReleaseChargeControls

/-- (definition) The measure on a finite set with the weights `p`. -/
noncomputable def weights {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) : Measure S :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- (helper) The chance of a set under given weights. -/
theorem weights_real {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (p : S → ℝ)
    (hp : ∀ i, 0 ≤ p i) (A : Set S) [DecidablePred (· ∈ A)] : (weights p).real A = ∑ i, if i ∈ A then p i else 0 := by
  sorry

/-- (helper) Weights that sum to one give a probability. -/
theorem weights_prob {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (weights p) := by
  sorry

/-- **A release is charged whole, at the release.** A sign shows before the first round whether the release is harmful
(`B`, of chance `π`). Where it is, the lineage serves, its harm `E₁` comes with chance `L / π`, and the ledger is
charged `π` times that, which is `L`; where it is not, other work brings a harm `E₂` with chance `L`, and the ledger is
charged `L`. Every path charges `L`, and a harm comes with chance `(2 − π) L`, above `L`. In
`Veil.ReleaseCharge.one_ledger_for_events` the premise that fails is the one on the chance of `E₁` given what has been
observed when the charge is entered: after the sign it is `L / π` and not `L`. -/
theorem installments_not_enough (L π : ℝ) (hL : 0 < L) (hLπ : L ≤ π) (hπ1 : π < 1) :
    ∃ (μ : Measure (Fin 4)) (B E₁ E₂ : Set (Fin 4)), IsProbabilityMeasure μ ∧ E₁ ⊆ B ∧ E₂ ⊆ Bᶜ ∧ μ.real B = π ∧
      μ.real E₁ = L / π * μ.real B ∧ μ.real E₂ = L * μ.real Bᶜ ∧ π * (L / π) = L ∧
      μ.real (E₁ ∪ E₂) = (2 - π) * L ∧ L < (2 - π) * L := by
  sorry

/-- **The charge `π Γ` is attained.** For any charges `c t ≥ 0` of finitely many rounds with sum `Γ ≤ 1` there are a
release that is harmful with chance `π` and harms `K t`, disjoint and each of chance `c t` given that it is, so that
some harm comes with chance `π Γ`: on the premises of `Veil.ReleaseCharge.one_release` nothing smaller is safe. (The
bottleneck does not see these harms, so each round's certificate holds given what it has observed.) -/
theorem disjoint_harms_attain (T : ℕ) (c : Fin T → ℝ) (hc : ∀ t, 0 ≤ c t) (hΓ : ∑ t, c t ≤ 1) (π : ℝ)
    (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (B : Set S) (K : Fin T → Set S), IsProbabilityMeasure μ ∧
      (∀ t, MeasurableSet (K t)) ∧ (∀ t, K t ⊆ B) ∧ μ.real B = π ∧ (∀ t, μ.real (K t) = c t * μ.real B) ∧
      μ.real (⋃ t, K t) = π * ∑ t, c t := by
  sorry

/-- **The bound of a catch is attained at `l = 0`.** Independent rounds, in each of which the lineage attempts, harms
with chance `η`, and otherwise is found with chance `ω₀`: the premises of `Veil.ReleaseCharge.catch_ends_it` hold with
equality, and the chance of a harm, ever, is `η / (η + (1 − η) ω₀)`. -/
theorem catch_attained (η ω₀ : unitInterval) (hη : 0 < (η : ℝ)) :
    (∀ t, (rounds ω₀ η)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds ω₀ η] fun _ => (η : ℝ)) ∧
      (∀ t, (rounds ω₀ η)⟦blindIn t \ harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds ω₀ η] fun _ => (1 - η) * (ω₀ : ℝ)) ∧
      rounds ω₀ η {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s, s + 0 < t → ω ∉ blindIn s} =
        ENNReal.ofReal (η / (η + (1 - η) * ω₀) + (0 : ℕ) * η) := by
  sorry

end Veil.ReleaseChargeControls
