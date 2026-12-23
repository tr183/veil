/-
veil: release 57, negative controls for `Veil.LedgerSpace` (Theorem 5.1 and Proposition 11.15 on any probability space,
and tests that all come back clean). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LedgerSpaceControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`. -/
import Mathlib
import Veil.LedgerSpace

/-!
# Veil.LedgerSpaceControls: what the premises of the ledger are for

1. The bound of Theorem 5.1 is attained, so its premises can be met together at every allowance in `[0, 1]`
   (`ledger_attained`). Without spend it fails (`needs_spend`), and without the term for the certificates' failure it
   fails, since cover is asked only where they hold (`needs_failure_term`).
2. Proposition 11.15(d) counts the rounds that open with the certificates holding. After a failure a round's expected
   number may be infinite while every premise holds, so the count cannot be widened, and the finite means that
   `Veil.GrowingLevel.expected_ledger` asks for do not follow (`later_rounds_uncounted`).
3. The chance of a failure is asked given that no earlier test failed. Tests that share one cause each fail with chance
   `s`, and all come back clean with chance `1 − s` however many they are (`shared_cause_clean`), so the bound read from
   a clean record does not cover (`shared_cause_breaks_bound`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.LedgerSpace

namespace Veil.LedgerSpaceControls

/-- (definition) The history that shows everything, at every round. -/
def all (Ω : Type) [m : MeasurableSpace Ω] : Filtration ℕ m := Filtration.const ℕ m le_rfl

/-- (helper) Given a history that shows it, an event has chance one or zero. -/
theorem cond_all {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) (t : ℕ) : μ⟦E|all Ω t⟧ = E.indicator fun _ => (1 : ℝ) := by
  sorry

/-- (definition) A history that shows nothing before round 1, and everything from then on. -/
def lateShown : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := fun s t hst => by
    by_cases h : s = 0
    · simp [h]
    · have : t ≠ 0 := by omega
      simp [h, this]
  le' := fun t => by by_cases h : t = 0 <;> simp [h]

/-- **The ledger's bound is attained.** For every `L₀` in `[0, 1]` there is a process with certificates that never fail,
cover, and spend, in which the chance of a severe harm by round 1 is `L₀`. -/
theorem ledger_attained (L₀ : unitInterval) : ∃ (S G : ℕ → Set Bool) (a : ℕ → Bool → ℝ), (∀ t, MeasurableSet (S t)) ∧
    (∀ t, MeasurableSet[lateShown t] (G t)) ∧ Antitone G ∧ (∀ t, Measurable[lateShown t] (a t)) ∧
    (∀ t ω, 0 ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂BlindRace.coin L₀, ω ∈ G t → ((BlindRace.coin L₀)⟦S (t + 1)|lateShown t⟧) ω ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂BlindRace.coin L₀, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) ∧
    BlindRace.coin L₀ (⋃ t ∈ range 1, S (t + 1)) = BlindRace.coin L₀ (G 1)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **Spend is needed.** With certificates that never fail and cover in every round, but an allotment above the
allowance `L₀ = 0`, the chance of a severe harm by round 1 is one. -/
theorem needs_spend : ∃ (S G : ℕ → Set Unit) (a : ℕ → Unit → ℝ), (∀ t, MeasurableSet (S t)) ∧
    (∀ t, MeasurableSet[all Unit t] (G t)) ∧ Antitone G ∧ (∀ t, Measurable[all Unit t] (a t)) ∧ (∀ t ω, 0 ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂Measure.dirac (), ω ∈ G t → ((Measure.dirac ())⟦S (t + 1)|all Unit t⟧) ω ≤ a t ω) ∧
    ¬ Measure.dirac () (⋃ t ∈ range 1, S (t + 1)) ≤ Measure.dirac () (G 1)ᶜ + ENNReal.ofReal 0 := by
  sorry

/-- **The term for the certificates' failure is needed.** Every premise of `ledger_space` holds with `L₀ = 0`: the
certificates hold at the start and fail at round 1, and a severe harm follows in round 1. The chance of a severe harm by
round 2 is one, and `L₀` alone does not bound it. -/
theorem needs_failure_term : ∃ (S G : ℕ → Set Unit) (a : ℕ → Unit → ℝ), (∀ t, MeasurableSet (S t)) ∧
    (∀ t, MeasurableSet[all Unit t] (G t)) ∧ Antitone G ∧ (∀ t, Measurable[all Unit t] (a t)) ∧ (∀ t ω, 0 ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂Measure.dirac (), ω ∈ G t → ((Measure.dirac ())⟦S (t + 1)|all Unit t⟧) ω ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂Measure.dirac (), ω ∈ G t → a t ω ≤ allowance 0 a t ω) ∧ G 0 = Set.univ ∧
    ¬ Measure.dirac () (⋃ t ∈ range 2, S (t + 1)) ≤ ENNReal.ofReal 0 := by
  sorry

/-- **Rounds that open after a failure are not counted (Proposition 11.15(d)).** Every premise of `injuries_ledger_ever`
holds with an allowance of zero, while the expected number of injuries in round 1, which opens with the certificates
failed, is infinite. -/
theorem later_rounds_uncounted : ∃ (G : ℕ → Set Unit) (N : ℕ → Unit → ℝ≥0∞) (a : ℕ → Unit → ℝ),
    (∀ t, MeasurableSet[all Unit t] (G t)) ∧ Antitone G ∧ (∀ t, Measurable (N t)) ∧ (∀ t ω, 0 ≤ a t ω) ∧
    (∀ t, ∀ᵐ ω ∂Measure.dirac (), ω ∈ G t → ((Measure.dirac ())⁻[N t|all Unit t]) ω ≤ ENNReal.ofReal (a t ω)) ∧
    (∀ t, ∀ᵐ ω ∂Measure.dirac (), ω ∈ G t → a t ω ≤ allowance 0 a t ω) ∧
    ∫⁻ ω, N 1 ω ∂Measure.dirac () = ∞ := by
  sorry

/-- **Tests that share one cause.** On one coin that comes up `true` with chance `s`, every test fails when it does.
Each test fails with chance `s`, and `N ≥ 1` tests all come back clean with chance `1 − s`, however large `N` is. -/
theorem shared_cause_clean (s : unitInterval) (N : ℕ) (hN : 1 ≤ N) :
    (∀ _i : ℕ, BlindRace.coin s {ω | ω = true} = ENNReal.ofReal s) ∧
      BlindRace.coin s {ω | ∀ i < N, ω ∉ (fun _ : ℕ => {ω : Bool | ω = true}) i} = ENNReal.ofReal (1 - s) := by
  sorry

/-- **The bound read from a clean record needs tests taken one by one.** With one shared cause of chance `1/2`, ten
tests come back clean with chance `1/2`, and the bound `1 − (1/20) ^ (1/10)` read from them is below `1/2`: it is wrong
with chance `1/2`, not `1/20`. -/
theorem shared_cause_breaks_bound (s : unitInterval) (hs : (s : ℝ) = 1 / 2) :
    BlindRace.coin s {ω | ∀ i < 10, ω ∉ (fun _ : ℕ => {ω : Bool | ω = true}) i} = ENNReal.ofReal (1 / 2) ∧
      1 - (1 / 20 : ℝ) ^ (1 / ((10 : ℕ) : ℝ)) < s := by
  sorry

end Veil.LedgerSpaceControls
