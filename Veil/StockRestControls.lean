/-
veil: release 57, negative controls for Veil.StockRest (Section 11). PROOFS, 23 December 2026.
The statements are those of statements/StockRestControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StockRest

/-!
# Veil.StockRestControls: what the premises of `Veil.StockRest` are for

1. `infinite_mean_reads_as_zero`: why `crossing_chance` takes conditional means with values in `[0, ∞]`. For real
   functions Mathlib's conditional expectation of an addition with an infinite mean is `0`, so a premise written with
   it holds, and the level reaches the threshold for certain while the bound is `0`.
2. `gate_needs_the_room_of_others`: with other sources at half of the threshold, a gate that keeps its own part at
   most `x`, and not at most `x − zbar`, lets the total pass `x`.
3. `mean_alone_not_enough`: with `a = 1`, a bound on the mean only, no work `c / (t + n)` will do.
4. `chances_must_not_rise`: rounds at their worst in every other round have chances whose powers have an infinite sum,
   and no two come in a row.
5. `share_must_hold_to_the_line`: a share that recovery keeps up to a low level says nothing about a higher line.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.StockRestControls

open StockRest

/-- (helper) One over a uniform draw from `(0, 1]` has an infinite mean. -/
theorem inv_not_integrable : ¬ Integrable (fun y : ℝ => y⁻¹) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  intro h
  have h1 : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h
  have h2 := intervalIntegrable_inv_iff.1 h1
  simp at h2

/-- **Control: an infinite mean must not read as zero (Proposition 11.25(c)).** Written with Mathlib's conditional
expectation of real functions, every premise of the bound holds here with `β t = 0` and an empty start, and the bound
is `0`. But the first round adds one over a uniform draw, whose mean is infinite, and the level reaches `1` for
certain. -/
theorem infinite_mean_reads_as_zero :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
      (X B : ℕ → ℝ → ℝ), (∀ t, Measurable[F t] (X t)) ∧ (∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω ∧ 0 ≤ B t ω) ∧
      (∀ t ω, X (t + 1) ω ≤ 1 * X t ω + B t ω) ∧ (∀ t ω, (μ[B t|F t]) ω ≤ 0) ∧ (∀ ω, X 0 ω = 0) ∧
      μ {ω | ∃ t, 1 ≤ X t ω} = 1 := by
  have hP : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ω ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine ⟨volume.restrict (Set.Ioc (0 : ℝ) 1), hP, Filtration.const ℕ inferInstance le_rfl,
    fun t ω => if t = 0 then 0 else ω⁻¹, fun t ω => if t = 0 then ω⁻¹ else 0, fun t => ?_, ?_, fun t ω => ?_,
    fun t ω => ?_, fun ω => by simp, ?_⟩
  · by_cases ht : t = 0
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]; exact (measurable_inv : Measurable fun y : ℝ => y⁻¹)
  · filter_upwards [hpos] with ω h t
    have h1 : 0 ≤ ω⁻¹ := inv_nonneg.2 h.1.le
    constructor <;> split_ifs <;> first | exact le_rfl | exact h1
  · by_cases ht : t = 0 <;> simp [ht]
  · by_cases ht : t = 0
    · simp only [ht, ite_true]
      rw [condExp_of_not_integrable inv_not_integrable]; exact le_rfl
    · simp only [ht, ite_false]
      have h1 := condExp_const (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
        ((Filtration.const ℕ (inferInstance : MeasurableSpace ℝ) le_rfl).le t) (0 : ℝ)
      rw [h1]
  · refine le_antisymm prob_le_one ?_
    have h1 : volume.restrict (Set.Ioc (0 : ℝ) 1) (Set.Ioc 0 1) = 1 := by simp
    refine h1.symm.le.trans (measure_mono fun ω h => ⟨1, ?_⟩)
    simpa using (one_le_inv₀ h.1).2 h.2

/-- **Control: the gate must leave the room of the others (Proposition 11.23, last sentence).** The threshold is `1`,
amounts end with their round, and other sources hold `1/2`. A gate run with `x = 1` admits `1`, and the total is
`3/2`. Run with `x − zbar = 1/2` it refuses that request. -/
theorem gate_needs_the_room_of_others :
    RecoveringII.gated 1 id (fun _ => 1) (fun _ => 1) 0 = 1 ∧ (1 : ℝ) < 1 + 1 / 2 ∧
      RecoveringII.gated (1 - 1 / 2) id (fun _ => 1) (fun _ => 1) 0 = 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [RecoveringII.gated_eq]; simp [RecoveringII.booked]
  · rw [RecoveringII.gated_eq]; norm_num [RecoveringII.booked]

/-- **Control: the moment must be of an order above one (after Proposition 11.16).** With `a = 1`, for every `c > 0`
and every `n ≥ 1` there are doses, independent over the rounds and with a mean of at most `M` given every past, under
which the work `c / (t + n)` takes the level above `x` in infinitely many rounds, almost surely. -/
theorem mean_alone_not_enough (c x M : ℝ≥0) (hc : 0 < c) (hx : 0 < x) (hM : 0 < M) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure μ),
      (∀ t, μ⁻[fun ω => (ω t : ℝ≥0∞)|shown t] ≤ᵐ[μ] fun _ => (M : ℝ≥0∞)) ∧
      ∀ X : ℕ → (ℕ → ℝ≥0) → ℝ≥0, (∀ (t : ℕ) (ω : ℕ → ℝ≥0), c / (t + n) * ω t ≤ X (t + 1) ω) →
        ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  have h1 : ¬ Summable fun t : ℕ => (c / ((t : ℝ≥0) + n)) ^ (1 : ℝ) := by
    simp only [NNReal.rpow_one]
    exact total_unbounded c hc n
  obtain ⟨μ, hP, -, -, h2, h3⟩ := moment_sum_needed (fun t : ℕ => c / ((t : ℝ≥0) + n)) x M 1 one_pos hx hM
    (fun t => by positivity) h1
  exact ⟨μ, hP, by simpa using h2, h3⟩

/-- **Control: the chances must not rise (after Proposition 11.24).** The gate is down, and the round at its worst, in
every other round. The chances are `1, 0, 1, 0, …`, and the sum of their squares is infinite. Two such rounds in a row
would carry the level past `6/5`; none come, and the level never exceeds `1`. -/
theorem chances_must_not_rise :
    ∃ (E : ℕ → Set Unit) (f : ℕ → ℝ) (X : ℕ → ℝ), (∀ t, f t = (Measure.dirac ()).real (E t)) ∧
      (¬ Summable fun t => f t ^ 2) ∧ (∀ t, 0 ≤ X t) ∧ (∀ t, () ∈ E t → (1 - 1 / 2) * X t + 1 ≤ X (t + 1)) ∧
      (6 / 5 : ℝ) < 1 * JoinedLaw.wSum (1 - 1 / 2) 2 ∧ ∀ t, X t ≤ 1 := by
  refine ⟨fun t => if Even t then Set.univ else ∅, fun t => if Even t then 1 else 0, fun t => if Even t then 0 else 1,
    fun t => ?_, fun h => ?_, fun t => ?_, fun t ht => ?_, ?_, fun t => ?_⟩
  · dsimp only; split_ifs <;> simp
  · have h1 := h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    have h2 := ha (2 * a) (by omega)
    simp at h2
  · dsimp only; split_ifs <;> norm_num
  · by_cases h : Even t
    · have h1 : ¬ Even (t + 1) := by rwa [Nat.even_add_one, not_not]
      simp [h, h1]
    · simp [h] at ht
  · norm_num [JoinedLaw.wSum, sum_range_succ]
  · dsimp only; split_ifs <;> norm_num

/-- **Control: the share must hold up to the line (after Proposition 11.24).** With `r(y) = y (1 − y) / 5` the share
`1/10` holds up to the level `1/2`. Work of `1/10` a round is at most `1/10` of the line `1`, and still the level
passes `1`: recovery is never above `1/20`. -/
theorem share_must_hold_to_the_line :
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), 1 / 10 * y ≤ y * (1 - y) / 5) ∧
      ∀ X : ℕ → ℝ, X 0 = 0 → (∀ t, X (t + 1) = X t - X t * (1 - X t) / 5 + 1 / 10) → 1 < X 21 := by
  refine ⟨fun y hy => by nlinarith [hy.1, hy.2], fun X h0 h1 => ?_⟩
  have h2 : ∀ t : ℕ, (t : ℝ) / 20 ≤ X t := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      rw [h1]; push_cast
      nlinarith [sq_nonneg (X t - 1 / 2)]
  have h3 := h2 21
  norm_num at h3
  linarith

end Veil.StockRestControls
