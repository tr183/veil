/-
veil: release 57, negative controls for Veil.StockRest (Section 11). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/StockRestControls.lean` repeats every statement word for word.
Helper lemmas carry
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
  sorry

/-- **Control: an infinite mean must not read as zero (Proposition 11.25(c)).** Written with Mathlib's conditional
expectation of real functions, every premise of the bound holds here with `β t = 0` and an empty start, and the bound
is `0`. But the first round adds one over a uniform draw, whose mean is infinite, and the level reaches `1` for
certain. -/
theorem infinite_mean_reads_as_zero :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
      (X B : ℕ → ℝ → ℝ), (∀ t, Measurable[F t] (X t)) ∧ (∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω ∧ 0 ≤ B t ω) ∧
      (∀ t ω, X (t + 1) ω ≤ 1 * X t ω + B t ω) ∧ (∀ t ω, (μ[B t|F t]) ω ≤ 0) ∧ (∀ ω, X 0 ω = 0) ∧
      μ {ω | ∃ t, 1 ≤ X t ω} = 1 := by
  sorry

/-- **Control: the gate must leave the room of the others (Proposition 11.23, last sentence).** The threshold is `1`,
amounts end with their round, and other sources hold `1/2`. A gate run with `x = 1` admits `1`, and the total is
`3/2`. Run with `x − zbar = 1/2` it refuses that request. -/
theorem gate_needs_the_room_of_others :
    RecoveringII.gated 1 id (fun _ => 1) (fun _ => 1) 0 = 1 ∧ (1 : ℝ) < 1 + 1 / 2 ∧
      RecoveringII.gated (1 - 1 / 2) id (fun _ => 1) (fun _ => 1) 0 = 0 := by
  sorry

/-- **Control: the moment must be of an order above one (after Proposition 11.16).** With `a = 1`, for every `c > 0`
and every `n ≥ 1` there are doses, independent over the rounds and with a mean of at most `M` given every past, under
which the work `c / (t + n)` takes the level above `x` in infinitely many rounds, almost surely. -/
theorem mean_alone_not_enough (c x M : ℝ≥0) (hc : 0 < c) (hx : 0 < x) (hM : 0 < M) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure μ),
      (∀ t, μ⁻[fun ω => (ω t : ℝ≥0∞)|shown t] ≤ᵐ[μ] fun _ => (M : ℝ≥0∞)) ∧
      ∀ X : ℕ → (ℕ → ℝ≥0) → ℝ≥0, (∀ (t : ℕ) (ω : ℕ → ℝ≥0), c / (t + n) * ω t ≤ X (t + 1) ω) →
        ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- **Control: the chances must not rise (after Proposition 11.24).** The gate is down, and the round at its worst, in
every other round. The chances are `1, 0, 1, 0, …`, and the sum of their squares is infinite. Two such rounds in a row
would carry the level past `6/5`; none come, and the level never exceeds `1`. -/
theorem chances_must_not_rise :
    ∃ (E : ℕ → Set Unit) (f : ℕ → ℝ) (X : ℕ → ℝ), (∀ t, f t = (Measure.dirac ()).real (E t)) ∧
      (¬ Summable fun t => f t ^ 2) ∧ (∀ t, 0 ≤ X t) ∧ (∀ t, () ∈ E t → (1 - 1 / 2) * X t + 1 ≤ X (t + 1)) ∧
      (6 / 5 : ℝ) < 1 * JoinedLaw.wSum (1 - 1 / 2) 2 ∧ ∀ t, X t ≤ 1 := by
  sorry

/-- **Control: the share must hold up to the line (after Proposition 11.24).** With `r(y) = y (1 − y) / 5` the share
`1/10` holds up to the level `1/2`. Work of `1/10` a round is at most `1/10` of the line `1`, and still the level
passes `1`: recovery is never above `1/20`. -/
theorem share_must_hold_to_the_line :
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), 1 / 10 * y ≤ y * (1 - y) / 5) ∧
      ∀ X : ℕ → ℝ, X 0 = 0 → (∀ t, X (t + 1) = X t - X t * (1 - X t) / 5 + 1 / 10) → 1 < X 21 := by
  sorry

end Veil.StockRestControls
