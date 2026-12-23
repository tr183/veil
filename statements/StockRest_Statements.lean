/-
veil: release 57, what Section 11 leaves to paper about stocks of harm (Propositions 11.4(d), 11.20, 11.22, 11.23, and
11.25(c), and the text after Propositions 11.16 and 11.24). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/StockRest.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel
import Veil.JoinedLaw
import Veil.Recovering
import Veil.RecoveringII
import Veil.RecoveringIII
import Veil.Stock2

/-!
# Veil.StockRest: levels of harm that recover, the steps that were left to paper

A level `X t` of harm (`X t` is the level after `t` rounds) loses a part of itself in every round and takes in what
the round's work adds. The severe harm comes when it passes the threshold `x` (the paper's `x*`). `F t` is what is
known before round `t`, and rounds count from `0`, so round `t` leads from `X t` to `X (t + 1)`.

1. Proposition 11.25(c), from the text's premises alone: `crossing_chance`, and `crossing_given_start` for a random
   start known at the outset, given that start. The conditional means are Mathlib's for functions with values in
   `[0, ∞]` (`μ⁻[f|F t]`), so nothing is asked about integrability, and the sum of the `β t` may be infinite, when the
   bound says nothing. `unit_charge`: the case `κ = 1`.
2. Proposition 11.20 for every path that recovers at least `r(y)`: `level_to_hold_every_path`, `most_every_path`.
3. Proposition 11.22 with one law for every exposure, and chance exactly `α`: `one_law_every_exposure`.
4. The last sentence of Proposition 11.23, on what other sources hold: `other_sources_gate`, `other_sources_admits`,
   `other_sources_no_more`.
5. Proposition 11.4(d) with latest rounds that may be "never" (`⊤`): `register_gate_keeps_below`,
   `register_never_rises`, `never_is_a_cap` (such work has a lifetime cap), `after_stop` (what is in motion when
   exposure stops), and `register_agrees` (with finite latest rounds it is the register of `Veil.Stock2`).
6. After Proposition 11.16, doses with an exponential tail given every past, without independence:
   `tail_given_every_past`, `finitely_often_given_every_past`.
7. After Proposition 11.16, a bound on a moment of order `a > 1`: `moment_round`, `moment_ever`, `moment_schedule`
   (work `c / (t + n)` will do), and the converse `moment_sum_needed`.
8. After Proposition 11.24, rounds at their worst that keep coming: `worst_rounds_cross`.
9. After Proposition 11.24, recovery that weakens as the level rises, with a lower line `x'`: `weakening_never`,
   `weakening_bound`, `weakening_kinds`, and the figures `worked_weakening`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.StockRest

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The chance of a crossing from the text's premises alone (Proposition 11.25(c)) -/

/-- (helper) If the mean of `U` given `m` is at most `C`, then `E[G U] ≤ C E[G]` for every nonnegative `G` that `m`
decides. -/
theorem lintegral_mul_le_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (G U : Ω → ℝ≥0∞) (hG : Measurable[m] G) (hU : Measurable U) (C : ℝ≥0∞)
    (h : μ⁻[U|m] ≤ᵐ[μ] fun _ => C) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  sorry

/-- (helper) The count behind Proposition 11.25(c), round by round, on any event `A` known at the outset: `x ^ κ` for
each path that has reached `x` by round `t`, and the power of the level on the others. -/
theorem crossing_by [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) (t : ℕ) :
    (x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) +
        ∫⁻ ω in A ∩ {ω | ∀ s ≤ t, X s ω < x}, (X t ω : ℝ≥0∞) ^ κ ∂μ ≤
      ∫⁻ ω in A, (X 0 ω : ℝ≥0∞) ^ κ ∂μ + (∑ s ∈ range t, β s) * μ A := by
  sorry

/-- (helper) Proposition 11.25(c) on any event `A` known at the outset, for all time. -/
theorem crossing_on [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0) (hx : 0 < x)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) :
    μ (A ∩ {ω | ∃ t, x ≤ X t ω}) ≤ ∫⁻ ω in A, ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ ∂μ := by
  sorry

/-- **The chance of a crossing, given the start (Proposition 11.25(c)).** The levels `X t` are at least `0` and known
at each round's opening, with a random start `X 0` known at the outset, and `X (t + 1) ≤ M t X t + B t`. The rounds
may depend on each other in any way. If for some `κ` in `(0, 1]` the mean of `M t ^ κ` given the past is at most one,
and that of `B t ^ κ` at most `β t`, then the chance, given what is known at the outset, that the level ever reaches
`x` is at most `(X 0 ^ κ + Σ β t) / x ^ κ`. -/
theorem crossing_given_start [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0) (hx : 0 < x) :
    μ⁻[{ω | ∃ t, x ≤ X t ω}.indicator 1|F 0] ≤ᵐ[μ] fun ω => ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ := by
  sorry

/-- **The chance of a crossing (Proposition 11.25(c)).** The premises are the text's and no more.
`X (t + 1) ≤ M t X t + B t`, with nonnegative factors and additions that may depend on the past in any way; for some
`κ` in `(0, 1]` the mean of `M t ^ κ` given the past is at most one, and that of `B t ^ κ` at most `β t`; the start is
at most `x₀`. Then the chance that the level ever reaches `x` is at most `(x₀ ^ κ + Σ β t) / x ^ κ`. Proved and not
assumed: that the means are finite. The sum may be infinite. -/
theorem crossing_chance [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x₀ x : ℝ≥0) (hx₀ : ∀ᵐ ω ∂μ, X 0 ω ≤ x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ ((x₀ : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ := by
  sorry

/-- **A charge by the unit (after Proposition 11.25, `κ = 1`).** Where the level does not grow on average and a unit
of work adds at most `ν` on average, the chance that the level ever reaches `x` is at most `x₀ / x + (ν / x) Σ e t`.
The total work may be infinite, and then nothing is claimed. -/
theorem unit_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞)|F t] ≤ᵐ[μ] fun _ => 1) (ν : ℝ≥0) (e : ℕ → ℝ≥0)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞)|F t] ≤ᵐ[μ] fun _ => ν * e t) (x₀ x : ℝ≥0) (hx₀ : ∀ᵐ ω ∂μ, X 0 ω ≤ x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ x₀ / x + ν / x * ∑' t, (e t : ℝ≥0∞) := by
  sorry

/-! ### 2. The level to hold, on every path (Proposition 11.20) -/

/-- (definition) A path of Proposition 11.20: from `x₀`, as long as the level is at most `x`, each round recovers at
least `r(y)` at level `y`, and at most the level itself, and adds `c`. -/
structure RecoversAtLeast (r : ℝ → ℝ) (x x₀ c : ℝ) (X : ℕ → ℝ) : Prop where
  start : X 0 = x₀
  step : ∀ t, X t ≤ x → ∃ ϱ, r (X t) ≤ ϱ ∧ ϱ ≤ X t ∧ X (t + 1) = X t - ϱ + c

/-- (definition) The path on which every round recovers exactly `r(y)`, kept where it is once it has passed `x`. -/
noncomputable def exactPath (r : ℝ → ℝ) (x x₀ c : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => if exactPath r x x₀ c t ≤ x then exactPath r x x₀ c t - r (exactPath r x x₀ c t) + c
      else exactPath r x x₀ c t

/-- (helper) It is one of the paths, and it recovers exactly `r(y)` up to `x`. -/
theorem exactPath_recovers (r : ℝ → ℝ) (x x₀ c : ℝ) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hx₀ : x₀ ∈ Set.Icc 0 x) (hc : 0 ≤ c) :
    RecoversAtLeast r x x₀ c (exactPath r x x₀ c) ∧
      ∀ t, exactPath r x x₀ c t ≤ x →
        exactPath r x x₀ c (t + 1) = exactPath r x x₀ c t - r (exactPath r x x₀ c t) + c := by
  sorry

/-- **The level to hold (Proposition 11.20).** Let `0 ≤ r(y) ≤ y`, `r` be continuous, and `y − r(y)` never fall on
`[0, x]`, and let `c ≥ 0` be added in every round, from `x₀` in `[0, x]`. The level stays at most `x` in every round,
on every path that recovers at least `r(y)` at level `y`, if and only if some level `y` in `[x₀, x]` has `r(y) ≥ c`.
-/
theorem level_to_hold_every_path (r : ℝ → ℝ) (x x₀ c : ℝ) (hcont : ContinuousOn r (Set.Icc 0 x))
    (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x))
    (hx₀ : x₀ ∈ Set.Icc 0 x) (hc : 0 ≤ c) :
    (∀ X, RecoversAtLeast r x x₀ c X → ∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x₀ x, c ≤ r y := by
  sorry

/-- **The most that can be added in every round (Proposition 11.20).** Recovery `r` has a greatest value on `[x₀, x]`,
at some level `y`, and a constant amount `c ≥ 0` keeps every path at most `x` forever exactly when `c ≤ r(y)`. -/
theorem most_every_path (r : ℝ → ℝ) (x x₀ : ℝ) (hcont : ContinuousOn r (Set.Icc 0 x))
    (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x))
    (hx₀ : x₀ ∈ Set.Icc 0 x) :
    ∃ y ∈ Set.Icc x₀ x, (∀ z ∈ Set.Icc x₀ x, r z ≤ r y) ∧
      ∀ c, 0 ≤ c → ((∀ X, RecoversAtLeast r x x₀ c X → ∀ t, X t ≤ x) ↔ c ≤ r y) := by
  sorry

/-! ### 3. No sample shows a sure bound: one law for every exposure (Proposition 11.22) -/

/-- (definition) The law of the proof of Proposition 11.22: a unit adds `0` with chance `a`, and otherwise `νbar` plus
an amount with no bound (`k + 1` with chance `2 ^ (−k−1)`; the paper takes an exponential one). -/
noncomputable def missedDose (a : ℝ) (νbar : ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • RecoveringII.wideDose.map (νbar + ·)

/-- (helper) It is a law, it shows at most `νbar` with chance exactly `a`, and it has no sure bound. -/
theorem missedDose_facts (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) (νbar : ℝ≥0) :
    IsProbabilityMeasure (missedDose a νbar) ∧ missedDose a νbar (Set.Iic νbar) = ENNReal.ofReal a ∧
      ∀ y, missedDose a νbar (Set.Ioi y) ≠ 0 := by
  sorry

/-- **No sample shows a sure bound, with one law for every exposure (Proposition 11.22).** For every `n ≥ 1`, every
`α` in `(0, 1)`, and every `νbar ≥ 0` there is one law of doses under which `n` units tested independently all show at
most `νbar` with chance exactly `α`, and under which, almost surely, every constant exposure `e > 0` after the test
takes every level that counts at least the round's own harm above every threshold, in infinitely many rounds. -/
theorem one_law_every_exposure (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar : ℝ≥0) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i ≤ νbar} = ENNReal.ofReal α ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ (x : ℝ≥0) (X : ℕ → ℝ≥0),
        (∀ t, e * ω (n + t) ≤ X t) → ∃ᶠ t in atTop, x < X t := by
  sorry

/-! ### 4. What other sources hold (Proposition 11.23) -/

/-- **Where other sources hold up to `zbar` (Proposition 11.23, last sentence, with (a)).** The gate of
`Veil.RecoveringII` run with `x − zbar` in place of `x` keeps the total, what it admitted and what the other sources
hold, at most `x` on every path, whatever is requested. -/
theorem other_sources_gate (x zbar : ℝ) (hz : zbar ≤ x) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (y : ℕ → ℕ → ℝ) (h1 : ∀ j k, y j k ≤ RecoveringII.gated (x - zbar) τ d r j) (h2 : ∀ j k, d j ≤ k → y j k ≤ 0)
    (z : ℕ → ℝ) (h3 : ∀ t, z t ≤ zbar) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) :
    ∑ j ∈ range i, y j (t - τ j) + z t ≤ x := by
  sorry

/-- **It admits the constant exposure that fits (Proposition 11.23, last sentence, with (b)).** With terms of at most
`D` rounds, the gate at `x − zbar` admits `e ≤ (x − zbar) / (νbar D)` in every round, forever. -/
theorem other_sources_admits (x zbar νbar e : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) (D : ℕ) (hD : 1 ≤ D)
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ D) (hx : e ≤ (x - zbar) / (νbar * D)) (i : ℕ) :
    RecoveringII.gated (x - zbar) id d (fun _ => νbar * e) i = νbar * e := by
  sorry

/-- **Which schedules are safe beside other sources (Proposition 11.23, last sentence).** Every path of the admitted
work, with every course `z` of the other sources between `0` and `zbar`, keeps the total at most `x` if and only if
`νbar` times the work of any `D` rounds in a row is at most `x − zbar`. -/
theorem other_sources_safe_iff (D : ℕ) (νbar : ℝ) (hν : 0 ≤ νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) (x zbar : ℝ)
    (hz : 0 ≤ zbar) :
    (∀ (y : ℕ → ℕ → ℝ) (z : ℕ → ℝ), (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) →
      (∀ s k, D ≤ k → y s k = 0) → (∀ t, 0 ≤ z t ∧ z t ≤ zbar) → ∀ t, RecoveringII.lvl y t + z t ≤ x) ↔
      ∀ t, νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) ≤ x - zbar := by
  sorry

/-- **No gate sound on every path admits more (Proposition 11.23, last sentence, with (b)).** If a schedule `w` keeps
the total at most `x` on every path, with every course of the other sources up to `zbar`, and holds the exposure `e`
in `D` rounds in a row, then `e ≤ (x − zbar) / (νbar D)`. -/
theorem other_sources_no_more (D : ℕ) (hD : 1 ≤ D) (νbar : ℝ) (hν : 0 < νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (x zbar e : ℝ) (hz : 0 ≤ zbar) (s : ℕ) (hrow : ∀ k < D, w (s + k) = e)
    (hsafe : ∀ (y : ℕ → ℕ → ℝ) (z : ℕ → ℝ), (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) →
      (∀ s k, D ≤ k → y s k = 0) → (∀ t, 0 ≤ z t ∧ z t ≤ zbar) → ∀ t, RecoveringII.lvl y t + z t ≤ x) :
    e ≤ (x - zbar) / (νbar * D) := by
  sorry

/-! ### 5. Effects whose latest round is "never" (Proposition 11.4(d)) -/

/-- (definition) The register's reserve before round `t` (Proposition 11.4(d)): `ν` times the exposure admitted before
round `t` whose latest round, `s + Δ s`, is `t` or later. `Δ s = ⊤` records "never", and such exposure is counted
whole in every later round. -/
noncomputable def reserve (ν : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) : ℝ :=
  open Classical in ν * ∑ s ∈ range t, if (t : ℕ∞) ≤ s + Δ s then e s else 0

/-- (definition) The register's other part: from `U₀`, it fades by the share `r` a round and takes in `ν` times an
exposure in the latest round recorded for it. What is recorded as "never" is never taken in. -/
noncomputable def fading (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) : ℕ → ℝ
  | 0 => U₀
  | t + 1 => open Classical in (1 - r) * fading r ν U₀ e Δ t
      + ν * ∑ s ∈ range (t + 1), if (s : ℕ∞) + Δ s = t then e s else 0

/-- With finite latest rounds this is the register of `Veil.Stock2` (release 22). -/
theorem register_agrees (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    reserve ν e (fun s => Δ s) t = Stock2.regR ν e Δ t ∧
      fading r ν U₀ e (fun s => Δ s) t = Stock2.regU r ν U₀ e Δ t := by
  sorry

/-- (helper) A latest round at or after `t` is `t` itself or a later one, or never. -/
theorem split_latest (a : ℕ∞) (t : ℕ) (v : ℝ) : open Classical in
    (if (t : ℕ∞) ≤ a then v else 0) = (if a = t then v else 0) + if ((t + 1 : ℕ) : ℕ∞) ≤ a then v else 0 := by
  sorry

/-- (helper) An exposure moves from the reserve to the fading part when its latest round comes, and nothing is lost on
the way. -/
theorem register_moves (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) :
    fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) = (1 - r) * fading r ν U₀ e Δ t + reserve ν e Δ t + ν * e t := by
  sorry

/-- (helper) The fading part is at least `0`. -/
theorem fading_nonneg (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (hr1 : r ≤ 1) (hν : 0 ≤ ν) (he : ∀ s, 0 ≤ e s)
    (hU₀ : 0 ≤ U₀) (t : ℕ) : 0 ≤ fading r ν U₀ e Δ t := by
  sorry

/-- **The register does not rise in a round that admits nothing (Proposition 11.4(d)),** with latest rounds that may
be "never". -/
theorem register_never_rises (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hν : 0 ≤ ν)
    (he : ∀ s, 0 ≤ e s) (hU₀ : 0 ≤ U₀) (het : e t = 0) :
    fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) ≤ fading r ν U₀ e Δ t + reserve ν e Δ t := by
  sorry

/-- (definition) What has landed before round `t` of the exposures whose latest round is `t` or later. -/
noncomputable def landed (L : ℕ → ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) : ℝ :=
  open Classical in ∑ s ∈ range t, if (t : ℕ∞) ≤ s + Δ s then ∑ j ∈ range t, L s j else 0

/-- **The register bounds the stock (Proposition 11.4(d)), with "never" among the latest rounds.** The exposure `e s`
admitted in round `s` adds `L s t ≥ 0` in round `t`, nothing outside the rounds `s` to `s + Δ s`, where `Δ s` may be
`⊤`, and at most `ν e s` in all. The stock starts at most at `U₀`, loses at least the share `r` a round, and takes in
what lands. Then it is at most the register. -/
theorem register_bounds_stock (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (r ν U₀ : ℝ)
    (hr0 : 0 ≤ r) (hϱ : ∀ t, r ≤ ϱ t ∧ ϱ t ≤ 1) (hX0 : 0 ≤ X 0) (hXU : X 0 ≤ U₀) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t) (t : ℕ) :
    0 ≤ X t ∧ X t ≤ fading r ν U₀ e Δ t + reserve ν e Δ t := by
  sorry

/-- **The register gate keeps the stock below its threshold (Proposition 11.4(d)), with "never" among the latest
rounds.** If the gate admits a round's exposure only when the register then stays at most `x`, then
`0 ≤ X t ≤ U t + R t ≤ x` in every round. -/
theorem register_gate_keeps_below (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (r ν U₀ x : ℝ)
    (hr0 : 0 ≤ r) (hϱ : ∀ t, r ≤ ϱ t ∧ ϱ t ≤ 1) (hν : 0 ≤ ν) (he : ∀ s, 0 ≤ e s) (hX0 : 0 ≤ X 0) (hXU : X 0 ≤ U₀)
    (hU₀ : U₀ ≤ x) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t)
    (hgate : ∀ t, 0 < e t → fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) ≤ x) (t : ℕ) :
    0 ≤ X t ∧ X t ≤ fading r ν U₀ e Δ t + reserve ν e Δ t ∧ fading r ν U₀ e Δ t + reserve ν e Δ t ≤ x := by
  sorry

/-- **Work with no latest round has a lifetime cap (Proposition 11.4(d) with "never").** As long as the register stays
at most `x`, all the exposure ever admitted with the latest round "never" is at most `x / ν`, whatever recovers. -/
theorem never_is_a_cap (r ν U₀ x : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (hr1 : r ≤ 1) (hν : 0 < ν) (he : ∀ s, 0 ≤ e s)
    (hU₀ : 0 ≤ U₀) (hgate : ∀ t, fading r ν U₀ e Δ t + reserve ν e Δ t ≤ x) (T : ℕ) :
    ∑ s ∈ range T, (open Classical in if Δ s = ⊤ then e s else 0) ≤ x / ν := by
  sorry

/-- **What is in motion when exposure stops (Proposition 11.4(c) with (d)), with "never" among the latest rounds.** If
nothing is admitted from round `n` on, the stock never rises above its level then by more than the register's reserve
`R n`. -/
theorem after_stop (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (ν : ℝ) (n : ℕ)
    (hϱ : ∀ t, 0 ≤ ϱ t ∧ ϱ t ≤ 1) (hX0 : 0 ≤ X 0) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t)
    (hstop : ∀ s, n ≤ s → e s = 0) (m : ℕ) (hm : n ≤ m) : X m ≤ X n + reserve ν e Δ n := by
  sorry

/-! ### 6. Exponential tails given every past (after Proposition 11.16) -/

/-- (helper) The constant `C = ∏ (k ≥ 1), 1 / (1 − r ^ k)` of the proof of Proposition 11.16(c) is finite for
`0 ≤ r < 1`. -/
theorem first_factor (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, Tendsto (fun n => ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹) atTop (𝓝 C) ∧
      ∀ n, ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹ ≤ C := by
  sorry

/-- **Exponential tails given every past, without independence (the remark in the proof of Proposition 11.16(c)).**
Given every past, a dose exceeds `y` with chance at most `exp (−θ₀ y)`, for every `y ≥ 0`; the level loses at least
the share `1 − q` a round and starts empty; and the schedule `w` falls by no more than the factor `β > q` in a round.
Then a round's level exceeds `x` with chance at most `C exp (−θ₀ x / w t)`, with
`C = ∏ (k ≥ 1), 1 / (1 − (q / β) ^ k)`. -/
theorem tail_given_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ)
    (x q β θ₀ : ℝ) (hw : ∀ t, 0 < w t) (hq0 : 0 ≤ q) (hqβ : q < β) (hθ₀ : 0 < θ₀)
    (hW : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω}|F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ₀ * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0) (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    ∃ C, Tendsto (fun n => ∏ k ∈ range n, (1 - (q / β) ^ (k + 1))⁻¹) atTop (𝓝 C) ∧
      ∀ t, μ.real {ω | x < X (t + 1) ω} ≤ C * Real.exp (-(θ₀ * x / w t)) := by
  sorry

/-- **Only finitely many crossings, without independence (the same remark).** If moreover the doses are at least `0`,
`β < 1`, and `∑ exp (−θ₀ x / w t)` is finite, the chances of being above `x` have a finite sum, and almost surely the
level is above `x` in only finitely many rounds. It is enough that the schedule falls by no more than `β` from some
round on. -/
theorem finitely_often_given_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x q β θ₀ : ℝ) (hx : 0 < x) (hw : ∀ t, 0 < w t) (hq0 : 0 ≤ q) (hqβ : q < β) (hβ1 : β < 1)
    (hθ₀ : 0 < θ₀) (hW : ∀ t, Measurable[F (t + 1)] (W t)) (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω}|F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ₀ * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0) (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω)
    (hβw : ∀ᶠ t in atTop, β * w t ≤ w (t + 1))
    (hsum : ∑' t, ENNReal.ofReal (Real.exp (-(θ₀ * x / w t))) ≠ ∞) :
    ∑' t, μ {ω | x < X t ω} ≠ ∞ ∧ ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, X t ω ≤ x := by
  sorry

/-! ### 7. Doses with a bound on a moment (after Proposition 11.16) -/

/-- (helper) Minkowski's inequality, round by round: the level over its work has a moment of order `a` of at most
`(M ^ (1 / a) / (1 − q / β)) ^ a`. -/
theorem moment_of_level (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    (∫⁻ ω, ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞) ^ a ∂μ) ^ (1 / a) ≤ ((M ^ (1 / a) / (1 - q / β) : ℝ≥0) : ℝ≥0∞) := by
  sorry

/-- **A bound on a moment (after Proposition 11.16).** For some `a ≥ 1` every dose has `E[W t ^ a] ≤ M`, as it has
when this holds given every past (`mean_of_cond`). The level loses at least the share `1 − q` a round and starts
empty, and the schedule falls by no more than the factor `β > q`. Then a round's level exceeds `x` with chance at most
`M (w t / ((1 − q / β) x)) ^ a`. -/
theorem moment_round (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (x q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hx : 0 < x) (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < X (t + 1) ω} ≤ ((M * (w t / ((1 - q / β) * x)) ^ a : ℝ≥0) : ℝ≥0∞) := by
  sorry

/-- **The chance of ever crossing under a bound on a moment (after Proposition 11.16).** It is at most a constant
times the sum of the `w t ^ a`, and nothing is asked of how the rounds depend on each other. -/
theorem moment_ever (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (x q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hx : 0 < x) (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω} ≤ ((M / ((1 - q / β) * x) ^ a : ℝ≥0) : ℝ≥0∞) * ∑' t, ((w t ^ a : ℝ≥0) : ℝ≥0∞) := by
  sorry

/-- (helper) A bound on the mean given the past is a bound on the mean. -/
theorem mean_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (U : Ω → ℝ≥0∞) (c : ℝ≥0∞) (h : μ⁻[U|m] ≤ᵐ[μ] fun _ => c) : ∫⁻ ω, U ω ∂μ ≤ c := by
  sorry

/-- (helper) The total of the work `c / (t + n)` has no bound. -/
theorem total_unbounded (c : ℝ≥0) (hc : 0 < c) (n : ℕ) : ¬ Summable fun t : ℕ => c / ((t : ℝ≥0) + n) := by
  sorry

/-- **Work like `c / (t + n)` will do (after Proposition 11.16).** For `a > 1` and every tolerance `ε > 0` there is a
`c₀ > 0` such that for every `c ≤ c₀`, and every `n` large enough for the condition on the schedule (`β (n + 1) ≤ n`),
the work `c / (t + n)` keeps the chance of ever exceeding `x` at most `ε`, for every such process of doses; and its
total has no bound. -/
theorem moment_schedule (x q β M ε : ℝ≥0) (a : ℝ) (ha : 1 < a) (hx : 0 < x) (hqβ : q < β) (hε : 0 < ε) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ c : ℝ≥0, 0 < c → c ≤ c₀ → ∀ n : ℕ, β * (n + 1) ≤ n →
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (W X : ℕ → Ω → ℝ≥0), (∀ t, Measurable (W t)) →
        (∀ t, Measurable (X t)) → (∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) → (∀ᵐ ω ∂μ, X 0 ω = 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + c / (t + n) * W t ω) → μ {ω | ∃ t, x < X t ω} ≤ ε) ∧
      ¬ Summable fun t : ℕ => c / ((t : ℝ≥0) + n) := by
  sorry

/-- (helper) For what is independent of the past, a bound on the mean is a bound given every past. -/
theorem cond_of_indep {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hind : Indep m' m μ) (U : Ω → ℝ≥0∞) (hU : Measurable[m'] U) (c : ℝ≥0∞)
    (h : ∫⁻ ω, U ω ∂μ ≤ c) : μ⁻[U|m] ≤ᵐ[μ] fun _ => c := by
  sorry

/-- (definition) The law of a rare dose: `B` with chance `p`, and `0` otherwise. -/
noncomputable def rare (p B : ℝ≥0) : Measure ℝ≥0 :=
  (p : ℝ≥0∞) • Measure.dirac B + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0

/-- (helper) It is a law, its moment of order `a` is `p B ^ a`, and `B` has chance at least `p`. -/
theorem rare_facts (p B : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (rare p B) ∧ ∫⁻ y, (y : ℝ≥0∞) ^ a ∂rare p B = p * (B : ℝ≥0∞) ^ a ∧
      (p : ℝ≥0∞) ≤ rare p B {B} := by
  sorry

/-- (definition) What the doses of the rounds before `t` show. -/
def shown : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ≥0)) where
  seq t := ⨆ i ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → ℝ≥0 => ω i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- (helper) A capped series is finite only if the schedule's is. -/
theorem summable_of_capped (w : ℕ → ℝ≥0) (x M : ℝ≥0) (a : ℝ) (hx : 0 < x) (hM : 0 < M)
    (h : Summable fun t => min 1 (M * (w t / (2 * x)) ^ a)) : Summable fun t => w t ^ a := by
  sorry

/-- **No schedule can do without the finite sum (after Proposition 11.16).** If `∑ w t ^ a` is infinite, there are
doses, independent over the rounds, whose moment of order `a` given every past is at most `M`, and under which every
level that counts at least the round's own harm exceeds `x` in infinitely many rounds, almost surely. -/
theorem moment_sum_needed (w : ℕ → ℝ≥0) (x M : ℝ≥0) (a : ℝ) (ha : 0 < a) (hx : 0 < x) (hM : 0 < M) (hw : ∀ t, 0 < w t)
    (hsum : ¬ Summable fun t => w t ^ a) :
    ∃ (μ : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure μ), iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ≥0) => ω t) μ ∧
      (∀ t, Measurable[shown (t + 1)] fun ω : ℕ → ℝ≥0 => ω t) ∧
      (∀ t, μ⁻[fun ω => (ω t : ℝ≥0∞) ^ a|shown t] ≤ᵐ[μ] fun _ => (M : ℝ≥0∞)) ∧
      ∀ X : ℕ → (ℕ → ℝ≥0) → ℝ≥0, (∀ t ω, w t * ω t ≤ X (t + 1) ω) → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-! ### 8. Rounds at their worst that keep coming (after Proposition 11.24) -/

/-- (helper) A lower bound on every event of the past is a lower bound on the conditional chance. -/
theorem cond_ge_of_sets {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (B : Set Ω) (hB : MeasurableSet B) (c : ℝ) (h : ∀ A, MeasurableSet[m] A → c * μ.real A ≤ μ.real (A ∩ B)) :
    ∀ᵐ ω ∂μ, c ≤ (μ⟦B|m⟧) ω := by
  sorry

/-- (helper) Given every past, `k` such rounds in a row come with chance at least the `k`-th power of the last bound.
-/
theorem run_chance [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω) (hE : ∀ t, MeasurableSet[F (t + 1)] (E t))
    (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) (hchance : ∀ t, ∀ᵐ ω ∂μ, f t ≤ (μ⟦E t|F t⟧) ω) (s : ℕ)
    (A : Set Ω) (hA : MeasurableSet[F s] A) (n : ℕ) : ∀ k ≤ n,
      MeasurableSet[F (s + k)] (A ∩ {ω | ∀ i < k, ω ∈ E (s + i)}) ∧
      f (s + n) ^ k * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < k, ω ∈ E (s + i)}) := by
  sorry

/-- **Rounds at their worst that keep coming (after Proposition 11.24).** `E t` is that in round `t` the gate is down
and the round at its worst: it recovers at most the share `ϱ` and adds at least `b`. Nothing is asked of the other
rounds but that no level is negative. Given every past `E t` has chance at least `f t`, which never rises. If `N` such
rounds in a row are enough, `b (1 + q + … + q ^ (N − 1)) > x` with `q = 1 − ϱ`, and `∑ f t ^ N` is infinite, the level
almost surely exceeds `x`, in infinitely many rounds. -/
theorem worst_rounds_cross [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f)
    (hchance : ∀ t, ∀ᵐ ω ∂μ, f t ≤ (μ⟦E t|F t⟧) ω) (X : ℕ → Ω → ℝ) (ϱ b x : ℝ) (hϱ : ϱ ≤ 1) (hx : 0 ≤ x)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω) (hX : ∀ᵐ ω ∂μ, ∀ t, ω ∈ E t → (1 - ϱ) * X t ω + b ≤ X (t + 1) ω) (N : ℕ)
    (hN : x < b * JoinedLaw.wSum (1 - ϱ) N) (hsum : ¬ Summable fun t => f t ^ N) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-! ### 9. A gate that fails, with recovery that weakens (after Proposition 11.24) -/

/-- (definition) A level whose recovery depends on it, known only up to the line `x'`: it starts at most at `x₀`, is
never negative, and as long as it is at most `x'` a round recovers at least `r(y)` at level `y`, and at most the level
itself, and adds at most `b` when the gate is down (`D`) and at most `u` when it is up. -/
structure Weakens (r : ℝ → ℝ) (x' x₀ u b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : X 0 ≤ x₀
  nonneg : ∀ t, 0 ≤ X t
  step : ∀ t, X t ≤ x' → ∃ s y, r (X t) ≤ s ∧ s ≤ X t ∧ X (t + 1) = X t - s + y ∧ (t ∈ D → y ≤ b) ∧ (t ∉ D → y ≤ u)

/-- (definition) The level until it first passes `x'`, and `0` from then on. -/
noncomputable def cut (x' : ℝ) (X : ℕ → ℝ) (t : ℕ) : ℝ := open Classical in if ∀ s < t, X s ≤ x' then X t else 0

/-- (helper) So cut, the level is a stock of Proposition 11.24 with the share `ϱ`, and it passes `x'` if the level
does. -/
theorem cut_stock {r : ℝ → ℝ} {ϱ x' x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (hϱ : ϱ ≤ 1)
    (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y) (hϱx : 0 ≤ ϱ * x₀) (hb : 0 ≤ b) (hX : Weakens r x' x₀ (ϱ * x₀) b D X) :
    JoinedLaw.Stock ϱ x₀ b D (cut x' X) ∧ ∀ t, x' < X t → ∃ s, x' < cut x' X s := by
  sorry

/-- **Proposition 11.24(a) with a lower line (after Proposition 11.24).** Recovery weakens as the level rises, and
`r(y) ≥ ϱ y` is known only on `[0, x']`. If a round with the gate down adds at most `b ≤ ϱ x'`, and one with the gate
up at most `ϱ x₀`, the level never exceeds `x'`, in whatever rounds the gate is down. -/
theorem weakening_never {r : ℝ → ℝ} {ϱ x' x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1)
    (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y) (hx₀ : x₀ ≤ x') (hb0 : 0 ≤ b) (hb : b ≤ ϱ * x')
    (hX : Weakens r x' x₀ (ϱ * x₀) b D X) (t : ℕ) : X t ≤ x' := by
  sorry

/-- **Proposition 11.24(c) with a lower line (after Proposition 11.24).** With `r(y) ≥ ϱ y` known only on `[0, x']`,
and `N` and `G` taken for the line `x'`, the chance that the level ever exceeds `x'` is at most `∑ p t R t ^ (N − 1)`,
under the premises of (c) on the gate. -/
theorem weakening_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (G : ℕ∞) (p R : ℕ → ℝ)
    (hp : ∀ t, ∀ᵐ ω ∂μ, (μ⟦JoinedLaw.BeginsAt E G t|F t⟧) ω ≤ p t)
    (hR : ∀ t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ E s → (μ⟦JoinedLaw.Again E G s|F (s + 1)⟧) ω ≤ R t)
    {r : ℝ → ℝ} {ϱ x₀ b x' : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y)
    (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : JoinedLaw.ClearTime ϱ x₀ b x' N G) (X : ℕ → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, Weakens r x' x₀ (ϱ * x₀) b (JoinedLaw.downs E ω) fun t => X t ω) :
    μ {ω | ∃ t, x' < X t ω} ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) := by
  sorry

/-- **The same with kinds of episode (Proposition 11.24(c), last sentence, with a lower line).** -/
theorem weakening_kinds [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (kind : ℕ → Ω → ι)
    (hkind : ∀ t i, MeasurableSet[F (t + 1)] {ω | ω ∈ E t ∧ kind t ω = i}) (G : ℕ∞)
    (hstay : ∀ ω s j, ω ∈ E s → JoinedLaw.Near G s j → ω ∈ E j → (∀ k, s < k → k < j → ω ∉ E k) → kind j ω = kind s ω)
    (p R : ι → ℕ → ℝ)
    (hp : ∀ i t, ∀ᵐ ω ∂μ, (μ⟦{ω | ω ∈ JoinedLaw.BeginsAt E G t ∧ kind t ω = i}|F t⟧) ω ≤ p i t)
    (hR : ∀ i t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ E s ∧ kind s ω = i → (μ⟦JoinedLaw.Again E G s|F (s + 1)⟧) ω ≤ R i t)
    {r : ℝ → ℝ} {ϱ x₀ b x' : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y)
    (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : JoinedLaw.ClearTime ϱ x₀ b x' N G) (X : ℕ → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, Weakens r x' x₀ (ϱ * x₀) b (JoinedLaw.downs E ω) fun t => X t ω) :
    μ {ω | ∃ t, x' < X t ω} ≤ ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (N - 1)) := by
  sorry

/-- **The figures after Proposition 11.24.** With `r(y) = y (1 − y) / 5` the share up to the line `x'` is
`(1 − x') / 5`, which is `1/10` at `x' = 1/2`; and work of at most `1/25` a round keeps a level that starts at or
below `2/5` there. -/
theorem worked_weakening :
    (∀ x' : ℝ, ∀ y ∈ Set.Icc 0 x', (1 - x') / 5 * y ≤ y * (1 - y) / 5) ∧ ((1 : ℝ) - 1 / 2) / 5 = 1 / 10 ∧
      ∀ X s y : ℕ → ℝ, X 0 ≤ 2 / 5 → (∀ t, 0 ≤ X t) → (∀ t, X t * (1 - X t) / 5 ≤ s t ∧ s t ≤ X t) →
        (∀ t, y t ≤ 1 / 25) → (∀ t, X (t + 1) = X t - s t + y t) → ∀ t, X t ≤ 2 / 5 := by
  sorry

end Veil.StockRest
