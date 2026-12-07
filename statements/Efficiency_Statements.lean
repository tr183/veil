/-
veil: release 41, algorithmic efficiency and a bottleneck on compute (Addendum 1, item E). STATEMENTS, 7 December 2026.
Every proof here is `sorry`. The proof file `Veil/Efficiency.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Efficiency here is the factor `ρ > 1` by which the capability one unit of compute buys grows each round (the compute
needed for a fixed capability falls by `ρ`). Part A, outside the bottleneck: uncovered compute `c`, of capability `E₀`
per unit at round 0, reaches a capability `K` exactly in the rounds at or past the threshold `log(K/(c E₀))/log ρ` (the
form of `Veil.catch_up_iff`); dividing `c` by `r` moves that threshold by `log r/log ρ`, which is `D · log₂ r` when
`ρ = 2^(1/D)`, so each halving buys one halving time `D` (the first whole round past the threshold moves by that amount
rounded to a whole round); uncovered compute bounded below by a positive constant reaches every `K` in every round from
some round on; it never reaches `K` only if it tends to `0`; a ceiling on efficiency with `c_max E_max < K` never reaches
it; efficiency shared by the outsider and the insiders leaves the outsider's share where it was. Part B, every route: the
chance of a severe harm by the union of the bottleneck's routes and outside routes is at most the sum of their chances,
so at most `ε + ∑ h^out_t` when the bottleneck's routes have chance at most `ε` and round `t`'s outside routes at most
`h^out_t`; if from some round on every round's chance of passing without a harm, given none before, is at most `1 − δ`
with `δ > 0`, the chance of no harm tends to `0`, and it also tends to `0` whenever the chances of a harm in each round,
given none before, have an infinite sum. Part C, a class metered in compute: if potency per metered unit grows by `ρ`
while the other factors of the floor fall by `ζ`, with `ζρ < 1`, the floors of a constant work `W` stay within `L` for
every horizon exactly when `W ≤ L(1 − ζρ)/φ₀` (Proposition 8.1(c) with `ζρ` for its factor,
`Veil.Sustain.floor_total_le_iff`); with `ζρ ≥ 1`, no work above a positive level lasts
(Proposition 8.1(b), `Veil.no_work_floor_forever`); a reservation for `T` rounds at round 0's potency covers `T` rounds
of charge where `∑_{k<T} ρ^k ≥ T` fall due. Part D, worked: `2^9 < 1000 < 2^10`, so dividing uncovered compute by
`1,000` buys between `9` and `10` halving times.
-/
import Mathlib
import Veil.Generations
import Veil.Sustain

open scoped BigOperators
open Filter Topology

namespace Veil.Efficiency

noncomputable section

/-! ## A. Outside the bottleneck: uncovered compute that buys more capability every round -/

/-- **The crossing round (A1).** Uncovered compute `c > 0`, of capability `E₀ > 0` per unit at round `0`, buying the
factor `ρ > 1` more each round, has capability `c · E₀ · ρ^t` at round `t`. It reaches a capability `K > 0` exactly when
`t ≥ log(K/(c E₀)) / log ρ`. -/
theorem cross_iff (c E₀ K ρ : ℝ) (t : ℕ) (hc : 0 < c) (hE : 0 < E₀) (hK : 0 < K) (hρ : 1 < ρ) :
    K ≤ c * E₀ * ρ ^ t ↔ Real.log (K / (c * E₀)) / Real.log ρ ≤ t := by
  sorry

/-- **Each division of the uncovered compute buys the same time (A2).** Dividing `c` by `r > 0` moves the threshold
`log(K/(c E₀)) / log ρ` of A1 by `log r / log ρ` (the first whole round that reaches `K` moves by that amount rounded to
a whole round). -/
theorem cross_delay (c E₀ K ρ r : ℝ) (hc : 0 < c) (hE : 0 < E₀) (hK : 0 < K) (hr : 0 < r) :
    Real.log (K / (c / r * E₀)) / Real.log ρ =
      Real.log (K / (c * E₀)) / Real.log ρ + Real.log r / Real.log ρ := by
  sorry

/-- **In halving times (A3).** With `ρ = 2^(1/D)`, efficiency that halves the compute for a fixed capability every
`D > 0` rounds, the delay `log r / log ρ` of A2 is `D · log₂ r`. -/
theorem delay_in_halvings (D r : ℝ) (hD : 0 < D) :
    Real.log r / Real.log ((2 : ℝ) ^ (1 / D)) = D * Real.logb 2 r := by
  sorry

/-- **One halving buys one halving time (A3, `r = 2`).** -/
theorem halving_buys_one_period (D : ℝ) (hD : 0 < D) :
    Real.log 2 / Real.log ((2 : ℝ) ^ (1 / D)) = D := by
  sorry

/-- **Uncovered compute bounded below reaches every capability, for good (A4).** If the uncovered compute of every
round is at least a positive constant `c_min` and efficiency grows by the factor `ρ > 1` a round, then for every `K`
there is a round `t₀` from which every round has `c t · E₀ · ρ^t ≥ K`. -/
theorem persistent_cover_crosses (c : ℕ → ℝ) (cmin E₀ K ρ : ℝ) (hmin : 0 < cmin) (hc : ∀ t, cmin ≤ c t)
    (hE : 0 < E₀) (hρ : 1 < ρ) : ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → K ≤ c t * E₀ * ρ ^ t := by
  sorry

/-- **Never crossing needs uncovered compute that vanishes (A5).** If the uncovered compute is never negative and its
capability `c t · E₀ · ρ^t` stays below `K` in every round, with `E₀ > 0` and `ρ > 1`, then `c t < (K/E₀) ρ^(−t)` and
`c t` tends to `0`. -/
theorem never_cross_tendsto_zero (c : ℕ → ℝ) (E₀ K ρ : ℝ) (hc0 : ∀ t, 0 ≤ c t) (hE : 0 < E₀) (hρ : 1 < ρ)
    (hnever : ∀ t, c t * E₀ * ρ ^ t < K) :
    (∀ t, c t < K / E₀ * ρ⁻¹ ^ t) ∧ Tendsto c atTop (𝓝 0) := by
  sorry

/-- **A ceiling on efficiency (A6).** If the uncovered compute never exceeds `c_max`, the capability per unit never
exceeds `E_max`, both are never negative, and `c_max · E_max < K`, no round reaches `K`. -/
theorem ceiling_never_crosses (c E : ℕ → ℝ) (cmax Emax K : ℝ) (hc0 : ∀ t, 0 ≤ c t) (hc : ∀ t, c t ≤ cmax)
    (hE0 : ∀ t, 0 ≤ E t) (hE : ∀ t, E t ≤ Emax) (hK : cmax * Emax < K) : ∀ t, c t * E t < K := by
  sorry

/-- **Shared efficiency leaves the outsider's share unchanged (A7).** If the outsider's compute `c_out` and the
insiders' `c_in` buy the same capability `E > 0` per unit, the outsider's share of the capability is its share of the
compute, whatever `E` is. -/
theorem shared_efficiency_share (cout cin E : ℝ) (hE : 0 < E) :
    cout * E / (cout * E + cin * E) = cout / (cout + cin) := by
  sorry

/-! ## B. Every route -/

/-- **The bound over every route (B1).** The chance of a harm by the bottleneck's routes (the event `A`) or by an outside
route in some round (the events `B t`) is at most the chance of `A` plus the sum of the chances of the `B t`. -/
theorem all_routes_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A : Set Ω) (B : ℕ → Set Ω) :
    μ (A ∪ ⋃ t, B t) ≤ μ A + ∑' t, μ (B t) := by
  sorry

/-- **The bound over every route, with the bottleneck's allowance (B1′).** If the bottleneck's routes cause a harm with
chance at most `ε` (as Theorem 5.1 gives) and the outside routes of round `t` with chance at most `h^out_t` (unconditional
chances), the chance of a harm by any route is at most `ε + ∑ h^out_t`. -/
theorem all_routes_le_of {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A : Set Ω) (B : ℕ → Set Ω)
    (ε : ENNReal) (hout : ℕ → ENNReal) (hA : μ A ≤ ε) (hB : ∀ t, μ (B t) ≤ hout t) :
    μ (A ∪ ⋃ t, B t) ≤ ε + ∑' t, hout t := by
  sorry

/-- **A gap that does not close: the chance of no harm tends to `0` (B2).** Let `q t ∈ [0, 1]` be the chance that
round `t` passes without a severe harm, given none before, so that `∏_{t<T} q t` is the chance of none in the first `T`
rounds. If from round `t₀` on every `q t` is at most `1 − δ`, with `δ > 0`, that chance tends to `0`. -/
theorem survival_tendsto_zero (q : ℕ → ℝ) (δ : ℝ) (t₀ : ℕ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hδ : 0 < δ) (hqδ : ∀ t, t₀ ≤ t → q t ≤ 1 - δ) :
    Tendsto (fun T => ∏ t ∈ Finset.range T, q t) atTop (𝓝 0) := by
  sorry

/-- **Chances of harm whose sum is infinite: the chance of no harm tends to `0` (B3).** Let `p t ∈ [0, 1]` be the
chance of a severe harm in round `t`, given none before, so that `∏_{t<T} (1 − p t)` is the chance of none in the first
`T` rounds. If the `p t` have an infinite sum (they are not summable), that chance tends to `0`. -/
theorem survival_tendsto_zero_of_not_summable (p : ℕ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (hns : ¬ Summable p) :
    Tendsto (fun T => ∏ t ∈ Finset.range T, (1 - p t)) atTop (𝓝 0) := by
  sorry

/-! ## C. A class metered in compute -/

/-- **Proposition 8.1(c) with efficiency (C1).** If the floor per metered unit of compute is `φ₀ ρ^t ζ^t` (potency per
unit grown by `ρ ≥ 0` a round, the other factors fallen by `ζ ≥ 0`), with `ζρ < 1` and `L ≥ 0`, the floors of a
constant work `W` stay within `L` for every horizon exactly when `W ≤ L(1 − ζρ)/φ₀`. -/
theorem efficiency_floor_le_iff (φ₀ ζ ρ L W : ℝ) (hφ₀ : 0 < φ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ) (hζρ : ζ * ρ < 1)
    (hL : 0 ≤ L) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * ζ ^ t * W ≤ L) ↔ W ≤ L * (1 - ζ * ρ) / φ₀ := by
  sorry

/-- (helper) A floor `φ₀ (ζρ)^t` with `φ₀ > 0` and `ζρ ≥ 1` is never below `φ₀`, so it is not summable. -/
theorem floor_not_summable (φ₀ ζ ρ : ℝ) (hφ₀ : 0 < φ₀) (hζρ : 1 ≤ ζ * ρ) :
    ¬ Summable (fun t : ℕ => φ₀ * ρ ^ t * ζ ^ t) := by
  sorry

/-- **Proposition 8.1(b) with efficiency (C2).** If potency per metered unit grows by `ρ` and the other factors of the
floor fall by `ζ` with `ζρ ≥ 1`, then for any certified hazards `h t ≥ φ₀ ρ^t ζ^t · w t` and any work `w t ≥ W > 0`
in every round, the partial sums of the hazards exceed every `L`. -/
theorem efficiency_no_forever (φ₀ ζ ρ W L : ℝ) (w h : ℕ → ℝ) (hφ₀ : 0 < φ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ)
    (hζρ : 1 ≤ ζ * ρ) (hW0 : 0 < W) (hh : ∀ t, φ₀ * ρ ^ t * ζ ^ t * w t ≤ h t) (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- **A reservation at the first round's potency is short (C3).** If potency per unit grows by `ρ ≥ 1` a round, a
decision of `T` rounds reserved at round `0`'s potency reserves `T` rounds of charge, and `∑_{k<T} ρ^k ≥ T` fall due. -/
theorem reservation_short (ρ : ℝ) (T : ℕ) (hρ : 1 ≤ ρ) : (T : ℝ) ≤ ∑ k ∈ Finset.range T, ρ ^ k := by
  sorry

/-! ## D. Worked -/

/-- **Dividing uncovered compute by `1,000` (D1).** `2^9 < 1000 < 2^10`, so `9 < log₂ 1000 < 10`: by A2 and A3 the
division buys between `9` and `10` halving times. -/
theorem worked_thousand : (2 : ℝ) ^ 9 < 1000 ∧ (1000 : ℝ) < 2 ^ 10 ∧
    9 < Real.logb 2 1000 ∧ Real.logb 2 1000 < 10 := by
  sorry

end

end Veil.Efficiency
