/-
veil: release 41, algorithmic efficiency and a bottleneck on compute (Addendum 1, item E). PROOFS, 7 December 2026.
The statements are those of statements/Efficiency_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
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
`1,000` buys between `9` and `10` halving times. Part E, potency that grows and use that grows (Proposition 8.8(d) of
the paper's version 4; release 51): if the floor per unit of work in round `t` is `χ₀ ρ^t ζ^t` and the work grows by `g`
a round from `W₀`, with `ζρg < 1`, the floors of the work `W₀ g^t` stay within `L` for every horizon exactly when
`W₀ ≤ L(1 − ζρg)/χ₀`; with `ζρg ≥ 1` no work of at least `W₀ g^t` with `W₀ > 0` lasts (Proposition 8.1(c) and (b) with
`ζρg` for the factor); with a round of a day and a year of `365.25` days, as in `Veil.GenerationsIIB`, use that doubles
each year asks the other factors to fall `65.1` times a year at a halving time of `8` months, and `33.6` and `1473.2`
times at `22` and `2` months.
-/
import Mathlib
import Veil.Generations
import Veil.Sustain
import Veil.GenerationsIIB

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
  have hb : 0 < Real.log ρ := Real.log_pos hρ
  have hcE : 0 < c * E₀ := mul_pos hc hE
  have hq : 0 < K / (c * E₀) := div_pos hK hcE
  have hp : 0 < ρ ^ t := pow_pos (by linarith) t
  rw [div_le_iff₀ hb, ← Real.log_pow, Real.log_le_log_iff hq hp, div_le_iff₀ hcE, mul_comm (ρ ^ t) (c * E₀)]

/-- **Each division of the uncovered compute buys the same time (A2).** Dividing `c` by `r > 0` moves the threshold
`log(K/(c E₀)) / log ρ` of A1 by `log r / log ρ` (the first whole round that reaches `K` moves by that amount rounded to
a whole round). -/
theorem cross_delay (c E₀ K ρ r : ℝ) (hc : 0 < c) (hE : 0 < E₀) (hK : 0 < K) (hr : 0 < r) :
    Real.log (K / (c / r * E₀)) / Real.log ρ =
      Real.log (K / (c * E₀)) / Real.log ρ + Real.log r / Real.log ρ := by
  rw [← add_div]
  congr 1
  have hc' : c ≠ 0 := hc.ne'
  have hE' : E₀ ≠ 0 := hE.ne'
  have hr' : r ≠ 0 := hr.ne'
  have e : K / (c / r * E₀) = K / (c * E₀) * r := by field_simp
  rw [e, Real.log_mul (div_pos hK (mul_pos hc hE)).ne' hr']

/-- **In halving times (A3).** With `ρ = 2^(1/D)`, efficiency that halves the compute for a fixed capability every
`D > 0` rounds, the delay `log r / log ρ` of A2 is `D · log₂ r`. -/
theorem delay_in_halvings (D r : ℝ) (hD : 0 < D) :
    Real.log r / Real.log ((2 : ℝ) ^ (1 / D)) = D * Real.logb 2 r := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hD' : D ≠ 0 := hD.ne'
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.logb]
  field_simp

/-- **One halving buys one halving time (A3, `r = 2`).** -/
theorem halving_buys_one_period (D : ℝ) (hD : 0 < D) :
    Real.log 2 / Real.log ((2 : ℝ) ^ (1 / D)) = D := by
  rw [delay_in_halvings D 2 hD, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Uncovered compute bounded below reaches every capability, for good (A4).** If the uncovered compute of every
round is at least a positive constant `c_min` and efficiency grows by the factor `ρ > 1` a round, then for every `K`
there is a round `t₀` from which every round has `c t · E₀ · ρ^t ≥ K`. -/
theorem persistent_cover_crosses (c : ℕ → ℝ) (cmin E₀ K ρ : ℝ) (hmin : 0 < cmin) (hc : ∀ t, cmin ≤ c t)
    (hE : 0 < E₀) (hρ : 1 < ρ) : ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → K ≤ c t * E₀ * ρ ^ t := by
  have hcE : 0 < cmin * E₀ := mul_pos hmin hE
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / (cmin * E₀)) hρ
  refine ⟨n, fun t ht => ?_⟩
  have hpow : ρ ^ n ≤ ρ ^ t := pow_le_pow_right₀ hρ.le ht
  have h1 : K < cmin * E₀ * ρ ^ t := by
    calc K < ρ ^ n * (cmin * E₀) := (div_lt_iff₀ hcE).mp hn
      _ ≤ ρ ^ t * (cmin * E₀) := mul_le_mul_of_nonneg_right hpow hcE.le
      _ = cmin * E₀ * ρ ^ t := by ring
  have h2 : cmin * E₀ * ρ ^ t ≤ c t * E₀ * ρ ^ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc t) hE.le) (pow_nonneg (by linarith) t)
  linarith

/-- **Never crossing needs uncovered compute that vanishes (A5).** If the uncovered compute is never negative and its
capability `c t · E₀ · ρ^t` stays below `K` in every round, with `E₀ > 0` and `ρ > 1`, then `c t < (K/E₀) ρ^(−t)` and
`c t` tends to `0`. -/
theorem never_cross_tendsto_zero (c : ℕ → ℝ) (E₀ K ρ : ℝ) (hc0 : ∀ t, 0 ≤ c t) (hE : 0 < E₀) (hρ : 1 < ρ)
    (hnever : ∀ t, c t * E₀ * ρ ^ t < K) :
    (∀ t, c t < K / E₀ * ρ⁻¹ ^ t) ∧ Tendsto c atTop (𝓝 0) := by
  have hρ0 : 0 < ρ := by linarith
  have hbound : ∀ t, c t < K / E₀ * ρ⁻¹ ^ t := by
    intro t
    have hp : 0 < E₀ * ρ ^ t := mul_pos hE (pow_pos hρ0 t)
    have e : K / E₀ * ρ⁻¹ ^ t = K / (E₀ * ρ ^ t) := by
      rw [inv_pow]
      field_simp
    rw [e, lt_div_iff₀ hp]
    calc c t * (E₀ * ρ ^ t) = c t * E₀ * ρ ^ t := by ring
      _ < K := hnever t
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun t : ℕ => K / E₀ * ρ⁻¹ ^ t) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ0.le)
      (inv_lt_one_of_one_lt₀ hρ)).const_mul (K / E₀)
    simpa using h
  exact squeeze_zero hc0 (fun t => (hbound t).le) hlim

/-- **A ceiling on efficiency (A6).** If the uncovered compute never exceeds `c_max`, the capability per unit never
exceeds `E_max`, both are never negative, and `c_max · E_max < K`, no round reaches `K`. -/
theorem ceiling_never_crosses (c E : ℕ → ℝ) (cmax Emax K : ℝ) (hc0 : ∀ t, 0 ≤ c t) (hc : ∀ t, c t ≤ cmax)
    (hE0 : ∀ t, 0 ≤ E t) (hE : ∀ t, E t ≤ Emax) (hK : cmax * Emax < K) : ∀ t, c t * E t < K := by
  intro t
  have hcm : 0 ≤ cmax := (hc0 t).trans (hc t)
  calc c t * E t ≤ cmax * Emax := mul_le_mul (hc t) (hE t) (hE0 t) hcm
    _ < K := hK

/-- **Shared efficiency leaves the outsider's share unchanged (A7).** If the outsider's compute `c_out` and the
insiders' `c_in` buy the same capability `E > 0` per unit, the outsider's share of the capability is its share of the
compute, whatever `E` is. -/
theorem shared_efficiency_share (cout cin E : ℝ) (hE : 0 < E) :
    cout * E / (cout * E + cin * E) = cout / (cout + cin) := by
  rw [← add_mul, mul_div_mul_right _ _ hE.ne']

/-! ## B. Every route -/

/-- **The bound over every route (B1).** The chance of a harm by the bottleneck's routes (the event `A`) or by an outside
route in some round (the events `B t`) is at most the chance of `A` plus the sum of the chances of the `B t`. -/
theorem all_routes_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A : Set Ω) (B : ℕ → Set Ω) :
    μ (A ∪ ⋃ t, B t) ≤ μ A + ∑' t, μ (B t) := by
  exact (MeasureTheory.measure_union_le A _).trans (add_le_add le_rfl (MeasureTheory.measure_iUnion_le B))

/-- **The bound over every route, with the bottleneck's allowance (B1′).** If the bottleneck's routes cause a harm with
chance at most `ε` (as Theorem 5.1 gives) and the outside routes of round `t` with chance at most `h^out_t` (unconditional
chances), the chance of a harm by any route is at most `ε + ∑ h^out_t`. -/
theorem all_routes_le_of {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A : Set Ω) (B : ℕ → Set Ω)
    (ε : ENNReal) (hout : ℕ → ENNReal) (hA : μ A ≤ ε) (hB : ∀ t, μ (B t) ≤ hout t) :
    μ (A ∪ ⋃ t, B t) ≤ ε + ∑' t, hout t := by
  exact (all_routes_le μ A B).trans (add_le_add hA (tsum_le_tsum (f := fun t => μ (B t)) (g := hout) hB))

/-- **A gap that does not close: the chance of no harm tends to `0` (B2).** Let `q t ∈ [0, 1]` be the chance that
round `t` passes without a severe harm, given none before, so that `∏_{t<T} q t` is the chance of none in the first `T`
rounds. If from round `t₀` on every `q t` is at most `1 − δ`, with `δ > 0`, that chance tends to `0`. -/
theorem survival_tendsto_zero (q : ℕ → ℝ) (δ : ℝ) (t₀ : ℕ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1)
    (hδ : 0 < δ) (hqδ : ∀ t, t₀ ≤ t → q t ≤ 1 - δ) :
    Tendsto (fun T => ∏ t ∈ Finset.range T, q t) atTop (𝓝 0) := by
  have h1 : 0 ≤ 1 - δ := (hq0 t₀).trans (hqδ t₀ le_rfl)
  have h2 : 1 - δ < 1 := by linarith
  have key : ∀ T, 0 ≤ ∏ t ∈ Finset.range T, q t ∧ ∏ t ∈ Finset.range T, q t ≤ (1 - δ) ^ (T - t₀) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      obtain ⟨ih0, ih1⟩ := ih
      rw [Finset.prod_range_succ]
      refine ⟨mul_nonneg ih0 (hq0 T), ?_⟩
      by_cases hT : t₀ ≤ T
      · have e : T + 1 - t₀ = (T - t₀) + 1 := by omega
        rw [e, pow_succ]
        exact mul_le_mul ih1 (hqδ T hT) (hq0 T) (pow_nonneg h1 _)
      · have e1 : T + 1 - t₀ = 0 := by omega
        have e2 : T - t₀ = 0 := by omega
        rw [e1, pow_zero]
        rw [e2, pow_zero] at ih1
        calc (∏ t ∈ Finset.range T, q t) * q T ≤ 1 * 1 := mul_le_mul ih1 (hq1 T) (hq0 T) zero_le_one
          _ = 1 := one_mul 1
  have hlim : Tendsto (fun T : ℕ => (1 - δ) ^ (T - t₀)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2).comp (tendsto_sub_atTop_nat t₀)
  exact squeeze_zero (fun T => (key T).1) (fun T => (key T).2) hlim

/-- **Chances of harm whose sum is infinite: the chance of no harm tends to `0` (B3).** Let `p t ∈ [0, 1]` be the
chance of a severe harm in round `t`, given none before, so that `∏_{t<T} (1 − p t)` is the chance of none in the first
`T` rounds. If the `p t` have an infinite sum (they are not summable), that chance tends to `0`. -/
theorem survival_tendsto_zero_of_not_summable (p : ℕ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (hns : ¬ Summable p) :
    Tendsto (fun T => ∏ t ∈ Finset.range T, (1 - p t)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun T => ∑ t ∈ Finset.range T, p t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hp0).mp hns
  have hexp : Tendsto (fun T => Real.exp (-(∑ t ∈ Finset.range T, p t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  have hle : ∀ T, ∏ t ∈ Finset.range T, (1 - p t) ≤ Real.exp (-(∑ t ∈ Finset.range T, p t)) := by
    intro T
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro t _
      linarith [hp1 t]
    · intro t _
      have := Real.add_one_le_exp (-p t)
      linarith
  have hnn : ∀ T, 0 ≤ ∏ t ∈ Finset.range T, (1 - p t) :=
    fun T => Finset.prod_nonneg (fun t _ => by linarith [hp1 t])
  exact squeeze_zero hnn hle hexp

/-! ## C. A class metered in compute -/

/-- **Proposition 8.1(c) with efficiency (C1).** If the floor per metered unit of compute is `φ₀ ρ^t ζ^t` (potency per
unit grown by `ρ ≥ 0` a round, the other factors fallen by `ζ ≥ 0`), with `ζρ < 1` and `L ≥ 0`, the floors of a
constant work `W` stay within `L` for every horizon exactly when `W ≤ L(1 − ζρ)/φ₀`. -/
theorem efficiency_floor_le_iff (φ₀ ζ ρ L W : ℝ) (hφ₀ : 0 < φ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ) (hζρ : ζ * ρ < 1)
    (hL : 0 ≤ L) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * ζ ^ t * W ≤ L) ↔ W ≤ L * (1 - ζ * ρ) / φ₀ := by
  have e : ∀ t : ℕ, φ₀ * ρ ^ t * ζ ^ t * W = φ₀ * (ζ * ρ) ^ t * W := fun t => by rw [mul_pow]; ring
  simp only [e]
  exact Veil.Sustain.floor_total_le_iff φ₀ (ζ * ρ) L W hφ₀ (mul_nonneg hζ hρ) hζρ hL

/-- (helper) A floor `φ₀ (ζρ)^t` with `φ₀ > 0` and `ζρ ≥ 1` is never below `φ₀`, so it is not summable. -/
theorem floor_not_summable (φ₀ ζ ρ : ℝ) (hφ₀ : 0 < φ₀) (hζρ : 1 ≤ ζ * ρ) :
    ¬ Summable (fun t : ℕ => φ₀ * ρ ^ t * ζ ^ t) := by
  intro hs
  obtain ⟨t, ht⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hφ₀)).exists
  have h1 : 1 ≤ (ζ * ρ) ^ t := one_le_pow₀ hζρ
  have e : φ₀ * ρ ^ t * ζ ^ t = φ₀ * (ζ * ρ) ^ t := by rw [mul_pow]; ring
  rw [e] at ht
  nlinarith

/-- **Proposition 8.1(b) with efficiency (C2).** If potency per metered unit grows by `ρ` and the other factors of the
floor fall by `ζ` with `ζρ ≥ 1`, then for any certified hazards `h t ≥ φ₀ ρ^t ζ^t · w t` and any work `w t ≥ W > 0`
in every round, the partial sums of the hazards exceed every `L`. -/
theorem efficiency_no_forever (φ₀ ζ ρ W L : ℝ) (w h : ℕ → ℝ) (hφ₀ : 0 < φ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ)
    (hζρ : 1 ≤ ζ * ρ) (hW0 : 0 < W) (hh : ∀ t, φ₀ * ρ ^ t * ζ ^ t * w t ≤ h t) (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  exact Veil.no_work_floor_forever (fun t => φ₀ * ρ ^ t * ζ ^ t) w h W L
    (fun t => mul_nonneg (mul_nonneg hφ₀.le (pow_nonneg hρ t)) (pow_nonneg hζ t))
    (floor_not_summable φ₀ ζ ρ hφ₀ hζρ) hW0 hh hW

/-- **A reservation at the first round's potency is short (C3).** If potency per unit grows by `ρ ≥ 1` a round, a
decision of `T` rounds reserved at round `0`'s potency reserves `T` rounds of charge, and `∑_{k<T} ρ^k ≥ T` fall due. -/
theorem reservation_short (ρ : ℝ) (T : ℕ) (hρ : 1 ≤ ρ) : (T : ℝ) ≤ ∑ k ∈ Finset.range T, ρ ^ k := by
  have h := Finset.card_nsmul_le_sum (Finset.range T) (fun k => ρ ^ k) 1 (fun k _ => one_le_pow₀ hρ)
  simpa using h

/-! ## D. Worked -/

/-- **Dividing uncovered compute by `1,000` (D1).** `2^9 < 1000 < 2^10`, so `9 < log₂ 1000 < 10`: by A2 and A3 the
division buys between `9` and `10` halving times. -/
theorem worked_thousand : (2 : ℝ) ^ 9 < 1000 ∧ (1000 : ℝ) < 2 ^ 10 ∧
    9 < Real.logb 2 1000 ∧ Real.logb 2 1000 < 10 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num

/-! ## E. Potency that grows and use that grows (Proposition 8.8(d)) -/

/-- **Proposition 8.8(d)(i), potency and use that grow (E1).** If the floor per unit of work in round `t` is
`χ₀ ρ^t ζ^t` (potency per unit grown by `ρ ≥ 0` a round, the other factors fallen by `ζ ≥ 0`) and the work grows by
`g ≥ 0` a round from `W₀`, with `ζρg < 1` and `L ≥ 0`, the floors of the work `W₀ g^t` stay within `L` for every horizon
exactly when `W₀ ≤ L(1 − ζρg)/χ₀` (Proposition 8.1(c) with `ζρg` for its factor, `Veil.Sustain.floor_total_le_iff`). -/
theorem growing_use_floor_le_iff (χ₀ ζ ρ g L W₀ : ℝ) (hχ₀ : 0 < χ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ) (hg : 0 ≤ g)
    (hζρg : ζ * ρ * g < 1) (hL : 0 ≤ L) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, χ₀ * ρ ^ t * ζ ^ t * (W₀ * g ^ t) ≤ L) ↔
      W₀ ≤ L * (1 - ζ * ρ * g) / χ₀ := by
  have e : ∀ t : ℕ, χ₀ * ρ ^ t * ζ ^ t * (W₀ * g ^ t) = χ₀ * (ζ * ρ * g) ^ t * W₀ := fun t => by
    rw [mul_pow, mul_pow]; ring
  simp only [e]
  exact Veil.Sustain.floor_total_le_iff χ₀ (ζ * ρ * g) L W₀ hχ₀ (mul_nonneg (mul_nonneg hζ hρ) hg) hζρg hL

/-- **Proposition 8.8(d)(ii), potency and use that grow (E2).** If the floor per unit of work in round `t` is
`χ₀ ρ^t ζ^t` with `ζ, ρ ≥ 0` and `ζρg ≥ 1`, no policy keeps the work of every round at least `W₀ g^t` with `W₀ > 0`:
for any certified hazards `h t ≥ χ₀ ρ^t ζ^t · w t` and any work `w t ≥ W₀ g^t` in every round, the partial sums of the
hazards exceed every `L` (Proposition 8.1(b) with `ζρg` for its factor, `Veil.no_work_floor_forever`). -/
theorem growing_use_no_forever (χ₀ ζ ρ g W₀ L : ℝ) (w h : ℕ → ℝ) (hχ₀ : 0 < χ₀) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ)
    (hζρg : 1 ≤ ζ * ρ * g) (hW0 : 0 < W₀) (hh : ∀ t, χ₀ * ρ ^ t * ζ ^ t * w t ≤ h t) (hW : ∀ t, W₀ * g ^ t ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  have hx : 0 ≤ ζ * ρ * g := by linarith
  have hns : ¬ Summable (fun t : ℕ => χ₀ * (ζ * ρ * g) ^ t) := by
    intro hs
    obtain ⟨t, ht⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hχ₀)).exists
    have h1 : 1 ≤ (ζ * ρ * g) ^ t := one_le_pow₀ hζρg
    nlinarith
  refine Veil.no_work_floor_forever (fun t => χ₀ * (ζ * ρ * g) ^ t) (fun _ => W₀) h W₀ L
    (fun t => mul_nonneg hχ₀.le (pow_nonneg hx t)) hns hW0 (fun t => ?_) (fun _ => le_rfl)
  have hc : 0 ≤ χ₀ * ρ ^ t * ζ ^ t := mul_nonneg (mul_nonneg hχ₀.le (pow_nonneg hρ t)) (pow_nonneg hζ t)
  calc χ₀ * (ζ * ρ * g) ^ t * W₀ = χ₀ * ρ ^ t * ζ ^ t * (W₀ * g ^ t) := by rw [mul_pow, mul_pow]; ring
    _ ≤ χ₀ * ρ ^ t * ζ ^ t * w t := mul_le_mul_of_nonneg_left (hW t) hc
    _ ≤ h t := hh t

/-- **Proposition 8.8(d)(iii), potency and use that grow, the yearly factors (E3).** With a round of a day and a year of
`365.25` days, as in `Veil.GenerationsIIB.worked_efficiency_year`: use that doubles each year grows by `2^(4/1461)` a
day; at constant potency and use the floor must fall `11.51`-fold a year; with potency per unit of compute growing
`2.83` times a year (halving every `8` months) and use doubling each year, the other factors must fall `65.1` times a
year, and at `22` and `2` months `33.6` and `1473.2` times, twice the `16.8` and `736.6` of constant use (each to the
digits shown). -/
theorem worked_growing_use_year :
    ((2 : ℝ) ^ ((4 : ℝ) / 1461)) ^ ((1461 : ℝ) / 4) = 2 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) - 1151 / 100| ≤ 1 / 200 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * GenerationsIIB.rhoDay 8 ^ ((1461 : ℝ) / 4) * 2 - 651 / 10| ≤ 1 / 20 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * GenerationsIIB.rhoDay 22 ^ ((1461 : ℝ) / 4) * 2 - 336 / 10| ≤ 1 / 20 ∧
      |(150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) * GenerationsIIB.rhoDay 2 ^ ((1461 : ℝ) / 4) * 2 - 14732 / 10|
        ≤ 1 / 20 := by
  refine ⟨?_, GenerationsIIB.worked_efficiency_year.1, ?_⟩
  · rw [← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨y1, y2⟩ := GenerationsIIB.year_factor_bounds
  have h8 : GenerationsIIB.rhoDay 8 ^ ((1461 : ℝ) / 4) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / (2 : ℕ)) := by
    rw [GenerationsIIB.rhoDay_year 8 (by norm_num), ← GenerationsIIB.two_rpow_div]; norm_num
  have h22 : GenerationsIIB.rhoDay 22 ^ ((1461 : ℝ) / 4) = ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (11 : ℕ)) := by
    rw [GenerationsIIB.rhoDay_year 22 (by norm_num), ← GenerationsIIB.two_rpow_div]; norm_num
  have h2 : GenerationsIIB.rhoDay 2 ^ ((1461 : ℝ) / 4) = 64 := by
    rw [GenerationsIIB.rhoDay_year 2 (by norm_num), show (12 : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  obtain ⟨s1, s2⟩ := GenerationsIIB.root_bracket ((2 : ℝ) ^ (3 : ℕ)) (282842 / 100000) (282843 / 100000) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t1, t2⟩ := GenerationsIIB.root_bracket ((2 : ℝ) ^ (6 : ℕ)) (145947 / 100000) (145949 / 100000) 11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h8, h22, h2]
  generalize (150 / 149 : ℝ) ^ ((1461 : ℝ) / 4) = Y at y1 y2 ⊢
  generalize ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / (2 : ℕ)) = s at s1 s2 ⊢
  generalize ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (11 : ℕ)) = u at t1 t2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

end

end Veil.Efficiency
