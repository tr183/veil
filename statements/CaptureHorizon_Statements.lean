/-
veil: release 56, the capture charge, for all time and over a horizon (Proposition 10.24(a), (c), and (e)).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/CaptureHorizon.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ReleaseCharge

/-!
# Veil.CaptureHorizon: what a function that units wait to capture is charged

`σ f` is the round at which function `f` is captured, a stopping time of the filtration `F` (`⊤`: never); `H f` is a
severe harm, ever, through `f` once captured; `h f` bounds its chance given every history at the capture. `B t` are the
harmful entries of round `t`, `b t` their mean, `N₀` the harmful units at the start, `m` the captured level `m*`, and
`τ` the chance that a unit's seats end in a round.

1. Proposition 10.24(a): `capture_charge`, by `captured_harm_le`. Proposition 10.24(e):
   `capture_charge_over_horizon`, for functions captured in the first `T` rounds.
2. The bounds of Proposition 10.24(b) with their sums over the first `T` rounds: `patient_within_poisson` and
   `patient_within_le` for a coalition whose seats do not end (any dependence in the second); `within_le_sum` for bounds
   round by round, which are those of batches and of terms that end (`termsCharge`; the round's own bound is
   `Veil.RegimeIIB.capture_round_le_meanPresent`).
3. Proposition 10.24(c), and with it the last claim of (e): `capture_needs_margin` for the chance itself;
   `horizon_bounds_mono` for the bounds, which fall as the margin rises and as terms end faster, and rise with every
   rate of entry; `poissonTail_anti`, `poissonTail_mono`. `horizon_charge_finite`: finite at every bounded rate.
4. `worked_horizon_charge`: the figures after Proposition 10.24.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.CaptureHorizon

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The charge, for all time and over a horizon -/

/-- (helper) On an event `C` known at the capture, on which the function is captured, the harm has chance at most `h`
times that of `C`. -/
theorem captured_harm_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : Ω → WithTop ℕ)
    (hσ : IsStoppingTime F σ) (H : Set Ω) (hH : MeasurableSet H) (h : ℝ)
    (hharm : ∀ᵐ ω ∂μ, σ ω ≠ ⊤ → (μ⟦H|hσ.measurableSpace⟧) ω ≤ h) (C : Set Ω)
    (hC : MeasurableSet[hσ.measurableSpace] C) (hCσ : ∀ ω ∈ C, σ ω ≠ ⊤) :
    μ (H ∩ C) ≤ ENNReal.ofReal h * μ C := by
  sorry

/-- **The capture charge (Proposition 10.24(a)).** If function `f` is ever captured with chance at most `π f`, and
given every history at the capture causes a severe harm, ever after, with chance at most `h f`, the chance of a severe
harm through a captured function, ever, is at most `Σ π_f h_f`. -/
theorem capture_charge [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (hcap : ∀ f, ∀ ω ∈ H f, σ f ω ≠ ⊤) (h π : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f) (hπ0 : ∀ f ∈ S, 0 ≤ π f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ S, μ {ω | σ f ω < ⊤} ≤ ENNReal.ofReal (π f)) :
    μ (⋃ f ∈ S, H f) ≤ ENNReal.ofReal (∑ f ∈ S, π f * h f) := by
  sorry

/-- **The capture charge over a horizon (Proposition 10.24(e)).** If `πT f` bounds the chance that `f` is captured in
the first `T` rounds, the chance of a severe harm, ever, through a function captured in those rounds is at most `Σ πT_f
h_f`. -/
theorem capture_charge_over_horizon [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (h : ι → ℝ) (T : ℕ) (πT : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f) (hπ0 : ∀ f ∈ S, 0 ≤ πT f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ S, μ {ω | σ f ω < T} ≤ ENNReal.ofReal (πT f)) :
    μ (⋃ f ∈ S, H f ∩ {ω | σ f ω < T}) ≤ ENNReal.ofReal (∑ f ∈ S, πT f * h f) := by
  sorry

/-! ### 2. The bounds of (b) over a horizon -/

/-- **A patient coalition under any dependence, over a horizon (Proposition 10.24(b) and (e)).** With at most `b t`
harmful entries expected in round `t`, from `N₀ < m` units, the chance that `m` are present by the end of the first `T`
rounds is at most `Σ_{t<T} b_t / (m − N₀)`. -/
theorem patient_within_le [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (hB : ∀ t, Measurable (B t)) (b : ℕ → ℝ≥0)
    (hb : ∀ t, ∫⁻ ω, (B t ω : ℝ≥0∞) ∂μ ≤ b t) (N₀ m T : ℕ) (hN : N₀ < m) :
    μ {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} ≤ ENNReal.ofReal ((∑ t ∈ range T, (b t : ℝ)) / (m - N₀ : ℕ)) := by
  sorry

/-- (definition) The chance that a Poisson count of mean `r` is at least `k`. -/
noncomputable def poissonTail (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real (Set.Ici k)

/-- **The tail as a series.** It is `Σ_i e^{−r} r^{k+i} / (k+i)!`, the form that
`Veil.RegimeIIB.patient_capture_poisson` uses. -/
theorem poissonTail_eq_tsum (r : ℝ≥0) (k : ℕ) :
    poissonTail r k = ∑' i, Real.exp (-r) * r ^ (k + i) / (k + i).factorial := by
  sorry

/-- (helper) A count of mean zero never reaches `1`. -/
theorem poissonTail_zero (k : ℕ) (hk : 0 < k) : poissonTail 0 k = 0 := by
  sorry

/-- (helper) A tail is a chance. -/
theorem poissonTail_mem (r : ℝ≥0) (k : ℕ) : 0 ≤ poissonTail r k ∧ poissonTail r k ≤ 1 := by
  sorry

/-- (helper) The entries of the first `T + 1` rounds, independent and Poisson, add up to a Poisson count. -/
theorem sum_hasLaw [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : iIndepFun B μ)
    (hB : ∀ t, Measurable (B t)) (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (T : ℕ) :
    HasLaw (∑ t ∈ range (T + 1), B t) (poissonMeasure (∑ t ∈ range (T + 1), b t)) μ := by
  sorry

/-- **A patient coalition with independent Poisson entries, over a horizon (Proposition 10.24(b) and (e)).** From `N₀ <
m` units, the chance that `m` are present by the end of the first `T` rounds is `Pr(Poisson(Σ_{t<T} b_t) ≥ m − N₀)`. -/
theorem patient_within_poisson [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : iIndepFun B μ)
    (hB : ∀ t, Measurable (B t)) (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (N₀ m T : ℕ) (hN : N₀ < m) :
    μ.real {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} = poissonTail (∑ t ∈ range T, b t) (m - N₀) := by
  sorry

/-- **Round by round (Proposition 10.24(b) and (e)).** If the event `A t` of a capture in round `t` has chance at most
`c t`, a capture in the first `T` rounds has chance at most `Σ_{t<T} c_t`, whatever the dependence. For batches `c t`
is the bound on the chance of a batch; for terms that end it is the round's term of `termsCharge`. -/
theorem within_le_sum [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (c : ℕ → ℝ) (hc : ∀ t, μ.real (A t) ≤ c t) (T : ℕ) :
    μ.real {ω | ∃ t < T, ω ∈ A t} ≤ ∑ t ∈ range T, c t := by
  sorry

/-! ### 3. What a margin buys -/

/-- **A Poisson tail falls as its threshold rises (Proposition 10.24(c)).** -/
theorem poissonTail_anti (r : ℝ≥0) : Antitone (poissonTail r) := by
  sorry

/-- **A Poisson tail rises with its mean (Proposition 10.24(c)).** The larger count is the smaller one plus an
independent one. -/
theorem poissonTail_mono (k : ℕ) : Monotone fun r => poissonTail r k := by
  sorry

/-- (definition) The mean number present, `μ_0 = 0` and `μ_{t+1} = (1 − τ) μ_t + b_t` (Proposition 10.21(b)). -/
noncomputable def present (τ : ℝ≥0) (b : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | t + 1 => (1 - τ) * present τ b t + b t

/-- (definition) The first bound of Proposition 10.21(b) over the first `T` rounds: `Σ_{t<T} b_t Pr(Poisson(μ_{t+1}) ≥
m − 1)`. -/
noncomputable def termsCharge (τ : ℝ≥0) (b : ℕ → ℝ≥0) (m T : ℕ) : ℝ :=
  ∑ t ∈ range T, b t * poissonTail (present τ b (t + 1)) (m - 1)

/-- (helper) The mean number present rises with every rate of entry and falls as terms end faster. -/
theorem present_mono (τ τ' : ℝ≥0) (b b' : ℕ → ℝ≥0) (hτ : τ' ≤ τ) (hb : ∀ t, b t ≤ b' t) (t : ℕ) :
    present τ b t ≤ present τ' b' t := by
  sorry

/-- **What a margin buys over a horizon (Proposition 10.24(c) and (e)).** The Poisson tail, the bound under any
dependence, and the first bound for terms that end, each over the first `T` rounds, fall as the captured level `m`
rises, and rise with every rate of entry; the last falls as `τ` rises. -/
theorem horizon_bounds_mono (N₀ m m' T : ℕ) (hm : m ≤ m') (hN : N₀ < m) (τ τ' : ℝ≥0) (hτ : τ' ≤ τ)
    (b b' : ℕ → ℝ≥0) (hb : ∀ t, b t ≤ b' t) :
    poissonTail (∑ t ∈ range T, b t) (m' - N₀) ≤ poissonTail (∑ t ∈ range T, b' t) (m - N₀) ∧
      (∑ t ∈ range T, (b t : ℝ)) / (m' - N₀ : ℕ) ≤ (∑ t ∈ range T, (b' t : ℝ)) / (m - N₀ : ℕ) ∧
        termsCharge τ b m' T ≤ termsCharge τ' b' m T := by
  sorry

omit mΩ in
/-- **The chance itself falls as the margin rises (Proposition 10.24(c) and (e)).** Whatever the count, a capture at a
higher level in the first `T` rounds is one at a lower level too. -/
theorem capture_needs_margin (N : ℕ → Ω → ℕ) (m m' T : ℕ) (hm : m ≤ m') :
    {ω | ∃ t < T, m' ≤ N t ω} ⊆ {ω | ∃ t < T, m ≤ N t ω} := by
  sorry

/-- **Finite at every rate (Proposition 10.24(e)).** With at most `b̄` harmful entries expected in a round, the bound
over `T` rounds is at most `T b̄`, whatever the margin. Over all time a constant rate makes capture certain (part (d)).
-/
theorem horizon_charge_finite (τ : ℝ≥0) (b : ℕ → ℝ≥0) (m T : ℕ) (bbar : ℝ≥0) (hb : ∀ t, b t ≤ bbar) :
    termsCharge τ b m T ≤ T * bbar := by
  sorry

/-! ### 4. The figures -/

/-- (definition) A whole-number upper bound on `10 ^ 12 μ_t` at `τ = 1/100` and `b = 1/1000`. -/
def scaled : ℕ → ℕ
  | 0 => 0
  | t + 1 => 99 * scaled t / 100 + 1 + 10 ^ 9

/-- (helper) It is one, and it stays at or below `11 / 100` of `10 ^ 12`. -/
theorem present_le_scaled (t : ℕ) :
    (present (1 / 100) (fun _ => 1 / 1000) t : ℝ) ≤ scaled t / 10 ^ 12 ∧ scaled t ≤ 11 * 10 ^ 10 := by
  sorry

/-- (helper) Bounds on `e^{−r}` for `r` in `[0, 1]`. -/
theorem exp_neg_bounds (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    1 - r + r ^ 2 / 2 - r ^ 3 / 6 - 5 / 96 * r ^ 4 ≤ Real.exp (-r) ∧ Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 := by
  sorry

/-- (helper) The chance of at least one. -/
theorem tail_one_le (r : ℝ≥0) (hr : (r : ℝ) ≤ 1) :
    poissonTail r 1 ≤ r - (r : ℝ) ^ 2 / 2 + (r : ℝ) ^ 3 / 6 + 5 / 96 * (r : ℝ) ^ 4 := by
  sorry

/-- (helper) The chance of at least six, for small means. -/
theorem tail_six_le (r : ℝ≥0) (hr : (r : ℝ) ≤ 11 / 100) :
    poissonTail r 6 ≤ (1 - r + (r : ℝ) ^ 2 / 2) * (r : ℝ) ^ 6 / 720 * (700 / 689) := by
  sorry

/-- (definition) `scaled` with the two sums over the rounds, computed together. -/
def run : ℕ → ℕ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | t + 1 => match run t with
    | (M, a, c) =>
      let M' := 99 * M / 100 + 1 + 10 ^ 9
      (M', a + (96 * M' * 10 ^ 36 - 48 * M' ^ 2 * 10 ^ 24 + 16 * M' ^ 3 * 10 ^ 12 + 5 * M' ^ 4),
        c + (2 * 10 ^ 24 - 2 * M' * 10 ^ 12 + M' ^ 2) * M' ^ 6)

set_option maxRecDepth 20000 in
/-- (helper) The two sums over `1,000` rounds, by the kernel. -/
theorem run_value : (run 1000).2.1 ≤ 86 * 96 * 10 ^ 48 ∧
    (run 1000).2.2 * 700 * 10 ^ 7 ≤ 97 * (2 * 720 * 689) * 10 ^ 95 := by
  sorry

/-- (helper) What `run` computes. -/
theorem run_eq (t : ℕ) : run t = (scaled t,
    ∑ s ∈ range t, (96 * (scaled (s + 1) : ℤ) * 10 ^ 36 - 48 * (scaled (s + 1) : ℤ) ^ 2 * 10 ^ 24 +
      16 * (scaled (s + 1) : ℤ) ^ 3 * 10 ^ 12 + 5 * (scaled (s + 1) : ℤ) ^ 4),
    ∑ s ∈ range t, (2 * 10 ^ 24 - 2 * (scaled (s + 1) : ℤ) * 10 ^ 12 + (scaled (s + 1) : ℤ) ^ 2) *
      (scaled (s + 1) : ℤ) ^ 6) := by
  sorry

/-- (helper) The bounds of the example, by `run`. -/
theorem charge_le_run (T : ℕ) :
    termsCharge (1 / 100) (fun _ => 1 / 1000) 2 T ≤ 1 / 1000 * (1 / (96 * 10 ^ 48)) * ((run T).2.1 : ℝ) ∧
      termsCharge (1 / 100) (fun _ => 1 / 1000) 7 T ≤
        1 / 1000 * (700 / (2 * 720 * 689 * 10 ^ 96)) * ((run T).2.2 : ℝ) := by
  sorry

/-- **The figures after Proposition 10.24.** With terms that end at rate `1/100` and one harmful entry expected in
`1,000` rounds, the charge over the first `1,000` rounds is at most `0.086 h_f` at `m* = 2` and `9.7 × 10⁻¹⁰ h_f` at
`m* = 7`. -/
theorem worked_horizon_charge :
    termsCharge (1 / 100) (fun _ => 1 / 1000) 2 1000 ≤ 86 / 1000 ∧
      termsCharge (1 / 100) (fun _ => 1 / 1000) 7 1000 ≤ 97 / 10 ^ 11 := by
  sorry

end Veil.CaptureHorizon
