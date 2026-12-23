/-
veil: release 56, the capture charge, for all time and over a horizon (Proposition 10.24(a), (c), and (e)).
PROOFS, 23 December 2026.
The statements are those of statements/CaptureHorizon_Statements.lean, word for word. Helper lemmas carry docstrings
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
  have h1 := ReleaseCharge.event_le_charge (μ := μ) hσ.measurableSpace_le H C hH hC (fun _ => h) (by
    filter_upwards [hharm] with ω h2 h3
    exact h2 (hCσ ω h3))
  refine h1.trans (le_of_eq ?_)
  have h2 : ∀ ω, ENNReal.ofReal (C.indicator (fun _ => h) ω) = C.indicator (fun _ => ENNReal.ofReal h) ω := fun ω => by
    by_cases h3 : ω ∈ C <;> simp [h3]
  simp only [h2]
  rw [lintegral_indicator (hσ.measurableSpace_le _ hC), setLIntegral_const]

/-- **The capture charge (Proposition 10.24(a)).** If function `f` is ever captured with chance at most `π f`, and
given every history at the capture causes a severe harm, ever after, with chance at most `h f`, the chance of a severe
harm through a captured function, ever, is at most `Σ π_f h_f`. -/
theorem capture_charge [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (hcap : ∀ f, ∀ ω ∈ H f, σ f ω ≠ ⊤) (h π : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f) (hπ0 : ∀ f ∈ S, 0 ≤ π f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ S, μ {ω | σ f ω < ⊤} ≤ ENNReal.ofReal (π f)) :
    μ (⋃ f ∈ S, H f) ≤ ENNReal.ofReal (∑ f ∈ S, π f * h f) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun f hf => mul_nonneg (hπ0 f hf) (h0 f hf)]
  refine (measure_biUnion_finset_le S H).trans (sum_le_sum fun f hf => ?_)
  have h1 : MeasurableSet[(hσ f).measurableSpace] {ω | σ f ω < ⊤} :=
    measurableSet_lt (hσ f).measurable measurable_const
  have h2 := captured_harm_le F (σ f) (hσ f) (H f) (hH f) (h f) (hharm f) _ h1 fun _ h => ne_top_of_lt h
  rw [Set.inter_eq_left.2 fun ω hω => lt_top_iff_ne_top.2 (hcap f ω hω)] at h2
  calc μ (H f) ≤ ENNReal.ofReal (h f) * μ {ω | σ f ω < ⊤} := h2
    _ ≤ ENNReal.ofReal (h f) * ENNReal.ofReal (π f) := mul_le_mul_right (hπ f hf) _
    _ = ENNReal.ofReal (π f * h f) := by rw [mul_comm, ENNReal.ofReal_mul (hπ0 f hf)]

/-- **The capture charge over a horizon (Proposition 10.24(e)).** If `πT f` bounds the chance that `f` is captured in
the first `T` rounds, the chance of a severe harm, ever, through a function captured in those rounds is at most `Σ πT_f
h_f`. -/
theorem capture_charge_over_horizon [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (h : ι → ℝ) (T : ℕ) (πT : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f) (hπ0 : ∀ f ∈ S, 0 ≤ πT f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (hπ : ∀ f ∈ S, μ {ω | σ f ω < T} ≤ ENNReal.ofReal (πT f)) :
    μ (⋃ f ∈ S, H f ∩ {ω | σ f ω < T}) ≤ ENNReal.ofReal (∑ f ∈ S, πT f * h f) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun f hf => mul_nonneg (hπ0 f hf) (h0 f hf)]
  refine (measure_biUnion_finset_le S _).trans (sum_le_sum fun f hf => ?_)
  have h1 : MeasurableSet[(hσ f).measurableSpace] {ω | σ f ω < T} := (hσ f).measurableSet_lt' T
  have h2 := captured_harm_le F (σ f) (hσ f) (H f) (hH f) (h f) (hharm f) _ h1 fun ω hω => ne_top_of_lt hω
  calc μ (H f ∩ {ω | σ f ω < T}) ≤ ENNReal.ofReal (h f) * μ {ω | σ f ω < T} := h2
    _ ≤ ENNReal.ofReal (h f) * ENNReal.ofReal (πT f) := mul_le_mul_right (hπ f hf) _
    _ = ENNReal.ofReal (πT f * h f) := by rw [mul_comm, ENNReal.ofReal_mul (hπ0 f hf)]

/-! ### 2. The bounds of (b) over a horizon -/

/-- **A patient coalition under any dependence, over a horizon (Proposition 10.24(b) and (e)).** With at most `b t`
harmful entries expected in round `t`, from `N₀ < m` units, the chance that `m` are present by the end of the first `T`
rounds is at most `Σ_{t<T} b_t / (m − N₀)`. -/
theorem patient_within_le [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (hB : ∀ t, Measurable (B t)) (b : ℕ → ℝ≥0)
    (hb : ∀ t, ∫⁻ ω, (B t ω : ℝ≥0∞) ∂μ ≤ b t) (N₀ m T : ℕ) (hN : N₀ < m) :
    μ {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} ≤ ENNReal.ofReal ((∑ t ∈ range T, (b t : ℝ)) / (m - N₀ : ℕ)) := by
  have hk : 0 < m - N₀ := Nat.sub_pos_of_lt hN
  have h1 : {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} ⊆
      {ω | ((m - N₀ : ℕ) : ℝ≥0∞) ≤ ∑ s ∈ range T, (B s ω : ℝ≥0∞)} := by
    rintro ω ⟨t, ht, h2⟩
    have h3 : ∑ s ∈ range t, B s ω ≤ ∑ s ∈ range T, B s ω := sum_le_sum_of_subset (range_subset_range.2 ht)
    show ((m - N₀ : ℕ) : ℝ≥0∞) ≤ _
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 (by omega)
  refine (measure_mono h1).trans ?_
  have h4 : Measurable fun ω => ∑ s ∈ range T, (B s ω : ℝ≥0∞) :=
    Finset.measurable_sum _ fun s _ => (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp (hB s)
  have h5 := meas_ge_le_lintegral_div (μ := μ) h4.aemeasurable (ε := ((m - N₀ : ℕ) : ℝ≥0∞))
    (Nat.cast_ne_zero.2 hk.ne') (ENNReal.natCast_ne_top _)
  refine h5.trans ?_
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hk), ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ?_ _
  have h6 : ∫⁻ ω, ∑ s ∈ range T, (B s ω : ℝ≥0∞) ∂μ = ∑ s ∈ range T, ∫⁻ ω, (B s ω : ℝ≥0∞) ∂μ :=
    lintegral_finsetSum _ fun s _ => (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp (hB s)
  rw [h6, ENNReal.ofReal_sum_of_nonneg fun t _ => NNReal.coe_nonneg (b t)]
  refine sum_le_sum fun t _ => (hb t).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_coe_nnreal]

/-- (definition) The chance that a Poisson count of mean `r` is at least `k`. -/
noncomputable def poissonTail (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real (Set.Ici k)

/-- **The tail as a series.** It is `Σ_i e^{−r} r^{k+i} / (k+i)!`, the form that
`Veil.RegimeIIB.patient_capture_poisson` uses. -/
theorem poissonTail_eq_tsum (r : ℝ≥0) (k : ℕ) :
    poissonTail r k = ∑' i, Real.exp (-r) * r ^ (k + i) / (k + i).factorial := by
  have h1 : Set.Ici k = ⋃ i, {k + i} := by
    ext n
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨n - k, by omega⟩, fun ⟨i, hi⟩ => by omega⟩
  have hd : Pairwise (Function.onFun Disjoint fun i : ℕ => ({k + i} : Set ℕ)) := fun i j hij =>
    Set.disjoint_singleton.2 (by omega)
  rw [poissonTail, h1, measureReal_def, measure_iUnion hd fun i => measurableSet_singleton _,
    ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
  exact tsum_congr fun i => poissonMeasure_real_singleton r (k + i)

/-- (helper) A count of mean zero never reaches `1`. -/
theorem poissonTail_zero (k : ℕ) (hk : 0 < k) : poissonTail 0 k = 0 := by
  rw [poissonTail_eq_tsum]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [NNReal.coe_zero, zero_pow (by omega)]; simp

/-- (helper) A tail is a chance. -/
theorem poissonTail_mem (r : ℝ≥0) (k : ℕ) : 0 ≤ poissonTail r k ∧ poissonTail r k ≤ 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- (helper) The entries of the first `T + 1` rounds, independent and Poisson, add up to a Poisson count. -/
theorem sum_hasLaw [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : iIndepFun B μ)
    (hB : ∀ t, Measurable (B t)) (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (T : ℕ) :
    HasLaw (∑ t ∈ range (T + 1), B t) (poissonMeasure (∑ t ∈ range (T + 1), b t)) μ := by
  induction T with
  | zero => simpa using hlaw 0
  | succ T ih =>
    rw [sum_range_succ B (T + 1), sum_range_succ b (T + 1)]
    exact (hind.indepFun_sum_range_succ hB (T + 1)).hasLaw_add_poissonMeasure ih (hlaw (T + 1))

/-- **A patient coalition with independent Poisson entries, over a horizon (Proposition 10.24(b) and (e)).** From `N₀ <
m` units, the chance that `m` are present by the end of the first `T` rounds is `Pr(Poisson(Σ_{t<T} b_t) ≥ m − N₀)`. -/
theorem patient_within_poisson [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : iIndepFun B μ)
    (hB : ∀ t, Measurable (B t)) (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (N₀ m T : ℕ) (hN : N₀ < m) :
    μ.real {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} = poissonTail (∑ t ∈ range T, b t) (m - N₀) := by
  have h1 : {ω | ∃ t ≤ T, m ≤ N₀ + ∑ s ∈ range t, B s ω} = {ω | m - N₀ ≤ ∑ s ∈ range T, B s ω} := by
    ext ω
    constructor
    · rintro ⟨t, ht, h2⟩
      have h3 : ∑ s ∈ range t, B s ω ≤ ∑ s ∈ range T, B s ω := sum_le_sum_of_subset (range_subset_range.2 ht)
      show m - N₀ ≤ _
      omega
    · intro h2
      have h3 : m - N₀ ≤ ∑ s ∈ range T, B s ω := h2
      exact ⟨T, le_rfl, by omega⟩
  rw [h1]
  cases T with
  | zero =>
    have h2 : {ω : Ω | m - N₀ ≤ ∑ s ∈ range 0, B s ω} = ∅ := by
      ext ω; simp; omega
    rw [h2, measureReal_empty, sum_range_zero, poissonTail_zero _ (Nat.sub_pos_of_lt hN)]
  | succ T =>
    have h2 := sum_hasLaw B b hind hB hlaw T
    rw [poissonTail, ← h2.map_eq, map_measureReal_apply_of_aemeasurable h2.aemeasurable measurableSet_Ici]
    congr 1
    ext ω
    simp

/-- **Round by round (Proposition 10.24(b) and (e)).** If the event `A t` of a capture in round `t` has chance at most
`c t`, a capture in the first `T` rounds has chance at most `Σ_{t<T} c_t`, whatever the dependence. For batches `c t`
is the bound on the chance of a batch; for terms that end it is the round's term of `termsCharge`. -/
theorem within_le_sum [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (c : ℕ → ℝ) (hc : ∀ t, μ.real (A t) ≤ c t) (T : ℕ) :
    μ.real {ω | ∃ t < T, ω ∈ A t} ≤ ∑ t ∈ range T, c t := by
  have h1 : {ω | ∃ t < T, ω ∈ A t} = ⋃ t ∈ range T, A t := by ext ω; simp
  rw [h1]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun t _ => hc t)

/-! ### 3. What a margin buys -/

/-- **A Poisson tail falls as its threshold rises (Proposition 10.24(c)).** -/
theorem poissonTail_anti (r : ℝ≥0) : Antitone (poissonTail r) := by
  intro j k hjk
  exact measureReal_mono (Set.Ici_subset_Ici.2 hjk)

/-- **A Poisson tail rises with its mean (Proposition 10.24(c)).** The larger count is the smaller one plus an
independent one. -/
theorem poissonTail_mono (k : ℕ) : Monotone fun r => poissonTail r k := by
  intro r s hrs
  obtain ⟨d, rfl⟩ := exists_add_of_le hrs
  set P := (poissonMeasure r).prod (poissonMeasure d) with hP
  have h1 : HasLaw (Prod.fst : ℕ × ℕ → ℕ) (poissonMeasure r) P := ⟨measurable_fst.aemeasurable, by simp [hP]⟩
  have h2 : HasLaw (Prod.snd : ℕ × ℕ → ℕ) (poissonMeasure d) P := ⟨measurable_snd.aemeasurable, by simp [hP]⟩
  have hi : IndepFun (Prod.fst : ℕ × ℕ → ℕ) Prod.snd P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have h3 := hi.hasLaw_add_poissonMeasure h1 h2
  show poissonTail r k ≤ poissonTail (r + d) k
  rw [poissonTail, poissonTail, ← h1.map_eq, ← h3.map_eq,
    map_measureReal_apply_of_aemeasurable h1.aemeasurable measurableSet_Ici,
    map_measureReal_apply_of_aemeasurable h3.aemeasurable measurableSet_Ici]
  exact measureReal_mono fun x hx => le_trans (show k ≤ x.1 from hx) (Nat.le_add_right _ _)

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
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_le_add (mul_le_mul' (tsub_le_tsub_left hτ 1) ih) (hb t)

/-- **What a margin buys over a horizon (Proposition 10.24(c) and (e)).** The Poisson tail, the bound under any
dependence, and the first bound for terms that end, each over the first `T` rounds, fall as the captured level `m`
rises, and rise with every rate of entry; the last falls as `τ` rises. -/
theorem horizon_bounds_mono (N₀ m m' T : ℕ) (hm : m ≤ m') (hN : N₀ < m) (τ τ' : ℝ≥0) (hτ : τ' ≤ τ)
    (b b' : ℕ → ℝ≥0) (hb : ∀ t, b t ≤ b' t) :
    poissonTail (∑ t ∈ range T, b t) (m' - N₀) ≤ poissonTail (∑ t ∈ range T, b' t) (m - N₀) ∧
      (∑ t ∈ range T, (b t : ℝ)) / (m' - N₀ : ℕ) ≤ (∑ t ∈ range T, (b' t : ℝ)) / (m - N₀ : ℕ) ∧
        termsCharge τ b m' T ≤ termsCharge τ' b' m T := by
  refine ⟨?_, ?_, ?_⟩
  · exact (poissonTail_anti _ (Nat.sub_le_sub_right hm N₀)).trans (poissonTail_mono _ (sum_le_sum fun t _ => hb t))
  · have h1 : (0 : ℝ) < (m - N₀ : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hN)
    exact div_le_div₀ (sum_nonneg fun t _ => (b' t).2) (sum_le_sum fun t _ => NNReal.coe_le_coe.2 (hb t)) h1
      (Nat.cast_le.2 (Nat.sub_le_sub_right hm N₀))
  · refine sum_le_sum fun t _ => mul_le_mul (NNReal.coe_le_coe.2 (hb t)) ?_ (poissonTail_mem _ _).1 (b' t).2
    exact (poissonTail_anti _ (Nat.sub_le_sub_right hm 1)).trans (poissonTail_mono _ (present_mono τ τ' b b' hτ hb _))

omit mΩ in
/-- **The chance itself falls as the margin rises (Proposition 10.24(c) and (e)).** Whatever the count, a capture at a
higher level in the first `T` rounds is one at a lower level too. -/
theorem capture_needs_margin (N : ℕ → Ω → ℕ) (m m' T : ℕ) (hm : m ≤ m') :
    {ω | ∃ t < T, m' ≤ N t ω} ⊆ {ω | ∃ t < T, m ≤ N t ω} := by
  rintro ω ⟨t, ht, h⟩
  exact ⟨t, ht, hm.trans h⟩

/-- **Finite at every rate (Proposition 10.24(e)).** With at most `b̄` harmful entries expected in a round, the bound
over `T` rounds is at most `T b̄`, whatever the margin. Over all time a constant rate makes capture certain (part (d)).
-/
theorem horizon_charge_finite (τ : ℝ≥0) (b : ℕ → ℝ≥0) (m T : ℕ) (bbar : ℝ≥0) (hb : ∀ t, b t ≤ bbar) :
    termsCharge τ b m T ≤ T * bbar := by
  calc termsCharge τ b m T ≤ ∑ _t ∈ range T, (bbar : ℝ) := sum_le_sum fun t _ =>
        (mul_le_of_le_one_right (b t).2 (poissonTail_mem _ _).2).trans (NNReal.coe_le_coe.2 (hb t))
    _ = T * bbar := by simp

/-! ### 4. The figures -/

/-- (definition) A whole-number upper bound on `10 ^ 12 μ_t` at `τ = 1/100` and `b = 1/1000`. -/
def scaled : ℕ → ℕ
  | 0 => 0
  | t + 1 => 99 * scaled t / 100 + 1 + 10 ^ 9

/-- (helper) It is one, and it stays at or below `11 / 100` of `10 ^ 12`. -/
theorem present_le_scaled (t : ℕ) :
    (present (1 / 100) (fun _ => 1 / 1000) t : ℝ) ≤ scaled t / 10 ^ 12 ∧ scaled t ≤ 11 * 10 ^ 10 := by
  induction t with
  | zero => simp [present, scaled]
  | succ t ih =>
    have h1 : ((1 - 1 / 100 : ℝ≥0) : ℝ) = 99 / 100 := by
      rw [NNReal.coe_sub (by rw [div_le_one (by norm_num)]; norm_num)]; norm_num
    have h2 : (99 * scaled t : ℕ) ≤ 100 * (99 * scaled t / 100 + 1) := by omega
    have h3 : (99 * (scaled t : ℝ)) ≤ 100 * ((99 * scaled t / 100 : ℕ) + 1) := by exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · simp only [present, scaled, NNReal.coe_add, NNReal.coe_mul, h1]
      push_cast
      rw [le_div_iff₀ (by norm_num)]
      have h4 := ih.1
      rw [le_div_iff₀ (by norm_num)] at h4
      linarith
    · have := ih.2
      simp only [scaled]; omega

/-- (helper) Bounds on `e^{−r}` for `r` in `[0, 1]`. -/
theorem exp_neg_bounds (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    1 - r + r ^ 2 / 2 - r ^ 3 / 6 - 5 / 96 * r ^ 4 ≤ Real.exp (-r) ∧ Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 := by
  have h2 := Real.exp_bound (x := -r) (n := 4) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0, abs_le] at h2
  norm_num [sum_range_succ, Nat.factorial] at h2
  have h3 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h4 : 0 ≤ r ^ 3 := pow_nonneg h0 3
  constructor <;> nlinarith [h2.1, h2.2]

/-- (helper) The chance of at least one. -/
theorem tail_one_le (r : ℝ≥0) (hr : (r : ℝ) ≤ 1) :
    poissonTail r 1 ≤ r - (r : ℝ) ^ 2 / 2 + (r : ℝ) ^ 3 / 6 + 5 / 96 * (r : ℝ) ^ 4 := by
  have h1 : poissonTail r 1 = 1 - Real.exp (-r) := by
    have h2 : (Set.Ici 1 : Set ℕ) = {0}ᶜ := by ext n; simp [Nat.one_le_iff_ne_zero]
    rw [poissonTail, h2, probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
    simp
  have h4 := (exp_neg_bounds r r.2 hr).1
  rw [h1]; linarith

/-- (helper) The chance of at least six, for small means. -/
theorem tail_six_le (r : ℝ≥0) (hr : (r : ℝ) ≤ 11 / 100) :
    poissonTail r 6 ≤ (1 - r + (r : ℝ) ^ 2 / 2) * (r : ℝ) ^ 6 / 720 * (700 / 689) := by
  have h0 : (0 : ℝ) ≤ r := r.2
  have h1 : (r : ℝ) / 7 < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one (r := (r : ℝ) / 7) (by positivity) h1
  have hterm : ∀ i : ℕ, Real.exp (-r) * (r : ℝ) ^ (6 + i) / (6 + i).factorial ≤
      Real.exp (-r) * (r : ℝ) ^ 6 / 720 * ((r : ℝ) / 7) ^ i := fun i => by
    have h2 : (720 * 7 ^ i : ℝ) ≤ (6 + i).factorial := by
      have := Nat.factorial_mul_pow_le_factorial (m := 6) (n := i)
      have h3 : Nat.factorial 6 = 720 := by decide
      rw [h3] at this
      exact_mod_cast this
    calc Real.exp (-r) * (r : ℝ) ^ (6 + i) / (6 + i).factorial
        ≤ Real.exp (-r) * (r : ℝ) ^ (6 + i) / (720 * 7 ^ i) := by gcongr
      _ = Real.exp (-r) * (r : ℝ) ^ 6 / 720 * ((r : ℝ) / 7) ^ i := by rw [pow_add, div_pow]; field_simp
  have hs := hg.summable.mul_left (Real.exp (-r) * (r : ℝ) ^ 6 / 720)
  have h2 : poissonTail r 6 ≤ Real.exp (-r) * (r : ℝ) ^ 6 / 720 * (1 - (r : ℝ) / 7)⁻¹ := by
    rw [poissonTail_eq_tsum, ← hg.tsum_eq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun i => by positivity) hterm hs) hs
  refine h2.trans (mul_le_mul ?_ ?_ (inv_nonneg.2 (by linarith)) (by
    have : 0 ≤ 1 - (r : ℝ) + (r : ℝ) ^ 2 / 2 := by nlinarith
    positivity))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_neg_bounds r h0 (by linarith)).2 (by positivity))
      (by norm_num)
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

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
  decide +kernel

/-- (helper) What `run` computes. -/
theorem run_eq (t : ℕ) : run t = (scaled t,
    ∑ s ∈ range t, (96 * (scaled (s + 1) : ℤ) * 10 ^ 36 - 48 * (scaled (s + 1) : ℤ) ^ 2 * 10 ^ 24 +
      16 * (scaled (s + 1) : ℤ) ^ 3 * 10 ^ 12 + 5 * (scaled (s + 1) : ℤ) ^ 4),
    ∑ s ∈ range t, (2 * 10 ^ 24 - 2 * (scaled (s + 1) : ℤ) * 10 ^ 12 + (scaled (s + 1) : ℤ) ^ 2) *
      (scaled (s + 1) : ℤ) ^ 6) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, sum_range_succ, sum_range_succ]; rfl

/-- (helper) The bounds of the example, by `run`. -/
theorem charge_le_run (T : ℕ) :
    termsCharge (1 / 100) (fun _ => 1 / 1000) 2 T ≤ 1 / 1000 * (1 / (96 * 10 ^ 48)) * ((run T).2.1 : ℝ) ∧
      termsCharge (1 / 100) (fun _ => 1 / 1000) 7 T ≤
        1 / 1000 * (700 / (2 * 720 * 689 * 10 ^ 96)) * ((run T).2.2 : ℝ) := by
  have key : ∀ t, ∃ r : ℝ≥0, (r : ℝ) = scaled (t + 1) / 10 ^ 12 ∧
      present (1 / 100) (fun _ => 1 / 1000) (t + 1) ≤ r ∧ (r : ℝ) ≤ 11 / 100 := fun t => by
    obtain ⟨h3, h4⟩ := present_le_scaled (t + 1)
    refine ⟨scaled (t + 1) / 10 ^ 12, by push_cast; rfl, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; exact h3
    · push_cast
      have h5 : (scaled (t + 1) : ℝ) ≤ 11 * 10 ^ 10 := by exact_mod_cast h4
      rw [div_le_iff₀ (by norm_num)]; linarith
  have hb : ((1 / 1000 : ℝ≥0) : ℝ) = 1 / 1000 := by push_cast; rfl
  rw [run_eq]
  constructor
  · rw [Int.cast_sum, mul_sum]
    refine sum_le_sum fun t _ => ?_
    obtain ⟨r, hr, hpr, hr1⟩ := key t
    rw [hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((poissonTail_mono 1) hpr).trans ((tail_one_le r (by linarith)).trans ?_))
      (by norm_num)
    rw [hr]; push_cast
    apply le_of_eq; field_simp; ring
  · rw [Int.cast_sum, mul_sum]
    refine sum_le_sum fun t _ => ?_
    obtain ⟨r, hr, hpr, hr1⟩ := key t
    rw [hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((poissonTail_mono 6) hpr).trans ((tail_six_le r hr1).trans ?_))
      (by norm_num)
    rw [hr]; push_cast
    apply le_of_eq; field_simp; ring

/-- **The figures after Proposition 10.24.** With terms that end at rate `1/100` and one harmful entry expected in
`1,000` rounds, the charge over the first `1,000` rounds is at most `0.086 h_f` at `m* = 2` and `9.7 × 10⁻¹⁰ h_f` at
`m* = 7`. -/
theorem worked_horizon_charge :
    termsCharge (1 / 100) (fun _ => 1 / 1000) 2 1000 ≤ 86 / 1000 ∧
      termsCharge (1 / 100) (fun _ => 1 / 1000) 7 1000 ≤ 97 / 10 ^ 11 := by
  obtain ⟨h1, h2⟩ := charge_le_run 1000
  obtain ⟨h3, h4⟩ := run_value
  generalize (run 1000).2.1 = a at h1 h3
  generalize (run 1000).2.2 = c at h2 h4
  have h5 : (a : ℝ) ≤ 86 * 96 * 10 ^ 48 := by exact_mod_cast h3
  have h6 : (c : ℝ) * 700 * 10 ^ 7 ≤ 97 * (2 * 720 * 689) * 10 ^ 95 := by exact_mod_cast h4
  constructor
  · refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by norm_num)).trans (le_of_eq ?_))
    norm_num
  · refine h2.trans ?_
    rw [show (1 / 1000 * (700 / (2 * 720 * 689 * 10 ^ 96)) : ℝ) = 700 * 10 ^ 7 / (1000 * (2 * 720 * 689) * 10 ^ 103) by
      norm_num, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith

end Veil.CaptureHorizon
