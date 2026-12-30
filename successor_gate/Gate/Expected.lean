import Mathlib
/-! Proposition 6(c) with a true expectation, over endlessly many steps, with numbers of copies and drills that may depend
on the past. `catch_all`, `gap_share`, `good_systems`, and `good_systems_one` are also in `Gate/Climb.lean`. -/
open Finset MeasureTheory
open scoped ENNReal
namespace Gate.Expected

/-- The chance that an examiner with miss chance `p` catches `a` copies in a row, times `a + 1`, is at most `1/p`. -/
theorem catch_all {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ℕ) : ((a : ℝ) + 1) * (1 - p) ^ a ≤ 1 / p := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  calc ((a : ℝ) + 1) * (1 - p) ^ a = ∑ _i ∈ range (a + 1), (1 - p) ^ a := by simp
    _ ≤ ∑ i ∈ range (a + 1), (1 - p) ^ i :=
        sum_le_sum fun i hi => pow_le_pow_of_le_one h0 h1.le (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ ≤ ∑' i : ℕ, (1 - p) ^ i := (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 i
    _ = 1 / p := by rw [tsum_geometric_of_lt_one h0 h1]; simp

theorem gap_share {G : ℝ} (hG : 1 ≤ G) (a : ℕ) : 1 / ((a : ℝ) + 1) ≤ G / (G + a) := by
  have h : (0 : ℝ) ≤ a := by positivity
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- **The other price.** An honest examiner misses each copy, and an honest stop fails each drill, with chance at least `p`,
independently; a good system gets through step `i` only if all `n i` copies are caught and all `m i` drills succeed. If the
charges of all steps stay within `S`, the expected number of good systems that get through, ever, is at most `S / p²`. -/
theorem good_systems {p S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (Γ Γ' : ℕ → ℝ) (hΓ : ∀ i, 1 ≤ Γ i) (hΓ' : ∀ i, 1 ≤ Γ' i)
    (n m : ℕ → ℕ) (k : ℕ) (hS : ∑ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) ≤ S) :
    ∑ i ∈ range k, (1 - p) ^ n i * (1 - p) ^ m i ≤ S / p ^ 2 := by
  have one : ∀ (G : ℝ) (a : ℕ), 1 ≤ G → (1 - p) ^ a ≤ 1 / p * (G / (G + a)) := by
    intro G a hG
    have h := catch_all hp0 hp1 a
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    calc (1 - p) ^ a = ((a : ℝ) + 1) * (1 - p) ^ a * (1 / ((a : ℝ) + 1)) := by field_simp
      _ ≤ 1 / p * (1 / ((a : ℝ) + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (gap_share hG a) (by positivity)
  have h0 : 0 ≤ 1 - p := by linarith
  calc _ ≤ ∑ i ∈ range k, 1 / p ^ 2 * ((Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i))) := by
        refine sum_le_sum fun i _ => ?_
        have a := one (Γ i) (n i) (hΓ i)
        have b := one (Γ' i) (m i) (hΓ' i)
        calc _ ≤ (1 / p * (Γ i / (Γ i + n i))) * (1 / p * (Γ' i / (Γ' i + m i))) :=
              mul_le_mul a b (pow_nonneg h0 _) ((pow_nonneg h0 _).trans a)
          _ = _ := by ring
    _ = 1 / p ^ 2 * ∑ i ∈ range k, (Γ i / (Γ i + n i)) * (Γ' i / (Γ' i + m i)) := by rw [mul_sum]
    _ ≤ 1 / p ^ 2 * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring


/-- `G i`: a good system gets through step `i`. Its chance is at most the average of `(1-p)^(n i) (1-p)^(m i)`. If the charges stay
within `S` in every course of events, the expected number of good systems that ever get through is at most `S / p²`. -/
theorem good_systems_expected {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {p S : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (Γ Γ' : ℕ → Ω → ℝ) (hΓ : ∀ i ω, 1 ≤ Γ i ω) (hΓ' : ∀ i ω, 1 ≤ Γ' i ω)
    (n m : ℕ → Ω → ℕ) (hn : ∀ i, Measurable (n i)) (hm : ∀ i, Measurable (m i)) (G : ℕ → Set Ω)
    (hG : ∀ i, MeasurableSet (G i))
    (hc : ∀ i, μ (G i) ≤ ∫⁻ ω, ENNReal.ofReal ((1 - p) ^ n i ω * (1 - p) ^ m i ω) ∂μ)
    (hS : ∀ k ω, ∑ i ∈ range k, (Γ i ω / (Γ i ω + n i ω)) * (Γ' i ω / (Γ' i ω + m i ω)) ≤ S) :
    ∫⁻ ω, ∑' i, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ ≤ ENNReal.ofReal (S / p ^ 2) := by
  have h0 : 0 ≤ 1 - p := by linarith
  have mf : ∀ i, Measurable fun ω => ENNReal.ofReal ((1 - p) ^ n i ω * (1 - p) ^ m i ω) := fun i =>
    (((measurable_of_countable fun a : ℕ => (1 - p) ^ a).comp (hn i)).mul
      ((measurable_of_countable fun a : ℕ => (1 - p) ^ a).comp (hm i))).ennreal_ofReal
  calc ∫⁻ ω, ∑' i, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      = ∑' i, ∫⁻ ω, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
        lintegral_tsum fun i => (measurable_const.indicator (hG i)).aemeasurable
    _ = ∑' i, μ (G i) := by
        refine tsum_congr fun i => ?_
        rw [lintegral_indicator (hG i)]; simp
    _ ≤ ∑' i, ∫⁻ ω, ENNReal.ofReal ((1 - p) ^ n i ω * (1 - p) ^ m i ω) ∂μ := ENNReal.tsum_le_tsum hc
    _ = ∫⁻ ω, ∑' i, ENNReal.ofReal ((1 - p) ^ n i ω * (1 - p) ^ m i ω) ∂μ :=
        (lintegral_tsum fun i => (mf i).aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal (S / p ^ 2) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun k => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)]
        exact ENNReal.ofReal_le_ofReal (good_systems hp0 hp1 (fun i => Γ i ω) (fun i => Γ' i ω) (fun i => hΓ i ω)
          (fun i => hΓ' i ω) (fun i => n i ω) (fun i => m i ω) k (hS k ω))
    _ = _ := by simp


/-- The same when the stop is not tested and fails with chance `s`: at most `S / (s p)`. -/
theorem good_systems_one {p s S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s) (Γ : ℕ → ℝ) (hΓ : ∀ i, 1 ≤ Γ i)
    (n : ℕ → ℕ) (k : ℕ) (hS : ∑ i ∈ range k, s * (Γ i / (Γ i + n i)) ≤ S) :
    ∑ i ∈ range k, (1 - p) ^ n i ≤ S / (s * p) := by
  calc _ ≤ ∑ i ∈ range k, 1 / (s * p) * (s * (Γ i / (Γ i + n i))) := by
        refine sum_le_sum fun i _ => ?_
        have h := catch_all hp0 hp1 (n i)
        have ha : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
        calc (1 - p) ^ n i = ((n i : ℝ) + 1) * (1 - p) ^ n i * (1 / ((n i : ℝ) + 1)) := by field_simp
          _ ≤ 1 / p * (1 / ((n i : ℝ) + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
          _ ≤ 1 / p * (Γ i / (Γ i + n i)) := mul_le_mul_of_nonneg_left (gap_share (hΓ i) (n i)) (by positivity)
          _ = _ := by field_simp
    _ = 1 / (s * p) * ∑ i ∈ range k, s * (Γ i / (Γ i + n i)) := by rw [mul_sum]
    _ ≤ 1 / (s * p) * S := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- The same when the stop is not tested and is charged at a chance `s` of failing: at most `S / (s p)`. -/
theorem good_systems_one_expected {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {p s S : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hs : 0 < s) (Γ : ℕ → Ω → ℝ) (hΓ : ∀ i ω, 1 ≤ Γ i ω)
    (n : ℕ → Ω → ℕ) (hn : ∀ i, Measurable (n i)) (G : ℕ → Set Ω) (hG : ∀ i, MeasurableSet (G i))
    (hc : ∀ i, μ (G i) ≤ ∫⁻ ω, ENNReal.ofReal ((1 - p) ^ n i ω) ∂μ)
    (hS : ∀ k ω, ∑ i ∈ range k, (Γ i ω / (Γ i ω + n i ω)) * s ≤ S) :
    ∫⁻ ω, ∑' i, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ ≤ ENNReal.ofReal (S / (s * p)) := by
  have h0 : 0 ≤ 1 - p := by linarith
  have mf : ∀ i, Measurable fun ω => ENNReal.ofReal ((1 - p) ^ n i ω) := fun i =>
    ((measurable_of_countable fun a : ℕ => (1 - p) ^ a).comp (hn i)).ennreal_ofReal
  have key : ∀ k ω, ∑ i ∈ range k, (1 - p) ^ n i ω ≤ S / (s * p) := by
    intro k ω
    have one : ∀ i, (1 - p) ^ n i ω ≤ 1 / (s * p) * ((Γ i ω / (Γ i ω + n i ω)) * s) := by
      intro i
      have h := catch_all hp0 hp1 (n i ω)
      have g := gap_share (hΓ i ω) (n i ω)
      have ha : (0 : ℝ) < (n i ω : ℝ) + 1 := by positivity
      calc (1 - p) ^ n i ω = (((n i ω : ℝ) + 1) * (1 - p) ^ n i ω) * (1 / ((n i ω : ℝ) + 1)) := by field_simp
        _ ≤ 1 / p * (1 / ((n i ω : ℝ) + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ 1 / p * (Γ i ω / (Γ i ω + n i ω)) := mul_le_mul_of_nonneg_left g (by positivity)
        _ = _ := by field_simp
    calc _ ≤ ∑ i ∈ range k, 1 / (s * p) * ((Γ i ω / (Γ i ω + n i ω)) * s) := sum_le_sum fun i _ => one i
      _ = 1 / (s * p) * ∑ i ∈ range k, (Γ i ω / (Γ i ω + n i ω)) * s := by rw [mul_sum]
      _ ≤ 1 / (s * p) * S := mul_le_mul_of_nonneg_left (hS k ω) (by positivity)
      _ = _ := by ring
  calc ∫⁻ ω, ∑' i, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      = ∑' i, ∫⁻ ω, (G i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
        lintegral_tsum fun i => (measurable_const.indicator (hG i)).aemeasurable
    _ = ∑' i, μ (G i) := by
        refine tsum_congr fun i => ?_
        rw [lintegral_indicator (hG i)]; simp
    _ ≤ ∑' i, ∫⁻ ω, ENNReal.ofReal ((1 - p) ^ n i ω) ∂μ := ENNReal.tsum_le_tsum hc
    _ = ∫⁻ ω, ∑' i, ENNReal.ofReal ((1 - p) ^ n i ω) ∂μ := (lintegral_tsum fun i => (mf i).aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal (S / (s * p)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun k => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => pow_nonneg h0 _]
        exact ENNReal.ofReal_le_ofReal (key k ω)
    _ = _ := by simp

end Gate.Expected
