import Mathlib
/-! Charging attempts, and why charging openings gives an examination no credit. -/
open MeasureTheory Filter Topology ENNReal
namespace Gate.Attempts

/-- Each attempt `k` harms with chance at most the mean of the charge `c k` entered before it is examined.
If the charges never add up to more than `S`, the chance that any attempt ever harms is at most `S`. -/
theorem attempts_paid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → Set Ω) (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ k, Measurable (c k)) (S : ℝ≥0∞)
    (hH : ∀ k, μ (H k) ≤ ∫⁻ ω, c k ω ∂μ) (hS : ∀ ω, ∑' k, c k ω ≤ S) :
    μ (⋃ k, H k) ≤ S := by
  calc μ (⋃ k, H k) ≤ ∑' k, μ (H k) := measure_iUnion_le H
    _ ≤ ∑' k, ∫⁻ ω, c k ω ∂μ := ENNReal.tsum_le_tsum fun k => hH k
    _ = ∫⁻ ω, ∑' k, c k ω ∂μ := (lintegral_tsum fun k => (hc k).aemeasurable).symm
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono hS
    _ = S := by simp

/-- One attempt: the harm needs a wrong certificate (chance at most `α`), or a dangerous model that is
passed (at most `b`) and then harms (at most `s` of the time, given that). -/
theorem one_attempt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H W P : Set Ω) (α b s : ℝ≥0∞) (hsub : H ⊆ W ∪ (H ∩ P)) (hW : μ W ≤ α) (hP : μ P ≤ b)
    (hs : μ (H ∩ P) ≤ s * μ P) : μ H ≤ α + s * b :=
  (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hW (hs.trans (mul_le_mul_right hP s))))

/-- The chance that a dangerous candidate, missed with chance `b` each time, slips through in `n` tries. -/
noncomputable def slip (b : ℝ) (n : ℕ) : ℝ := 1 - (1 - b) ^ n

theorem slip_tendsto {b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) : Tendsto (slip b) atTop (𝓝 1) := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - b) (by linarith) (by linarith)
  have h := this.const_sub 1
  rw [sub_zero] at h
  exact h

/-- A fee `c` paid only when a model is opened covers the harm of a maker that may try as often as it
likes exactly when it is at least `s`, the harm with no examination at all. -/
theorem opening_fee_iff {b s c : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) (hs : 0 ≤ s) :
    (∀ n, slip b n * s ≤ c) ↔ s ≤ c := by
  constructor
  · intro h
    have := (slip_tendsto h0 h1).mul_const s
    rw [one_mul] at this
    exact le_of_tendsto' this h
  · intro h n
    have : slip b n ≤ 1 := by
      have : 0 ≤ (1 - b) ^ n := pow_nonneg (by linarith) n
      unfold slip; linarith
    nlinarith

/-- With `n` tries the fee for each attempt covers the harm: `slip b n * s ≤ n * (b * s)`. -/
theorem attempt_fee_covers {b s : ℝ} (h1 : b ≤ 1) (hs : 0 ≤ s) (n : ℕ) :
    slip b n * s ≤ n * (b * s) := by
  have := one_add_mul_le_pow (a := -b) (by linarith) n
  have h : slip b n ≤ n * b := by
    unfold slip
    have e : (1 - b) ^ n = (1 + -b) ^ n := by ring
    rw [e]; linarith
  nlinarith

end Gate.Attempts
