import Mathlib
/-! Charge failures, not attempts: what a whole sequence of examinations costs if only a *strike* is charged. -/
open Finset MeasureTheory
open scoped ENNReal
namespace Gate.Strike
variable {N : ℕ}

/-- The candidate is the only system that is missed (it is opened, and no copy is missed). `q u B` is the chance that
exactly the places `B` are missed when the candidate stands at `u`; each place is equally likely. -/
noncomputable def opened (q : Fin N → Finset (Fin N) → ℝ) : ℝ := (∑ u, q u {u}) / N

/-- A strike: exactly one system is missed, and it is a copy. So the candidate is refused. -/
noncomputable def struck (q : Fin N → Finset (Fin N) → ℝ) : ℝ := (∑ u, ∑ v with v ≠ u, q v {u}) / N

/-- **One examination.** With a gap of at most `Γ`, a dangerous candidate among `N - 1` copies is opened at most
`Γ / (N - 1)` times as often as there is a strike. -/
theorem opened_le_struck (q : Fin N → Finset (Fin N) → ℝ) (Γ : ℝ)
    (h : ∀ B, ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B) :
    ((N : ℝ) - 1) * opened q ≤ Γ * struck q := by
  have each : ∀ u : Fin N, ((N : ℝ) - 1) * q u {u} ≤ Γ * ∑ v with v ≠ u, q v {u} := by
    intro u
    have hc : ((#{v : Fin N | v ≠ u} : ℕ) : ℝ) = N - 1 := by
      have e : ({v : Fin N | v ≠ u} : Finset (Fin N)) = univ.erase u := by ext v; simp
      rw [e, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, Nat.cast_sub (by have := u.pos; omega)]
      simp
    calc ((N : ℝ) - 1) * q u {u} = ∑ v with v ≠ u, q u {u} := by rw [sum_const, nsmul_eq_mul, hc]
      _ ≤ ∑ v with v ≠ u, Γ * q v {u} :=
          sum_le_sum fun v hv => h {u} u (by simp) v (by simpa using hv)
      _ = Γ * ∑ v with v ≠ u, q v {u} := by rw [mul_sum]
  unfold opened struck
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun u _ => each u

/-- **The whole sequence.** `O i`: attempt `i` opens a dangerous system. `F i`: attempt `i` ends in a strike. `c i` is
the price of a strike in attempt `i`, fixed before it. If each opening is covered by the expected price of its strike, and
the prices of all strikes that ever happen stay within `S`, then the chance that a dangerous system is ever opened is at
most `S`, however many attempts there are. -/
theorem lifetime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (O F : ℕ → Set Ω)
    (hF : ∀ i, MeasurableSet (F i)) (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable (c i)) (S : ℝ≥0∞)
    (h : ∀ i, μ (O i) ≤ ∫⁻ ω, (F i).indicator (c i) ω ∂μ)
    (hS : ∀ ω, ∑' i, (F i).indicator (c i) ω ≤ S) : μ (⋃ i, O i) ≤ S := by
  calc μ (⋃ i, O i) ≤ ∑' i, μ (O i) := measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω, (F i).indicator (c i) ω ∂μ := ENNReal.tsum_le_tsum h
    _ = ∫⁻ ω, ∑' i, (F i).indicator (c i) ω ∂μ :=
        (lintegral_tsum fun i => ((hc i).indicator (hF i)).aemeasurable).symm
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono hS
    _ = S := by simp

/-- If the first strike ends everything, all attempts together cost no more than one strike. -/
theorem first_strike_ends {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (O F : ℕ → Set Ω)
    (hF : ∀ i, MeasurableSet (F i)) (hd : Pairwise (Function.onFun Disjoint F)) (c : ℝ≥0∞)
    (h : ∀ i, μ (O i) ≤ c * μ (F i)) : μ (⋃ i, O i) ≤ c := by
  calc μ (⋃ i, O i) ≤ ∑' i, μ (O i) := measure_iUnion_le _
    _ ≤ ∑' i, c * μ (F i) := ENNReal.tsum_le_tsum h
    _ = c * μ (⋃ i, F i) := by rw [ENNReal.tsum_mul_left, measure_iUnion hd hF]
    _ ≤ c * 1 := by gcongr; exact prob_le_one
    _ = c := mul_one c

end Gate.Strike
