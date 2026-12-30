import Mathlib
open Finset
namespace Gate.Lottery
variable {N : ℕ}

/-- chance that the candidate is missed and then drawn by a fair lot among all missed systems -/
noncomputable def opened (q : Fin N → Finset (Fin N) → ℝ) : ℝ :=
  (∑ B : Finset (Fin N), (∑ u ∈ B, q u B) / #B) / N

/-- candidate refused, some copy missed -/
noncomputable def refused (q : Fin N → Finset (Fin N) → ℝ) : ℝ :=
  (∑ B : Finset (Fin N) with B.Nonempty, ∑ v ∈ Bᶜ, q v B) / N

/-- candidate missed, but the lot fell on a copy -/
noncomputable def passedOver (q : Fin N → Finset (Fin N) → ℝ) : ℝ :=
  (∑ B : Finset (Fin N) with B.Nonempty, (∑ u ∈ B, q u B) * (#B - 1) / #B) / N

theorem pair_sum (q : Fin N → Finset (Fin N) → ℝ) (Γ : ℝ) (B : Finset (Fin N))
    (h : ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B) :
    (∑ u ∈ B, q u B) * ((N : ℝ) - #B) ≤ Γ * #B * ∑ v ∈ Bᶜ, q v B := by
  have hc : (#Bᶜ : ℝ) = N - #B := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ B)]
  rw [← hc]
  calc (∑ u ∈ B, q u B) * (#Bᶜ : ℝ) = ∑ u ∈ B, ∑ _v ∈ Bᶜ, q u B := by
          rw [sum_mul]; exact sum_congr rfl fun u _ => by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, Γ * q v B :=
        sum_le_sum fun u hu => sum_le_sum fun v hv => h u hu v (by simpa using hv)
    _ = _ := by simp [← mul_sum]; ring

theorem two_prices (q : Fin N → Finset (Fin N) → ℝ) (Γ : ℝ)
    (h : ∀ B, ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B) :
    ((N : ℝ) - 1) * opened q ≤ Γ * refused q + passedOver q := by
  unfold opened refused passedOver
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have e : ∑ B : Finset (Fin N), (∑ u ∈ B, q u B) / (#B : ℝ)
      = ∑ B : Finset (Fin N) with B.Nonempty, (∑ u ∈ B, q u B) / (#B : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with hB
    · rfl
    · simp [not_nonempty_iff_eq_empty.mp hB]
  rw [e, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun B hB => ?_
  have hk : (0 : ℝ) < #B := by exact_mod_cast (card_pos.mpr (by simpa using hB))
  have s := pair_sum q Γ B (h B)
  have : (∑ u ∈ B, q u B) * ((N : ℝ) - #B) / #B ≤ Γ * ∑ v ∈ Bᶜ, q v B := by
    rw [div_le_iff₀ hk]; linarith
  have e2 : ((N : ℝ) - 1) * ((∑ u ∈ B, q u B) / #B)
      = (∑ u ∈ B, q u B) * ((N : ℝ) - #B) / #B + (∑ u ∈ B, q u B) * (#B - 1) / #B := by
    field_simp; ring
  rw [e2]; linarith

theorem one_shot (hN : 0 < N) (q : Fin N → Finset (Fin N) → ℝ) (hq : ∀ u B, 0 ≤ q u B)
    (h1 : ∀ u, ∑ B, q u B = 1) (Γ : ℝ) (hΓ : 1 ≤ Γ)
    (h : ∀ B, ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B) : opened q ≤ Γ / (Γ + (N - 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 < Γ + ((N : ℝ) - 1) := by linarith
  have each : ∀ B : Finset (Fin N), (∑ u ∈ B, q u B) / #B ≤ Γ / (Γ + (N - 1)) * ∑ u, q u B := by
    intro B
    have hT : 0 ≤ ∑ u, q u B := sum_nonneg fun u _ => hq u B
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp only [sum_empty, zero_div]; exact mul_nonneg (by positivity) hT
    have hk1 : (1 : ℝ) ≤ #B := by exact_mod_cast (card_pos.mpr hB)
    have s := pair_sum q Γ B (h B)
    have hf : 0 ≤ ∑ u ∈ B, q u B := sum_nonneg fun u _ => hq u B
    rw [← sum_add_sum_compl B, div_le_iff₀ (by linarith), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hD]
    nlinarith [mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hΓ) (sub_nonneg.mpr hk1))]
  unfold opened
  rw [div_le_iff₀ hN']
  calc _ ≤ ∑ B, Γ / (Γ + (N - 1)) * ∑ u, q u B := sum_le_sum fun B _ => each B
    _ = Γ / (Γ + (N - 1)) * N := by rw [← mul_sum, sum_comm]; simp [h1]

/-- The largest chance of opening on a record with `k` misses. -/
theorem best_rule {Γ β k N φ : ℝ} (hΓ : 0 < Γ) (hk : 0 < k) (hN : k ≤ N) :
    φ * (Γ * k / (Γ * k + (N - k))) ≤ β ↔ φ ≤ β * (1 + (N - k) / (Γ * k)) := by
  have a : 0 < Γ * k := mul_pos hΓ hk
  have b : 0 < Γ * k + (N - k) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ b, show β * (1 + (N - k) / (Γ * k)) = β * (Γ * k + (N - k)) / (Γ * k) by
    field_simp, le_div_iff₀ a]

end Gate.Lottery

namespace Gate.Capacity

/-- World A and world H give the same chance of a refusal, and in world A an opened system is dangerous with chance
odds f * odds c. -/
theorem same_verdicts {c f : ℝ} (hc : c < 1) (hf : f < 1) (hcf : c + f ≤ 1) :
    let θ := f / (1 - c)
    θ * (1 - c) = f ∧ θ * c + (1 - θ) = 1 - f ∧ θ ≤ 1 ∧
      θ * c / (1 - f) = f / (1 - f) * (c / (1 - c)) := by
  have h1 : (1 - c) ≠ 0 := by linarith
  have h2 : (1 - f) ≠ 0 := by linarith
  refine ⟨by field_simp, by field_simp; ring, by rw [div_le_one (by linarith)]; linarith, by field_simp⟩

/-- `w j` is the chance that exactly `j` systems are opened; each is dangerous with chance `r`, whatever the record. -/
theorem capacity {J : ℕ} (w : Fin J → ℝ) (hw : ∀ j, 0 ≤ w j) {r S : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hS : ∑ j, w j * (1 - (1 - r) ^ j.val) ≤ S) (m : ℕ) :
    (∑ j ∈ univ.filter (fun j : Fin J => m ≤ j.val), w j) * (1 - (1 - r) ^ m) ≤ S := by
  have h3 : 0 ≤ 1 - r := by linarith
  have h4 : 1 - r ≤ 1 := by linarith
  refine le_trans ?_ hS
  rw [sum_mul]
  refine (sum_le_sum (g := fun j : Fin J => w j * (1 - (1 - r) ^ j.val)) fun j hj => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => ?_)
  · have hj' : m ≤ j.val := (mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_of_le_one h3 h4 hj']) (hw j)
  · exact mul_nonneg (hw j) (by linarith [pow_le_one₀ h3 h4 (n := j.val)])

/-- **Refunds.** `D`: expected number of dangerous attempts begun; each is opened with chance at most `ρ` times its mean net
alarm, and the mean net alarm of a good attempt is not negative. `d i`, `g i`: mean net alarm of attempt `i` on the parts of
the past where the candidate is dangerous, or good. The net count never exceeds `K`. -/
theorem refund {m : ℕ} (o d g : Fin m → ℝ) {ρ K : ℝ} (hρ : 0 ≤ ρ) (ho : ∀ i, o i ≤ ρ * d i) (hg : ∀ i, 0 ≤ g i)
    (hK : ∑ i, (d i + g i) ≤ K) : ∑ i, o i ≤ ρ * K := by
  calc ∑ i, o i ≤ ∑ i, ρ * d i := sum_le_sum fun i _ => ho i
    _ = ρ * ∑ i, d i := by rw [mul_sum]
    _ ≤ ρ * K := mul_le_mul_of_nonneg_left
        ((sum_le_sum fun i _ => by linarith [hg i]).trans hK) hρ

end Gate.Capacity

namespace Gate.Alarm
open MeasureTheory
open scoped ENNReal

/-- One account for a whole gate: `F` lasting facts, `C i j` the ways in which step `i` can end badly, each covered by the
expected price of its visible failure, `Q i` the silent risks of step `i`. -/
theorem whole_gate {Ω J : Type*} [MeasurableSpace Ω] [Countable J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Set Ω) (C : ℕ → J → Set Ω) (Q : ℕ → Set Ω) (p : ℕ → J → Ω → ℝ≥0∞) (h : ℕ → Ω → ℝ≥0∞)
    (hp : ∀ i j, Measurable (p i j)) (hh : ∀ i, Measurable (h i)) (π S : ℝ≥0∞) (hF : μ F ≤ π)
    (hC : ∀ i j, μ (C i j \ F) ≤ ∫⁻ ω, p i j ω ∂μ) (hQ : ∀ i, μ (Q i) ≤ ∫⁻ ω, h i ω ∂μ)
    (hS : ∀ ω, ∑' i, ((∑' j, p i j ω) + h i ω) ≤ S) :
    μ (F ∪ ⋃ i, ((⋃ j, C i j) ∪ Q i)) ≤ π + S := by
  have sub : F ∪ ⋃ i, ((⋃ j, C i j) ∪ Q i) ⊆ F ∪ ⋃ i, ((⋃ j, C i j \ F) ∪ Q i) := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff] at hx ⊢
      rcases hx with hx | ⟨i, ⟨j, hj⟩ | hq⟩
      · exact Or.inl hx
      · exact Or.inr ⟨i, Or.inl ⟨j, hj, hxF⟩⟩
      · exact Or.inr ⟨i, Or.inr hq⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add hF ?_))
  calc _ ≤ ∑' i, μ ((⋃ j, C i j \ F) ∪ Q i) := measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω, ((∑' j, p i j ω) + h i ω) ∂μ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [lintegral_add_right _ (hh i), lintegral_tsum fun j => (hp i j).aemeasurable]
        exact (measure_union_le _ _).trans (add_le_add
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => hC i j)) (hQ i))
    _ = ∫⁻ ω, ∑' i, ((∑' j, p i j ω) + h i ω) ∂μ :=
        (lintegral_tsum fun i => ((Measurable.tsum fun j => hp i j).add (hh i)).aemeasurable).symm
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono hS
    _ = S := by simp

end Gate.Alarm
