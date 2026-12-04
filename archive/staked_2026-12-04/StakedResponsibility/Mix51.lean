/-
Staked Responsibility II, §10, after Proposition 51: a rule that mixes actions at random, independently of
everything before. Statements first, 4 December 2026 (in statements/Mix51_Statements.lean); this file holds the proofs.
The mean recursion `mseq` and `AH` are those of MapA (Proposition 51).
-/
import StakedResponsibility.MapA

open scoped BigOperators

namespace AfS.Map

noncomputable section

/-- The mean count under a fixed mixture w of actions, each action i with averaged rates a i and r i:
m₀ = B₀ and m_{t+1} = Σ_i w_i (N a_i + (1 − a_i − r_i) m_t), the step of Proposition 2 averaged over the draw. -/
def mixSeq {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => ∑ i ∈ s, w i * (N * a i + (1 - a i - r i) * mixSeq s w a r N B₀ t)

/-- ā + r̄ = Σ w_i (a_i + r_i). -/
theorem mix_kappa_eq {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) :
    (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * r i) = ∑ i ∈ s, w i * (a i + r i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Weights ≥ 0 that add up to 1 give some action positive weight. -/
theorem mix_exists_active {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) : ∃ i ∈ s, 0 < w i := by
  by_contra h
  push_neg at h
  have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos h
  linarith

theorem mix_kappa_sum_pos {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) :
    0 < ∑ i ∈ s, w i * (a i + r i) := by
  apply Finset.sum_pos'
  · intro i hi
    rcases (hw0 i hi).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact (mul_pos h0 (hpos i hi h0)).le
  · obtain ⟨i, hi, h0⟩ := mix_exists_active s w hw0 hw1
    exact ⟨i, hi, mul_pos h0 (hpos i hi h0)⟩

/-- **Mixing, the step:** with weights summing to 1, the averaged step is the step of Proposition 2 with the
averaged rates ā = Σ w_i a_i and r̄ = Σ w_i r_i. -/
theorem mix_step {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B : ℝ) (hw1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (N * a i + (1 - a i - r i) * B) =
      N * (∑ i ∈ s, w i * a i) + (1 - (∑ i ∈ s, w i * a i) - (∑ i ∈ s, w i * r i)) * B := by
  have h : ∀ i ∈ s, w i * (N * a i + (1 - a i - r i) * B) =
      N * (w i * a i) + B * w i - B * (w i * a i) - B * (w i * r i) := fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
  ring

/-- **Mixing, the mean:** with weights summing to 1, the mixture's mean count is Proposition 51's `mseq` with the
averaged rates, at every t; so Proposition 51 (a) to (c) apply to ā and r̄. -/
theorem mix_mseq {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (N B₀ : ℝ) (hw1 : ∑ i ∈ s, w i = 1) (t : ℕ) :
    mixSeq s w a r N B₀ t = mseq N (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * r i) B₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mixSeq, mseq, ← ih, mix_step s w a r N _ hw1]

/-- **Mixing, the floor is a mediant:** with weights w_i ≥ 0 summing to 1 and a_i + r_i > 0 for every action with
w_i > 0, the mixture's floor ā/(ā + r̄) is at least the floor a_i/(a_i + r_i) of some action with w_i > 0 and at most
that of some action with w_j > 0. -/
theorem mix_floor_between {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) :
    (∃ i ∈ s, 0 < w i ∧
      a i / (a i + r i) ≤ (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j))) ∧
    (∃ i ∈ s, 0 < w i ∧
      (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j)) ≤ a i / (a i + r i)) := by
  have hK := mix_kappa_sum_pos s w a r hw0 hw1 hpos
  rw [mix_kappa_eq]
  constructor
  · by_contra h
    push_neg at h
    have hlt : ∑ i ∈ s, ((∑ j ∈ s, w j * a j) / (∑ j ∈ s, w j * (a j + r j))) * (w i * (a i + r i)) <
        ∑ i ∈ s, w i * a i := by
      apply Finset.sum_lt_sum
      · intro i hi
        rcases (hw0 i hi).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hk := hpos i hi h0
          have hh := h i hi h0
          rw [lt_div_iff₀ hk] at hh
          nlinarith [mul_lt_mul_of_pos_left hh h0]
      · obtain ⟨i, hi, h0⟩ := mix_exists_active s w hw0 hw1
        refine ⟨i, hi, ?_⟩
        have hk := hpos i hi h0
        have hh := h i hi h0
        rw [lt_div_iff₀ hk] at hh
        nlinarith [mul_lt_mul_of_pos_left hh h0]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ hK.ne'] at hlt
    exact lt_irrefl _ hlt
  · by_contra h
    push_neg at h
    have hlt : ∑ i ∈ s, w i * a i <
        ∑ i ∈ s, ((∑ j ∈ s, w j * a j) / (∑ j ∈ s, w j * (a j + r j))) * (w i * (a i + r i)) := by
      apply Finset.sum_lt_sum
      · intro i hi
        rcases (hw0 i hi).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hk := hpos i hi h0
          have hh := h i hi h0
          rw [div_lt_iff₀ hk] at hh
          nlinarith [mul_lt_mul_of_pos_left hh h0]
      · obtain ⟨i, hi, h0⟩ := mix_exists_active s w hw0 hw1
        refine ⟨i, hi, ?_⟩
        have hk := hpos i hi h0
        have hh := h i hi h0
        rw [div_lt_iff₀ hk] at hh
        nlinarith [mul_lt_mul_of_pos_left hh h0]
    rw [← Finset.mul_sum, div_mul_cancel₀ _ hK.ne'] at hlt
    exact lt_irrefl _ hlt

/-- **Mixing, no lower floor:** under the same premises, no mixture has a floor below the least floor of the
actions it uses with positive weight. -/
theorem mix_floor_ge_best {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) (k : ℝ)
    (hk : ∀ i ∈ s, 0 < w i → k ≤ a i / (a i + r i)) :
    k ≤ (∑ j ∈ s, w j * a j) / ((∑ j ∈ s, w j * a j) + (∑ j ∈ s, w j * r j)) := by
  obtain ⟨i, hi, h0, hle⟩ := (mix_floor_between s w a r hw0 hw1 hpos).1
  exact (hk i hi h0).trans hle

/-- **Mixing, the averaged rates are rates** (added after the blind read): if every action with w_i > 0 has
0 ≤ a_i, 0 ≤ r_i and a_i + r_i ≤ 1, so do ā and r̄; these are the premises of Proposition 51(b). -/
theorem mix_rates_bounds {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (h : ∀ i ∈ s, 0 < w i → 0 ≤ a i ∧ 0 ≤ r i ∧ a i + r i ≤ 1) :
    0 ≤ ∑ i ∈ s, w i * a i ∧ 0 ≤ ∑ i ∈ s, w i * r i ∧
      (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * r i) ≤ 1 := by
  have hterm : ∀ i ∈ s, 0 ≤ w i * a i ∧ 0 ≤ w i * r i ∧ w i * (a i + r i) ≤ w i := by
    intro i hi
    rcases (hw0 i hi).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · obtain ⟨ha, hr, h1⟩ := h i hi h0
      exact ⟨mul_nonneg h0.le ha, mul_nonneg h0.le hr, mul_le_of_le_one_right h0.le h1⟩
  refine ⟨Finset.sum_nonneg fun i hi => (hterm i hi).1, Finset.sum_nonneg fun i hi => (hterm i hi).2.1, ?_⟩
  rw [mix_kappa_eq, ← hw1]
  exact Finset.sum_le_sum fun i hi => (hterm i hi).2.2

/-- **Mixing, κ̄ > 0** (added after the blind read): under the premises of `mix_floor_between`, ā + r̄ > 0, as
Proposition 51 (a) and (c) need. -/
theorem mix_kappa_pos {ι : Type*} (s : Finset ι) (w a r : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hpos : ∀ i ∈ s, 0 < w i → 0 < a i + r i) :
    0 < (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * r i) := by
  rw [mix_kappa_eq]
  exact mix_kappa_sum_pos s w a r hw0 hw1 hpos

end

end AfS.Map
