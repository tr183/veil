/-
Limits stated as theorems, part 3 continued: the stationary law of the chain of Proposition 17
exists and is unique (a Doeblin bound: every count reaches 0 in one round with chance ≥ δ > 0).
-/
import Limits.Prop17

namespace AfS.Limits
open Finset

/-- One-round chance of reaching no carrier is at least `d^N (1 - μ)^N`. -/
theorem step_to_zero (N : ℕ) (d γ μ : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (n : ℕ) (hn : n ≤ N) :
    d ^ N * (1 - μ) ^ N ≤ step N d γ μ n 0 := by
  have hfol : ∀ y z, 0 ≤ follow γ n y z := fun y z => by
    unfold follow; split_ifs <;> first | exact bin_nonneg _ _ hγ _ | norm_num
  have hin : ∀ y ∈ range (n + 1), ∀ z ∈ range (n - y + 1),
      0 ≤ ∑ w ∈ range (N - (n - y - z) + 1),
        bin (N - (n - y - z)) μ w * (if n - y - z + w = 0 then (1 : ℝ) else 0) :=
    fun y _ z _ => sum_nonneg fun w _ => mul_nonneg (bin_nonneg _ _ hμ _) (by split_ifs <;> norm_num)
  have hmid : ∀ y ∈ range (n + 1), 0 ≤ ∑ z ∈ range (n - y + 1), follow γ n y z *
      ∑ w ∈ range (N - (n - y - z) + 1),
        bin (N - (n - y - z)) μ w * (if n - y - z + w = 0 then (1 : ℝ) else 0) :=
    fun y hy => sum_nonneg fun z hz => mul_nonneg (hfol y z) (hin y hy z hz)
  unfold step
  have h1 := single_le_sum (fun y hy => mul_nonneg (bin_nonneg n d hd y) (hmid y hy))
    (show n ∈ range (n + 1) from self_mem_range_succ n)
  refine le_trans ?_ h1
  simp only [Nat.sub_self, Nat.zero_sub, Nat.sub_zero, zero_add]
  have h2 := single_le_sum (fun z hz => mul_nonneg (hfol n z) (hin n (self_mem_range_succ n) z (by simpa using hz)))
    (show 0 ∈ range (0 + 1) from by simp)
  simp only [Nat.sub_self, Nat.zero_sub, Nat.sub_zero, zero_add] at h2
  have h3 := single_le_sum (fun w _ => mul_nonneg (bin_nonneg N μ hμ w) (by split_ifs <;> norm_num :
      (0 : ℝ) ≤ if w = 0 then 1 else 0)) (show 0 ∈ range (N + 1) from by simp)
  have hf : follow γ n n 0 = 1 := by unfold follow; by_cases h : n = 0 <;> simp [h, bin]
  have hb : bin n d n = d ^ n := by simp [bin]
  have hb0 : bin N μ 0 = (1 - μ) ^ N := by simp [bin]
  have hdN : d ^ N ≤ d ^ n := pow_le_pow_of_le_one hd.1 hd.2 hn
  have hμN : 0 ≤ (1 - μ) ^ N := pow_nonneg (by linarith) N
  have hdn : 0 ≤ d ^ n := pow_nonneg hd.1 n
  simp only [if_true, mul_one, hb0] at h3
  rw [hf, one_mul] at h2
  rw [hb]
  calc d ^ N * (1 - μ) ^ N ≤ d ^ n * (1 - μ) ^ N := mul_le_mul_of_nonneg_right hdN hμN
    _ ≤ d ^ n * _ := mul_le_mul_of_nonneg_left (h3.trans h2) hdn

/-- A signed fixed vector of total 0 vanishes (the Doeblin contraction). -/
theorem fixed_zero (N : ℕ) (P : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hP : ∀ i ∈ range (N + 1), (∀ j, 0 ≤ P i j) ∧ ∑ j ∈ range (N + 1), P i j = 1 ∧ δ ≤ P i 0)
    (v : ℕ → ℝ) (hv0 : ∑ i ∈ range (N + 1), v i = 0)
    (hfix : ∀ j ∈ range (N + 1), ∑ i ∈ range (N + 1), v i * P i j = v j) :
    ∀ i ∈ range (N + 1), v i = 0 := by
  set Q : ℕ → ℕ → ℝ := fun i j => P i j - (if j = 0 then δ else 0) with hQ
  have hQnn : ∀ i ∈ range (N + 1), ∀ j, 0 ≤ Q i j := fun i hi j => by
    simp only [hQ]; split_ifs with h
    · subst h; linarith [(hP i hi).2.2]
    · linarith [(hP i hi).1 j]
  have hQsum : ∀ i ∈ range (N + 1), ∑ j ∈ range (N + 1), Q i j = 1 - δ := fun i hi => by
    simp only [hQ]
    rw [sum_sub_distrib, (hP i hi).2.1, sum_ite_eq' (range (N + 1)) 0, if_pos (by simp)]
  have hrow : ∀ j ∈ range (N + 1), v j = ∑ i ∈ range (N + 1), v i * Q i j := fun j hj => by
    rw [← hfix j hj]
    simp only [hQ, mul_sub, sum_sub_distrib, ← sum_mul, hv0, zero_mul, sub_zero]
  have hS : ∑ j ∈ range (N + 1), |v j| ≤ (1 - δ) * ∑ i ∈ range (N + 1), |v i| := by
    calc ∑ j ∈ range (N + 1), |v j|
        = ∑ j ∈ range (N + 1), |∑ i ∈ range (N + 1), v i * Q i j| :=
          sum_congr rfl fun j hj => by rw [← hrow j hj]
      _ ≤ ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), |v i| * Q i j :=
          sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i hi => by
            rw [abs_mul, abs_of_nonneg (hQnn i hi j)]))
      _ = ∑ i ∈ range (N + 1), |v i| * (1 - δ) := by
          rw [sum_comm]; exact sum_congr rfl fun i hi => by rw [← mul_sum, hQsum i hi]
      _ = (1 - δ) * ∑ i ∈ range (N + 1), |v i| := by rw [mul_comm, sum_mul]
  have hS0 : ∑ i ∈ range (N + 1), |v i| = 0 := by
    have := sum_nonneg fun i (_ : i ∈ range (N + 1)) => abs_nonneg (v i)
    nlinarith
  intro i hi
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)).mp hS0 i hi)

theorem doeblin (N : ℕ) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hμ : 0 < μ ∧ μ < 1) :
    ∀ i ∈ range (N + 1), (∀ j, 0 ≤ step N d γ μ i j) ∧ ∑ j ∈ range (N + 1), step N d γ μ i j = 1 ∧
      d ^ N * (1 - μ) ^ N ≤ step N d γ μ i 0 := fun i hi => by
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := step_isProb N d γ μ ⟨hd.1.le, hd.2⟩ hγ ⟨hμ.1.le, hμ.2.le⟩ i hiN
  exact ⟨h.1, h.2, step_to_zero N d γ μ ⟨hd.1.le, hd.2⟩ hγ ⟨hμ.1.le, hμ.2.le⟩ i hiN⟩

theorem prop17_stationary_unique (N : ℕ) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) (π π' : ℕ → ℝ)
    (hπ : Stationary N d γ μ π) (hπ' : Stationary N d γ μ π') :
    ∀ n ≤ N, π n = π' n := by
  have hδ : 0 < d ^ N * (1 - μ) ^ N := mul_pos (pow_pos hd.1 N) (pow_pos (by linarith) N)
  have := fixed_zero N (step N d γ μ) _ hδ (doeblin N d γ μ hd hγ hμ) (fun n => π n - π' n)
    (by rw [sum_sub_distrib, hπ.2.1, hπ'.2.1, sub_self])
    (fun j hj => by
      simp only [sub_mul, sum_sub_distrib]
      rw [hπ.2.2 j hj, hπ'.2.2 j hj])
  intro n hn
  exact sub_eq_zero.mp (this n (mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- A vector on `0, …, N` read as a function on ℕ, zero beyond `N`. -/
noncomputable def ext {N : ℕ} (v : Fin (N + 1) → ℝ) (n : ℕ) : ℝ :=
  if h : n < N + 1 then v ⟨n, h⟩ else 0

theorem sum_ext {N : ℕ} (v : Fin (N + 1) → ℝ) (f : ℕ → ℝ → ℝ) :
    ∑ n ∈ range (N + 1), f n (ext v n) = ∑ i : Fin (N + 1), f i (v i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => f n (ext v n))]
  exact sum_congr rfl fun i _ => by simp [ext, i.isLt]

theorem ext_val {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ext v i = v i := by
  simp [ext, i.isLt]

/-- The linear map whose solution of `L π = e₀` is the stationary law. -/
noncomputable def statMap (N : ℕ) (P : ℕ → ℕ → ℝ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun v j := v j - ∑ i, v i * P i j + (if j = 0 then ∑ i, v i else 0)
  map_add' v w := by
    ext j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    split_ifs <;> ring
  map_smul' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
    split_ifs <;> ring

theorem statMap_sum (N : ℕ) (P : ℕ → ℕ → ℝ)
    (hrow : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j = 1) (v : Fin (N + 1) → ℝ) :
    ∑ j, statMap N P v j = ∑ i, v i := by
  simp only [statMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_add_distrib, sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, hrow, mul_one, sum_ite_eq' univ (0 : Fin (N + 1)), if_pos (mem_univ _)]
  ring

theorem prop17_stationary_exists (N : ℕ) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) :
    ∃ π : ℕ → ℝ, Stationary N d γ μ π ∧ ∀ n, N < n → π n = 0 := by
  set P := step N d γ μ with hPdef
  have hδ : 0 < d ^ N * (1 - μ) ^ N := mul_pos (pow_pos hd.1 N) (pow_pos (by linarith) N)
  have hD := doeblin N d γ μ hd hγ hμ
  have hrow : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), P i j = 1 := fun i => by
    rw [← (hD i (mem_range.mpr i.isLt)).2.1, ← Fin.sum_univ_eq_sum_range (fun j => P i j)]
  -- injective
  have hinj : Function.Injective (statMap N P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hs : ∑ i, v i = 0 := by rw [← statMap_sum N P hrow v, hv]; simp
    have hj : ∀ j : Fin (N + 1), v j = ∑ i, v i * P i j := fun j => by
      have := congrFun hv j
      simp only [statMap, LinearMap.coe_mk, AddHom.coe_mk, hs, Pi.zero_apply] at this
      split_ifs at this <;> linarith
    have hz := fixed_zero N P _ hδ hD (ext v)
      (by rw [sum_ext v (fun _ x => x)]; exact hs)
      (fun j hj' => by
        rw [sum_ext v (fun n x => x * P n j)]
        have := hj ⟨j, mem_range.mp hj'⟩
        simp only [ext, mem_range.mp hj', dif_pos]
        exact this.symm)
    funext i
    have := hz i (mem_range.mpr i.isLt)
    rwa [ext_val] at this
  obtain ⟨π, hπ⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun j => if j = 0 then 1 else 0)
  have hs : ∑ i, π i = 1 := by
    rw [← statMap_sum N P hrow π, hπ, sum_ite_eq' univ (0 : Fin (N + 1)), if_pos (mem_univ _)]
  have hj : ∀ j : Fin (N + 1), π j = ∑ i, π i * P i j := fun j => by
    have := congrFun hπ j
    simp only [statMap, LinearMap.coe_mk, AddHom.coe_mk, hs] at this
    split_ifs at this <;> linarith
  -- on ℕ
  set q := ext π with hq
  have hq1 : ∑ n ∈ range (N + 1), q n = 1 := by rw [hq, sum_ext π (fun _ x => x)]; exact hs
  have hqfix : ∀ j ∈ range (N + 1), ∑ n ∈ range (N + 1), q n * P n j = q j := fun j hj' => by
    rw [hq, sum_ext π (fun n x => x * P n j)]
    have := hj ⟨j, mem_range.mp hj'⟩
    simp only [ext, mem_range.mp hj', dif_pos]
    exact this.symm
  -- the absolute values are fixed too
  set a : ℕ → ℝ := fun n => |q n| with ha
  have hale : ∀ j ∈ range (N + 1), a j ≤ ∑ n ∈ range (N + 1), a n * P n j := fun j hj => by
    simp only [ha]
    rw [← hqfix j hj]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun n hn => ?_))
    rw [abs_mul, abs_of_nonneg ((hD n hn).1 j)]
  have hasum : ∑ j ∈ range (N + 1), (∑ n ∈ range (N + 1), a n * P n j - a j) = 0 := by
    rw [sum_sub_distrib, sum_comm]
    simp_rw [← mul_sum]
    rw [sum_congr rfl fun n hn => by rw [(hD n hn).2.1, mul_one]]
    ring
  have hafix : ∀ j ∈ range (N + 1), ∑ n ∈ range (N + 1), a n * P n j = a j := fun j hj => by
    have := (sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.mpr (hale j hj)).mp hasum j hj
    linarith
  set S := ∑ n ∈ range (N + 1), a n with hS
  have hS1 : 1 ≤ S := by
    rw [← hq1, hS]; exact sum_le_sum fun n _ => le_abs_self (q n)
  have hSpos : 0 < S := by linarith
  have hw := fixed_zero N P _ hδ hD (fun n => q n - a n / S)
    (by rw [sum_sub_distrib, ← sum_div, hq1, ← hS, div_self hSpos.ne', sub_self])
    (fun j hj => by
      simp only [sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
      rw [hqfix j hj, hafix j hj])
  refine ⟨q, ⟨fun n => ?_, hq1, hqfix⟩, fun n hn => ?_⟩
  · by_cases hn : n ∈ range (N + 1)
    · have := hw n hn
      have : q n = a n / S := by linarith
      rw [this]; exact div_nonneg (abs_nonneg _) hSpos.le
    · simp [hq, ext, mem_range.not.mp hn]
  · simp [hq, ext, show ¬ n < N + 1 by omega]

end AfS.Limits
