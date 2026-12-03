/-
Limits stated as theorems, part 3: Paper II, Proposition 17 (proofs).
-/
import Limits.Defs

namespace AfS.Limits
open Finset

theorem bin_sum (n : ℕ) (q : ℝ) : ∑ k ∈ range (n + 1), bin n q k = 1 := by
  have := (add_pow q (1 - q) n).symm
  rw [add_sub_cancel, one_pow] at this
  exact (sum_congr rfl fun k _ => by unfold bin; ring).trans this

theorem bin_mean (n : ℕ) (q : ℝ) : ∑ k ∈ range (n + 1), bin n q k * k = n * q := by
  cases n with
  | zero => simp [bin]
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
    have h : ∀ k ∈ range (n + 1), bin (n + 1) q (k + 1) * ((k + 1 : ℕ) : ℝ)
        = ((n + 1 : ℕ) : ℝ) * q * bin n q k := by
      intro k _
      unfold bin
      have := Nat.add_one_mul_choose_eq n k
      have hc : ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast this.symm
      rw [show n + 1 - (k + 1) = n - k by omega]
      linear_combination (q ^ (k + 1) * (1 - q) ^ (n - k)) * hc
    rw [sum_congr rfl h, ← mul_sum, bin_sum, mul_one]

theorem bin_nonneg (n : ℕ) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (k : ℕ) : 0 ≤ bin n q k := by
  unfold bin
  have : 0 ≤ 1 - q := by linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg this _)

theorem bin_zero (n : ℕ) (q : ℝ) : bin n q 0 = (1 - q) ^ n := by simp [bin]

/-- The law of total expectation for one round. -/
theorem stepExp (N : ℕ) (d γ μ : ℝ) (n : ℕ) (hn : n ≤ N) (φ : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), step N d γ μ n m * φ m =
      ∑ y ∈ range (n + 1), bin n d y *
        ∑ z ∈ range (n - y + 1), follow γ n y z *
          ∑ w ∈ range (N - (n - y - z) + 1), bin (N - (n - y - z)) μ w * φ (n - y - z + w) := by
  unfold step
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hmem : n - y - z + w ∈ range (N + 1) := by
    have := mem_range.mp hw
    rw [mem_range]; omega
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos hmem]
  ring

theorem step_isProb (N : ℕ) (d γ μ : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (n : ℕ) (hn : n ≤ N) :
    (∀ m, 0 ≤ step N d γ μ n m) ∧ ∑ m ∈ range (N + 1), step N d γ μ n m = 1 := by
  refine ⟨fun m => ?_, ?_⟩
  · unfold step
    refine sum_nonneg fun y _ => mul_nonneg (bin_nonneg _ _ hd _) (sum_nonneg fun z _ =>
      mul_nonneg ?_ (sum_nonneg fun w _ => mul_nonneg (bin_nonneg _ _ hμ _) (by split_ifs <;> norm_num)))
    unfold follow; split_ifs <;> first | exact bin_nonneg _ _ hγ _ | norm_num
  · have := stepExp N d γ μ n hn (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    have hz : ∀ y ∈ range (n + 1), ∑ z ∈ range (n - y + 1), follow γ n y z *
        ∑ w ∈ range (N - (n - y - z) + 1), bin (N - (n - y - z)) μ w = 1 := by
      intro y _
      simp_rw [bin_sum, mul_one]
      unfold follow
      by_cases hy : y = 0
      · simp [hy]
      · simp only [hy, if_false]; exact bin_sum _ _
    rw [sum_congr rfl fun y hy => by rw [hz y hy], ]
    simp_rw [mul_one]; exact bin_sum _ _

theorem prop17_drift (N : ℕ) (d γ μ : ℝ) (n : ℕ) (hn : n ≤ N) :
    nextMean N d γ μ n - n = μ * (N - n) - (1 - μ) * psi γ d n := by
  unfold nextMean
  rw [stepExp N d γ μ n hn (fun m => (m : ℝ))]
  -- innermost: new carriers
  have hw : ∀ y ∈ range (n + 1), ∀ z ∈ range (n - y + 1),
      ∑ w ∈ range (N - (n - y - z) + 1), bin (N - (n - y - z)) μ w * ((n - y - z + w : ℕ) : ℝ)
        = μ * N + (1 - μ) * ((n - y : ℕ) - z : ℝ) := by
    intro y hy z hz
    have hy' : y ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hy)
    have hz' : z ≤ n - y := Nat.lt_succ_iff.mp (mem_range.mp hz)
    have hr : n - y - z ≤ N := by omega
    simp_rw [Nat.cast_add, mul_add, sum_add_distrib, ← sum_mul, bin_sum, bin_mean,
      Nat.cast_sub hr, Nat.cast_sub hz']
    ring
  -- the follow-up
  have hz : ∀ y ∈ range (n + 1),
      ∑ z ∈ range (n - y + 1), follow γ n y z *
        ∑ w ∈ range (N - (n - y - z) + 1), bin (N - (n - y - z)) μ w * ((n - y - z + w : ℕ) : ℝ)
        = μ * N + (1 - μ) * (((n - y : ℕ) : ℝ) * (1 - γ) + (if y = 0 then (n : ℝ) * γ else 0)) := by
    intro y hy
    rw [sum_congr rfl fun z hz => by rw [hw y hy z hz]]
    unfold follow
    by_cases h0 : y = 0
    · subst h0
      simp only [if_true, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' (range (n - 0 + 1)) 0, if_pos (by simp)]
      simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
      ring
    · simp only [h0, if_false, add_zero]
      have h1 : ∀ z ∈ range (n - y + 1), bin (n - y) γ z * (μ * N + (1 - μ) * (((n - y : ℕ) : ℝ) - z))
          = (μ * N + (1 - μ) * ((n - y : ℕ) : ℝ)) * bin (n - y) γ z - (1 - μ) * (bin (n - y) γ z * z) := by
        intro z _; ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum, bin_sum, bin_mean]
      ring
  rw [sum_congr rfl fun y hy => by rw [hz y hy]]
  have h2 : ∀ y ∈ range (n + 1), bin n d y * (μ * N + (1 - μ) * (((n - y : ℕ) : ℝ) * (1 - γ)
        + (if y = 0 then (n : ℝ) * γ else 0)))
      = μ * N * bin n d y + (1 - μ) * (1 - γ) * (n * bin n d y - bin n d y * y)
        + (1 - μ) * n * γ * (if y = 0 then bin n d y else 0) := by
    intro y hy
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hy))]
    split_ifs <;> ring
  rw [sum_congr rfl h2, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_sub_distrib, ← mul_sum, bin_sum, bin_mean, sum_ite_eq' (range (n + 1)) 0, if_pos (by simp),
    bin_zero]
  unfold psi
  ring

theorem psi_bounds (γ d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) (n : ℕ) :
    d * n ≤ psi γ d n ∧ psi γ d n ≤ (γ + (1 - γ) * d) * n := by
  unfold psi
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ (1 - d) ^ n := pow_nonneg (by linarith) n
  constructor
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have : (1 - d) ^ n ≤ 1 - d := pow_le_of_le_one (by linarith) (by linarith) hpos.ne'
      have : 0 ≤ γ * n * (1 - (1 - d) ^ n - d) :=
        mul_nonneg (mul_nonneg hγ.1 hn) (by linarith)
      nlinarith
  · have : 0 ≤ γ * n * (1 - d) ^ n := mul_nonneg (mul_nonneg hγ.1 hn) hp0
    nlinarith

theorem stationary_balance (N : ℕ) (d γ μ : ℝ) (π : ℕ → ℝ) (hπ : Stationary N d γ μ π) :
    μ * (N - ∑ n ∈ range (N + 1), π n * n) = (1 - μ) * ∑ n ∈ range (N + 1), π n * psi γ d n := by
  obtain ⟨-, hsum, hst⟩ := hπ
  have hE : ∑ m ∈ range (N + 1), π m * m = ∑ n ∈ range (N + 1), π n * nextMean N d γ μ n := by
    calc ∑ m ∈ range (N + 1), π m * m
        = ∑ m ∈ range (N + 1), (∑ n ∈ range (N + 1), π n * step N d γ μ n m) * m :=
          sum_congr rfl fun m hm => by rw [hst m hm]
      _ = ∑ n ∈ range (N + 1), π n * nextMean N d γ μ n := by
          unfold nextMean
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
  have hdr : ∀ n ∈ range (N + 1), π n * nextMean N d γ μ n
      = π n * n + μ * N * π n - μ * (π n * n) - (1 - μ) * (π n * psi γ d n) := by
    intro n hn
    have := prop17_drift N d γ μ n (Nat.lt_succ_iff.mp (mem_range.mp hn))
    have : nextMean N d γ μ n = n + μ * (N - n) - (1 - μ) * psi γ d n := by linarith
    rw [this]; ring
  rw [sum_congr rfl hdr, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hsum] at hE
  linarith

theorem prop17_bounds (N : ℕ) (hN : 1 ≤ N) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) (π : ℕ → ℝ) (hπ : Stationary N d γ μ π) :
    μ / (μ + (1 - μ) * (γ + (1 - γ) * d)) ≤ (∑ n ∈ range (N + 1), π n * n) / N ∧
    (∑ n ∈ range (N + 1), π n * n) / N ≤ μ / (μ + (1 - μ) * d) := by
  have hbal := stationary_balance N d γ μ π hπ
  set E := ∑ n ∈ range (N + 1), π n * n with hEdef
  set F := ∑ n ∈ range (N + 1), π n * psi γ d n with hFdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : d * E ≤ F := by
    rw [hEdef, hFdef, mul_sum]
    exact sum_le_sum fun n _ => by
      have := (psi_bounds γ d ⟨hd.1.le, hd.2⟩ hγ n).1
      have := hπ.1 n
      nlinarith
  have hhi : F ≤ (γ + (1 - γ) * d) * E := by
    rw [hEdef, hFdef, mul_sum]
    exact sum_le_sum fun n _ => by
      have := (psi_bounds γ d ⟨hd.1.le, hd.2⟩ hγ n).2
      have := hπ.1 n
      nlinarith
  have h1μ : 0 < 1 - μ := by linarith
  have hg : 0 ≤ γ + (1 - γ) * d := by nlinarith
  have hA : 0 < μ + (1 - μ) * d := by nlinarith
  have hB : 0 < μ + (1 - μ) * (γ + (1 - γ) * d) := by nlinarith
  constructor
  · rw [div_le_div_iff₀ hB hNpos]
    nlinarith
  · rw [div_le_div_iff₀ hNpos hA]
    nlinarith

end AfS.Limits
