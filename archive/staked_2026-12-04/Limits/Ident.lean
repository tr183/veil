/-
Limits stated as theorems, part 1: the identification limit (proofs).
-/
import Limits.Defs

namespace AfS.Limits
open Finset Polynomial

theorem alt_sum_poly (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) (a h : ℝ) :
    ∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * P.eval (a + j * h) = 0 := by
  have hlin : (C a + C h * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have hQ : (P.comp (C a + C h * X)).natDegree < n + 1 := by
    have := natDegree_comp_le (p := P) (q := C a + C h * X)
    have : P.natDegree * (C a + C h * X).natDegree ≤ n * 1 := Nat.mul_le_mul hP hlin
    omega
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, eval_comp, eval_add,
    eval_C, eval_mul, eval_X, zsmul_eq_mul] at h0
  have key : ∀ k ∈ range (n + 1 + 1),
      (((-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ) : ℤ) : ℝ) * P.eval (a + h * k)
        = (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * P.eval (a + k * h)) := by
    intro k hk
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : (-1 : ℝ) ^ (n + 1) = (-1) ^ (n + 1 - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk']
    rw [this, mul_comm h]
    push_cast
    have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(-1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) * P.eval (a + k * h)) * h1
  rw [sum_congr rfl key, ← mul_sum] at h0
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · exact h1


/-- Expectation of `f` under a finitely supported weight function. -/
noncomputable def mexp (w : ℝ →₀ ℝ) (f : ℝ → ℝ) : ℝ := w.sum (fun p a => a * f p)

noncomputable def mkW (x wt : ℕ → ℝ) (K : ℕ) : ℝ →₀ ℝ :=
  ∑ j ∈ range K, Finsupp.single (x j) (wt j)

theorem mkW_sum (x wt : ℕ → ℝ) (K : ℕ) (g : ℝ → ℝ → ℝ) (h0 : ∀ p, g p 0 = 0)
    (hadd : ∀ p a b, g p (a + b) = g p a + g p b) :
    (mkW x wt K).sum g = ∑ j ∈ range K, g (x j) (wt j) := by
  unfold mkW
  rw [← Finsupp.sum_finsetSum_index h0 hadd]
  exact sum_congr rfl fun j _ => Finsupp.sum_single_index (h0 _)

theorem mkW_apply (x wt : ℕ → ℝ) (K : ℕ) (p : ℝ) :
    mkW x wt K p = ∑ j ∈ range K, if p = x j then wt j else 0 := by
  unfold mkW
  rw [Finsupp.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Finsupp.single_apply]
  by_cases h : x j = p
  · simp [h]
  · simp [h, Ne.symm h]

theorem mkW_mexp (x wt : ℕ → ℝ) (K : ℕ) (f : ℝ → ℝ) :
    mexp (mkW x wt K) f = ∑ j ∈ range K, wt j * f (x j) :=
  mkW_sum x wt K _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- A mixing law from finitely many points and weights. -/
noncomputable def mkLaw (x wt : ℕ → ℝ) (K : ℕ) (hnn : ∀ j, 0 ≤ wt j)
    (hsum : ∑ j ∈ range K, wt j = 1) (hx : ∀ j < K, 0 ≤ x j ∧ x j ≤ 1) : MixLaw where
  w := mkW x wt K
  nonneg p := by
    rw [mkW_apply]
    exact sum_nonneg fun j _ => by split_ifs <;> simp [hnn]
  total := by rw [mkW_sum x wt K _ (fun _ => rfl) (fun _ _ _ => rfl)]; exact hsum
  inUnit p hp := by
    unfold mkW at hp
    have := Finsupp.support_finsetSum hp
    simp only [Finset.mem_biUnion, mem_range] at this
    obtain ⟨j, hj, hpj⟩ := this
    have := Finsupp.support_single_subset hpj
    rw [Finset.mem_singleton] at this
    subst this
    exact hx j hj

theorem seqLaw_eq (μ : MixLaw) (n : ℕ) (s : Fin n → Bool) :
    seqLaw μ n s = mexp μ.w (fun p => ∏ i, (if s i then p else 1 - p)) := rfl

theorem countLaw_eq (μ : MixLaw) (n k : ℕ) :
    countLaw μ n k = mexp μ.w (fun p => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := rfl

theorem badShare_eq (μ : MixLaw) (c : ℝ) :
    badShare μ c = mexp μ.w (fun p => if c ≤ p then 1 else 0) := by
  unfold badShare mexp
  exact Finsupp.sum_congr fun p _ => by by_cases h : c ≤ p <;> simp [h]

/-- Partial alternating sums of a binomial row. -/
theorem alt_partial (N k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * ((N + 1).choose j : ℝ) = (-1) ^ k * (N.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

theorem count_poly (n k : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
    ∀ p, P.eval p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  by_cases hk : k ≤ n
  · refine ⟨C (n.choose k : ℝ) * X ^ k * (1 - X) ^ (n - k), ?_, fun p => by simp⟩
    have h1 : ((1 : ℝ[X]) - X).natDegree ≤ 1 := by compute_degree
    calc _ ≤ (C (n.choose k : ℝ) * X ^ k).natDegree + (((1 : ℝ[X]) - X) ^ (n - k)).natDegree :=
          natDegree_mul_le
      _ ≤ (0 + k) + (n - k) * 1 := by
          gcongr
          · exact natDegree_mul_le.trans (by gcongr <;> simp)
          · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
      _ = n := by omega
  · refine ⟨0, by simp, fun p => ?_⟩
    simp [Nat.choose_eq_zero_of_lt (not_le.mp hk)]

theorem seq_poly (n : ℕ) (s : Fin n → Bool) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
    ∀ p, P.eval p = ∏ i, (if s i then p else 1 - p) := by
  refine ⟨∏ i, (if s i then X else 1 - X), ?_, fun p => ?_⟩
  · calc _ ≤ ∑ i, (if s i then (X : ℝ[X]) else 1 - X).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by
          split_ifs
          · simp
          · compute_degree
      _ = n := by simp
  · rw [eval_prod]
    exact prod_congr rfl fun i _ => by split_ifs <;> simp


/-! ### The construction -/

theorem wt_diff (n j : ℕ) :
    (if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      - (if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      = (-1) ^ j * ((n + 1).choose j : ℝ) / 2 ^ n := by
  rcases Nat.even_or_odd j with h | h
  · simp [h, h.neg_one_pow]
  · have : ¬ Even j := Nat.not_even_iff_odd.mpr h
    simp [this, h.neg_one_pow, neg_div]

theorem wt_add (n j : ℕ) :
    (if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      + (if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      = ((n + 1).choose j : ℝ) / 2 ^ n := by
  by_cases h : Even j <;> simp [h]

theorem alt_full (n : ℕ) :
    ∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) = 0 := by
  have := alt_partial n (n + 1)
  rw [Nat.choose_succ_self] at this
  simpa using this

theorem wt_sums (n : ℕ) :
    ∑ j ∈ range (n + 2), (if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) = 1 ∧
    ∑ j ∈ range (n + 2), (if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) = 1 := by
  have hadd : ∑ j ∈ range (n + 2), ((if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      + (if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)) = 2 := by
    simp_rw [wt_add, ← sum_div]
    have : ∑ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℝ) = 2 ^ (n + 1) := by
      exact_mod_cast Nat.sum_range_choose (n + 1)
    rw [this, pow_succ]
    field_simp
  have hsub : ∑ j ∈ range (n + 2), ((if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)
      - (if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0)) = 0 := by
    simp_rw [wt_diff, ← sum_div, alt_full, zero_div]
  rw [sum_add_distrib] at hadd
  rw [sum_sub_distrib] at hsub
  constructor <;> linarith

theorem tail_alt (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    ∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * (if m ≤ j then 1 else 0)
      = (-1) ^ m * (n.choose (m - 1) : ℝ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← sum_range_add_sum_Ico _ (show m' + 1 ≤ n + 2 by omega)]
  have h1 : ∑ j ∈ range (m' + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * (if m' + 1 ≤ j then 1 else 0) = 0 :=
    sum_eq_zero fun j hj => by
      have : ¬ m' + 1 ≤ j := by have := mem_range.mp hj; omega
      simp [this]
  have h2 : ∑ j ∈ Ico (m' + 1) (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * (if m' + 1 ≤ j then 1 else 0)
      = ∑ j ∈ Ico (m' + 1) (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) :=
    sum_congr rfl fun j hj => by
      have : m' + 1 ≤ j := (mem_Ico.mp hj).1
      simp [this]
  rw [h1, h2, zero_add, sum_Ico_eq_sub _ (show m' + 1 ≤ n + 2 by omega), alt_full, alt_partial]
  simp [pow_succ]

theorem identification_construction (n m : ℕ) (c h : ℝ) (hh : 0 < h) (hm1 : 1 ≤ m)
    (hmn : m ≤ n + 1) (hlo : 0 ≤ c - m * h) (hhi : c + ((n + 1 : ℕ) - m) * h ≤ 1) :
    ∃ μ ν : MixLaw,
      (∀ p, μ.w p = ∑ j ∈ range (n + 2),
          if p = c + ((j : ℝ) - m) * h ∧ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      (∀ p, ν.w p = ∑ j ∈ range (n + 2),
          if p = c + ((j : ℝ) - m) * h ∧ ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      (∀ k, countLaw μ n k = countLaw ν n k) ∧
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c = ∑ j ∈ range (n + 2),
          (if Even j ∧ m ≤ j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      badShare ν c = ∑ j ∈ range (n + 2),
          (if ¬ Even j ∧ m ≤ j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      badShare μ c - badShare ν c = (-1 : ℝ) ^ m * ((n.choose (m - 1) : ℝ) / 2 ^ n) := by
  set x : ℕ → ℝ := fun j => (c - m * h) + j * h with hxdef
  set wE : ℕ → ℝ := fun j => if Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0 with hwE
  set wO : ℕ → ℝ := fun j => if ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0 with hwO
  have hx : ∀ j < n + 2, 0 ≤ x j ∧ x j ≤ 1 := by
    intro j hj
    have hj' : (j : ℝ) ≤ n + 1 := by exact_mod_cast (show j ≤ n + 1 by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast at hhi
    simp only [hxdef]
    constructor <;> nlinarith
  have hnnE : ∀ j, 0 ≤ wE j := fun j => by simp only [hwE]; split_ifs <;> positivity
  have hnnO : ∀ j, 0 ≤ wO j := fun j => by simp only [hwO]; split_ifs <;> positivity
  let μ := mkLaw x wE (n + 2) hnnE (wt_sums n).1 hx
  let ν := mkLaw x wO (n + 2) hnnO (wt_sums n).2 hx
  have hxj : ∀ j : ℕ, x j = c + ((j : ℝ) - m) * h := fun j => by simp only [hxdef]; ring
  -- the difference of the two expectations of any `f`
  have hdiff : ∀ f : ℝ → ℝ, mexp μ.w f - mexp ν.w f
      = ∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) / 2 ^ n * f (x j) := by
    intro f
    show mexp (mkW x wE (n + 2)) f - mexp (mkW x wO (n + 2)) f = _
    rw [mkW_mexp, mkW_mexp, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul]
    simp only [hwE, hwO]
    rw [wt_diff]
  have hpoly : ∀ P : ℝ[X], P.natDegree ≤ n → mexp μ.w P.eval = mexp ν.w P.eval := by
    intro P hP
    rw [← sub_eq_zero, hdiff]
    have := alt_sum_poly n P hP (c - m * h) h
    calc _ = (∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * P.eval (c - m * h + j * h)) / 2 ^ n := by
          rw [sum_div]; exact sum_congr rfl fun j _ => by simp only [hxdef]; ring
      _ = 0 := by rw [this, zero_div]
  have hind : ∀ j : ℕ, (if c ≤ x j then (1 : ℝ) else 0) = if m ≤ j then 1 else 0 := by
    intro j
    have : c ≤ x j ↔ m ≤ j := by
      rw [hxj]
      constructor
      · intro hc
        have : (0 : ℝ) ≤ ((j : ℝ) - m) * h := by linarith
        have : (m : ℝ) ≤ j := by nlinarith
        exact_mod_cast this
      · intro hj
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
    by_cases hj : m ≤ j <;> simp [hj, this]
  have hshare : ∀ (wt : ℕ → ℝ) (hnn : ∀ j, 0 ≤ wt j) (hs : ∑ j ∈ range (n + 2), wt j = 1),
      badShare (mkLaw x wt (n + 2) hnn hs hx) c = ∑ j ∈ range (n + 2), wt j * (if m ≤ j then 1 else 0) := by
    intro wt hnn hs
    rw [badShare_eq]
    show mexp (mkW x wt (n + 2)) _ = _
    rw [mkW_mexp]
    exact sum_congr rfl fun j _ => by rw [hind]
  refine ⟨μ, ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    show mkW x wE (n + 2) p = _
    rw [mkW_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [hxj]
    simp only [hwE]
    by_cases h1 : p = c + ((j : ℝ) - m) * h <;> by_cases h2 : Even j <;> simp [h1, h2]
  · intro p
    show mkW x wO (n + 2) p = _
    rw [mkW_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [hxj]
    simp only [hwO]
    by_cases h1 : p = c + ((j : ℝ) - m) * h <;> by_cases h2 : Even j <;> simp [h1, h2]
  · intro k
    obtain ⟨P, hP, hPe⟩ := count_poly n k
    rw [countLaw_eq, countLaw_eq]
    have := hpoly P hP
    simp only [funext hPe] at this
    exact this
  · intro s
    obtain ⟨P, hP, hPe⟩ := seq_poly n s
    rw [seqLaw_eq, seqLaw_eq]
    have := hpoly P hP
    simp only [funext hPe] at this
    exact this
  · rw [hshare]
    exact sum_congr rfl fun j _ => by
      simp only [hwE]; by_cases h1 : Even j <;> by_cases h2 : m ≤ j <;> simp [h1, h2]
  · rw [hshare]
    exact sum_congr rfl fun j _ => by
      simp only [hwO]; by_cases h1 : Even j <;> by_cases h2 : m ≤ j <;> simp [h1, h2]
  · rw [badShare_eq, badShare_eq, hdiff]
    simp_rw [hind]
    rw [show ∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) / 2 ^ n * (if m ≤ j then 1 else 0)
        = (∑ j ∈ range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * (if m ≤ j then 1 else 0)) / 2 ^ n by
          rw [sum_div]; exact sum_congr rfl fun j _ => by ring,
      tail_alt n m hm1 hmn]
    ring

end AfS.Limits
