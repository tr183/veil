/-
Limits stated as theorems, part 1 continued: the general limit, the instance, the corollaries.
-/
import Limits.Ident

namespace AfS.Limits
open Finset Polynomial

theorem identification_limit (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ μ ν : MixLaw,
      (∀ k, countLaw μ n k = countLaw ν n k) ∧
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c - badShare ν c = (n.choose (n / 2) : ℝ) / 2 ^ n ∧
      badShare μ c ≠ badShare ν c := by
  set r := min c (1 - c) with hr
  have hr0 : 0 < r := lt_min hc0 (by linarith)
  have hrc : r ≤ c := min_le_left _ _
  have hr1 : r ≤ 1 - c := min_le_right _ _
  set h := r / (n + 2) with hh
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hh0 : 0 < h := div_pos hr0 hn2
  have hhr : (n + 2 : ℝ) * h = r := by rw [hh]; field_simp
  set m := n / 2 + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n + 1 := by omega
  have hmR : (m : ℝ) ≤ n + 1 := by exact_mod_cast hmn
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlo : 0 ≤ c - m * h := by nlinarith
  have hhi : c + ((n + 1 : ℕ) - m) * h ≤ 1 := by push_cast; nlinarith
  obtain ⟨μ, ν, -, -, hc, hs, -, -, hb⟩ := identification_construction n m c h hh0 hm1 hmn hlo hhi
  have hm' : m - 1 = n / 2 := by omega
  rw [hm'] at hb
  have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) / 2 ^ n := by
    have : 0 < n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    positivity
  rcases neg_one_pow_eq_or ℝ m with h1 | h1
  · rw [h1, one_mul] at hb
    exact ⟨μ, ν, hc, hs, hb, fun he => by rw [he, sub_self] at hb; linarith⟩
  · rw [h1, neg_one_mul] at hb
    refine ⟨ν, μ, fun k => (hc k).symm, fun s => (hs s).symm, by linarith, fun he => ?_⟩
    rw [he, sub_self] at hb; linarith

theorem choose_fact (n k : ℕ) :
    n.choose k = if k ≤ n then Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k)) else 0 := by
  split_ifs with h
  · exact Nat.choose_eq_factorial_div_factorial h
  · exact Nat.choose_eq_zero_of_lt (not_le.mp h)

theorem instance_sum_even : ∑ j ∈ range 202, (if Even j ∧ 100 ≤ j then (201).choose j else 0)
    = 938395274166559928022400141716733446440437543882977677003348 := by
  simp only [choose_fact]
  decide +kernel

theorem instance_sum_odd : ∑ j ∈ range 202, (if ¬ Even j ∧ 100 ≤ j then (201).choose j else 0)
    = 848743279457546778353683134709323383198353791729103086071348 := by
  simp only [choose_fact]
  decide +kernel

theorem identification_instance_200 :
    ∃ μ ν : MixLaw,
      (∀ p, μ.w p = ∑ j ∈ range 202,
          if p = ((100 + j : ℕ) : ℝ) / 1000 ∧ Even j then ((201).choose j : ℝ) / 2 ^ 200 else 0) ∧
      (∀ p, ν.w p = ∑ j ∈ range 202,
          if p = ((100 + j : ℕ) : ℝ) / 1000 ∧ ¬ Even j then ((201).choose j : ℝ) / 2 ^ 200 else 0) ∧
      (∀ k, countLaw μ 200 k = countLaw ν 200 k) ∧
      (∀ s : Fin 200 → Bool, seqLaw μ 200 s = seqLaw ν 200 s) ∧
      badShare μ (1 / 5) = (938395274166559928022400141716733446440437543882977677003348 : ℝ) / 2 ^ 200 ∧
      badShare ν (1 / 5) = (848743279457546778353683134709323383198353791729103086071348 : ℝ) / 2 ^ 200 ∧
      badShare μ (1 / 5) - badShare ν (1 / 5) = ((200).choose 99 : ℝ) / 2 ^ 200 ∧
      (0.5839648127 : ℝ) < badShare μ (1 / 5) ∧ badShare μ (1 / 5) < 0.5839648128 ∧
      (0.5281742395 : ℝ) < badShare ν (1 / 5) ∧ badShare ν (1 / 5) < 0.5281742396 := by
  obtain ⟨μ, ν, hμ, hν, hc, hs, hbμ, hbν, hb⟩ := identification_construction 200 100 (1 / 5) (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpt : ∀ j : ℕ, (1 / 5 : ℝ) + ((j : ℝ) - ((100 : ℕ) : ℝ)) * (1 / 1000) = ((100 + j : ℕ) : ℝ) / 1000 := by
    intro j; push_cast; ring
  have hA : badShare μ (1 / 5) = (938395274166559928022400141716733446440437543882977677003348 : ℝ) / 2 ^ 200 := by
    rw [hbμ]
    have := congrArg (fun t : ℕ => (t : ℝ) / 2 ^ 200) instance_sum_even
    rw [Nat.cast_ofNat] at this
    rw [← this, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hB : badShare ν (1 / 5) = (848743279457546778353683134709323383198353791729103086071348 : ℝ) / 2 ^ 200 := by
    rw [hbν]
    have := congrArg (fun t : ℕ => (t : ℝ) / 2 ^ 200) instance_sum_odd
    rw [Nat.cast_ofNat] at this
    rw [← this, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  refine ⟨μ, ν, fun p => ?_, fun p => ?_, hc, hs, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ p]; exact sum_congr rfl fun j _ => by rw [hpt j]
  · rw [hν p]; exact sum_congr rfl fun j _ => by rw [hpt j]
  · rw [hb, show (100 : ℕ) - 1 = 99 from rfl, show (-1 : ℝ) ^ 100 = 1 by norm_num, one_mul]
  · rw [hA]; norm_num
  · rw [hA]; norm_num
  · rw [hB]; norm_num
  · rw [hB]; norm_num

/-! ### Probability-law sanity -/

theorem w_sum_eq (μ : MixLaw) (g : ℝ → ℝ → ℝ) :
    μ.w.sum g = ∑ p ∈ μ.w.support, g p (μ.w p) := rfl

theorem mexp_nonneg (μ : MixLaw) (f : ℝ → ℝ) (hf : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ f p) :
    0 ≤ mexp μ.w f := by
  unfold mexp
  rw [w_sum_eq]
  exact sum_nonneg fun p hp => mul_nonneg (μ.nonneg p) (hf p (μ.inUnit p hp).1 (μ.inUnit p hp).2)

theorem mexp_sum_one {ι : Type*} (μ : MixLaw) (t : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ p, 0 ≤ p → p ≤ 1 → ∑ i ∈ t, f i p = 1) :
    ∑ i ∈ t, mexp μ.w (f i) = 1 := by
  unfold mexp
  simp only [w_sum_eq]
  rw [sum_comm]
  have := μ.total
  rw [w_sum_eq] at this
  rw [← this]
  exact sum_congr rfl fun p hp => by
    rw [← mul_sum, hf p (μ.inUnit p hp).1 (μ.inUnit p hp).2, mul_one]

theorem seqLaw_isProb (μ : MixLaw) (n : ℕ) :
    (∀ s, 0 ≤ seqLaw μ n s) ∧ ∑ s : Fin n → Bool, seqLaw μ n s = 1 := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [seqLaw_eq]
    exact mexp_nonneg μ _ fun p h0 h1 => prod_nonneg fun i _ => by
      split_ifs <;> linarith
  · simp only [seqLaw_eq]
    refine mexp_sum_one μ univ _ fun p _ _ => ?_
    have := (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)).symm
    rw [this]
    simp

theorem countLaw_isProb (μ : MixLaw) (n : ℕ) :
    (∀ k, 0 ≤ countLaw μ n k) ∧ ∑ k ∈ range (n + 1), countLaw μ n k = 1 := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [countLaw_eq]
    exact mexp_nonneg μ _ fun p h0 h1 => by
      have : 0 ≤ 1 - p := by linarith
      positivity
  · simp only [countLaw_eq]
    refine mexp_sum_one μ _ _ fun p _ _ => ?_
    have := (add_pow p (1 - p) n).symm
    rw [add_sub_cancel, one_pow] at this
    exact (sum_congr rfl fun k _ => by ring).trans this

theorem dataLaw_isProb (μ : MixLaw) (n m : ℕ) :
    (∀ x, 0 ≤ dataLaw μ n m x) ∧ ∑ x : Fin m → Fin n → Bool, dataLaw μ n m x = 1 := by
  refine ⟨fun x => prod_nonneg fun i _ => (seqLaw_isProb μ n).1 _, ?_⟩
  unfold dataLaw
  rw [← Fintype.prod_sum (fun (_ : Fin m) (s : Fin n → Bool) => seqLaw μ n s)]
  simp [(seqLaw_isProb μ n).2]

theorem dataLaw_eq (μ ν : MixLaw) (n : ℕ) (h : ∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s)
    (m : ℕ) (x : Fin m → Fin n → Bool) : dataLaw μ n m x = dataLaw ν n m x :=
  prod_congr rfl fun i _ => h (x i)

/-! ### Estimators -/

theorem identification_minimax (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ μ ν : MixLaw,
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c - badShare ν c = (n.choose (n / 2) : ℝ) / 2 ^ n ∧
      ∀ (T : Estimator n) (m : ℕ),
        missProb T μ c ((n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) m +
        missProb T ν c ((n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) m ≥ 1 := by
  obtain ⟨μ, ν, -, hs, hb, -⟩ := identification_limit n c hc0 hc1
  refine ⟨μ, ν, hs, hb, fun T m => ?_⟩
  have hD : ∀ x, dataLaw ν n m x = dataLaw μ n m x := fun x =>
    prod_congr rfl fun i _ => (hs (x i)).symm
  set ε := (n.choose (n / 2) : ℝ) / 2 ^ (n + 1) with hε
  have h2 : badShare μ c - badShare ν c = 2 * ε := by rw [hb, hε, pow_succ]; field_simp
  unfold missProb
  simp_rw [hD]
  rw [← sum_add_distrib, ← (dataLaw_isProb μ n m).2]
  refine sum_le_sum fun x _ => ?_
  have hx0 := (dataLaw_isProb μ n m).1 x
  have : ε ≤ |T m x - badShare μ c| ∨ ε ≤ |T m x - badShare ν c| := by
    by_contra hcon
    push Not at hcon
    have := abs_sub_lt_iff.mp hcon.1
    have := abs_sub_lt_iff.mp hcon.2
    linarith
  rcases this with h | h
  · simp only [h, ↓reduceIte]; split_ifs <;> linarith
  · simp only [h, ↓reduceIte]; split_ifs <;> linarith

theorem no_consistent_estimator (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ ∃ T : Estimator n, ∀ μ : MixLaw, Consistent T μ c := by
  rintro ⟨T, hT⟩
  obtain ⟨μ, ν, -, -, hmin⟩ := identification_minimax n c hc0 hc1
  have hε : (0 : ℝ) < (n.choose (n / 2) : ℝ) / 2 ^ (n + 1) := by
    have : 0 < n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    positivity
  have hlim := (hT μ _ hε).add (hT ν _ hε)
  rw [add_zero] at hlim
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun m => hmin T m
  linarith

end AfS.Limits
