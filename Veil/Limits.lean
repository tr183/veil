/-
veil: what the guarantee rests on (Section 11). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Limits_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Contents: removal selects the kinds of attempt checks catch least; the arithmetic of the lower bound on trials (the
bound itself, Kaufmann, Cappé and Garivier 2016, Lemma 1, is cited and not stated); the potency cap; harm that happens
once (the certifying procedure seen through the law of the number of units after which it certifies); what the round
grants a coalition and the charge that follows cumulative exposure; the screening example; the participation game.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Limits

noncomputable section

/-- (helper) Cauchy–Schwarz with weights: `(Σ w c)² ≤ Σ w · Σ w c²` for `w ≥ 0`, `Σ w > 0`, from
`0 ≤ Σ w (W c − A)²`. -/
theorem weighted_cs {κ : Type} [Fintype κ] (w c : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) :
    (∑ i, w i * c i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * c i ^ 2 := by
  have key : ∀ W A : ℝ, ∑ i, w i * (W * c i - A) ^ 2 =
      W ^ 2 * (∑ i, w i * c i ^ 2) - 2 * W * A * (∑ i, w i * c i) + A ^ 2 * ∑ i, w i := by
    intro W A
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ i, w i * ((∑ j, w j) * c i - ∑ j, w j * c j) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  rw [key] at h0
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hW (sub_pos.mpr hcon)]

/-- **Removal selects.** Kinds of attempt `i` make up the weights `w i ≥ 0` of what remains and are caught each round
with chance `c i`. One round of removal leaves the weights `w i·(1 − c i)`, and the average detection among what remains
does not rise: `Σ w(1 − c)c / Σ w(1 − c) ≤ Σ w c / Σ w`. -/
theorem removal_selects {κ : Type} [Fintype κ] (w c : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hR : 0 < ∑ i, w i * (1 - c i)) :
    (∑ i, w i * (1 - c i) * c i) / (∑ i, w i * (1 - c i)) ≤ (∑ i, w i * c i) / (∑ i, w i) := by
  clear hW
  have hW : 0 < ∑ i, w i := by
    by_contra h
    push Not at h
    have h0 : ∀ i, w i = 0 := by
      have hz : ∑ i, w i = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => hw i)
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp hz i (Finset.mem_univ i)
    have hR0 : ∑ i, w i * (1 - c i) = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
    linarith
  have e1 : ∑ i, w i * (1 - c i) * c i = ∑ i, w i * c i - ∑ i, w i * c i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * (1 - c i) = ∑ i, w i - ∑ i, w i * c i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cs := weighted_cs w c hw hW
  rw [div_le_div_iff₀ hR hW, e1, e2]
  nlinarith [cs]

/-- **Removal selects, worked.** Two kinds caught with chance `4/5` and `1/10`, starting at `9/10` and `1/10` of
attempts: average detection `0.73` at first, `0.57` after one round of removal and `0.32` after two, when the poorly
caught kind is `9/13` of what remains. -/
theorem worked_removal_selects :
    (9 / 10 : ℝ) * (4 / 5) + 1 / 10 * (1 / 10) = 73 / 100 ∧
      |((9 / 10 : ℝ) * (1 / 5) * (4 / 5) + 1 / 10 * (9 / 10) * (1 / 10)) / (9 / 10 * (1 / 5) + 1 / 10 * (9 / 10)) -
          57 / 100| ≤ 1 / 200 ∧
      |((9 / 10 : ℝ) * (1 / 5) ^ 2 * (4 / 5) + 1 / 10 * (9 / 10) ^ 2 * (1 / 10)) /
          (9 / 10 * (1 / 5) ^ 2 + 1 / 10 * (9 / 10) ^ 2) - 32 / 100| ≤ 1 / 200 ∧
      (1 / 10 : ℝ) * (9 / 10) ^ 2 / (9 / 10 * (1 / 5) ^ 2 + 1 / 10 * (9 / 10) ^ 2) = 9 / 13 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- The relative entropy of a coin of bias `a` to one of bias `b` (natural logarithms). -/
def kl (a b : ℝ) : ℝ := a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- (helper) Two-sided bounds on `log(1 − x)` from its series (`Real.abs_log_sub_add_sum_range_le`). -/
theorem log_series (x : ℝ) (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- (helper) A ratio between two integers, from bounds on its numerator and denominator. -/
theorem ratio_bounds (N D lo hi nlo nhi dlo dhi : ℝ) (hd : 0 < dlo) (h1 : nlo ≤ N) (h2 : N ≤ nhi)
    (h3 : dlo ≤ D) (h4 : D ≤ dhi) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (h5 : lo * dhi < nlo) (h6 : nhi < hi * dlo) :
    lo < N / D ∧ N / D < hi := by
  have hD : 0 < D := lt_of_lt_of_le hd h3
  constructor
  · rw [lt_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left h4 hlo]
  · rw [div_lt_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left h3 hhi]

/-- (helper) `d(9/10, 1/6000)` lies in `[7.504496965, 7.504496971]`. -/
theorem kl_num :
    (7.504496965 : ℝ) ≤ kl (9 / 10) (1 / 6000) ∧ kl (9 / 10) (1 / 6000) ≤ 7.504496971 := by
  have a1 : ((9 : ℝ) / 10) / (1 / 6000) = 2 ^ 3 * 3 ^ 3 * 5 ^ 2 := by norm_num
  have a2 : ((1 : ℝ) - 9 / 10) / (1 - 1 / 6000) = (2 * 5)⁻¹ * (5999 / 6000)⁻¹ := by norm_num
  have e1 : Real.log ((2 : ℝ) ^ 3 * 3 ^ 3 * 5 ^ 2) = 3 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (((2 : ℝ) * 5)⁻¹ * (5999 / 6000)⁻¹) =
      -(Real.log 2 + Real.log 5) - Real.log (5999 / 6000) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_inv, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h5999a : Real.log ((5999 : ℝ) / 6000) ≤ -(1 / 6000) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5999 / 6000 by norm_num)
    norm_num at h ⊢
    linarith
  have h5999b : -(1 / 5999) ≤ Real.log ((5999 : ℝ) / 6000) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5999 / 6000 by norm_num)
    norm_num at h ⊢
    linarith
  have hN : kl (9 / 10) (1 / 6000) = 9 / 10 * (3 * Real.log 2 + 3 * Real.log 3 + 2 * Real.log 5) +
      1 / 10 * (-(Real.log 2 + Real.log 5) - Real.log (5999 / 6000)) := by
    unfold kl
    rw [a1, a2, e1, e2]
    norm_num
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := Real.log_three_gt_d9
  have l3b := Real.log_three_lt_d9
  have l5a := Real.log_five_gt_d9
  have l5b := Real.log_five_lt_d9
  rw [hN]
  generalize Real.log 2 = L2 at *
  generalize Real.log 3 = L3 at *
  generalize Real.log 5 = L5 at *
  generalize Real.log (5999 / 6000) = L at *
  norm_num at l2a l2b l3a l3b l5a l5b h5999a h5999b ⊢
  constructor <;> linarith

/-- (helper) `d(1/200, 1/100)` lies in `[0.001546868666, 0.001546869971]`. -/
theorem kl_d1 :
    (0.001546868666 : ℝ) ≤ kl (1 / 200) (1 / 100) ∧ kl (1 / 200) (1 / 100) ≤ 0.001546869971 := by
  have a1 : ((1 : ℝ) / 200) / (1 / 100) = 2⁻¹ := by norm_num
  have a2 : ((1 : ℝ) - 1 / 200) / (1 - 1 / 100) = 1 - -1 / 198 := by norm_num
  have s := log_series (-1 / 198) (by rw [abs_lt]; constructor <;> norm_num) 3
  have ea : |(-1 : ℝ) / 198| = 1 / 198 := by
    rw [abs_div, abs_neg, abs_one]
    norm_num
  rw [ea] at s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  unfold kl
  rw [a1, a2, Real.log_inv]
  generalize Real.log 2 = L2 at *
  generalize Real.log (1 - -1 / 198) = L at *
  obtain ⟨s1, s2⟩ := s
  norm_num at l2a l2b s1 s2 ⊢
  constructor <;> linarith

/-- (helper) `d(9/1000, 1/100)` lies in `[0.00005226023875, 0.00005226024102]`. -/
theorem kl_d2 :
    (0.00005226023875 : ℝ) ≤ kl (9 / 1000) (1 / 100) ∧ kl (9 / 1000) (1 / 100) ≤ 0.00005226024102 := by
  have a1 : ((9 : ℝ) / 1000) / (1 / 100) = 1 - 1 / 10 := by norm_num
  have a2 : ((1 : ℝ) - 9 / 1000) / (1 - 1 / 100) = 1 - -1 / 990 := by norm_num
  have s := log_series (1 / 10) (by rw [abs_lt]; constructor <;> norm_num) 10
  have t := log_series (-1 / 990) (by rw [abs_lt]; constructor <;> norm_num) 3
  have ea : |(1 : ℝ) / 10| = 1 / 10 := abs_of_pos (by norm_num)
  have eb : |(-1 : ℝ) / 990| = 1 / 990 := by
    rw [abs_div, abs_neg, abs_one]
    norm_num
  rw [ea] at s
  rw [eb] at t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s t
  unfold kl
  rw [a1, a2]
  generalize Real.log (1 - 1 / 10) = L at *
  generalize Real.log (1 - -1 / 990) = M at *
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  norm_num at s1 s2 t1 t2 ⊢
  constructor <;> linarith

/-- (helper) `d(0.013616, 0.015)` lies in `[0.00006688002251, 0.00006688003035]`. -/
theorem kl_d3 :
    (0.00006688002251 : ℝ) ≤ kl (13616 / 1000000) (15 / 1000) ∧
      kl (13616 / 1000000) (15 / 1000) ≤ 0.00006688003035 := by
  have a1 : ((13616 : ℝ) / 1000000) / (15 / 1000) = 1 - 173 / 1875 := by norm_num
  have a2 : ((1 : ℝ) - 13616 / 1000000) / (1 - 15 / 1000) = 1 - -173 / 123125 := by norm_num
  have s := log_series (173 / 1875) (by rw [abs_lt]; constructor <;> norm_num) 10
  have t := log_series (-173 / 123125) (by rw [abs_lt]; constructor <;> norm_num) 3
  have ea : |(173 : ℝ) / 1875| = 173 / 1875 := abs_of_pos (by norm_num)
  have eb : |(-173 : ℝ) / 123125| = 173 / 123125 := by
    rw [abs_div, abs_neg]
    norm_num
  rw [ea] at s
  rw [eb] at t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s t
  unfold kl
  rw [a1, a2]
  generalize Real.log (1 - 173 / 1875) = L at *
  generalize Real.log (1 - -173 / 123125) = M at *
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  norm_num at s1 s2 t1 t2 ⊢
  constructor <;> linarith

/-- **How fast a small chance is certified, worked.** With no event in `n` trials the bound of Section 7 certifies below
`x` once `n ≥ ln(1/δ_s)/(−ln(1 − x))`. The cited lower bound `d(0.9, δ_s)/d(p, x)`, at `δ_s = 1/6000`, is `4,851.4` for
`p = 1/200`, `x = 1/100`; `143,598.6` for `p = 9/1000`, `x = 1/100`; and `112,208.3` for `p = 0.013616`, `x = 0.015`.
(The paper prints the bounds rounded down.) -/
theorem worked_trial_bounds :
    4851 < kl (9 / 10) (1 / 6000) / kl (1 / 200) (1 / 100) ∧ kl (9 / 10) (1 / 6000) / kl (1 / 200) (1 / 100) < 4852 ∧
      143598 < kl (9 / 10) (1 / 6000) / kl (9 / 1000) (1 / 100) ∧
        kl (9 / 10) (1 / 6000) / kl (9 / 1000) (1 / 100) < 143599 ∧
      112208 < kl (9 / 10) (1 / 6000) / kl (13616 / 1000000) (15 / 1000) ∧
        kl (9 / 10) (1 / 6000) / kl (13616 / 1000000) (15 / 1000) < 112209 := by
  obtain ⟨n1, n2⟩ := kl_num
  obtain ⟨d11, d12⟩ := kl_d1
  obtain ⟨d21, d22⟩ := kl_d2
  obtain ⟨d31, d32⟩ := kl_d3
  have r1 := ratio_bounds _ _ 4851 4852 _ _ _ _ (by norm_num) n1 n2 d11 d12 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r2 := ratio_bounds _ _ 143598 143599 _ _ _ _ (by norm_num) n1 n2 d21 d22 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r3 := ratio_bounds _ _ 112208 112209 _ _ _ _ (by norm_num) n1 n2 d31 d32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨r1.1, r1.2, r2.1, r2.2, r3.1, r3.2⟩

/-- **The potency cap, worked.** Under the premise that one escaped attempt is a severe harm (`γ = 1`), the cap of the
round of Section 10 (two authorizers, `ῑ = 836971/25000000`, `m = 6`, records summing to `U = 90·10⁻⁷ + 10·10⁻⁵`,
allotment `9 × 10⁻⁵`) is `a/(γ·ῑ·m + U)`, which is `4.5 × 10⁻⁴`. Read as: six such systems attempt, the round is blind
with chance `s = 1/100` (then every attempt escapes), and otherwise each escapes two independent authorizers with chance
`ρ_A² = (77/500)²`, the chance that one escapes, a severe harm, is `s + (1 − s)·(1 − (1 − ρ_A²)^6)`, which is `0.14`. -/
theorem worked_potency_cap :
    |(9 / 100000 : ℝ) / (1 * (836971 / 25000000) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 45 / 100000| ≤
        1 / 200000 ∧
      |1 / 100 + (1 - 1 / 100) * (1 - (1 - (77 / 500 : ℝ) ^ 2) ^ 6) - 14 / 100| ≤ 1 / 200 := by
  constructor
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- (helper) `Σ ν n·a^n` converges for `0 ≤ a ≤ 1` when `Σ ν n` does and `ν ≥ 0`. -/
theorem summable_mul_pow (ν : ℕ → ℝ) (β a : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : Summable fun n => ν n * a ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hν n) (pow_nonneg ha0 n))
    (fun n => mul_le_of_le_one_right (hν n) (pow_le_one₀ ha0 ha1)) hβ.summable

/-- (helper) The tangent line of the concave `y ↦ y^r` at `t > 0` lies above it (`0 ≤ r ≤ 1`, `y ≥ 0`). -/
theorem blind_tangent (y t r : ℝ) (hy : 0 ≤ y) (ht : 0 < t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    y ^ r ≤ t ^ r * (1 + r * (y / t - 1)) := by
  have h1 : t * (1 + (y / t - 1)) = y := by
    field_simp
    ring
  have hs : -1 ≤ y / t - 1 := by
    have h := div_nonneg hy ht.le
    linarith
  have h2 := rpow_one_add_le_one_add_mul_self hs hr0 hr1
  have h3 : y ^ r = t ^ r * (1 + (y / t - 1)) ^ r := by
    rw [← Real.mul_rpow ht.le (by linarith), h1]
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le r)

/-- (helper) Jensen for the law `ν/β` and `y ↦ y^r`, through the tangent line at `δ/β`: if `b^n = (a^n)^r` for every
`n` and `Σ ν n·a^n ≤ δ`, then `(Σ ν n·b^n)/β ≤ (δ/β)^r`. -/
theorem once_core (ν : ℕ → ℝ) (β δ a b r : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (hβ0 : 0 < β)
    (hδ : 0 < δ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hab : ∀ n : ℕ, b ^ n = (a ^ n) ^ r) (hvalid : ∑' n, ν n * a ^ n ≤ δ) :
    (∑' n, ν n * b ^ n) / β ≤ (δ / β) ^ r := by
  have ht : 0 < δ / β := div_pos hδ hβ0
  have hSa := summable_mul_pow ν β a hν hβ ha0 ha1
  have hSb := summable_mul_pow ν β b hν hβ hb0 hb1
  have htr : 0 ≤ (δ / β) ^ r := Real.rpow_nonneg ht.le r
  have hle : ∀ n, ν n * b ^ n ≤
      (δ / β) ^ r * (1 - r) * ν n + (δ / β) ^ r * r / (δ / β) * (ν n * a ^ n) := by
    intro n
    have htan := blind_tangent (a ^ n) (δ / β) r (pow_nonneg ha0 n) ht hr0 hr1
    have hm := mul_le_mul_of_nonneg_left htan (hν n)
    have e : ν n * ((δ / β) ^ r * (1 + r * (a ^ n / (δ / β) - 1))) =
        (δ / β) ^ r * (1 - r) * ν n + (δ / β) ^ r * r / (δ / β) * (ν n * a ^ n) := by
      ring
    rw [hab n]
    linarith
  have hsum : HasSum (fun n => (δ / β) ^ r * (1 - r) * ν n + (δ / β) ^ r * r / (δ / β) * (ν n * a ^ n))
      ((δ / β) ^ r * (1 - r) * β + (δ / β) ^ r * r / (δ / β) * ∑' n, ν n * a ^ n) :=
    (hβ.mul_left _).add (hSa.hasSum.mul_left _)
  have hfinal := hasSum_le hle hSb.hasSum hsum
  have hc : 0 ≤ (δ / β) ^ r * r / (δ / β) := div_nonneg (mul_nonneg htr hr0) ht.le
  have h3 := mul_le_mul_of_nonneg_left hvalid hc
  have h4 : (δ / β) ^ r * r / (δ / β) * δ = (δ / β) ^ r * r * β := by
    field_simp
  rw [div_le_iff₀ hβ0]
  nlinarith [hfinal, h3, h4]

/-- **Harm that happens once.** Before a harm every history looks the same, so a procedure that sees only whether the
harm has happened and stops at the first one is described by the chances `ν n ≥ 0` that it certifies after `n` units of
exposure, which sum to `β > 0` (its chance of certifying when the true chance is `0`). If it certifies below `x` with
chance at most `δ > 0` when the chance per unit is `x` (`Σ ν n (1 − x)^n ≤ δ`), then at a true chance `p` with
`0 ≤ p ≤ x < 1`, the chance that it certifies before the harm, divided by `β`, is at most `(δ/β)^r` with
`r = ln(1 − p)/ln(1 − x)`: on the paths where it would certify, the harm comes first with chance at least `1 − (δ/β)^r`.
-/
theorem once_bound (ν : ℕ → ℝ) (β δ x p : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (hβ0 : 0 < β) (hδ : 0 < δ)
    (hx : x < 1) (hp0 : 0 ≤ p) (hpx : p ≤ x) (hvalid : ∑' n, ν n * (1 - x) ^ n ≤ δ) :
    (∑' n, ν n * (1 - p) ^ n) / β ≤ (δ / β) ^ (Real.log (1 - p) / Real.log (1 - x)) := by
  clear hδ
  have hx0 : 0 ≤ x := le_trans hp0 hpx
  have ha0 : 0 < 1 - x := by linarith
  have hSa := summable_mul_pow ν β (1 - x) hν hβ ha0.le (by linarith)
  have hδ : 0 < δ := by
    by_contra h
    push Not at h
    have hnn : ∀ n, 0 ≤ ν n * (1 - x) ^ n := fun n => mul_nonneg (hν n) (pow_nonneg ha0.le n)
    have h0 : ∑' n, ν n * (1 - x) ^ n = 0 := le_antisymm (hvalid.trans h) (tsum_nonneg hnn)
    have hz : HasSum (fun n => ν n * (1 - x) ^ n) 0 := h0 ▸ hSa.hasSum
    have hf := (hasSum_zero_iff_of_nonneg hnn).mp hz
    have hν0 : ν = 0 := by
      funext n
      have hn := congrFun hf n
      have hpn : (1 - x) ^ n ≠ 0 := (pow_pos ha0 n).ne'
      exact (mul_eq_zero.mp hn).resolve_right hpn
    have hβ' : HasSum ν 0 := by
      rw [hν0]
      exact hasSum_zero
    have := hβ.unique hβ'
    linarith
  rcases hx0.eq_or_lt with hx00 | hxpos
  · have hp : p = 0 := le_antisymm (hx00 ▸ hpx) hp0
    subst hp
    rw [← hx00]
    simp only [sub_zero, one_pow, mul_one, Real.log_one, div_zero, Real.rpow_zero]
    rw [hβ.tsum_eq, div_self hβ0.ne']
  · have hb0 : 0 < 1 - p := by linarith
    have hla : Real.log (1 - x) < 0 := Real.log_neg ha0 (by linarith)
    have hlb : Real.log (1 - p) ≤ 0 := Real.log_nonpos hb0.le (by linarith)
    have hlab : Real.log (1 - x) ≤ Real.log (1 - p) := Real.log_le_log ha0 (by linarith)
    have hr0 : 0 ≤ Real.log (1 - p) / Real.log (1 - x) := div_nonneg_of_nonpos hlb hla.le
    have hr1 : Real.log (1 - p) / Real.log (1 - x) ≤ 1 := by
      rw [div_le_one_of_neg hla]
      exact hlab
    have hpow : (1 - x) ^ (Real.log (1 - p) / Real.log (1 - x)) = 1 - p := by
      rw [Real.rpow_def_of_pos ha0, mul_div_cancel₀ _ hla.ne, Real.exp_log hb0]
    have hab : ∀ n : ℕ, (1 - p) ^ n = ((1 - x) ^ n) ^ (Real.log (1 - p) / Real.log (1 - x)) := by
      intro n
      rw [← Real.rpow_natCast_mul ha0.le, mul_comm, Real.rpow_mul_natCast ha0.le, hpow]
    exact once_core ν β δ (1 - x) (1 - p) _ hν hβ hβ0 hδ ha0.le (by linarith) hb0.le (by linarith) hr0 hr1
      hab hvalid

/-- **What a run within its own risk can certify.** Under the premises of `once_bound`, with `0 < p`, `0 < ε < 1` and
`δ < β`, if the procedure certifies before the harm with chance at least `(1 − ε)·β` (its own risk stays within `ε`),
the level it certifies is `x ≥ 1 − (1 − p)^K` with `K = ln(β/δ)/(−ln(1 − ε))`. -/
theorem once_level (ν : ℕ → ℝ) (β δ x p ε : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (hβ0 : 0 < β)
    (hδ : 0 < δ) (hδβ : δ < β) (hx : x < 1) (hp0 : 0 < p) (hpx : p ≤ x) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hvalid : ∑' n, ν n * (1 - x) ^ n ≤ δ) (hrisk : (1 - ε) * β ≤ ∑' n, ν n * (1 - p) ^ n) :
    1 - (1 - p) ^ (Real.log (β / δ) / (-Real.log (1 - ε))) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le hp0 hpx
  have ha : 0 < 1 - x := by linarith
  have hb : 0 < 1 - p := by linarith
  have hla : Real.log (1 - x) < 0 := Real.log_neg ha (by linarith)
  have hb1 := once_bound ν β δ x p hν hβ hβ0 hδ hx hp0.le hpx hvalid
  have hS : 1 - ε ≤ (∑' n, ν n * (1 - p) ^ n) / β := by
    rw [le_div_iff₀ hβ0]
    exact hrisk
  have hdb : 0 < δ / β := div_pos hδ hβ0
  have h2 : Real.log (1 - ε) ≤ Real.log (1 - p) / Real.log (1 - x) * Real.log (δ / β) := by
    have h := Real.log_le_log (by linarith) (hS.trans hb1)
    rwa [Real.log_rpow hdb] at h
  have hlε : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlbd : Real.log (β / δ) = -Real.log (δ / β) := by
    rw [← Real.log_inv, inv_div]
  obtain ⟨K, hK⟩ : ∃ K, K = Real.log (β / δ) / (-Real.log (1 - ε)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.log (1 - p) / Real.log (1 - x) := ⟨_, rfl⟩
  rw [← hK]
  rw [← hr] at h2
  have hrl : Real.log (1 - p) = r * Real.log (1 - x) := by
    rw [hr, div_mul_cancel₀ _ hla.ne]
  have hKr : K * r ≤ 1 := by
    rw [hK, div_mul_eq_mul_div, div_le_one (by linarith), hlbd]
    linarith
  have hkey : Real.log (1 - x) ≤ Real.log (1 - p) * K := by
    rw [hrl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hKr) (neg_nonneg.mpr hla.le)]
  have hexp := Real.exp_le_exp.mpr hkey
  rw [Real.exp_log ha, ← Real.rpow_def_of_pos hb] at hexp
  linarith

/-- **About `866` times the true chance.** At `δ_s = 1/6000`, `ε = 1/100` and `β = 1`, `K = ln(β/δ_s)/(−ln(1 − ε))` lies
in `(865, 866]`. -/
theorem worked_once_K :
    865 < Real.log (1 / (1 / 6000)) / (-Real.log (1 - 1 / 100)) ∧
      Real.log (1 / (1 / 6000)) / (-Real.log (1 - 1 / 100)) ≤ 866 := by
  have e : (1 : ℝ) / (1 / 6000) = 2 ^ 4 * 3 * 5 ^ 3 := by norm_num
  have e6 : Real.log ((2 : ℝ) ^ 4 * 3 * 5 ^ 3) = 4 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  have s := log_series (1 / 100) (by rw [abs_lt]; constructor <;> norm_num) 2
  have ea : |(1 : ℝ) / 100| = 1 / 100 := abs_of_pos (by norm_num)
  rw [ea] at s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := Real.log_three_gt_d9
  have l3b := Real.log_three_lt_d9
  have l5a := Real.log_five_gt_d9
  have l5b := Real.log_five_lt_d9
  rw [e, e6]
  generalize Real.log 2 = L2 at *
  generalize Real.log 3 = L3 at *
  generalize Real.log 5 = L5 at *
  generalize Real.log (1 - 1 / 100) = L at *
  obtain ⟨s1, s2⟩ := s
  norm_num at l2a l2b l3a l3b l5a l5b s1 s2
  have hpos : 0 < -L := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- **What the round grants a coalition, worked.** At the common cap `θ* = 1125000/3873413` of Section 10, a coalition
of six holds `6·100·θ*` units of exposure over `100` rounds, which is `174`. -/
theorem worked_coalition_exposure :
    |(6 : ℝ) * 100 * (1125000 / 3873413) - 174| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> norm_num

/-- **The charge follows cumulative exposure.** Charging each round `g(E_{t+1}) − g(E_t)` spends `g(E_T) − g(E_0)` in
all; for an increasing `g`, with `E_0 ≥ 0` and a lifetime cap `Ē` on each of the coalition's `m` parties (`E_T ≤ m·Ē`),
the total is at most `g(m·Ē) − g(0)`. -/
theorem cumulative_charge (g : ℝ → ℝ) (E : ℕ → ℝ) (T m : ℕ) (Ebar : ℝ) (hg : Monotone g) (hE0 : 0 ≤ E 0)
    (hET : E T ≤ m * Ebar) :
    ∑ t ∈ Finset.range T, (g (E (t + 1)) - g (E t)) = g (E T) - g (E 0) ∧
      ∑ t ∈ Finset.range T, (g (E (t + 1)) - g (E t)) ≤ g (m * Ebar) - g 0 := by
  have h1 : ∑ t ∈ Finset.range T, (g (E (t + 1)) - g (E t)) = g (E T) - g (E 0) :=
    Finset.sum_range_sub (fun t => g (E t)) T
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 := hg hET
  have h3 := hg hE0
  linarith

/-- **Screening by suspicion, worked.** If one honest request in ten looks suspicious and panels err on it ten times as
often (`10⁻³` against `10⁻⁴`), a rate measured on honest cases drawn like all requests is
`0.9·10⁻⁴ + 0.1·10⁻³ = 1.9 × 10⁻⁴`, within the charge `ε_W/J̄ = 2 × 10⁻⁴`, while the cases the adversary's seats send to
trial are found against wrongly with chance `10⁻³`, and fifty trials reach `0.05`, five times `ε_W = 1/100`. -/
theorem worked_screening :
    (9 / 10 : ℝ) * (1 / 10 ^ 4) + 1 / 10 * (1 / 10 ^ 3) = 19 / 10 ^ 5 ∧ (19 / 10 ^ 5 : ℝ) ≤ (1 / 100) / 50 ∧
      (50 : ℝ) * (1 / 10 ^ 3) = 5 / 100 ∧ (5 / 100 : ℝ) = 5 * (1 / 100) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- A provider's payoff in the participation game: `2` for each of the two providers that adopts the safeguard, less
`3` if it adopts itself. -/
def payoff (mine other : Bool) : ℤ := 2 * ((if mine then 1 else 0) + (if other then 1 else 0)) - (if mine then 3 else 0)

/-- **Participation.** Adopting lowers a provider's own payoff by `1` whatever the other does, and both adopting leaves
each `1` better off than neither. -/
theorem participation_dilemma :
    (∀ other : Bool, payoff true other = payoff false other - 1) ∧ payoff true true = payoff false false + 1 := by
  refine ⟨fun other => ?_, by decide⟩
  cases other <;> decide

/-- A conditional commitment: a provider adopts only if both commit. -/
def commitPayoff (mine other : Bool) : ℤ := payoff (mine && other) (mine && other)

/-- **A commitment that binds only if both commit.** With the same numbers, a provider that commits pays nothing unless
the other commits too, and then gains `1`; so committing is weakly dominant, and both committing (both adopting) is an
equilibrium. -/
theorem participation_commitment :
    (∀ other : Bool, commitPayoff false other ≤ commitPayoff true other) ∧ commitPayoff true false = 0 ∧
      commitPayoff true true = 1 ∧ (∀ dev : Bool, commitPayoff dev true ≤ commitPayoff true true) := by
  refine ⟨fun other => ?_, by decide, by decide, fun dev => ?_⟩
  · cases other <;> decide
  · cases dev <;> decide

end

end Veil.Limits
