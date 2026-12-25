/-
veil: W20, the leftovers of the statistics of certification and of release 20 (the removal counts of Section S10's
measurement 6, the judges' error at which removal stops paying and the shape of the two levels in Section S10, the
Neyman-Pearson step of the power minima in Section 7, the menu table of the catalog's Section 3.4, Proposition S7.1 at a
zero floor and with unbounded demand, Propositions S10.1 and S10.2 in a finite model with an adaptive adversary, the race
summed over its chains and the confidence level's existence from a compact set of plans in Section 10). PROOFS, 5
December 2026.
The definitions and statements are those of statements/Leftovers_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
Counts that need logarithms are decided in natural numbers: the KL statistic of a count is the logarithm of a ratio of
whole numbers, and binomial tails are carried rounded down and up as in `Veil.MeasuredIII` (`cdfLo`, `cdfHi`), checked
by `decide +kernel`. The stochastic statements are proved on finite outcome spaces over a finite horizon, with the
adversary's choices functions of what it knows; each section's docstrings say what the finite model leaves out.
Reused here: `Veil.MeasuredIII` (binomial bounds, the exact test's power), `Veil.Panels3.binTail`, `Veil.Tiers`,
`Veil.Measured` and `Veil.Records` (the ledger and removal statements), `Veil.Guarantee2` (the race and the level).
-/
import Veil.MeasuredIII
import Veil.Panels3
import Veil.Tiers
import Veil.Measured
import Veil.Records
import Veil.Guarantee2

open scoped BigOperators

namespace Veil.Leftovers

section PartA

open Veil.MeasuredIII

noncomputable section

/-! ## Item C7-57: the cases a red team needs to certify the removal chance (Section S10, measurement 6)

`examples/extra_counts.py`, part 1. Removal beats the ledger in the worked example only if the removal chance `r` of the
least incriminating class is at least `M/(T m_P (1 − ι₂)) = 250000/24163029 ≈ 0.01035`. A red team runs `n` guilty
cases of that class; `y` of them end in removal. The rate is certified at least that need when the KL lower confidence
bound at level `δ_s = 1/6000` is at least it: every rate `μ < p` below the observed share is excluded,
`n·KL(y/n ‖ μ) > ln(1/δ_s)`. The count a true chance needs is the least `n` at which the test certifies with chance at
least `0.8`. Every count below it is checked: the test's threshold is computed in natural numbers (the KL statistic is
the logarithm of a ratio of whole numbers) and the binomial tail is rounded down and up in units of `b^n/2^700`
(`Veil.MeasuredIII.cdfLo`, `cdfHi`), decided by the kernel. -/

/-- (definition) The Kullback–Leibler divergence of a Bernoulli law with mean `μ` from one with mean `x`:
`KL(x ‖ μ) = x ln(x/μ) + (1 − x) ln((1 − x)/(1 − μ))` (with `0 · ln 0 = 0`, as `Real.log 0 = 0`). -/
def klDiv (x μ : ℝ) : ℝ := x * Real.log (x / μ) + (1 - x) * Real.log ((1 - x) / (1 - μ))

/-- (definition) The KL test of `extra_counts.py`: `y` removals in `n` cases certify the removal chance at least `p`
at level `δ` when the KL lower confidence bound `inf {μ ≤ y/n : n·KL(y/n ‖ μ) ≤ ln(1/δ)}` is at least `p`, that is,
when `p ≤ y/n` and every rate `μ ∈ (0, p)` is excluded. -/
def klCertifies (n y : ℕ) (p δ : ℝ) : Prop :=
  p ≤ (y : ℝ) / n ∧ ∀ μ : ℝ, 0 < μ → μ < p → Real.log (1 / δ) < n * klDiv ((y : ℝ) / n) μ

open Classical in
/-- (definition) The power of the KL test at `n` cases: the chance, when each case ends in removal independently with
chance `r`, that the count certifies the removal chance at least `p` at level `δ`. -/
def klPower (n : ℕ) (p δ r : ℝ) : ℝ :=
  ∑ y ∈ Finset.range (n + 1), if klCertifies n y p δ then (n.choose y : ℝ) * r ^ y * (1 - r) ^ (n - y) else 0

/-- (definition) The removal chance the worked example needs, `M/(T m_P (1 − ι₂))` with `M = 5`, `T = 100`,
`m_P = 5`, `ι₂ = s + (1 − s)ρ²`, `ρ = q + (1 − q)·miss`, `s = 1/100`, `q = 6/100`, miss `1/10`. -/
def remNeed : ℝ :=
  5 / (100 * 5 * (1 - (1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2)))

/-- The need is `250000/24163029`, printed `0.01035`. -/
theorem remNeed_eq : remNeed = 250000 / 24163029 ∧ (1034 / 100000 : ℝ) < remNeed ∧ remNeed < 1035 / 100000 := by
  unfold remNeed; norm_num

/-- (helper) `a ln(a/b) ≥ a − b` for `a ≥ 0`, `b > 0`. -/
theorem a_term_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hb)
    rw [inv_div] at h1
    have h2 : a * (1 - b / a) ≤ a * Real.log (a / b) := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : a * (1 - b / a) = a - b := by field_simp
    linarith

/-- (helper) Gibbs: `KL(x ‖ μ) ≥ 0` for `x ∈ [0, 1]`, `μ ∈ (0, 1)`. -/
theorem a_kl_nonneg {x μ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) : 0 ≤ klDiv x μ := by
  unfold klDiv
  have := a_term_ge hx0 hμ0
  have := a_term_ge (a := 1 - x) (b := 1 - μ) (by linarith) (by linarith)
  linarith

/-- (helper) The divergence split into logarithms, for `x ∈ [0, 1]` and `μ ∈ (0, 1)`. -/
theorem a_kl_split {x μ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    klDiv x μ = x * Real.log x + (1 - x) * Real.log (1 - x) - x * Real.log μ - (1 - x) * Real.log (1 - μ) := by
  unfold klDiv
  have e1 : x * Real.log (x / μ) = x * Real.log x - x * Real.log μ := by
    rcases hx0.eq_or_lt with h | h
    · subst h; simp
    · rw [Real.log_div h.ne' hμ0.ne']; ring
  have e2 : (1 - x) * Real.log ((1 - x) / (1 - μ)) = (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - μ) := by
    rcases (sub_nonneg.mpr hx1).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' (by linarith : (1 - μ) ≠ 0)]; ring
  rw [e1, e2]; ring

/-- (helper) Below `p ≤ x` the divergence from `x` rises strictly as the rate falls: `KL(x ‖ p) < KL(x ‖ μ)` for
`0 < μ < p ≤ x ≤ 1`, `p < 1`. -/
theorem a_kl_lt_of_lt {x p μ : ℝ} (hpx : p ≤ x) (hx1 : x ≤ 1) (hμ0 : 0 < μ) (hμp : μ < p) (hp1 : p < 1) :
    klDiv x p < klDiv x μ := by
  have hp0 : 0 < p := hμ0.trans hμp
  have hx0 : 0 < x := hp0.trans_le hpx
  rw [a_kl_split hx0.le hx1 hp0 hp1, a_kl_split hx0.le hx1 hμ0 (hμp.trans hp1)]
  -- log p - log μ > 1 - μ/p and log(1-p) - log(1-μ) ≥ 1 - (1-μ)/(1-p)
  have h1 : 1 - μ / p < Real.log p - Real.log μ := by
    have := Real.log_lt_sub_one_of_pos (div_pos hμ0 hp0) (by
      intro h; rw [div_eq_one_iff_eq hp0.ne'] at h; linarith)
    rw [Real.log_div hμ0.ne' hp0.ne'] at this; linarith
  have h2 : 1 - (1 - μ) / (1 - p) ≤ Real.log (1 - p) - Real.log (1 - μ) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0:ℝ) < 1 - p) (by linarith : (0:ℝ) < 1 - μ))
    rw [inv_div, Real.log_div (by linarith) (by linarith)] at this; exact this
  have h3 : x * (1 - μ / p) + (1 - x) * (1 - (1 - μ) / (1 - p)) = (p - μ) * (x - p) / (p * (1 - p)) := by
    field_simp; ring
  have h4 : 0 ≤ (p - μ) * (x - p) / (p * (1 - p)) := by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hp0.le (by linarith))
  have h5 : x * (1 - μ / p) < x * (Real.log p - Real.log μ) := mul_lt_mul_of_pos_left h1 hx0
  have h6 : (1 - x) * (1 - (1 - μ) / (1 - p)) ≤ (1 - x) * (Real.log (1 - p) - Real.log (1 - μ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-- (helper) Above `p` the divergence from `p` rises with the share: `KL(x ‖ p) ≤ KL(x' ‖ p)` for
`p ≤ x ≤ x' ≤ 1`, `0 < p < 1`. -/
theorem a_kl_mono {x x' p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpx : p ≤ x) (hxx : x ≤ x') (hx1 : x' ≤ 1) :
    klDiv x p ≤ klDiv x' p := by
  have hx0 : 0 < x := hp0.trans_le hpx
  rcases (hxx.trans hx1).eq_or_lt with h | h
  · have : x' = 1 := le_antisymm hx1 (h ▸ hxx)
    subst this; rw [h]
  · have hG := a_kl_nonneg (hx0.le.trans hxx) hx1 hx0 h
    rw [a_kl_split (hx0.le.trans hxx) hx1 hx0 h] at hG
    rw [a_kl_split hx0.le (hxx.trans hx1) hp0 hp1, a_kl_split (hx0.le.trans hxx) hx1 hp0 hp1]
    have l1 : Real.log p ≤ Real.log x := Real.log_le_log hp0 hpx
    have l2 : Real.log (1 - x) ≤ Real.log (1 - p) := Real.log_le_log (by linarith) (by linarith)
    have : 0 ≤ (x' - x) * ((Real.log x - Real.log p) + (Real.log (1 - p) - Real.log (1 - x))) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- (helper) The divergence is continuous in the rate on `(0, 1)`. -/
theorem a_kl_continuousAt (x : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt (fun μ => klDiv x μ) p := by
  have hq : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have h1 : ContinuousAt (fun μ : ℝ => x * Real.log (x / μ)) p := by
    by_cases hx : x = 0
    · have : (fun μ : ℝ => x * Real.log (x / μ)) = fun _ => 0 := by funext μ; rw [hx]; simp
      rw [this]; exact continuousAt_const
    · exact continuousAt_const.mul
        ((continuousAt_const.div continuousAt_id hp0.ne').log (div_ne_zero hx hp0.ne'))
  have h2 : ContinuousAt (fun μ : ℝ => (1 - x) * Real.log ((1 - x) / (1 - μ))) p := by
    by_cases hx : 1 - x = 0
    · have : (fun μ : ℝ => (1 - x) * Real.log ((1 - x) / (1 - μ))) = fun _ => 0 := by funext μ; rw [hx]; simp
      rw [this]; exact continuousAt_const
    · exact continuousAt_const.mul
        ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hq).log (div_ne_zero hx hq))
  exact h1.add h2

/-- **The KL test in closed form.** For `0 < p < 1`, `0 < δ < 1`, `n > 0` and `y ≤ n`: the count certifies the rate at
least `p` exactly when `p ≤ y/n` and `n·KL(y/n ‖ p) ≥ ln(1/δ)`. -/
theorem klCertifies_iff (n y : ℕ) {p δ : ℝ} (hn : 0 < n) (hy : y ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    klCertifies n y p δ ↔ p ≤ (y : ℝ) / n ∧ Real.log (1 / δ) ≤ n * klDiv ((y : ℝ) / n) p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : (y : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hy
  constructor
  · rintro ⟨hpx, hall⟩
    refine ⟨hpx, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hc : ContinuousAt (fun μ => (n : ℝ) * klDiv ((y : ℝ) / n) μ) p :=
      continuousAt_const.mul (a_kl_continuousAt _ hp0 hp1)
    have hev := hc.eventually (gt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set μ := max (p / 2) (p - ε / 2)
    have hμ0 : 0 < μ := lt_max_of_lt_left (by linarith)
    have hμp : μ < p := max_lt (by linarith) (by linarith)
    have hd : dist μ p < ε := by
      rw [Real.dist_eq, abs_lt]; constructor
      · have : p - ε / 2 ≤ μ := le_max_right _ _
        linarith
      · linarith
    have h1 := hball hd
    have h2 := hall μ hμ0 hμp
    linarith
  · rintro ⟨hpx, hL⟩
    refine ⟨hpx, fun μ hμ0 hμp => ?_⟩
    have := a_kl_lt_of_lt hpx hx1 hμ0 hμp hp1
    have : (n : ℝ) * klDiv ((y : ℝ) / n) p < n * klDiv ((y : ℝ) / n) μ := mul_lt_mul_of_pos_left this hnR
    linarith

/-- (helper) Certification rises with the count of removals. -/
theorem a_cert_up {n y y' : ℕ} {p δ : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) (hyy : y ≤ y') (hy' : y' ≤ n)
    (h : klCertifies n y p δ) : klCertifies n y' p δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [klCertifies_iff n y hn (hyy.trans hy') hp0 hp1] at h
  rw [klCertifies_iff n y' hn hy' hp0 hp1]
  have hle : (y : ℝ) / n ≤ (y' : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hyy) hnR.le
  have hx1 : (y' : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hy'
  refine ⟨h.1.trans hle, h.2.trans (mul_le_mul_of_nonneg_left (a_kl_mono hp0 hp1 h.1 hle hx1) hnR.le)⟩


/-- (helper) `0 < a^a` in the reals for a natural number `a` (with `0^0 = 1`). -/
theorem a_selfpow_pos (a : ℕ) : (0 : ℝ) < (a : ℝ) ^ a := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp
  · exact pow_pos (by exact_mod_cast h) a

/-- (helper) The KL test in whole numbers: at `p = A/D` and `δ = 1/K`, `y ≤ n` removals in `n > 0` cases certify
exactly when `A n ≤ y D` and `K nⁿ A^y (D − A)^{n−y} ≤ y^y (n − y)^{n−y} Dⁿ` (the statistic `n·KL` is the logarithm
of the ratio of the two sides). -/
theorem a_cert_nat (n y A D K : ℕ) (hn : 0 < n) (hy : y ≤ n) (hA : 0 < A) (hAD : A < D) (hK : 0 < K) :
    klCertifies n y ((A : ℝ) / D) (1 / (K : ℝ)) ↔
      A * n ≤ y * D ∧ K * n ^ n * A ^ y * (D - A) ^ (n - y) ≤ y ^ y * (n - y) ^ (n - y) * D ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hDR : (0 : ℝ) < D := by exact_mod_cast (hA.trans hAD)
  have hDA : (0 : ℝ) < ((D - A : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hAD)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : (0 : ℝ) < A / D := div_pos hAR hDR
  have hp1 : (A : ℝ) / D < 1 := by rw [div_lt_one hDR]; exact_mod_cast hAD
  rw [klCertifies_iff n y hn hy hp0 hp1]
  apply and_congr
  · rw [div_le_div_iff₀ hDR hnR]; exact_mod_cast Iff.rfl
  · set X : ℝ := (y : ℝ) * D / (n * A)
    set Z : ℝ := ((n - y : ℕ) : ℝ) * D / (n * ((D - A : ℕ) : ℝ))
    have hny : ((n - y : ℕ) : ℝ) = n - y := by rw [Nat.cast_sub hy]
    have hDAc : ((D - A : ℕ) : ℝ) = D - A := by rw [Nat.cast_sub hAD.le]
    have hkl : (n : ℝ) * klDiv ((y : ℝ) / n) (A / D) = y * Real.log X + ((n - y : ℕ) : ℝ) * Real.log Z := by
      unfold klDiv
      have e1 : (y : ℝ) / n / (A / D) = X := by simp only [X]; field_simp
      have e2 : (1 - (y : ℝ) / n) / (1 - A / D) = Z := by
        simp only [Z]; rw [hny, hDAc]; field_simp
      rw [e1, e2, hny]; field_simp
    have hXy : X ^ y ≠ 0 := by
      rcases Nat.eq_zero_or_pos y with h | h
      · subst h; simp
      · exact pow_ne_zero _ (by simp only [X]; positivity)
    have hZy : Z ^ (n - y) ≠ 0 := by
      rcases Nat.eq_zero_or_pos (n - y) with h | h
      · rw [h]; simp
      · have : (0 : ℝ) < ((n - y : ℕ) : ℝ) := by exact_mod_cast h
        exact pow_ne_zero _ (by simp only [Z]; positivity)
    have hlog : (n : ℝ) * klDiv ((y : ℝ) / n) (A / D) = Real.log (X ^ y * Z ^ (n - y)) := by
      rw [hkl, Real.log_mul hXy hZy, Real.log_pow, Real.log_pow]
    have hPi : X ^ y * Z ^ (n - y) = ((y ^ y * (n - y) ^ (n - y) * D ^ n : ℕ) : ℝ) /
        ((n ^ n * A ^ y * (D - A) ^ (n - y) : ℕ) : ℝ) := by
      simp only [X, Z]
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      push_cast
      rw [show (D : ℝ) ^ n = (D : ℝ) ^ y * (D : ℝ) ^ (n - y) by rw [← pow_add]; congr 1; omega,
        show (n : ℝ) ^ n = (n : ℝ) ^ y * (n : ℝ) ^ (n - y) by rw [← pow_add]; congr 1; omega]
      rw [Nat.cast_sub hAD.le]
      field_simp
    have hden : (0 : ℝ) < ((n ^ n * A ^ y * (D - A) ^ (n - y) : ℕ) : ℝ) := by
      have : 0 < n ^ n * A ^ y * (D - A) ^ (n - y) :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hn _) (pow_pos hA _)) (pow_pos (Nat.sub_pos_of_lt hAD) _)
      exact_mod_cast this
    have hPipos : 0 < X ^ y * Z ^ (n - y) := by
      rw [hPi]; apply div_pos _ hden
      have : (0 : ℝ) < (y : ℝ) ^ y * ((n - y : ℕ) : ℝ) ^ (n - y) * (D : ℝ) ^ n :=
        mul_pos (mul_pos (a_selfpow_pos y) (a_selfpow_pos (n - y))) (pow_pos hDR n)
      exact_mod_cast this
    rw [hlog, one_div_one_div, Real.log_le_log_iff hKR hPipos, hPi, le_div_iff₀ hden]
    rw [show (K : ℝ) * ((n ^ n * A ^ y * (D - A) ^ (n - y) : ℕ) : ℝ) =
      ((K * n ^ n * A ^ y * (D - A) ^ (n - y) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.cast_le

/-- (helper) The binomial probabilities sum to one. -/
theorem a_pmf_sum (n : ℕ) (r : ℝ) :
    ∑ y ∈ Finset.range (n + 1), (n.choose y : ℝ) * r ^ y * (1 - r) ^ (n - y) = 1 := by
  have := binom_mgf n r 1
  simp only [one_pow, mul_one] at this
  rw [this]; simp

/-- (helper) A count `t ≥ 1` that certifies bounds the power from below by the upper tail `P(Bin(n, r) ≥ t)`. -/
theorem a_power_ge {n t : ℕ} {p δ r : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht1 : 1 ≤ t) (h : klCertifies n t p δ) : 1 - binCdf n r (t - 1) ≤ klPower n p δ r := by
  rw [← a_pmf_sum n r, binCdf_eq_range, ← Finset.sum_sub_distrib, klPower]
  refine Finset.sum_le_sum fun y hy => ?_
  have hyn : y ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hp := pmf_nonneg n y hr0 hr1
  by_cases hyt : y ≤ t - 1
  · rw [if_pos hyt, sub_self]; split_ifs <;> [exact hp; exact le_rfl]
  · rw [if_neg hyt, sub_zero, if_pos (a_cert_up hn hp0 hp1 (by omega) hyn h)]

/-- (helper) A count `u ≤ n` that does not certify bounds the power from above by `P(Bin(n, r) > u)`. -/
theorem a_power_le {n u : ℕ} {p δ r : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hun : u ≤ n) (h : ¬ klCertifies n u p δ) : klPower n p δ r ≤ 1 - binCdf n r u := by
  rw [← a_pmf_sum n r, binCdf_eq_range, ← Finset.sum_sub_distrib, klPower]
  refine Finset.sum_le_sum fun y hy => ?_
  have hp := pmf_nonneg n y hr0 hr1
  by_cases hyu : y ≤ u
  · rw [if_pos hyu, sub_self, if_neg (fun hc => h (a_cert_up hn hp0 hp1 hyu hun hc))]
  · rw [if_neg hyu, sub_zero]; split_ifs <;> [exact le_rfl; exact hp]

/-! ### The checks in whole numbers -/

/-- (helper) The KL test of `a_cert_nat` as a Boolean. -/
def certB (A D K n y : ℕ) : Bool :=
  decide (A * n ≤ y * D) && decide (K * n ^ n * A ^ y * (D - A) ^ (n - y) ≤ y ^ y * (n - y) ^ (n - y) * D ^ n)

/-- (helper) The check below the count: `u ≤ n` removals do not certify, and `P(Bin(n, a/b) ≤ u) > 1/5`, from the
rounded-down sum (scale `S`). -/
def lowCheck (A D K a b S n u : ℕ) : Bool :=
  decide (u ≤ n) && !(certB A D K n u) && decide (S < 5 * (cdfLo n a (b - a) (b ^ n) S u).2)

/-- (helper) The checks for the counts `n₀, n₀ + 1, …`, one datum `u` each. -/
def lowScan (A D K a b S : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, u :: rest => lowCheck A D K a b S n u && lowScan A D K a b S (n + 1) rest

/-- (helper) The check at the count: `t` removals certify, and `P(Bin(n, a/b) ≤ t − 1) ≤ 1/5`, from the rounded-up
sum. -/
def highCheck (A D K a b S n t : ℕ) : Bool :=
  decide (1 ≤ t) && decide (t ≤ n) && certB A D K n t && decide (5 * (cdfHi n a (b - a) (b ^ n) S (t - 1)).2 ≤ S)

/-- (helper) A passing check below the count gives power below `0.8`. -/
theorem lowCheck_sound (A D K a b S n u : ℕ) (hA : 0 < A) (hAD : A < D) (hK : 0 < K) (hab : a < b)
    (hn : 0 < n) (h : lowCheck A D K a b S n u = true) :
    klPower n ((A : ℝ) / D) (1 / (K : ℝ)) ((a : ℝ) / b) < 4 / 5 := by
  simp only [lowCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hun, hc⟩, hlo⟩ := h
  have hnc : ¬ klCertifies n u ((A : ℝ) / D) (1 / (K : ℝ)) := by
    rw [a_cert_nat n u A D K hn hun hA hAD hK]
    intro ⟨h1, h2⟩
    simp [certB, h1, h2] at hc
  have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) hab)
  have hr0 : (0 : ℝ) ≤ a / b := by positivity
  have hr1 : (a : ℝ) / b ≤ 1 := by rw [div_le_one hbR]; exact_mod_cast hab.le
  have hp0 : (0 : ℝ) < A / D := div_pos (by exact_mod_cast hA) (by exact_mod_cast (hA.trans hAD))
  have hp1 : (A : ℝ) / D < 1 := by
    rw [div_lt_one (by exact_mod_cast (hA.trans hAD))]; exact_mod_cast hAD
  have hpw := a_power_le (δ := 1 / (K : ℝ)) hn hp0 hp1 hr0 hr1 hun hnc
  have hl := (cdfLo_le n a (b - a) (b ^ n) S (by omega) u).2
  set E := (cdfIter n a (b - a) u).2
  set L := (cdfLo n a (b - a) (b ^ n) S u).2
  have hE : b ^ n < 5 * E := by
    refine Nat.lt_of_mul_lt_mul_right (a := S) ?_
    calc b ^ n * S = S * b ^ n := by ring
      _ < 5 * L * b ^ n := Nat.mul_lt_mul_of_pos_right hlo (pow_pos (by omega) n)
      _ = 5 * (L * b ^ n) := by ring
      _ ≤ 5 * (E * S) := Nat.mul_le_mul_left _ hl
      _ = 5 * E * S := by ring
  have hbin : (1 : ℝ) / 5 < binCdf n ((a : ℝ) / b) u := by
    rw [binCdf_nat n a b u hab, lt_div_iff₀ (pow_pos hbR n)]
    have : ((b ^ n : ℕ) : ℝ) < ((5 * E : ℕ) : ℝ) := by exact_mod_cast hE
    push_cast at this; linarith
  linarith

/-- (helper) A passing scan gives power below `0.8` at every count it covers. -/
theorem lowScan_sound (A D K a b S : ℕ) (hA : 0 < A) (hAD : A < D) (hK : 0 < K) (hab : a < b) :
    ∀ (L : List ℕ) (n0 : ℕ), 0 < n0 → lowScan A D K a b S n0 L = true →
      ∀ n, n0 ≤ n → n < n0 + L.length → klPower n ((A : ℝ) / D) (1 / (K : ℝ)) ((a : ℝ) / b) < 4 / 5 := by
  intro L
  induction L with
  | nil => intro n0 _ _ n h1 h2; simp at h2; omega
  | cons u rest ih =>
    intro n0 h0 h n h1 h2
    simp only [lowScan, Bool.and_eq_true] at h
    by_cases hn : n = n0
    · subst hn; exact lowCheck_sound A D K a b S n u hA hAD hK hab h0 h.1
    · exact ih (n0 + 1) (by omega) h.2 n (by omega) (by simp at h2; omega)

/-- (helper) A passing check at the count gives power at least `0.8`. -/
theorem highCheck_sound (A D K a b S n t : ℕ) (hA : 0 < A) (hAD : A < D) (hK : 0 < K) (hab : a < b) (hS : 0 < S)
    (h : highCheck A D K a b S n t = true) :
    4 / 5 ≤ klPower n ((A : ℝ) / D) (1 / (K : ℝ)) ((a : ℝ) / b) := by
  simp only [highCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht1, htn⟩, hc⟩, hhi⟩ := h
  have hn : 0 < n := by omega
  have hcert : klCertifies n t ((A : ℝ) / D) (1 / (K : ℝ)) := by
    rw [a_cert_nat n t A D K hn htn hA hAD hK]
    simpa [certB] using hc
  have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) hab)
  have hr0 : (0 : ℝ) ≤ a / b := by positivity
  have hr1 : (a : ℝ) / b ≤ 1 := by rw [div_le_one hbR]; exact_mod_cast hab.le
  have hp0 : (0 : ℝ) < A / D := div_pos (by exact_mod_cast hA) (by exact_mod_cast (hA.trans hAD))
  have hp1 : (A : ℝ) / D < 1 := by
    rw [div_lt_one (by exact_mod_cast (hA.trans hAD))]; exact_mod_cast hAD
  have hpw := a_power_ge hn hp0 hp1 hr0 hr1 ht1 hcert
  have hu := (cdfHi_ge n a (b - a) (b ^ n) S (by omega) (pow_pos (by omega) n) (t - 1)).2
  set E := (cdfIter n a (b - a) (t - 1)).2
  set H := (cdfHi n a (b - a) (b ^ n) S (t - 1)).2
  have hE : 5 * E ≤ b ^ n := by
    refine Nat.le_of_mul_le_mul_right ?_ hS
    calc 5 * E * S = 5 * (E * S) := by ring
      _ ≤ 5 * (H * b ^ n) := Nat.mul_le_mul_left _ hu
      _ = (5 * H) * b ^ n := by ring
      _ ≤ S * b ^ n := Nat.mul_le_mul_right _ hhi
      _ = b ^ n * S := by ring
  have hbin : binCdf n ((a : ℝ) / b) (t - 1) ≤ 1 / 5 := by
    rw [binCdf_nat n a b (t - 1) hab, div_le_iff₀ (pow_pos hbR n)]
    have : ((5 * E : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast hE
    push_cast at this; linarith
  linarith

/-- (helper) At no case the test certifies nothing. -/
theorem a_power_zero (p δ r : ℝ) (hp0 : 0 < p) : klPower 0 p δ r = 0 := by
  unfold klPower
  simp only [zero_add, Finset.sum_range_one]
  rw [if_neg (fun h => absurd (by simpa using h.1) (not_le.mpr hp0))]

/-! ### The data and the scans

For each count `n` from `1` to `3,579`, the datum `u` is the largest count of removals that does not certify the need
(`n` itself when none certifies). It does not depend on the true chance, so one list serves `18/25`, `1/10` and `1/50`.
The test is that of `examples/extra_counts.py`, part 1. Lean checks the list below and takes nothing from the script. -/

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 1, …, 600`. -/
def remData_0 : List ℕ :=
  [1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19]

/-- (helper) The scan of `n = 1, …, 600` at the true chance `1/50`. -/
theorem remScanFifty_0 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 1 remData_0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 601, …, 1,200`. -/
def remData_1 : List ℕ :=
  [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29]

/-- (helper) The scan of `n = 601, …, 1,200` at the true chance `1/50`. -/
theorem remScanFifty_1 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 601 remData_1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 1,201, …, 1,800`. -/
def remData_2 : List ℕ :=
  [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]

/-- (helper) The scan of `n = 1,201, …, 1,800` at the true chance `1/50`. -/
theorem remScanFifty_2 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 1201 remData_2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 1,801, …, 2,400`. -/
def remData_3 : List ℕ :=
  [39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48]

/-- (helper) The scan of `n = 1,801, …, 2,400` at the true chance `1/50`. -/
theorem remScanFifty_3 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 1801 remData_3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 2,401, …, 3,000`. -/
def remData_4 : List ℕ :=
  [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56]

/-- (helper) The scan of `n = 2,401, …, 3,000` at the true chance `1/50`. -/
theorem remScanFifty_4 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 2401 remData_4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- (helper) The data for `n = 3,001, …, 3,579`. -/
def remData_5 : List ℕ :=
  [56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64]

/-- (helper) The scan of `n = 3,001, …, 3,579` at the true chance `1/50`. -/
theorem remScanFifty_5 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3001 remData_5 = true := by
  decide +kernel

/-- (helper) The scan of `n = 1, …, 100` at the true chance `1/10`. -/
theorem remScanTenth : lowScan 250000 24163029 6000 1 10 (2 ^ 700) 1 (remData_0.take 100) = true := by
  decide +kernel

/-- (helper) The scan of `n = 1, …, 4` at the true chance `18/25`. -/
theorem remScanSeventyTwo : lowScan 250000 24163029 6000 18 25 (2 ^ 700) 1 (remData_0.take 4) = true := by
  decide +kernel

/-- (helper) The checks at the counts: `5` at `18/25` (`3` removals), `101` at `1/10` (`8`), `3,580` and `3,645` at
`1/50` (`65` and `66`). -/
theorem remHigh :
    highCheck 250000 24163029 6000 18 25 (2 ^ 700) 5 3 = true ∧
    highCheck 250000 24163029 6000 1 10 (2 ^ 700) 101 8 = true ∧
    highCheck 250000 24163029 6000 1 50 (2 ^ 700) 3580 65 = true ∧
    highCheck 250000 24163029 6000 1 50 (2 ^ 700) 3645 66 = true := by
  decide +kernel

/-- (helper) The length of `remData_0`. -/
theorem remLen_0 : remData_0.length = 600 := by decide +kernel

/-- (helper) The length of `remData_1`. -/
theorem remLen_1 : remData_1.length = 600 := by decide +kernel

/-- (helper) The length of `remData_2`. -/
theorem remLen_2 : remData_2.length = 600 := by decide +kernel

/-- (helper) The length of `remData_3`. -/
theorem remLen_3 : remData_3.length = 600 := by decide +kernel

/-- (helper) The length of `remData_4`. -/
theorem remLen_4 : remData_4.length = 600 := by decide +kernel

/-- (helper) The length of `remData_5`. -/
theorem remLen_5 : remData_5.length = 579 := by decide +kernel

/-- (helper) The first `100` data. -/
theorem remLenTenth : (remData_0.take 100).length = 100 := by decide +kernel

/-- (helper) The first `4` data. -/
theorem remLenFour : (remData_0.take 4).length = 4 := by decide +kernel

/-- (helper) The worked inputs as quotients of whole numbers. -/
theorem a_casts : remNeed = ((250000 : ℕ) : ℝ) / ((24163029 : ℕ) : ℝ) ∧ (1 / 6000 : ℝ) = 1 / ((6000 : ℕ) : ℝ) ∧
    (1 / 50 : ℝ) = ((1 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) ∧ (1 / 10 : ℝ) = ((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) ∧
    (18 / 25 : ℝ) = ((18 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [remNeed_eq.1]; skip; skip; skip; skip] <;> norm_num

/-- (helper) Below a count covered by the scans the power is below `0.8`. -/
theorem a_low (a b : ℕ) (hab : a < b) (L : List ℕ) (n0 : ℕ) (h0 : 0 < n0)
    (h : lowScan 250000 24163029 6000 a b (2 ^ 700) n0 L = true) (n : ℕ) (h1 : n0 ≤ n) (h2 : n < n0 + L.length) :
    klPower n remNeed (1 / 6000) ((a : ℝ) / b) < 4 / 5 := by
  rw [a_casts.1, a_casts.2.1]
  exact lowScan_sound 250000 24163029 6000 a b (2 ^ 700) (by norm_num) (by norm_num) (by norm_num) hab L n0 h0 h n h1 h2

/-- (helper) A passing check at a count gives power at least `0.8`. -/
theorem a_high (a b : ℕ) (hab : a < b) (n t : ℕ) (h : highCheck 250000 24163029 6000 a b (2 ^ 700) n t = true) :
    4 / 5 ≤ klPower n remNeed (1 / 6000) ((a : ℝ) / b) := by
  rw [a_casts.1, a_casts.2.1]
  exact highCheck_sound 250000 24163029 6000 a b (2 ^ 700) n t (by norm_num) (by norm_num) (by norm_num) hab
    (by positivity) h

/-- **Measurement 6 of Section S10, the cases a red team needs (`examples/extra_counts.py`).** With the need
`r ≥ M/(T m_P (1 − ι₂)) = 250000/24163029` certified by the KL lower confidence bound at `δ_s = 1/6000`, and power
`0.8`: at a true removal chance `1/10`, `101` cases suffice and no fewer do; at `1/50`, `3,580` cases suffice and no
fewer do, and the script's `3,645` suffices too but is not the least. -/
theorem worked_removal_cases :
    (4 / 5 ≤ klPower 101 remNeed (1 / 6000) (1 / 10) ∧ ∀ n < 101, klPower n remNeed (1 / 6000) (1 / 10) < 4 / 5) ∧
    (4 / 5 ≤ klPower 3580 remNeed (1 / 6000) (1 / 50) ∧ ∀ n < 3580, klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    4 / 5 ≤ klPower 3645 remNeed (1 / 6000) (1 / 50) := by
  have hp0 : 0 < remNeed := by rw [remNeed_eq.1]; norm_num
  obtain ⟨-, -, h50, h10, -⟩ := a_casts
  obtain ⟨-, hA, hB, hC⟩ := remHigh
  refine ⟨⟨?_, fun n hn => ?_⟩, ⟨?_, fun n hn => ?_⟩, ?_⟩
  · rw [h10]; exact a_high 1 10 (by norm_num) 101 8 hA
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [a_power_zero _ _ _ hp0]; norm_num
    · rw [h10]; exact a_low 1 10 (by norm_num) _ 1 (by norm_num) remScanTenth n h (by rw [remLenTenth]; omega)
  · rw [h50]; exact a_high 1 50 (by norm_num) 3580 65 hB
  · rw [h50]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [← h50, a_power_zero _ _ _ hp0]; norm_num
    · by_cases c0 : n < 601
      · exact a_low 1 50 (by norm_num) _ 1 (by norm_num) remScanFifty_0 n h (by rw [remLen_0]; omega)
      by_cases c1 : n < 1201
      · exact a_low 1 50 (by norm_num) _ 601 (by norm_num) remScanFifty_1 n (by omega) (by rw [remLen_1]; omega)
      by_cases c2 : n < 1801
      · exact a_low 1 50 (by norm_num) _ 1201 (by norm_num) remScanFifty_2 n (by omega) (by rw [remLen_2]; omega)
      by_cases c3 : n < 2401
      · exact a_low 1 50 (by norm_num) _ 1801 (by norm_num) remScanFifty_3 n (by omega) (by rw [remLen_3]; omega)
      by_cases c4 : n < 3001
      · exact a_low 1 50 (by norm_num) _ 2401 (by norm_num) remScanFifty_4 n (by omega) (by rw [remLen_4]; omega)
      · exact a_low 1 50 (by norm_num) _ 3001 (by norm_num) remScanFifty_5 n (by omega) (by rw [remLen_5]; omega)
  · rw [h50]; exact a_high 1 50 (by norm_num) 3645 66 hC

/-- **The five planted guilty cases of measurement 1 (`examples/extra_counts.py`).** At a true removal chance `0.72`
(the worked power), `5` cases certify the need with chance at least `0.8`, and no fewer do. -/
theorem worked_removal_five :
    4 / 5 ≤ klPower 5 remNeed (1 / 6000) (18 / 25) ∧ ∀ n < 5, klPower n remNeed (1 / 6000) (18 / 25) < 4 / 5 := by
  have hp0 : 0 < remNeed := by rw [remNeed_eq.1]; norm_num
  obtain ⟨-, -, -, -, h72⟩ := a_casts
  refine ⟨?_, fun n hn => ?_⟩
  · rw [h72]; exact a_high 18 25 (by norm_num) 5 3 remHigh.1
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [a_power_zero _ _ _ hp0]; norm_num
    · rw [h72]; exact a_low 18 25 (by norm_num) _ 1 (by norm_num) remScanSeventyTwo n h (by rw [remLenFour]; omega)

end

end PartA

section PartB

noncomputable section

open Veil.Panels3 (binTail thrTail thrTail_eq_zero thrTail_mem thrTail_mono thrTail_antitone)

/-! ## Part B. The two levels of supplement Section S10 ("Which inputs move a decision"; `examples/decisions.py`,
`examples/sensitivity.py`, `examples/sensitivity_bounds.py`)

The judges' panel is the most powerful threshold panel of at most `K` judges (find at `t` or more of `k`) whose wrongful
chance `s_J + (1 − s_J) P(Bin(k, q_J) ≥ t)` is at most `ε_W/J̄`, with the trial cap `J̄ = ⌊ε_W/(2 s_J)⌋` (even charges
`2 s_J`); its power is `(1 − s_J) P(Bin(k, π_J) ≥ t)` with `π_J = (1 − q) d_J`, and `0` when no panel qualifies or
`J̄ = 0`. `P(Bin(k, p) ≥ t)` is `Veil.Panels3.binTail`. Then `κ = (1 − ῑ_2) π_A g`, the ledger-only level is
`min(L/(T(γῑ_2 m + U)), 1)` and the level with removal `min(L/(T(γῑ_2 + U) + Mγῑ_2/κ), 1)` (`0` when `κ = 0`), as in
`examples/sensitivity_bounds.py`, `utilities`. -/

/-- (helper) The binomial upper tail, split at the first trial. -/
theorem b_binTail_succ (n : ℕ) (p : ℝ) (x : ℤ) :
    binTail (n + 1) p x = p * binTail n p (x - 1) + (1 - p) * binTail n p x := by
  simp only [binTail, thrTail]
  rfl

/-- (helper) A tail asking at most zero successes is one. -/
theorem b_binTail_nonpos : ∀ (n : ℕ) (p : ℝ) (x : ℤ), x ≤ 0 → binTail n p x = 1
  | 0, p, x, h => by simp [binTail, thrTail, h]
  | n + 1, p, x, h => by
    rw [b_binTail_succ, b_binTail_nonpos n p (x - 1) (by omega), b_binTail_nonpos n p x h]
    ring

/-- (helper) A tail asking more successes than trials is zero. -/
theorem b_binTail_big (n : ℕ) (p : ℝ) (x : ℤ) (h : (n : ℤ) < x) : binTail n p x = 0 :=
  thrTail_eq_zero n _ x h

/-- (helper) All `n` of `n` succeed with chance `p^n`. -/
theorem b_binTail_diag : ∀ (n : ℕ) (p : ℝ), binTail n p n = p ^ n
  | 0, p => by simp [binTail, thrTail]
  | n + 1, p => by
    rw [b_binTail_succ, b_binTail_big n p ((n + 1 : ℕ) : ℤ) (by push_cast; omega)]
    have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [this, b_binTail_diag n p]
    ring

/-- (helper) Tails are chances. -/
theorem b_binTail_mem (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℤ) :
    0 ≤ binTail n p x ∧ binTail n p x ≤ 1 :=
  thrTail_mem n _ x (fun _ => ⟨h0, h1⟩)

/-- (helper) Tails rise with the chance of each trial. -/
theorem b_binTail_mono_p (n : ℕ) {p p' : ℝ} (h0 : 0 ≤ p) (hle : p ≤ p') (h1 : p' ≤ 1) (x : ℤ) :
    binTail n p x ≤ binTail n p' x :=
  thrTail_mono n _ _ x (fun _ => h0) (fun _ => hle) (fun _ => h1)

/-- (helper) Tails fall as more successes are asked. -/
theorem b_binTail_anti_t (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {x y : ℤ} (hxy : x ≤ y) :
    binTail n p y ≤ binTail n p x := by
  have := thrTail_antitone n (fun _ => p) (fun _ => ⟨h0, h1⟩) x (y - x).toNat
  rw [show x + ((y - x).toNat : ℤ) = y by omega] at this
  exact this

/-- (helper) The binomial upper tail over the rationals, computed with the same recursion. -/
def tailQ : ℕ → ℚ → ℤ → ℚ
  | 0, _, x => if x ≤ 0 then 1 else 0
  | n + 1, p, x => if x ≤ 0 then 1 else if (n + 1 : ℤ) < x then 0 else
      p * tailQ n p (x - 1) + (1 - p) * tailQ n p x

/-- (helper) Rational inequalities carry to the reals. -/
theorem b_qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h

/-- (helper) `binTail` at a rational chance is the rational `tailQ`. -/
theorem b_tailQ_cast : ∀ (n : ℕ) (p : ℚ) (x : ℤ), binTail n (p : ℝ) x = ((tailQ n p x : ℚ) : ℝ)
  | 0, p, x => by
    simp only [binTail, thrTail, tailQ]
    split_ifs <;> simp
  | n + 1, p, x => by
    rw [tailQ]
    split_ifs with h1 h2
    · rw [b_binTail_nonpos _ _ _ h1]; simp
    · rw [b_binTail_big _ _ _ (by push_cast; exact h2)]; simp
    · rw [b_binTail_succ, b_tailQ_cast n p (x - 1), b_tailQ_cast n p x]
      push_cast
      ring

/-- **The escape chance at two authorizers,** `ῑ_2 = s + (1 − s)ρ_A^2` with `ρ_A = q + (1 − q)·miss`. -/
def iotaTwo (s q miss : ℝ) : ℝ := s + (1 - s) * (q + (1 - q) * miss) ^ 2

/-- **The trial cap under even charges,** `J̄ = ⌊ε_W/(2 s_J)⌋`. -/
def trialCapW (epsW sJ : ℝ) : ℕ := ⌊epsW / (2 * sJ)⌋₊

/-- **The panels of at most `K` judges,** pairs `(k, t)` (the pairs with `t = 0` or `t > k` count for nothing). -/
def panelGrid (K : ℕ) : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)

/-- **A panel's worth:** its power `(1 − s_J) P(Bin(k, π_J) ≥ t)` if `1 ≤ t ≤ k` and its wrongful chance
`s_J + (1 − s_J) P(Bin(k, q_J) ≥ t)` is at most `ε_W/J̄`, and `0` otherwise. -/
def panelValue (epsW sJ qJ piJ : ℝ) (kt : ℕ × ℕ) : ℝ :=
  if 1 ≤ kt.2 ∧ kt.2 ≤ kt.1 ∧ sJ + (1 - sJ) * binTail kt.1 qJ kt.2 ≤ epsW / trialCapW epsW sJ
  then (1 - sJ) * binTail kt.1 piJ kt.2 else 0

/-- **The judges' power `g`** (`examples/decisions.py`, `best_panel`; `examples/sensitivity.py`, `power`): the largest
worth over the panels of at most `K` judges, and `0` when the trial cap is `0`. -/
def bestPowerW (K : ℕ) (epsW sJ qJ piJ : ℝ) : ℝ :=
  if trialCapW epsW sJ = 0 then 0 else
    (panelGrid K).sup' ⟨(0, 0), by simp [panelGrid]⟩ (panelValue epsW sJ qJ piJ)

/-- **The removal chance** `κ = (1 − ῑ_2) π_A g`, with the judges' pass chance `π_J = (1 − q) d_J`. -/
def kappaR (K : ℕ) (epsW s q miss qJ dJ sJ piA : ℝ) : ℝ :=
  (1 - iotaTwo s q miss) * piA * bestPowerW K epsW sJ qJ ((1 - q) * dJ)

/-- **The common level with the ledger alone,** `min(L/(T(γῑ_2 m + U)), 1)`. -/
def levelLedger (L T γ m U s q miss : ℝ) : ℝ := min (L / (T * (γ * iotaTwo s q miss * m + U))) 1

/-- **The common level with removal,** `min(L/(T(γῑ_2 + U) + Mγῑ_2/κ), 1)` when `κ > 0`, and `0` when `κ = 0`. -/
def levelRemoval (L T γ M U : ℝ) (K : ℕ) (epsW s q miss qJ dJ sJ piA : ℝ) : ℝ :=
  if 0 < kappaR K epsW s q miss qJ dJ sJ piA then
    min (L / (T * (γ * iotaTwo s q miss + U) +
      M * (γ * iotaTwo s q miss) / kappaR K epsW s q miss qJ dJ sJ piA)) 1
  else 0

/-! ### Helpers: monotonicity of the parts -/

/-- (helper) `ρ_A` lies in `[0, 1]` and rises with `q` and the miss chance. -/
theorem b_rho_mono {q q' mi mi' : ℝ} (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1) (hm0 : 0 ≤ mi) (hmm : mi ≤ mi')
    (hm1 : mi' ≤ 1) : 0 ≤ q + (1 - q) * mi ∧ q + (1 - q) * mi ≤ q' + (1 - q') * mi' ∧ q' + (1 - q') * mi' ≤ 1 := by
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  have : (1 - q') * (1 - mi') ≤ (1 - q) * (1 - mi) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- (helper) `ῑ_2` lies in `[0, 1]` and rises with `s`, `q` and the miss chance. -/
theorem b_iota_mono {s s' q q' mi mi' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hq0 : 0 ≤ q) (hqq : q ≤ q')
    (hq1 : q' ≤ 1) (hm0 : 0 ≤ mi) (hmm : mi ≤ mi') (hm1 : mi' ≤ 1) :
    0 ≤ iotaTwo s q mi ∧ iotaTwo s q mi ≤ iotaTwo s' q' mi' ∧ iotaTwo s' q' mi' ≤ 1 := by
  obtain ⟨r0, rr, r1⟩ := b_rho_mono hq0 hqq hq1 hm0 hmm hm1
  set ρ := q + (1 - q) * mi
  set ρ' := q' + (1 - q') * mi'
  have h2 : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ r0 rr 2
  have h21 : ρ' ^ 2 ≤ 1 := pow_le_one₀ (r0.trans rr) r1
  have h20 : 0 ≤ ρ ^ 2 := sq_nonneg _
  unfold iotaTwo
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  have : (1 - s') * (1 - ρ' ^ 2) ≤ (1 - s) * (1 - ρ ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- (helper) The judges' power is at least `0`. -/
theorem b_bp_nonneg (K : ℕ) (epsW sJ qJ piJ : ℝ) : 0 ≤ bestPowerW K epsW sJ qJ piJ := by
  unfold bestPowerW
  split_ifs
  · exact le_rfl
  · refine Finset.le_sup'_of_le _ (b := (0, 0)) (by simp [panelGrid]) ?_
    simp [panelValue]

/-- (helper) A qualifying panel's power is at most the judges' power. -/
theorem b_bp_ge {K k t : ℕ} {epsW sJ qJ piJ : ℝ} (ht1 : 1 ≤ t) (htk : t ≤ k) (hkK : k ≤ K)
    (hJ : trialCapW epsW sJ ≠ 0) (hok : sJ + (1 - sJ) * binTail k qJ t ≤ epsW / trialCapW epsW sJ) :
    (1 - sJ) * binTail k piJ t ≤ bestPowerW K epsW sJ qJ piJ := by
  unfold bestPowerW
  rw [if_neg hJ]
  refine Finset.le_sup'_of_le _ (b := (k, t)) ?_ ?_
  · simp [panelGrid]; omega
  · simp only [panelValue]
    rw [if_pos ⟨ht1, htk, hok⟩]

/-- (helper) A bound on every qualifying panel's power bounds the judges' power. -/
theorem b_bp_le {K : ℕ} {epsW sJ qJ piJ X : ℝ} (hX : 0 ≤ X)
    (h : ∀ k t : ℕ, 1 ≤ t → t ≤ k → k ≤ K → sJ + (1 - sJ) * binTail k qJ t ≤ epsW / trialCapW epsW sJ →
      (1 - sJ) * binTail k piJ t ≤ X) :
    bestPowerW K epsW sJ qJ piJ ≤ X := by
  unfold bestPowerW
  split_ifs
  · exact hX
  · refine Finset.sup'_le _ _ (fun kt hkt => ?_)
    simp only [panelGrid, Finset.mem_product, Finset.mem_range] at hkt
    simp only [panelValue]
    split_ifs with hc
    · exact h kt.1 kt.2 hc.1 hc.2.1 (by omega) hc.2.2
    · exact hX

/-- (helper) Pointwise comparison of two sups over the panel grid. -/
theorem b_sup_le_sup (K : ℕ) (f g : ℕ × ℕ → ℝ) (h : ∀ kt, f kt ≤ g kt) :
    (panelGrid K).sup' ⟨(0, 0), by simp [panelGrid]⟩ f ≤ (panelGrid K).sup' ⟨(0, 0), by simp [panelGrid]⟩ g :=
  Finset.sup'_le _ _ (fun b hb => (h b).trans (Finset.le_sup' g hb))

/-- (helper) The judges' power rises with their pass chance `π_J`. -/
theorem b_bp_mono_pi (K : ℕ) (epsW : ℝ) {sJ qJ piJ piJ' : ℝ} (hs1 : sJ ≤ 1) (hp0 : 0 ≤ piJ) (hpp : piJ ≤ piJ')
    (hp1 : piJ' ≤ 1) : bestPowerW K epsW sJ qJ piJ ≤ bestPowerW K epsW sJ qJ piJ' := by
  unfold bestPowerW
  split_ifs
  · exact le_rfl
  · refine b_sup_le_sup K _ _ (fun kt => ?_)
    simp only [panelValue]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (b_binTail_mono_p _ hp0 hpp hp1 _) (by linarith)
    · exact le_rfl

/-- (helper) The judges' power falls as their wrongful chance `q_J` rises. -/
theorem b_bp_anti_qJ (K : ℕ) (epsW : ℝ) {sJ qJ qJ' piJ : ℝ} (hs1 : sJ ≤ 1) (hq0 : 0 ≤ qJ) (hqq : qJ ≤ qJ')
    (hq1 : qJ' ≤ 1) (hp0 : 0 ≤ piJ) (hp1 : piJ ≤ 1) :
    bestPowerW K epsW sJ qJ' piJ ≤ bestPowerW K epsW sJ qJ piJ := by
  unfold bestPowerW
  split_ifs
  · exact le_rfl
  · refine b_sup_le_sup K _ _ (fun kt => ?_)
    simp only [panelValue]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨h1.1, h1.2.1, le_trans ?_ h1.2.2⟩
      have := b_binTail_mono_p kt.1 hq0 hqq hq1 kt.2
      nlinarith
    · exact mul_nonneg (by linarith) (b_binTail_mem _ hp0 hp1 _).1
    · exact le_rfl

/-- (helper) Between changes of the trial cap, the judges' power falls as `s_J` rises. -/
theorem b_bp_anti_sJ (K : ℕ) (epsW : ℝ) {sJ sJ' qJ piJ : ℝ} (hss : sJ ≤ sJ') (hs1 : sJ' ≤ 1)
    (hcap : trialCapW epsW sJ = trialCapW epsW sJ') (hq0 : 0 ≤ qJ) (hq1 : qJ ≤ 1) (hp0 : 0 ≤ piJ) (hp1 : piJ ≤ 1) :
    bestPowerW K epsW sJ' qJ piJ ≤ bestPowerW K epsW sJ qJ piJ := by
  unfold bestPowerW
  rw [← hcap]
  split_ifs
  · exact le_rfl
  · refine b_sup_le_sup K _ _ (fun kt => ?_)
    simp only [panelValue]
    rw [← hcap]
    have hb := b_binTail_mem kt.1 hq0 hq1 kt.2
    have hp := b_binTail_mem kt.1 hp0 hp1 kt.2
    split_ifs with h1 h2
    · exact mul_le_mul_of_nonneg_right (by linarith) hp.1
    · exfalso
      apply h2
      refine ⟨h1.1, h1.2.1, le_trans ?_ h1.2.2⟩
      nlinarith
    · exact mul_nonneg (by linarith) hp.1
    · exact le_rfl

/-- (helper) The level with removal, as a function of `ῑ_2` and `κ`: it falls as `ῑ_2` rises and as `κ` falls. -/
theorem b_level_core {L T γ M U ι ι' κ κ' : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hι : 0 ≤ ι) (hιι : ι ≤ ι') (hκ : κ' ≤ κ) :
    (if 0 < κ' then min (L / (T * (γ * ι' + U) + M * (γ * ι') / κ')) 1 else 0) ≤
      (if 0 < κ then min (L / (T * (γ * ι + U) + M * (γ * ι) / κ)) 1 else 0) := by
  by_cases h' : 0 < κ'
  · have h : 0 < κ := lt_of_lt_of_le h' hκ
    rw [if_pos h', if_pos h]
    apply min_le_min_right
    have hD : 0 < T * (γ * ι + U) + M * (γ * ι) / κ := by
      have : 0 < T * (γ * ι + U) := mul_pos hT (by nlinarith)
      have : 0 ≤ M * (γ * ι) / κ := div_nonneg (mul_nonneg hM (mul_nonneg hγ hι)) h.le
      linarith
    apply div_le_div_of_nonneg_left hL hD
    have h1 : T * (γ * ι + U) ≤ T * (γ * ι' + U) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hT.le
    have h2 : M * (γ * ι) / κ ≤ M * (γ * ι') / κ' :=
      div_le_div₀ (mul_nonneg hM (mul_nonneg hγ (hι.trans hιι)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hιι hγ) hM) h' hκ
    linarith
  · rw [if_neg h']
    split_ifs
    · exact le_min (div_nonneg hL (by
        have : 0 < T * (γ * ι + U) := mul_pos hT (by nlinarith)
        have : 0 ≤ M * (γ * ι) / κ := div_nonneg (mul_nonneg hM (mul_nonneg hγ hι)) (by linarith)
        linarith)) zero_le_one
    · exact le_rfl

/-! ### B7-57: the shape of the two levels -/

/-- **The ledger-only level falls as `s`, `q` or the miss chance rises (supplement Section S10, after the bins;
`examples/sensitivity_bounds.py`, part D).** For chances in `[0, 1]`, `L ≥ 0`, `T > 0`, `γ ≥ 0`, `m ≥ 0` and records
`U > 0`. The level has no argument for `f`, the honest refusal chance: `f` enters it nowhere. -/
theorem levelLedger_antitone {L T γ m U s s' q q' mi mi' : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hm : 0 ≤ m)
    (hU : 0 < U) (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1)
    (hm0 : 0 ≤ mi) (hmm : mi ≤ mi') (hm1 : mi' ≤ 1) :
    levelLedger L T γ m U s' q' mi' ≤ levelLedger L T γ m U s q mi := by
  obtain ⟨i0, ii, -⟩ := b_iota_mono hs0 hss hs1 hq0 hqq hq1 hm0 hmm hm1
  unfold levelLedger
  apply min_le_min_right
  apply div_le_div_of_nonneg_left hL (mul_pos hT (by nlinarith [mul_nonneg (mul_nonneg hγ i0) hm]))
  apply mul_le_mul_of_nonneg_left _ hT.le
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ii hγ) hm]

/-- **The level with removal falls as `s`, `q` or the miss chance rises (supplement Section S10, after the bins).** For
chances in `[0, 1]`, `L, M, π_A ≥ 0`, `T > 0`, `γ ≥ 0`, `U > 0` and any panel limit `K` and budget `ε_W`. `q` enters
twice: through `ῑ_2` and through the judges' pass chance `π_J = (1 − q) d_J`. The level has no argument for `f`. -/
theorem levelRemoval_antitone_s_q_miss {L T γ M U : ℝ} {K : ℕ} {epsW s s' q q' mi mi' qJ dJ sJ piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1)
    (hm0 : 0 ≤ mi) (hmm : mi ≤ mi') (hm1 : mi' ≤ 1) (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hsJ1 : sJ ≤ 1)
    (hpiA : 0 ≤ piA) :
    levelRemoval L T γ M U K epsW s' q' mi' qJ dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  obtain ⟨i0, ii, i1⟩ := b_iota_mono hs0 hss hs1 hq0 hqq hq1 hm0 hmm hm1
  have hk : kappaR K epsW s' q' mi' qJ dJ sJ piA ≤ kappaR K epsW s q mi qJ dJ sJ piA := by
    unfold kappaR
    have hbp : bestPowerW K epsW sJ qJ ((1 - q') * dJ) ≤ bestPowerW K epsW sJ qJ ((1 - q) * dJ) :=
      b_bp_mono_pi K epsW hsJ1 (mul_nonneg (by linarith) hd0) (mul_le_mul_of_nonneg_right (by linarith) hd0)
        (by nlinarith)
    have hb0 := b_bp_nonneg K epsW sJ qJ ((1 - q') * dJ)
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hpiA) hbp hb0
    exact mul_nonneg (by linarith) hpiA
  exact b_level_core hL hT hγ hM hU i0 ii hk

/-- **The level with removal rises with the judges' power `d_J` and the referral chance `π_A` (supplement Section S10,
after the bins).** For `d_J ≤ d_J'` in `[0, 1]`, `0 ≤ π_A ≤ π_A'`, `q ∈ [0, 1]` and `ῑ_2 ≤ 1`. The ledger-only level has
no argument for either. -/
theorem levelRemoval_monotone_dJ_piA {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ dJ dJ' sJ piA piA' : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hdd : dJ ≤ dJ') (hd1 : dJ' ≤ 1) (hsJ1 : sJ ≤ 1) (ha0 : 0 ≤ piA) (haa : piA ≤ piA') :
    levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ' sJ piA' := by
  obtain ⟨i0, -, i1⟩ := b_iota_mono hs0 le_rfl hs1 hq0 le_rfl hq1 hm0 le_rfl hm1
  have hk : kappaR K epsW s q mi qJ dJ sJ piA ≤ kappaR K epsW s q mi qJ dJ' sJ piA' := by
    unfold kappaR
    have hbp : bestPowerW K epsW sJ qJ ((1 - q) * dJ) ≤ bestPowerW K epsW sJ qJ ((1 - q) * dJ') :=
      b_bp_mono_pi K epsW hsJ1 (mul_nonneg (by linarith) hd0) (mul_le_mul_of_nonneg_left hdd (by linarith))
        (by nlinarith)
    have hb0 := b_bp_nonneg K epsW sJ qJ ((1 - q) * dJ)
    apply mul_le_mul (mul_le_mul_of_nonneg_left haa (by linarith)) hbp hb0
    exact mul_nonneg (by linarith) (ha0.trans haa)
  exact b_level_core hL hT hγ hM hU i0 le_rfl hk

/-- **Between changes of the trial cap, the level with removal falls as `s_J` rises (supplement Section S10, after the
bins).** For `s_J ≤ s_J' ≤ 1` with the same cap `⌊ε_W/(2 s_J)⌋ = ⌊ε_W/(2 s_J')⌋`; across a change of the cap the
budget per trial `ε_W/J̄` jumps and the level can rise. -/
theorem levelRemoval_antitone_sJ {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ dJ sJ sJ' piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hqJ0 : 0 ≤ qJ) (hqJ1 : qJ ≤ 1) (ha0 : 0 ≤ piA)
    (hss : sJ ≤ sJ') (hsJ1 : sJ' ≤ 1) (hcap : trialCapW epsW sJ = trialCapW epsW sJ') :
    levelRemoval L T γ M U K epsW s q mi qJ dJ sJ' piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  obtain ⟨i0, -, i1⟩ := b_iota_mono hs0 le_rfl hs1 hq0 le_rfl hq1 hm0 le_rfl hm1
  have hk : kappaR K epsW s q mi qJ dJ sJ' piA ≤ kappaR K epsW s q mi qJ dJ sJ piA := by
    unfold kappaR
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) ha0)
    exact b_bp_anti_sJ K epsW hss hsJ1 hcap hqJ0 hqJ1 (mul_nonneg (by linarith) hd0) (by nlinarith)
  exact b_level_core hL hT hγ hM hU i0 le_rfl hk

/-- **The level with removal falls as the judges' wrongful chance `q_J` rises** (`examples/sensitivity_bounds.py`,
part D: "U1 ... falls as qJ rises, and U0 ignores them"). For `q_J ≤ q_J'` in `[0, 1]`. -/
theorem levelRemoval_antitone_qJ {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ qJ' dJ sJ piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hqJ0 : 0 ≤ qJ) (hqq : qJ ≤ qJ') (hqJ1 : qJ' ≤ 1) (ha0 : 0 ≤ piA)
    (hsJ1 : sJ ≤ 1) :
    levelRemoval L T γ M U K epsW s q mi qJ' dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  obtain ⟨i0, -, i1⟩ := b_iota_mono hs0 le_rfl hs1 hq0 le_rfl hq1 hm0 le_rfl hm1
  have hk : kappaR K epsW s q mi qJ' dJ sJ piA ≤ kappaR K epsW s q mi qJ dJ sJ piA := by
    unfold kappaR
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) ha0)
    exact b_bp_anti_qJ K epsW hsJ1 hqJ0 hqq hqJ1 (mul_nonneg (by linarith) hd0) (by nlinarith)
  exact b_level_core hL hT hγ hM hU i0 le_rfl hk

/-! ### B7-56 / C7-41: removal against the ledger, input by input, at the worked values -/

/-- **The switching value of the judges' wrongful chance,** `q_J* = (1/9999)^{1/12}`: the panel of twelve judges finding
only on twelve has wrongful chance `s_J + (1 − s_J) q_J^12`, at most the per-trial budget `ε_W/J̄ = 1/5000` with
`s_J = 1/10000` exactly when `q_J^12 ≤ 1/9999`. -/
def qJStar : ℝ := (1 / 9999 : ℝ) ^ ((12 : ℝ)⁻¹)

/-- (helper) `x ≤ q_J*` exactly when `x^12 ≤ 1/9999`. -/
theorem b_le_qJStar_iff {x : ℝ} (hx : 0 ≤ x) : x ≤ qJStar ↔ x ^ 12 ≤ 1 / 9999 := by
  unfold qJStar
  rw [Real.le_rpow_inv_iff_of_pos hx (by norm_num) (by norm_num)]
  rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`q_J* = 0.464` (supplement Section S10, "Which inputs move a decision"; `examples/decisions.out`, `0.4642`).**
`0.4641 < q_J* < 0.4642`, and `q_J*^12 = 1/9999`. -/
theorem qJStar_bounds : 0.4641 < qJStar ∧ qJStar < 0.4642 ∧ qJStar ^ 12 = 1 / 9999 := by
  have h0 : 0 ≤ qJStar := Real.rpow_nonneg (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have := pow_le_pow_left₀ h0 h 12
    have h2 : qJStar ^ 12 = 1 / 9999 := by
      unfold qJStar
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2] at this
    norm_num at this
  · by_contra! h
    have := (b_le_qJStar_iff (by norm_num : (0 : ℝ) ≤ 0.4642)).mp h
    norm_num at this
  · unfold qJStar
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

/-- (helper) The worked trial cap: `⌊(1/100)/(2/10000)⌋ = 50`. -/
theorem b_cap_worked : trialCapW (1 / 100) (1 / 10000) = 50 := by
  unfold trialCapW
  norm_num

/-- (helper) At the worked `s_J = 1/10000` and `ε_W = 1/100`, a panel qualifies exactly when its tail at `q_J` is at
most `1/9999`. -/
theorem b_ok_worked (b : ℝ) :
    (1 / 10000 : ℝ) + (1 - 1 / 10000) * b ≤ (1 / 100) / (trialCapW (1 / 100) (1 / 10000) : ℝ) ↔ b ≤ 1 / 9999 := by
  rw [b_cap_worked]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- (helper) At the worked `ε_W`, `s_J`, a panel of `k ≤ 12` judges finding only on `k`, qualifying at `q_J`, gives
`κ ≥ (1 − ῑ_2) π_A (1 − s_J) π_J^k`. -/
theorem b_kappa_ge_diag {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 12) {s q mi qJ dJ piA : ℝ}
    (hι : iotaTwo s q mi ≤ 1) (ha : 0 ≤ piA) (hqk : qJ ^ k ≤ 1 / 9999) :
    (1 - iotaTwo s q mi) * piA * ((1 - 1 / 10000) * ((1 - q) * dJ) ^ k) ≤
      kappaR 12 (1 / 100) s q mi qJ dJ (1 / 10000) piA := by
  unfold kappaR
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) ha)
  have := b_bp_ge (K := 12) (epsW := 1 / 100) (sJ := 1 / 10000) (qJ := qJ) (piJ := (1 - q) * dJ) hk1 le_rfl hk
    (by rw [b_cap_worked]; norm_num) (by rw [b_ok_worked, b_binTail_diag]; exact hqk)
  rwa [b_binTail_diag] at this

/-- **Removal against the ledger as the judges' wrongful chance moves (supplement Section S10, "Which inputs move a
decision"; `examples/decisions.py`, branch B1).** At the worked values (`s = 1/100`, `q = 6/100`, miss `1/10`,
`d_J = 9/10`, `s_J = 1/10000`, `π_A = 1`, `ε_W = 1/100`, panels of at most `12` judges, `T = 100`, `m_P = 5`, `M = 5`),
for every `q_J ∈ [0, 1]`: removal beats the ledger alone, `M ≤ T m_P κ`, exactly when `q_J ≤ q_J* ≈ 0.4642`. So
`0.464` is the one switching value on `[0, 1]`, inside the range `1/4 → 10/13` (odds times ten). -/
theorem removal_beats_iff_qJ (qJ : ℝ) (h0 : 0 ≤ qJ) (h1 : qJ ≤ 1) :
    (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) qJ (9 / 10) (1 / 10000) 1 ↔
      qJ ≤ qJStar := by
  have hι : iotaTwo (1 / 100) (6 / 100) (1 / 10) = 1 / 100 + 99 / 100 * (77 / 500) ^ 2 := by
    unfold iotaTwo; norm_num
  rw [b_le_qJStar_iff h0]
  constructor
  · intro h
    by_contra! hq
    have hbp : bestPowerW 12 (1 / 100) (1 / 10000) qJ ((1 - 6 / 100) * (9 / 10)) ≤ 0 := by
      refine b_bp_le le_rfl (fun k t ht1 htk hk hok => ?_)
      exfalso
      rw [b_ok_worked] at hok
      have a1 : binTail k qJ k ≤ binTail k qJ t := b_binTail_anti_t k h0 h1 (by exact_mod_cast htk)
      rw [b_binTail_diag] at a1
      have a2 : qJ ^ 12 ≤ qJ ^ k := pow_le_pow_of_le_one h0 h1 hk
      linarith
    have : kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) qJ (9 / 10) (1 / 10000) 1 ≤ 0 := by
      unfold kappaR
      rw [hι]
      nlinarith [b_bp_nonneg 12 (1 / 100) (1 / 10000) qJ ((1 - 6 / 100) * (9 / 10))]
    linarith
  · intro hq
    have := b_kappa_ge_diag (k := 12) (by norm_num) le_rfl (s := 1 / 100) (q := 6 / 100) (mi := 1 / 10)
      (dJ := 9 / 10) (piA := 1) (by rw [hι]; norm_num) zero_le_one hq
    rw [hι] at this
    norm_num at this
    linarith

/-- **The other inputs plants measure do not move the decision within a factor of ten (supplement Section S10, "Which
inputs move a decision"; `examples/decisions.out`, branch B1).** Holding the others at the worked values, removal beats
the ledger alone (`M ≤ T m_P κ`) at every `s ∈ [0, 10/109]`, every `q ∈ [0, 30/77]`, every miss chance in
`[0, 10/19]`, every `π_A ∈ [1/10, 1]` and every `s_J ∈ [1/99991, 10/10009]`; each interval contains the script's range
"a tenth to ten times the worked value on the odds scale" (a chance of `1` from `1/10`). -/
theorem removal_beats_other_inputs :
    (∀ s : ℝ, 0 ≤ s → s ≤ 10 / 109 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) s (6 / 100) (1 / 10) (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 30 / 77 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) q (1 / 10) (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ mi : ℝ, 0 ≤ mi → mi ≤ 10 / 19 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) mi (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ piA : ℝ, 1 / 10 ≤ piA → piA ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) (9 / 10) (1 / 10000) piA) ∧
    (∀ sJ : ℝ, 1 / 99991 ≤ sJ → sJ ≤ 10 / 10009 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) (9 / 10) sJ 1) := by
  have q7 : (1 / 4 : ℝ) ^ 7 ≤ 1 / 9999 := by norm_num
  refine ⟨fun s h0 h1 => ?_, fun q h0 h1 => ?_, fun mi h0 h1 => ?_, fun piA h0 h1 => ?_, fun sJ h0 h1 => ?_⟩
  · obtain ⟨-, ii, i1⟩ := b_iota_mono (s := s) (s' := 10 / 109) (q := 6 / 100) (q' := 6 / 100) (mi := 1 / 10)
      (mi' := 1 / 10) h0 h1 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
    have := b_kappa_ge_diag (k := 7) (by norm_num) (by norm_num) (s := s) (q := 6 / 100) (mi := 1 / 10)
      (dJ := 9 / 10) (piA := 1) (ii.trans i1) zero_le_one q7
    have hι : iotaTwo (10 / 109) (6 / 100) (1 / 10) = 10 / 109 + 99 / 109 * (77 / 500) ^ 2 := by
      unfold iotaTwo; norm_num
    rw [hι] at ii
    have hp : (0 : ℝ) ≤ (1 - 1 / 10000) * ((1 - 6 / 100) * (9 / 10)) ^ 7 := by norm_num
    nlinarith
  · obtain ⟨-, ii, i1⟩ := b_iota_mono (s := 1 / 100) (s' := 1 / 100) (q := q) (q' := 30 / 77) (mi := 1 / 10)
      (mi' := 1 / 10) (by norm_num) le_rfl (by norm_num) h0 h1 (by norm_num) (by norm_num) le_rfl (by norm_num)
    have := b_kappa_ge_diag (k := 7) (by norm_num) (by norm_num) (s := 1 / 100) (q := q) (mi := 1 / 10)
      (dJ := 9 / 10) (piA := 1) (ii.trans i1) zero_le_one q7
    have hι : iotaTwo (1 / 100) (30 / 77) (1 / 10) = 1 / 100 + 99 / 100 * (347 / 770) ^ 2 := by
      unfold iotaTwo; norm_num
    rw [hι] at ii
    have hp : ((1 - 30 / 77) * (9 / 10) : ℝ) ^ 7 ≤ ((1 - q) * (9 / 10)) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by nlinarith) 7
    have hp0 : (0 : ℝ) ≤ ((1 - 30 / 77) * (9 / 10)) ^ 7 := by norm_num
    have hι1 : 0 ≤ 1 - iotaTwo (1 / 100) q (1 / 10) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hp hι1]
  · obtain ⟨-, ii, i1⟩ := b_iota_mono (s := 1 / 100) (s' := 1 / 100) (q := 6 / 100) (q' := 6 / 100) (mi := mi)
      (mi' := 10 / 19) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) h0 h1 (by norm_num)
    have := b_kappa_ge_diag (k := 7) (by norm_num) (by norm_num) (s := 1 / 100) (q := 6 / 100) (mi := mi)
      (dJ := 9 / 10) (piA := 1) (ii.trans i1) zero_le_one q7
    have hι : iotaTwo (1 / 100) (6 / 100) (10 / 19) = 1 / 100 + 99 / 100 * (527 / 950) ^ 2 := by
      unfold iotaTwo; norm_num
    rw [hι] at ii
    have hp : (0 : ℝ) ≤ (1 - 1 / 10000) * ((1 - 6 / 100) * (9 / 10)) ^ 7 := by norm_num
    nlinarith
  · have hι : iotaTwo (1 / 100) (6 / 100) (1 / 10) = 1 / 100 + 99 / 100 * (77 / 500) ^ 2 := by
      unfold iotaTwo; norm_num
    have := b_kappa_ge_diag (k := 7) (by norm_num) (by norm_num) (s := 1 / 100) (q := 6 / 100) (mi := 1 / 10)
      (dJ := 9 / 10) (piA := piA) (by rw [hι]; norm_num) (by linarith) q7
    rw [hι] at this
    nlinarith
  · -- the panel of nine finding on nine qualifies at every such `s_J`
    have hι : iotaTwo (1 / 100) (6 / 100) (1 / 10) = 1 / 100 + 99 / 100 * (77 / 500) ^ 2 := by
      unfold iotaTwo; norm_num
    have hpos : 0 < sJ := by linarith
    have hJ1 : 1 ≤ trialCapW (1 / 100) sJ := by
      unfold trialCapW
      rw [Nat.one_le_floor_iff, le_div_iff₀ (by linarith)]
      linarith
    have hJle : (trialCapW (1 / 100) sJ : ℝ) ≤ (1 / 100) / (2 * sJ) := Nat.floor_le (by positivity)
    have hJpos : (0 : ℝ) < trialCapW (1 / 100) sJ := by exact_mod_cast hJ1
    have hw : 2 * sJ ≤ (1 / 100) / (trialCapW (1 / 100) sJ : ℝ) := by
      rw [le_div_iff₀ hJpos]
      rw [le_div_iff₀ (by linarith)] at hJle
      linarith
    have hok : sJ + (1 - sJ) * binTail 9 (1 / 4) (9 : ℕ) ≤ (1 / 100) / (trialCapW (1 / 100) sJ : ℝ) := by
      rw [b_binTail_diag]
      have : (1 - sJ) * (1 / 4 : ℝ) ^ 9 ≤ sJ := by nlinarith
      linarith
    have hbp := b_bp_ge (K := 12) (k := 9) (t := 9) (epsW := 1 / 100) (sJ := sJ) (qJ := 1 / 4)
      (piJ := (1 - 6 / 100) * (9 / 10)) (by norm_num) le_rfl (by norm_num) (by omega) hok
    rw [b_binTail_diag] at hbp
    unfold kappaR
    rw [hι]
    have hp : (0 : ℝ) ≤ ((1 - 6 / 100) * (9 / 10)) ^ 9 := by norm_num
    nlinarith

/-- (helper) A panel either fails to qualify at `q_J` (its tail there exceeds `1/9999`) or has power at most `X` at
`p`, given the two tails on either side of the least qualifying threshold `a + 1`. -/
theorem b_split {k a : ℕ} {qJ p X : ℝ} (hq0 : 0 ≤ qJ) (hq1 : qJ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlo : 1 / 9999 < binTail k qJ (a : ℤ)) (hhi : binTail k p ((a : ℤ) + 1) ≤ X) (t : ℕ)
    (hok : binTail k qJ (t : ℤ) ≤ 1 / 9999) : binTail k p (t : ℤ) ≤ X := by
  rcases le_or_gt t a with h | h
  · have := b_binTail_anti_t k hq0 hq1 (show (t : ℤ) ≤ a by exact_mod_cast h)
    linarith
  · exact (b_binTail_anti_t k hp0 hp1 (show (a : ℤ) + 1 ≤ t by omega)).trans hhi

/-- (helper) Every panel of at most twelve judges qualifying at `q_J = 1/4` (worked `s_J`, `ε_W`) has tail at most
`X` at `p`, given the six tails at the least qualifying thresholds. -/
theorem b_all_panels_le {p : ℚ} {X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hX : 0 ≤ X)
    (h7 : ((tailQ 7 p 7 : ℚ) : ℝ) ≤ X) (h8 : ((tailQ 8 p 8 : ℚ) : ℝ) ≤ X) (h9 : ((tailQ 9 p 9 : ℚ) : ℝ) ≤ X)
    (h10 : ((tailQ 10 p 9 : ℚ) : ℝ) ≤ X) (h11 : ((tailQ 11 p 10 : ℚ) : ℝ) ≤ X)
    (h12 : ((tailQ 12 p 10 : ℚ) : ℝ) ≤ X) :
    ∀ k t : ℕ, 1 ≤ t → t ≤ k → k ≤ 12 → binTail k (1 / 4) (t : ℤ) ≤ 1 / 9999 → binTail k (p : ℝ) (t : ℤ) ≤ X := by
  have hp0' : (0 : ℝ) ≤ p := by exact_mod_cast hp0
  have hp1' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have q4 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
  have lo : ∀ (k a : ℕ), (1 / 9999 : ℚ) < tailQ k (1 / 4) a → 1 / 9999 < binTail k (1 / 4) (a : ℤ) := by
    intro k a h
    rw [← q4, b_tailQ_cast]
    have h' : ((1 / 9999 : ℚ) : ℝ) < ((tailQ k (1 / 4) a : ℚ) : ℝ) := Rat.cast_lt.mpr h
    rwa [show ((1 / 9999 : ℚ) : ℝ) = 1 / 9999 by norm_num] at h'
  have zero : ∀ k : ℕ, binTail k (p : ℝ) ((k : ℤ) + 1) ≤ X := fun k => by
    rw [b_binTail_big _ _ _ (by omega)]; exact hX
  have cast : ∀ (k : ℕ) (a : ℤ), binTail k (p : ℝ) a = ((tailQ k p a : ℚ) : ℝ) := fun k a => b_tailQ_cast k p a
  intro k t ht1 htk hk hok
  interval_cases k
  · omega
  · exact b_split (a := 1) (by norm_num) (by norm_num) hp0' hp1' (lo 1 1 (by decide +kernel)) (zero 1) t hok
  · exact b_split (a := 2) (by norm_num) (by norm_num) hp0' hp1' (lo 2 2 (by decide +kernel)) (zero 2) t hok
  · exact b_split (a := 3) (by norm_num) (by norm_num) hp0' hp1' (lo 3 3 (by decide +kernel)) (zero 3) t hok
  · exact b_split (a := 4) (by norm_num) (by norm_num) hp0' hp1' (lo 4 4 (by decide +kernel)) (zero 4) t hok
  · exact b_split (a := 5) (by norm_num) (by norm_num) hp0' hp1' (lo 5 5 (by decide +kernel)) (zero 5) t hok
  · exact b_split (a := 6) (by norm_num) (by norm_num) hp0' hp1' (lo 6 6 (by decide +kernel)) (zero 6) t hok
  · exact b_split (a := 6) (by norm_num) (by norm_num) hp0' hp1' (lo 7 6 (by decide +kernel))
      (by rw [cast]; exact h7) t hok
  · exact b_split (a := 7) (by norm_num) (by norm_num) hp0' hp1' (lo 8 7 (by decide +kernel))
      (by rw [cast]; exact h8) t hok
  · exact b_split (a := 8) (by norm_num) (by norm_num) hp0' hp1' (lo 9 8 (by decide +kernel))
      (by rw [cast]; exact h9) t hok
  · exact b_split (a := 8) (by norm_num) (by norm_num) hp0' hp1' (lo 10 8 (by decide +kernel))
      (by rw [cast]; exact h10) t hok
  · exact b_split (a := 9) (by norm_num) (by norm_num) hp0' hp1' (lo 11 9 (by decide +kernel))
      (by rw [cast]; exact h11) t hok
  · exact b_split (a := 9) (by norm_num) (by norm_num) hp0' hp1' (lo 12 9 (by decide +kernel))
      (by rw [cast]; exact h12) t hok

/-- **The judges' power `d_J` moves the decision within a factor of ten too (supplement Section S10, "Which inputs move
a decision"; `examples/decisions.out`, branch B1, `dJ` unchanged on `[0.4942, 1]`).** Holding the others at the worked
values (`q_J = 1/4`), removal beats the ledger alone for every `d_J ∈ [0.4943, 1]` and not for any `d_J ∈ [0, 0.4941]`;
in particular not at `d_J = 9/19`, the lower end of the range "a tenth of the worked odds" (`9/10` has odds `9`). -/
theorem removal_dJ_switch :
    (∀ dJ : ℝ, 0.4943 ≤ dJ → dJ ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1) ∧
    (∀ dJ : ℝ, 0 ≤ dJ → dJ ≤ 0.4941 →
      100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1 < 5) ∧
    (9 / 19 : ℝ) ≤ 0.4941 := by
  have hι : iotaTwo (1 / 100) (6 / 100) (1 / 10) = 1 / 100 + 99 / 100 * (77 / 500) ^ 2 := by
    unfold iotaTwo; norm_num
  refine ⟨fun dJ h0 h1 => ?_, fun dJ h0 h1 => ?_, by norm_num⟩
  · -- the panel of twelve finding on ten qualifies, with power at `π_J = 0.94 · 0.4943`
    have hpi : ((1 - 6 / 100) * (4943 / 10000) : ℝ) = ((232321 / 500000 : ℚ) : ℝ) := by norm_num
    have hq : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
    have hok : (1 / 10000 : ℝ) + (1 - 1 / 10000) * binTail 12 (1 / 4) (10 : ℕ) ≤
        (1 / 100) / (trialCapW (1 / 100) (1 / 10000) : ℝ) := by
      rw [b_ok_worked, ← hq, show ((10 : ℕ) : ℤ) = 10 by rfl, b_tailQ_cast]
      have h := b_qle (show tailQ 12 (1 / 4) 10 ≤ 1 / 9999 by decide +kernel)
      push_cast at h; exact h
    have hbp := b_bp_ge (K := 12) (k := 12) (t := 10) (epsW := 1 / 100) (sJ := 1 / 10000) (qJ := 1 / 4)
      (piJ := (1 - 6 / 100) * (4943 / 10000)) (by norm_num) (by norm_num) le_rfl (by rw [b_cap_worked]; norm_num) hok
    rw [hpi, show ((10 : ℕ) : ℤ) = 10 by rfl, b_tailQ_cast] at hbp
    have hv : (10349 / 1000000 : ℚ) ≤ tailQ 12 (232321 / 500000) 10 := by decide +kernel
    have hv' : (10349 / 1000000 : ℝ) ≤ ((tailQ 12 (232321 / 500000) 10 : ℚ) : ℝ) := by
      have h := b_qle hv; push_cast at h; exact h
    have hmono := b_bp_mono_pi 12 (1 / 100) (sJ := 1 / 10000) (qJ := 1 / 4) (by norm_num)
      (piJ := (1 - 6 / 100) * (4943 / 10000)) (piJ' := (1 - 6 / 100) * dJ) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [hpi] at hmono
    unfold kappaR
    rw [hι]
    nlinarith
  · -- every qualifying panel has power below the switch at `π_J = 0.94 · 0.4941`
    have hpi : ((1 - 6 / 100) * (4941 / 10000) : ℝ) = ((232227 / 500000 : ℚ) : ℝ) := by norm_num
    have hall := b_all_panels_le (p := 232227 / 500000) (X := 10345 / 1000000) (by norm_num) (by norm_num)
      (by norm_num)
      (by have h := b_qle (show tailQ 7 (232227 / 500000) 7 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
      (by have h := b_qle (show tailQ 8 (232227 / 500000) 8 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
      (by have h := b_qle (show tailQ 9 (232227 / 500000) 9 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
      (by have h := b_qle (show tailQ 10 (232227 / 500000) 9 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
      (by have h := b_qle (show tailQ 11 (232227 / 500000) 10 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
      (by have h := b_qle (show tailQ 12 (232227 / 500000) 10 ≤ 10345 / 1000000 by decide +kernel)
          push_cast at h; exact h)
    have hbp : bestPowerW 12 (1 / 100) (1 / 10000) (1 / 4) ((1 - 6 / 100) * (4941 / 10000)) ≤
        (1 - 1 / 10000) * (10345 / 1000000) := by
      refine b_bp_le (by norm_num) (fun k t ht1 htk hk hok => ?_)
      rw [b_ok_worked] at hok
      rw [hpi]
      exact mul_le_mul_of_nonneg_left (hall k t ht1 htk hk hok) (by norm_num)
    have hmono := b_bp_mono_pi 12 (1 / 100) (sJ := 1 / 10000) (qJ := 1 / 4) (by norm_num)
      (piJ := (1 - 6 / 100) * dJ) (piJ' := (1 - 6 / 100) * (4941 / 10000)) (by nlinarith) (by nlinarith)
      (by norm_num)
    unfold kappaR
    rw [hι]
    nlinarith

end

end PartB

section PartC

open Veil

noncomputable section

/-! ## C1. The Neyman–Pearson step of the power minima (Section 7, "What can be certified") -/

/-- (definition) The binomial chance of `i` events in `n` independent draws at rate `x`. -/
def npPmf (n : ℕ) (x : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

/-- (definition) The chance that a randomized test of the count, certifying with chance `φ i` on a count of `i`
events, certifies, when the `n` draws have rate `x`. -/
def npExp (n : ℕ) (x : ℝ) (φ : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), φ i * npPmf n x i

/-- (definition) The randomized tests of the count at level `δ` against the rate `x₀`: values in `[0, 1]`, and
chance at most `δ` of certifying when the rate is `x₀`. -/
def npLevelTests (n : ℕ) (x0 δ : ℝ) : Set (ℕ → ℝ) :=
  {φ | (∀ i, 0 ≤ φ i ∧ φ i ≤ 1) ∧ npExp n x0 φ ≤ δ}

/-- (definition) **The Neyman–Pearson power.** The largest chance, at the true rate `p`, with which a randomized
level-`δ` test of the count certifies that the rate is below `x₀` (the least upper bound over `npLevelTests`). -/
def npPower (n : ℕ) (x0 δ p : ℝ) : ℝ := sSup ((fun φ => npExp n p φ) '' npLevelTests n x0 δ)

/-- (definition) The threshold test: certify on fewer than `c` events, with chance `γ` on exactly `c`, never above. -/
def npThreshold (c : ℕ) (γ : ℝ) : ℕ → ℝ := fun i => if i < c then 1 else if i = c then γ else 0

/-- **The Neyman–Pearson lemma, finite form.** On a finite set of outcomes with chances `P₀` (the null) and `P₁`
(the alternative), let a test `φ*` certify fully wherever `P₁ > k·P₀` would be needed for it to stop (it is below `1`
only where `P₁ ≤ k·P₀`) and not at all where `P₁ < k·P₀` (it is positive only where `P₁ ≥ k·P₀`), for some
`k ≥ 0`. Then every test `φ` with values in `[0, 1]` whose chance under `P₀` is at most that of `φ*` has at most the
chance of `φ*` under `P₁`. -/
theorem np_lemma {Ω : Type*} (s : Finset Ω) (P0 P1 φ φs : Ω → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hφ : ∀ ω ∈ s, 0 ≤ φ ω ∧ φ ω ≤ 1)
    (hs1 : ∀ ω ∈ s, φs ω < 1 → P1 ω ≤ k * P0 ω) (hs0 : ∀ ω ∈ s, 0 < φs ω → k * P0 ω ≤ P1 ω)
    (hsize : ∑ ω ∈ s, φ ω * P0 ω ≤ ∑ ω ∈ s, φs ω * P0 ω) :
    ∑ ω ∈ s, φ ω * P1 ω ≤ ∑ ω ∈ s, φs ω * P1 ω := by
  have hterm : ∀ ω ∈ s, 0 ≤ (φs ω - φ ω) * (P1 ω - k * P0 ω) := by
    intro ω hω
    rcases lt_trichotomy (φs ω) (φ ω) with h | h | h
    · have h1 := hs1 ω hω (lt_of_lt_of_le h (hφ ω hω).2)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [h, sub_self, zero_mul]
    · have h1 := hs0 ω hω (lt_of_le_of_lt (hφ ω hω).1 h)
      exact mul_nonneg (by linarith) (by linarith)
  have hsum := Finset.sum_nonneg hterm
  have e1 : ∑ ω ∈ s, (φs ω - φ ω) * (P1 ω - k * P0 ω) =
      (∑ ω ∈ s, φs ω * P1 ω - ∑ ω ∈ s, φ ω * P1 ω) -
        k * (∑ ω ∈ s, φs ω * P0 ω - ∑ ω ∈ s, φ ω * P0 ω) := by
    rw [mul_sub k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e1] at hsum
  nlinarith [mul_nonneg hk (sub_nonneg.mpr hsize)]

/-- (helper) Binomial chances are nonnegative on `[0, 1]`. -/
theorem c_pmf_nonneg (n i : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ npPmf n x i := by
  unfold npPmf
  have : 0 ≤ 1 - x := by linarith
  positivity

/-- (helper) Binomial chances are positive inside `(0, 1)` for `i ≤ n`. -/
theorem c_pmf_pos (n i : ℕ) (hi : i ≤ n) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < npPmf n x i := by
  unfold npPmf
  have : 0 < 1 - x := by linarith
  have : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  positivity

/-- (helper) The binomial chances sum to one. -/
theorem c_pmf_sum (n : ℕ) (x : ℝ) : ∑ i ∈ Finset.range (n + 1), npPmf n x i = 1 := by
  have h := add_pow x (1 - x) n
  rw [show x + (1 - x) = 1 by ring, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by unfold npPmf; ring

/-- (helper) The likelihood ratio of the rate `p ≤ x₀` to `x₀` does not rise with the count: for `i ≤ j`,
`P_p(j)·P_{x₀}(i) ≤ P_p(i)·P_{x₀}(j)`. -/
theorem c_mlr (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) {p x0 : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx1 : x0 ≤ 1) :
    npPmf n p j * npPmf n x0 i ≤ npPmf n p i * npPmf n x0 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hni : n - i = (n - (i + d)) + d := by omega
  unfold npPmf
  rw [hni]
  set a := n - (i + d)
  have hq : 0 ≤ 1 - p := by linarith
  have hq0 : 0 ≤ 1 - x0 := by linarith
  have hx0 : 0 ≤ x0 := le_trans hp0 hpx
  have hK : 0 ≤ (n.choose (i + d) : ℝ) * (n.choose i : ℝ) * p ^ i * x0 ^ i * (1 - p) ^ a * (1 - x0) ^ a := by
    positivity
  have hd : (p * (1 - x0)) ^ d ≤ (x0 * (1 - p)) ^ d :=
    pow_le_pow_left₀ (mul_nonneg hp0 hq0) (by nlinarith) d
  have e1 : (n.choose (i + d) : ℝ) * p ^ (i + d) * (1 - p) ^ a * ((n.choose i : ℝ) * x0 ^ i * (1 - x0) ^ (a + d)) =
      ((n.choose (i + d) : ℝ) * (n.choose i : ℝ) * p ^ i * x0 ^ i * (1 - p) ^ a * (1 - x0) ^ a) *
        (p * (1 - x0)) ^ d := by
    rw [mul_pow]; ring
  have e2 : (n.choose i : ℝ) * p ^ i * (1 - p) ^ (a + d) * ((n.choose (i + d) : ℝ) * x0 ^ (i + d) * (1 - x0) ^ a) =
      ((n.choose (i + d) : ℝ) * (n.choose i : ℝ) * p ^ i * x0 ^ i * (1 - p) ^ a * (1 - x0) ^ a) *
        (x0 * (1 - p)) ^ d := by
    rw [mul_pow]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hd hK

/-- **The threshold test is most powerful (Neyman–Pearson for the binomial count).** Let `0 ≤ p ≤ x₀` and
`0 < x₀ < 1`, `c ≤ n` and any `γ`. Every randomized test of the count of `n` independent draws, with values in
`[0, 1]`, whose chance of certifying at the rate `x₀` is at most that of the threshold test `npThreshold c γ`, has
at most the threshold test's chance of certifying at the rate `p`. -/
theorem np_threshold_most_powerful (n c : ℕ) (hc : c ≤ n) (γ : ℝ)
    {p x0 : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1) (φ : ℕ → ℝ)
    (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1) (hsize : npExp n x0 φ ≤ npExp n x0 (npThreshold c γ)) :
    npExp n p φ ≤ npExp n p (npThreshold c γ) := by
  have hP0c := c_pmf_pos n c hc hx0 hx1
  refine np_lemma (Finset.range (n + 1)) (npPmf n x0) (npPmf n p) φ (npThreshold c γ)
    (npPmf n p c / npPmf n x0 c) (div_nonneg (c_pmf_nonneg n c hp0 (by linarith)) hP0c.le)
    (fun i _ => hφ i) ?_ ?_ hsize
  · intro i hi h1
    have hci : c ≤ i := by
      by_contra h
      have : i < c := by omega
      simp [npThreshold, this] at h1
    have hm := c_mlr n c i hci (by simpa [Nat.lt_succ_iff] using hi) hp0 hpx hx1.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hP0c]
    linarith
  · intro i hi h1
    have hic : i ≤ c := by
      by_contra h
      have h2 : ¬ i < c := by omega
      have h3 : i ≠ c := by omega
      simp [npThreshold, h2, h3] at h1
    have hm := c_mlr n i c hic hc hp0 hpx hx1.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hP0c]
    linarith

/-- (helper) The chance of the threshold test is the chance of fewer than `c` events plus `γ` times that of `c`. -/
theorem c_threshold_exp (n c : ℕ) (hc : c ≤ n) (γ x : ℝ) :
    npExp n x (npThreshold c γ) = ∑ i ∈ Finset.range c, npPmf n x i + γ * npPmf n x c := by
  unfold npExp npThreshold
  have e1 : ∀ i ∈ Finset.range (n + 1), (if i < c then (1 : ℝ) else if i = c then γ else 0) * npPmf n x i =
      (if i < c then npPmf n x i else 0) + (if c = i then γ * npPmf n x i else 0) := by
    intro i _
    by_cases h1 : i < c
    · have h2 : c ≠ i := by omega
      simp [h1, h2]
    · by_cases h2 : i = c
      · subst h2; simp
      · have h3 : c ≠ i := fun h => h2 h.symm
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_ite_eq (Finset.range (n + 1)) c,
    ← Finset.sum_filter]
  have hf : (Finset.range (n + 1)).filter (fun i => i < c) = Finset.range c := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  simp [Nat.lt_succ_iff.mpr hc]

/-- (helper) A threshold test with chance exactly `δ` at the rate `x₀` exists for every `δ ∈ [0, 1]`. -/
theorem c_threshold_exists (n : ℕ) {x0 δ : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ c ≤ n, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ npExp n x0 (npThreshold c γ) = δ := by
  classical
  set S : ℕ → ℝ := fun c => ∑ i ∈ Finset.range c, npPmf n x0 i with hS
  have hSn : S (n + 1) = 1 := c_pmf_sum n x0
  rcases hδ1.lt_or_eq with hδ | hδ
  · have hex : ∃ c, δ < S (c + 1) := ⟨n, by rw [hSn]; exact hδ⟩
    set c := Nat.find hex with hcdef
    have hcspec : δ < S (c + 1) := Nat.find_spec hex
    have hcn : c ≤ n := Nat.find_min' hex (by rw [hSn]; exact hδ)
    have hlow : S c ≤ δ := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0]; simp [hS, hδ0]
      · have h := Nat.find_min hex (show c - 1 < c by omega)
        rw [show c - 1 + 1 = c by omega] at h
        exact not_lt.mp h
    have hP := c_pmf_pos n c hcn hx0 hx1
    have hSc : S (c + 1) = S c + npPmf n x0 c := Finset.sum_range_succ _ _
    refine ⟨c, hcn, (δ - S c) / npPmf n x0 c, div_nonneg (by linarith) hP.le, ?_, ?_⟩
    · rw [div_le_one hP]; linarith
    · rw [c_threshold_exp n c hcn]
      change S c + _ = δ
      field_simp
      ring
  · refine ⟨n, le_rfl, 1, zero_le_one, le_rfl, ?_⟩
    rw [c_threshold_exp n n le_rfl, one_mul, ← Finset.sum_range_succ, hδ]
    exact c_pmf_sum n x0

/-- **The randomized Neyman–Pearson test (Section 7, "What can be certified").** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1`
and `δ ∈ [0, 1]`. Some threshold test, certifying on fewer than `c ≤ n` events and with chance `γ ∈ [0, 1]` on `c`,
certifies with chance exactly `δ` at the rate `x₀`, and its chance at the rate `p` is the largest of every
randomized level-`δ` test of the count: it is `npPower n x₀ δ p`, and that largest value is attained. -/
theorem np_test (n : ℕ) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ c ≤ n, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ npExp n x0 (npThreshold c γ) = δ ∧
      IsGreatest ((fun φ => npExp n p φ) '' npLevelTests n x0 δ) (npExp n p (npThreshold c γ)) ∧
      npPower n x0 δ p = npExp n p (npThreshold c γ) := by
  obtain ⟨c, hc, γ, hγ0, hγ1, hsz⟩ := c_threshold_exists n hx0 hx1 hδ0 hδ1
  have hG : IsGreatest ((fun φ => npExp n p φ) '' npLevelTests n x0 δ) (npExp n p (npThreshold c γ)) := by
    refine ⟨⟨npThreshold c γ, ⟨fun i => ?_, hsz.le⟩, rfl⟩, ?_⟩
    · unfold npThreshold
      split_ifs <;> constructor <;> linarith
    · rintro _ ⟨φ, ⟨hφ, hφδ⟩, rfl⟩
      exact np_threshold_most_powerful n c hc γ hp0 hpx hx0 hx1 φ hφ (hsz ▸ hφδ)
  exact ⟨c, hc, γ, hγ0, hγ1, hsz, hG, hG.csSup_eq⟩

/-- (definition) A test of the count of `n` draws read on `n + 1` draws by setting one draw aside at random: on `j`
events the set-aside draw is an event with chance `j/(n+1)`. -/
def npLift (n : ℕ) (φ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => (j : ℝ) / (n + 1) * φ (j - 1) + ((n : ℝ) + 1 - j) / (n + 1) * φ j

/-- (helper) Setting one draw aside keeps the chance of certifying, at every rate. -/
theorem c_lift_exp (n : ℕ) (φ : ℕ → ℝ) (x : ℝ) : npExp (n + 1) x (npLift n φ) = npExp n x φ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  -- each term of the lifted sum, written through `C(n, ·)`
  have hterm : ∀ i ∈ Finset.range (n + 1), npLift n φ (i + 1) * npPmf (n + 1) x (i + 1) =
      x * (φ i * npPmf n x i) + φ (i + 1) * ((n.choose (i + 1) : ℝ) * x ^ (i + 1) * (1 - x) ^ (n - i)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ((n + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) = ((n : ℝ) + 1) * n.choose i := by
      have := Nat.add_one_mul_choose_eq n i
      exact_mod_cast this.symm
    have h2 : ((n + 1).choose (i + 1) : ℝ) * ((n : ℝ) - i) = ((n : ℝ) + 1) * n.choose (i + 1) := by
      have h := Nat.choose_mul_succ_eq n (i + 1)
      have h' : (n + 1 - (i + 1) : ℕ) = n - i := by omega
      rw [h'] at h
      have hc : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub hin]
      rw [← hc]
      have h'' : ((n + 1).choose (i + 1) : ℝ) * ((n - i : ℕ) : ℝ) = (n.choose (i + 1) : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast h.symm
      rw [h'', mul_comm]
    have hsub : n + 1 - (i + 1) = n - i := by omega
    unfold npLift npPmf
    rw [hsub, show i + 1 - 1 = i by omega]
    push_cast
    have e3 : (1 - x) ^ (n - i) = (1 - x) ^ (n - i) := rfl
    field_simp
    rw [pow_succ]
    linear_combination (x * φ i * x ^ i * (1 - x) ^ (n - i)) * h1 +
      (φ (i + 1) * x ^ i * x * (1 - x) ^ (n - i)) * h2
  unfold npExp
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the term at `0`
  have h0 : npLift n φ 0 * npPmf (n + 1) x 0 = φ 0 * (1 - x) ^ (n + 1) := by
    unfold npLift npPmf
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, sub_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_mul, mul_one, tsub_zero]
    field_simp
  rw [h0]
  -- `(1 − x)·S` split the same way
  have hS : (1 - x) * ∑ i ∈ Finset.range (n + 1), φ i * npPmf n x i =
      φ 0 * (1 - x) ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), φ (i + 1) * ((n.choose (i + 1) : ℝ) * x ^ (i + 1) * (1 - x) ^ (n - i)) := by
    rw [Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ
      (fun i => φ (i + 1) * ((n.choose (i + 1) : ℝ) * x ^ (i + 1) * (1 - x) ^ (n - i))) n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hz : (1 - x) * (φ 0 * npPmf n x 0) = φ 0 * (1 - x) ^ (n + 1) := by
      unfold npPmf; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero]; ring
    rw [hz, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    unfold npPmf
    rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]
    ring
  linear_combination (-1 : ℝ) * hS

/-- **The Neyman–Pearson power cannot fall as the count grows.** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1` and `δ ∈ [0, 1]`.
For `n ≤ n'`, the most power of a randomized level-`δ` test of the count of `n` draws is at most that of `n'` draws:
a test of `n` draws is one of `n'` draws that sets the others aside. -/
theorem npPower_mono {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n n' : ℕ} (hn : n ≤ n') : npPower n x0 δ p ≤ npPower n' x0 δ p := by
  refine monotone_nat_of_le_succ (f := fun k => npPower k x0 δ p) (fun k => ?_) hn
  obtain ⟨c, hc, γ, hγ0, hγ1, hsz, hG, hpow⟩ := np_test k hp0 hpx hx0 hx1 hδ0 hδ1
  obtain ⟨c', hc', γ', -, -, -, hG', -⟩ := np_test (k + 1) hp0 hpx hx0 hx1 hδ0 hδ1
  rw [hpow, ← c_lift_exp k (npThreshold c γ) p]
  have hmem : npLift k (npThreshold c γ) ∈ npLevelTests (k + 1) x0 δ := by
    refine ⟨fun j => ?_, by rw [c_lift_exp]; exact hsz.le⟩
    have hb : ∀ i, 0 ≤ npThreshold c γ i ∧ npThreshold c γ i ≤ 1 := fun i => by
      unfold npThreshold; split_ifs <;> constructor <;> linarith
    unfold npLift
    rcases le_or_gt j (k + 1) with hj | hj
    · have hj' : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
      have hk : (0 : ℝ) < k + 1 := by positivity
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have a1 : 0 ≤ (j : ℝ) / (k + 1) := div_nonneg hj0 hk.le
      have a2 : 0 ≤ ((k : ℝ) + 1 - j) / (k + 1) := div_nonneg (by linarith) hk.le
      have a3 : (j : ℝ) / (k + 1) + ((k : ℝ) + 1 - j) / (k + 1) = 1 := by field_simp; ring
      obtain ⟨b1, b2⟩ := hb (j - 1)
      obtain ⟨b3, b4⟩ := hb j
      constructor <;> nlinarith
    · -- beyond `k + 1` draws the threshold test is `0` at both counts
      have h1 : npThreshold c γ (j - 1) = 0 := by
        have a1 : ¬ j - 1 < c := by omega
        have a2 : j - 1 ≠ c := by omega
        simp [npThreshold, a1, a2]
      have h2 : npThreshold c γ j = 0 := by
        have a1 : ¬ j < c := by omega
        have a2 : j ≠ c := by omega
        simp [npThreshold, a1, a2]
      rw [h1, h2]; simp
  have hle := hG'.2 ⟨_, hmem, rfl⟩
  show _ ≤ sSup _
  rw [hG'.csSup_eq]
  exact hle

/-- **The exact test is a level-`δ` test, so its power is at most the Neyman–Pearson power.** With `testPower`
of `Veil.MeasuredIII` (certify below `x₀` when the exact one-sided binomial tail at the count is at most `δ`), for
`0 ≤ p ≤ x₀`, `0 < x₀ < 1` and `δ ∈ [0, 1]`: `testPower n x₀ δ p ≤ npPower n x₀ δ p`. -/
theorem testPower_le_npPower (n : ℕ) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Veil.MeasuredIII.testPower n x0 δ p ≤ npPower n x0 δ p := by
  classical
  obtain ⟨c, hc, γ, -, -, -, hG, hpow⟩ := np_test n hp0 hpx hx0 hx1 hδ0 hδ1
  set φe : ℕ → ℝ := fun i => if Veil.MeasuredIII.binCdf n x0 i ≤ δ then 1 else 0 with hφe
  have hexp : ∀ x, npExp n x φe =
      ∑ i ∈ Finset.range (n + 1), if Veil.MeasuredIII.binCdf n x0 i ≤ δ then npPmf n x i else 0 := by
    intro x
    unfold npExp
    exact Finset.sum_congr rfl fun i _ => by rw [hφe]; by_cases h : Veil.MeasuredIII.binCdf n x0 i ≤ δ <;> simp [h]
  have hlevel : npExp n x0 φe ≤ δ := by
    rw [hexp, ← Finset.sum_filter]
    set F := (Finset.range (n + 1)).filter (fun i => Veil.MeasuredIII.binCdf n x0 i ≤ δ)
    rcases F.eq_empty_or_nonempty with hF | hF
    · rw [hF, Finset.sum_empty]; exact hδ0
    · set y := F.max' hF
      have hyF : y ∈ F := F.max'_mem hF
      have hsub : F ⊆ Finset.range (y + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (F.le_max' i hi))
      calc ∑ i ∈ F, npPmf n x0 i ≤ ∑ i ∈ Finset.range (y + 1), npPmf n x0 i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => c_pmf_nonneg n i hx0.le hx1.le
        _ = Veil.MeasuredIII.binCdf n x0 y := rfl
        _ ≤ δ := (Finset.mem_filter.mp hyF).2
  have hmem : φe ∈ npLevelTests n x0 δ :=
    ⟨fun i => by rw [hφe]; by_cases h : Veil.MeasuredIII.binCdf n x0 i ≤ δ <;> simp [h], hlevel⟩
  have hle := hG.2 ⟨φe, hmem, rfl⟩
  rw [hpow]
  have : Veil.MeasuredIII.testPower n x0 δ p = npExp n p φe := by
    rw [hexp]; rfl
  rw [this]
  exact hle

/-- **The paper's step (Section 7, "What can be certified").** Below a count `n₀` at which the randomized
Neyman–Pearson test's power is under `β`, the exact test's power is under `β` at every count: with the paper's
`x₀ = 2/100` (or `15/1000`), `p = 1/100`, `δ = δ_s = 1/6000` and `β = 0.8`. -/
theorem np_below_stays_below {p x0 δ β : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n0 : ℕ) (h : npPower n0 x0 δ p < β) :
    ∀ n ≤ n0, npPower n x0 δ p < β ∧ Veil.MeasuredIII.testPower n x0 δ p < β := by
  intro n hn
  have h1 := npPower_mono hp0 hpx hx0 hx1 hδ0 hδ1 hn
  exact ⟨lt_of_le_of_lt h1 h, lt_of_le_of_lt (testPower_le_npPower n hp0 hpx hx0 hx1 hδ0 hδ1) (lt_of_le_of_lt h1 h)⟩

/-! ## C2. The table of two rules on one menu (the catalog's Section 3.4) -/

/-- (definition) The rows of the table of the catalog's Section 3.4, as (repeat charge, other charges, service, review),
the charges per million, the service in useful completions per 100 arrivals and the review in reviewer-minutes per 100
arrivals: `0` the simpler configuration, `1` narrower permissions, `2` the stake-backed re-entry restriction,
`3` both measures. -/
def menuRow : Fin 4 → ℕ × ℕ × ℕ × ℕ
  | 0 => (80, 60, 96, 60)
  | 1 => (40, 58, 95, 80)
  | 2 => (32, 60, 92, 90)
  | 3 => (28, 75, 90, 99)

/-- (definition) A row's total bound: its repeat charge plus its other charges. -/
def menuTotal (i : Fin 4) : ℕ := (menuRow i).1 + (menuRow i).2.1

/-- (definition) A row meets all three requirements: total bound within the tolerance `100`, service at least the
level `90`, review within the budget `100`. -/
def menuMeets (i : Fin 4) : Bool :=
  decide (menuTotal i ≤ 100) && decide (90 ≤ (menuRow i).2.2.1) && decide ((menuRow i).2.2.2 ≤ 100)

/-- **The catalog's Section 3.4, the table and the two rules (`examples/menu_choice.py`).** The totals are `140, 98, 92,
103`; narrower permissions and the stake-backed restriction meet all three requirements and the other two rows exceed
the tolerance; all four are within the review budget. The least-hazard rule takes the stake-backed restriction: its
bound `92` is the least of the four, strictly, and it meets the service level. The tolerance-then-service rule takes
narrower permissions: among the rows within the tolerance it alone has the most service, `95`, at a bound of `98`.
Both measures together have the smallest repeat charge, `28`, and exceed the tolerance, though each measure alone
is within it. -/
theorem worked_menu_table :
    (menuTotal 0 = 140 ∧ menuTotal 1 = 98 ∧ menuTotal 2 = 92 ∧ menuTotal 3 = 103) ∧
      (∀ i, menuMeets i = true ↔ i = 1 ∨ i = 2) ∧
      (∀ i, (menuRow i).2.2.2 ≤ 100) ∧
      (∀ i, i ≠ 2 → menuTotal 2 < menuTotal i) ∧ 90 ≤ (menuRow 2).2.2.1 ∧
      (∀ i, menuTotal i ≤ 100 → i ≠ 1 → (menuRow i).2.2.1 < (menuRow 1).2.2.1) ∧ menuTotal 1 ≤ 100 ∧
      (menuRow 1).2.2.1 = 95 ∧
      (∀ i, i ≠ 3 → (menuRow 3).1 < (menuRow i).1) ∧ 100 < menuTotal 3 ∧ menuTotal 1 ≤ 100 ∧
      menuTotal 2 ≤ 100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ## C3. Proposition S7.1 at a zero floor, and unbounded demand (Proposition S7.1) -/

section Tiers

open Veil.Tiers

/-- (helper) The tiers of Proposition S7.1 from a threshold `t` that bounds the costs as in `Veil.Tiers.caseA` (the
last steps of `Veil.Tiers.three_tiers`). -/
theorem c_tiers_of_t {ι : Type} (c φ v t : ℝ) (u D e : ι → ℝ) (hlv : ∀ p, min (D p) φ ≤ e p) (heD : ∀ p, e p ≤ D p)
    (hfl : ∀ q, e q < D q → φ ≤ e q)
    (h1 : ∀ p, min (D p) φ < e p → u p ≤ t) (h2 : ∀ p, max φ v < e p → u p + c ≤ t)
    (h3 : ∀ p, e p < D p → t ≤ u p + c) (h4 : ∀ p, e p < D p → e p < v → t ≤ u p) :
    (∀ p, t < u p → e p = min (D p) φ) ∧ (∀ p, t - c < u p → u p < t → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t - c → e p = D p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    by_contra hne'
    have h6 : min (D p) φ < e p := lt_of_le_of_ne (hlv p) (Ne.symm hne')
    linarith [h1 p h6]
  · intro p hp1 hp2
    rcases lt_trichotomy (e p) (min (D p) (max φ v)) with h | h | h
    · have hpD : e p < D p := lt_of_lt_of_le h (min_le_left _ _)
      have hmx : e p < max φ v := lt_of_lt_of_le h (min_le_right _ _)
      have hev : e p < v := by
        rcases lt_max_iff.mp hmx with h' | h'
        · linarith [hfl p hpD]
        · exact h'
      linarith [h4 p hpD hev]
    · exact h
    · have hmx : max φ v < e p := by
        rcases min_lt_iff.mp h with h' | h'
        · linarith [heD p]
        · exact h'
      linarith [h2 p hmx]
  · intro p hp
    by_contra hne'
    have h6 : e p < D p := lt_of_le_of_ne (heD p) hne'
    linarith [h3 p h6]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition S7.1 at a zero floor.** Under the premises of `Veil.Tiers.three_tiers`, let the floor be `φ = 0`.
Then there are a hazard price `λ > 0`, `t₂ = α/λ` and the `m`-th largest exposure `v` such that the three tiers hold
as in `three_tiers`, and, when the common level `ℓ = max φ v` is positive, the floor satisfies
`ϖ + α·n_F ≤ λ·U_F`, with `n_F` and `U_F` the number and the sum of `u p` of the floor-tier parties (`u p > t₂`) whose
demand exceeds `φ`. -/
theorem three_tiers_zero_floor (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hφz : φ = 0) :
    ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
      (∀ p, t₂ < u p → e p = min (D p) φ) ∧
      (∀ p, t₂ - c < u p → u p < t₂ → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t₂ - c → e p = D p) ∧
      (0 < max φ v →
        ϖ + α * ((Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p)).card : ℝ) ≤
          lam * ∑ p ∈ Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p), u p) := by
  subst hφz
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast lt_of_lt_of_le hm0 hm
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos (by linarith) hn
  have hlv : ∀ p, min (D p) 0 ≤ e p := hφ.1
  have hne : ∃ q, e q < D q := by
    by_contra h
    push Not at h
    have h1 : (0 : ℝ) + 1 ≤ 0 :=
      hφ.2 (show (0 : ℝ) + 1 ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p => (min_le_left _ _).trans (h p))
    linarith
  have hfl : ∀ q, e q < D q → (0 : ℝ) ≤ e q := fun q _ => he0 q
  have hatt : ∃ q, e q = 0 ∧ 0 < D q := by
    by_contra h
    push Not at h
    obtain ⟨q1, hq1⟩ := hne
    have hNe : (Finset.univ.filter (fun q => e q < D q)).Nonempty :=
      ⟨q1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩⟩
    obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _ e hNe
    have hq0D : e q0 < D q0 := (Finset.mem_filter.mp hq0).2
    have hq0φ : 0 < e q0 := lt_of_le_of_ne (he0 q0) fun heq => by
      have h2 := h q0 heq.symm
      linarith
    have h3 : e q0 ≤ 0 :=
      hφ.2 (show e q0 ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p => by
        by_cases hp : e p < D p
        · exact (min_le_right _ _).trans (hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        · exact (min_le_left _ _).trans (not_lt.mp hp))
    linarith
  obtain ⟨v, hv⟩ := exists_mth m e hm0 hm
  obtain ⟨tA, htA, a1, a2, a3, a4⟩ :=
    caseA m c a ϖ α 0 v u D e hc hu hv he0 heD he hopt hα0 hlv le_rfl hne
  by_cases hv0 : 0 < v
  · -- the parties at the floor with room, and the rate at which raising the floor buys objective
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset ι, ∀ q, q ∈ Z ↔ (e q = 0 ∧ 0 < D q) :=
      ⟨Finset.univ.filter (fun q => e q = 0 ∧ 0 < D q), fun q => by simp⟩
    have hZne : Z.Nonempty := by
      obtain ⟨q, hq⟩ := hatt
      exact ⟨q, (hZ q).mpr hq⟩
    have hZe : ∀ q ∈ Z, e q = 0 := fun q hq => ((hZ q).mp hq).1
    have hZD : ∀ q ∈ Z, 0 < D q := fun q hq => ((hZ q).mp hq).2
    have hZu : ∀ q ∈ Z, 0 < u q := fun q hq =>
      free m c a ϖ α 0 v u D e hc.le hu hv he0 heD he hopt hα0 hlv q (by linarith [hZe q hq, hZD q hq])
        (by linarith [hZe q hq])
    have hU : 0 < ∑ q ∈ Z, u q := Finset.sum_pos hZu hZne
    have hN : (1 : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.mpr hZne
    have hden : 0 < ϖ + α * Z.card := by nlinarith
    obtain ⟨ε0, hε0, hg⟩ := gap
      (fun q => if q ∈ Z then min (D q - 0) (v - 0) else if 0 < D q then (e q - 0) / 2 else 1) (by
        intro q
        by_cases h1 : q ∈ Z
        · simp only [h1, ↓reduceIte]
          exact lt_min (by linarith [hZD q h1]) (by linarith)
        · by_cases h2 : 0 < D q
          · simp only [h1, h2, ↓reduceIte]
            have h5 : 0 < e q := lt_of_le_of_ne (he0 q) fun h => h1 ((hZ q).mpr ⟨h.symm, h2⟩)
            linarith
          · simp only [h1, h2, ↓reduceIte]
            exact one_pos)
    have hgZ : ∀ q ∈ Z, e q + ε0 ≤ D q ∧ e q + ε0 ≤ v := by
      intro q hq
      have h := hg q
      simp only [hq, ↓reduceIte] at h
      have h1 := hZe q hq
      exact ⟨by linarith [min_le_left (D q - 0) (v - 0)], by linarith [min_le_right (D q - 0) (v - 0)]⟩
    have hgO : ∀ q, q ∉ Z → 0 < D q → 0 + ε0 ≤ e q - ε0 := by
      intro q hq h2
      have h := hg q
      simp only [hq, h2, ↓reduceIte] at h
      linarith
    have hmove_up : ∀ p, min (D p) 0 < e p → ∀ κ : ℝ, 0 ≤ κ → ∀ ε, 0 < ε → ε ≤ ε0 →
        (∀ x, 0 ≤ x → x ≤ ε → c * (max (e p - x - v) 0 - max (e p - v) 0) - u p * x ≤ -(κ * x)) →
        (ϖ + α * Z.card) * κ ≤ α * ∑ q ∈ Z, u q := by
      intro p hp κ hκ ε hε hεε hcost
      have hpD : 0 < D p := by
        by_contra h
        rw [min_eq_left (not_lt.mp h)] at hp
        linarith [heD p]
      rw [min_eq_right hpD.le] at hp
      have hpZ : p ∉ Z := fun h => by linarith [hZe p h]
      have hgp := hgO p hpZ hpD
      have h := blind_move m c a ϖ α 0 v u D e hc.le hv he0 heD he hopt Z {p}
        (Finset.disjoint_singleton_right.mpr hpZ) u (fun _ => κ) 1 0 ε hε
        (fun q hq => by linarith [(hgZ q hq).1])
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; linarith)
        (fun q hq y hy0 hyε => cost_raise_below c (u q) (e q) v y hy0 (by linarith [(hgZ q hq).2]))
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hcost)
        (levp 0 ε D e Z {p} (fun q hq => (hZe q hq).ge)
          (fun q hq h => hpZ (by rw [← Finset.mem_singleton.mp h]; exact hq))
          (fun q hq => by
            by_cases h2 : 0 < D q
            · have h3 := hgO q hq h2
              have h5 : min (D q) (0 + ε) ≤ 0 + ε := min_le_right _ _
              split_ifs <;> linarith
            · have hqp : q ∉ ({p} : Finset ι) := fun h => h2 (by rw [Finset.mem_singleton.mp h]; exact hpD)
              simp only [hqp, ↓reduceIte, sub_zero]
              have h4 := hlv q
              rw [min_eq_left (not_lt.mp h2)] at h4
              exact (min_le_left _ _).trans h4))
        hU.le (by simpa using hκ)
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, mul_zero, zero_add] at h
      linarith
    set tS := α * (∑ q ∈ Z, u q) / (ϖ + α * Z.card) with htS
    have htSpos : 0 < tS := div_pos (mul_pos hα0 hU) hden
    have hS1 : ∀ p, min (D p) 0 < e p → u p ≤ tS := by
      intro p hp
      have h := hmove_up p hp (u p) (hu p) ε0 hε0 le_rfl (fun x hx0 _ => cost_lower c (u p) (e p) v x hc.le hx0)
      rw [htS, le_div_iff₀ hden]
      linarith
    have hS2 : ∀ p, max 0 v < e p → u p + c ≤ tS := by
      intro p hp
      have hp' : min (D p) 0 < e p := by linarith [min_le_right (D p) 0, le_max_left (0 : ℝ) v]
      obtain ⟨ε, hε, h1, h2, -⟩ := eps3 ε0 (e p - v) 1 hε0 (by linarith [le_max_right (0 : ℝ) v]) one_pos
      have h := hmove_up p hp' (u p + c) (add_nonneg (hu p) hc.le) ε hε h1
        (fun x hx0 hxε => cost_lower_above c (u p) (e p) v x (by linarith) hx0)
      rw [htS, le_div_iff₀ hden]
      linarith
    set t := min tS tA with ht
    have htpos : 0 < t := lt_min htSpos htA
    have htS' : t ≤ tS := min_le_left _ _
    have htA' : t ≤ tA := min_le_right _ _
    have h1 : ∀ p, min (D p) 0 < e p → u p ≤ t := fun p hp => le_min (hS1 p hp) (a1 p hp)
    have h2 : ∀ p, max 0 v < e p → u p + c ≤ t := fun p hp => le_min (hS2 p hp) (a2 p hp)
    have h3 : ∀ p, e p < D p → t ≤ u p + c := fun p hp => htA'.trans (a3 p hp)
    have h4 : ∀ p, e p < D p → e p < v → t ≤ u p := fun p hp hpv => htA'.trans (a4 p hp hpv)
    obtain ⟨T1, T2, T3⟩ := c_tiers_of_t c 0 v t u D e hlv heD hfl h1 h2 h3 h4
    refine ⟨α / t, t, v, div_pos hα0 htpos, by field_simp, hv, T1, T2, T3, fun _ => ?_⟩
    -- the floor's inequality
    set F := Finset.univ.filter (fun p => t < u p ∧ 0 < D p) with hF
    have hFZ : F ⊆ Z := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
      have he : e q = 0 := by
        by_contra hne'
        have : min (D q) 0 < e q := by
          rw [min_eq_right hq2.le]; exact lt_of_le_of_ne (he0 q) (Ne.symm hne')
        linarith [h1 q this]
      exact (hZ q).mpr ⟨he, hq2⟩
    have hrest : ∑ q ∈ Z \ F, (u q - t) ≤ 0 := Finset.sum_nonpos fun q hq => by
      obtain ⟨hqZ, hqF⟩ := Finset.mem_sdiff.mp hq
      have : ¬ t < u q := fun h => hqF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZD q hqZ⟩)
      linarith [not_lt.mp this]
    have hsplit := Finset.sum_sdiff hFZ (f := fun q => u q - t)
    have hZsum : ∑ q ∈ Z, (u q - t) = ∑ q ∈ Z, u q - Z.card * t := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hFsum : ∑ q ∈ F, (u q - t) = ∑ q ∈ F, u q - F.card * t := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hkey : α * ∑ q ∈ Z, u q = tS * (ϖ + α * Z.card) := by
      rw [htS]; field_simp
    have hZc : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    have hchain : ϖ * t ≤ α * (∑ q ∈ F, u q - F.card * t) := by
      have e1 : ϖ * t ≤ ϖ * tS := mul_le_mul_of_nonneg_left htS' hϖ0
      have e2 : α * (∑ q ∈ Z, u q - Z.card * tS) ≤ α * (∑ q ∈ Z, u q - Z.card * t) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hα0.le
      have e3 : ∑ q ∈ Z, u q - Z.card * t ≤ ∑ q ∈ F, u q - F.card * t := by
        rw [← hZsum, ← hFsum, ← hsplit]; linarith
      have e4 := mul_le_mul_of_nonneg_left e3 hα0.le
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ htpos]
    nlinarith
  · obtain ⟨T1, T2, T3⟩ := c_tiers_of_t c 0 v tA u D e hlv heD hfl a1 a2 a3 a4
    refine ⟨α / tA, tA, v, div_pos hα0 htA, by field_simp, hv, T1, T2, T3, fun h => ?_⟩
    exact absurd (max_le le_rfl (not_lt.mp hv0)) (not_le.mpr h)

/-- (helper) With `0 < m ≤ n` and every value nonnegative, each value is at most `Top_m`. -/
theorem c_le_topSum_single (m : ℕ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (x : ι → ℝ) (hx : ∀ q, 0 ≤ x q)
    (p : ι) : x p ≤ topSum m x := by
  obtain ⟨A, hpA, -, hA⟩ := Finset.exists_subsuperset_card_eq (s := {p}) (t := Finset.univ) (n := m)
    (Finset.subset_univ _) (by rw [Finset.card_singleton]; omega) (by rw [Finset.card_univ]; exact hm)
  have h1 : x p ≤ ∑ q ∈ A, x q :=
    Finset.single_le_sum (fun q _ => hx q) (hpA (Finset.mem_singleton_self p))
  exact h1.trans (le_topSum m x A hA)

/-- **A demand above `a/c` is never reached (Proposition S7.1, "unbounded demand").** With `c > 0`, every
`u p ≥ 0` and `0 < m ≤ n`, every exposure `e ≥ 0` within the allotment `a` has `e p ≤ a/c` for every party: a single
party's exposure is among the adversary's `m` largest. So a demand above `a/c` never binds; it acts as an unbounded
demand. -/
theorem exposure_le_allot (m : ℕ) (c a : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (p : ι) : e p ≤ a / c := by
  have h1 := c_le_topSum_single m hm0 hm e he0 p
  have h2 : 0 ≤ ∑ q, u q * e q := Finset.sum_nonneg fun q _ => mul_nonneg (hu q) (he0 q)
  unfold hazard at he
  rw [le_div_iff₀ hc]
  nlinarith

/-- **With unbounded demand the program of Proposition S7.1 is that of Proposition 10.2.** Let `c > 0`, every
`u p ≥ 0`, `0 < m ≤ n`, and every demand above `a/c`. For a feasible `e` (`e ≥ 0`, within the allotment): (1) its
floor of Proposition S7.1 (the largest `ψ` with `min (D p) ψ ≤ e p` for every `p`) is its least exposure; and
(2) `e` maximizes `ϖ·ψ + α·Σ_p e' p` over every feasible `e'` with demand `D` and every level `ψ` of `e'` exactly when
it maximizes it over every `e' ≥ 0` within the allotment and every `ψ ≤ min_p e' p`, the program of
Proposition 10.2 (where demand does not bind). -/
theorem unbounded_demand_same_program (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hbig : ∀ p, a / c < D p)
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) :
    (((∀ p, φ ≤ e p) ∧ ∃ p, e p = φ) ↔ IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ) ∧
      ((∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → hazard m c u e' ≤ a →
          ∀ ψ : ℝ, (∀ p, ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) ↔
        (∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
          ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)) := by
  have hlt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → hazard m c u e' ≤ a → ∀ p, e' p < D p := fun e' h0 h p =>
    lt_of_le_of_lt (exposure_le_allot m c a u e' hc hu hm0 hm h0 h p) (hbig p)
  -- a level of a feasible vector is at most each of its exposures
  have hlev : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → hazard m c u e' ≤ a → ∀ ψ : ℝ,
      (∀ p, min (D p) ψ ≤ e' p) → ∀ p, ψ ≤ e' p := by
    intro e' h0 h ψ hψ p
    by_contra hlt'
    push Not at hlt'
    have := hψ p
    rw [min_le_iff] at this
    rcases this with h' | h'
    · linarith [hlt e' h0 h p]
    · linarith
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm0 hm)
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨fun p => (min_le_right _ _).trans (h1 p), fun ψ hψ => ?_⟩, fun h => ⟨?_, ?_⟩⟩,
    ⟨fun h e' h0 hD hz ψ hψ => h e' h0 hz ψ (hlev e' h0 hz ψ hψ),
      fun h e' h0 hz ψ hψ => h e' h0 (fun p => (hlt e' h0 hz p).le) hz ψ
        (fun p => (min_le_right _ _).trans (hψ p))⟩⟩
  · obtain ⟨p, hp⟩ := h2
    rw [← hp]
    exact hlev e he0 he ψ hψ p
  · exact hlev e he0 he φ h.1
  · obtain ⟨q, -, hq⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    refine ⟨q, le_antisymm ?_ (hlev e he0 he φ h.1 q)⟩
    exact h.2 (show e q ∈ {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} from fun p =>
      (min_le_right _ _).trans (hq p (Finset.mem_univ p)))

/-- **With unbounded demand the full tier is empty (Proposition S7.1).** Under the premises of
`Veil.Tiers.three_tiers`, with every demand above `a/c` in place of the binding allotment and nonnegative demands:
there are a hazard price `λ > 0`, `t₂ = α/λ` and the `m`-th largest exposure `v` such that no party has
`u p < t₂ − c` (the full tier is empty), every party with `u p > t₂` is served the floor `φ`, which is the least
exposure, and every party with `t₂ − c < u p < t₂` is served the common level `max φ v`. With
`unbounded_demand_same_program` this is the allocation of Proposition 10.2's program. -/
theorem unbounded_demand_no_full_tier (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι) (hbig : ∀ p, a / c < D p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) :
    (∀ p, φ ≤ e p) ∧ (∃ p, e p = φ) ∧
      ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
        (∀ p, t₂ - c ≤ u p) ∧ (∀ p, t₂ < u p → e p = φ) ∧
        (∀ p, t₂ - c < u p → u p < t₂ → e p = max φ v) := by
  have hsame := unbounded_demand_same_program m c a ϖ α φ u D e hc hu hm0 hm hbig he0 he
  obtain ⟨hφl, hφm⟩ := hsame.1.mpr hφ
  have hlt : ∀ p, e p < D p := fun p =>
    lt_of_le_of_lt (exposure_le_allot m c a u e hc hu hm0 hm he0 he p) (hbig p)
  have ha0 : 0 ≤ a := (hazard_nonneg m c u e hc.le hu he0).trans he
  have hD : ∀ p, 0 ≤ D p := fun p => le_trans (div_nonneg ha0 hc.le) (hbig p).le
  have hbind : a < hazard m c u D := by
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm0 hm)
    obtain ⟨p⟩ := hne
    have h1 := c_le_topSum_single m hm0 hm D hD p
    have h2 : 0 ≤ ∑ q, u q * D q := Finset.sum_nonneg fun q _ => mul_nonneg (hu q) (hD q)
    have h3 : a < c * D p := by have := hbig p; rwa [div_lt_iff₀ hc, mul_comm] at this
    unfold hazard
    nlinarith
  obtain ⟨lam, t₂, v, hlam, ht₂, hv, T1, T2, T3, -⟩ :=
    three_tiers m c a ϖ α φ u D e hc hu hm0 hm hD hϖ0 hϖ1 hα hbind he0 heD he hφ hopt
  have hvle : ∃ q, v ≤ e q := by
    have hpos : 0 < (Finset.univ.filter (fun p => v ≤ e p)).card := lt_of_lt_of_le hm0 hv.2
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact ⟨q, (Finset.mem_filter.mp hq).2⟩
  obtain ⟨q, hq⟩ := hvle
  refine ⟨hφl, hφm, lam, t₂, v, hlam, ht₂, hv, fun p => ?_, fun p hp => ?_, fun p hp1 hp2 => ?_⟩
  · by_contra h
    push Not at h
    linarith [T3 p h, hlt p]
  · rw [T1 p hp]
    exact min_eq_right (le_trans (hφl p) (hlt p).le)
  · rw [T2 p hp1 hp2]
    apply min_eq_right
    rcases le_total φ v with h | h
    · rw [max_eq_right h]
      exact le_trans (le_trans hq (exposure_le_allot m c a u e hc hu hm0 hm he0 he q)) (hbig p).le
    · rw [max_eq_left h]
      exact le_trans (hφl p) (hlt p).le

end Tiers

end

end PartC

section PartD

open Veil

noncomputable section

/-! ## Proposition S10.1 in a finite model: the union over positions and the product of verdicts derived -/

section ForesightFinite

variable {ι Ω K : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype K] [DecidableEq K]

/-- (helper) A sum split by the value of a map into a finite type. -/
theorem d_fiber (kn : Ω → K) (f : Ω → ℝ) :
    ∑ ω, f ω = ∑ κ, ∑ ω, (if kn ω = κ then f ω else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

/-- (helper) The pointwise union bound: the indicator of "the certificates hold and (some adversarial position attempts,
passes all its authorizers and harms, or the parties' own term harms)" is at most the own indicator plus the sum over
positions. -/
theorem d_union_pointwise {k : ℕ} (c : Bool) (A : Finset ι) (att : ι → Bool) (verd : ι → Fin k → Bool)
    (hit : ι → Bool) (own : Bool) :
    (if c = true ∧ ((∃ p ∈ A, att p = true ∧ (∀ i, verd p i = true) ∧ hit p = true) ∨ own = true)
      then (1 : ℝ) else 0) ≤
    (if c = true ∧ own = true then (1 : ℝ) else 0) +
      ∑ p, (if c = true ∧ p ∈ A ∧ att p = true ∧ (∀ i, verd p i = true) ∧ hit p = true then (1 : ℝ) else 0) := by
  have hnn : ∀ p, 0 ≤ (if c = true ∧ p ∈ A ∧ att p = true ∧ (∀ i, verd p i = true) ∧ hit p = true
      then (1 : ℝ) else 0) := fun p => by split_ifs <;> norm_num
  have hS0 := Finset.sum_nonneg (s := Finset.univ) fun p _ => hnn p
  by_cases hc : c = true ∧ ((∃ p ∈ A, att p = true ∧ (∀ i, verd p i = true) ∧ hit p = true) ∨ own = true)
  · rw [if_pos hc]
    obtain ⟨hc1, h2 | h2⟩ := hc
    · obtain ⟨p, hpA, hp⟩ := h2
      have h1 : (1 : ℝ) ≤ ∑ q, (if c = true ∧ q ∈ A ∧ att q = true ∧ (∀ i, verd q i = true) ∧ hit q = true
          then (1 : ℝ) else 0) := by
        have := Finset.single_le_sum (s := Finset.univ) (fun q _ => hnn q) (Finset.mem_univ p)
        rw [if_pos ⟨hc1, hpA, hp⟩] at this
        exact this
      have h0 : (0 : ℝ) ≤ (if c = true ∧ own = true then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · rw [if_pos ⟨hc1, h2⟩]; linarith
  · rw [if_neg hc]
    have h0 : (0 : ℝ) ≤ (if c = true ∧ own = true then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith

/-- (helper) **Proposition S10.1, one round, with total mass `Z`.** The statement of `foresight_round_finite` with the
weights summing to `Z` instead of one (so that it can be applied to the joint weights of an observed history). -/
theorem d_foresight_mass (m k : ℕ) (γ ρ sbar Z : ℝ) (P : Ω → ℝ) (kn : Ω → K) (blind cert : K → Bool)
    (A : K → Finset ι) (att : K → ι → Bool) (pv : K → ι → Fin k → ℝ) (verd : Ω → ι → Fin k → Bool)
    (hit : Ω → ι → Bool) (own : Ω → Bool) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hPZ : ∑ ω, P ω = Z)
    (hs : ∑ ω, P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0) ≤ sbar * Z)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ κ, cert κ = true → (A κ).card ≤ m)
    (hpv0 : ∀ κ p i, 0 ≤ pv κ p i) (hpv : ∀ κ p i, cert κ = true → blind κ = false → pv κ p i ≤ ρ)
    (hind : ∀ κ p (w : Fin k → Bool), cert κ = true → blind κ = false →
      ∑ ω, P ω * (if kn ω = κ ∧ verd ω p = w then 1 else 0) =
        (∑ ω, P ω * (if kn ω = κ then 1 else 0)) * ∏ i, (if w i = true then pv κ p i else 1 - pv κ p i))
    (hhit : ∀ κ p, cert κ = true →
      ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) ≤
        γ * e p * ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then 1 else 0))
    (hown : ∑ ω, P ω * (if cert (kn ω) = true ∧ own ω = true then 1 else 0) ≤ (∑ p, u p * e p) * Z) :
    ∑ ω, P ω * (if cert (kn ω) = true ∧ ((∃ p ∈ A (kn ω), att (kn ω) p = true ∧ (∀ i, verd ω p i = true) ∧
        hit ω p = true) ∨ own ω = true) then 1 else 0) ≤
      hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e * Z := by
  -- the fiber masses and the escape bound of a state
  set mk : K → ℝ := fun κ => ∑ ω, P ω * (if kn ω = κ then 1 else 0) with hmk
  set b : K → ℝ := fun κ => if blind κ = true then 1 else ρ ^ k with hb
  have hρk0 : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hρk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hb0 : ∀ κ, 0 ≤ b κ := fun κ => by simp only [hb]; split_ifs <;> linarith
  have hT0 : 0 ≤ topSum m e := by
    have h := Veil.Measured.sum_le_topSum_of_card_le m e he hm_le ∅ (by simp)
    simpa using h
  -- step 1: the union bound, pointwise, then summed
  have step1 : ∑ ω, P ω * (if cert (kn ω) = true ∧ ((∃ p ∈ A (kn ω), att (kn ω) p = true ∧
        (∀ i, verd ω p i = true) ∧ hit ω p = true) ∨ own ω = true) then 1 else 0) ≤
      ∑ ω, P ω * (if cert (kn ω) = true ∧ own ω = true then 1 else 0) +
        ∑ p, ∑ ω, P ω * (if cert (kn ω) = true ∧ p ∈ A (kn ω) ∧ att (kn ω) p = true ∧
          (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) := by
    rw [Finset.sum_comm (f := fun p ω => P ω * _), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (d_union_pointwise _ _ _ _ _ _) (hP0 ω)
  -- step 2: each position, split by the state
  have step2 : ∀ p, ∑ ω, P ω * (if cert (kn ω) = true ∧ p ∈ A (kn ω) ∧ att (kn ω) p = true ∧
      (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) ≤
      ∑ κ, (if cert κ = true ∧ p ∈ A κ then γ * e p * (b κ * mk κ) else 0) := by
    intro p
    rw [d_fiber kn]
    refine Finset.sum_le_sum fun κ _ => ?_
    have hrw : ∑ ω, (if kn ω = κ then P ω * (if cert (kn ω) = true ∧ p ∈ A (kn ω) ∧ att (kn ω) p = true ∧
        (∀ i, verd ω p i = true) ∧ hit ω p = true then (1 : ℝ) else 0) else 0) =
        (if cert κ = true ∧ p ∈ A κ ∧ att κ p = true then
          ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) else 0) := by
      split_ifs with hc
      · refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hk : kn ω = κ
        · subst hk; simp [hc]
        · simp [hk]
      · refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases hk : kn ω = κ
        · subst hk
          rw [if_pos rfl]
          have : ¬ (cert (kn ω) = true ∧ p ∈ A (kn ω) ∧ att (kn ω) p = true ∧
              (∀ i, verd ω p i = true) ∧ hit ω p = true) := fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
          simp [this]
        · simp [hk]
    rw [hrw]
    -- the escape chance in the state κ
    have hesc : ∀ κ, cert κ = true →
        ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then 1 else 0) ≤ b κ * mk κ := by
      intro κ hc
      by_cases hbl : blind κ = true
      · simp only [hb, hbl, if_true, one_mul, hmk]
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hP0 ω)
        by_cases h1 : kn ω = κ
        · simp only [h1, true_and]; split_ifs <;> norm_num
        · simp [h1]
      · have hbf : blind κ = false := by simpa using hbl
        have hall : ∀ ω, (kn ω = κ ∧ (∀ i, verd ω p i = true)) ↔ (kn ω = κ ∧ verd ω p = fun _ => true) := by
          intro ω; constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, funext h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by rw [h2]⟩
        have heq : ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then (1 : ℝ) else 0) =
            ∑ ω, P ω * (if kn ω = κ ∧ verd ω p = (fun _ => true) then 1 else 0) :=
          Finset.sum_congr rfl fun ω _ => by simp only [hall ω]
        rw [heq, hind κ p _ hc hbf]
        simp only [hb, hbl, if_false, Bool.false_eq_true]
        have hprod : ∏ i, (if (fun _ : Fin k => true) i = true then pv κ p i else 1 - pv κ p i) ≤ ρ ^ k := by
          simp only [if_true]
          calc ∏ i, pv κ p i ≤ ∏ _i : Fin k, ρ :=
                Finset.prod_le_prod₀ (s := Finset.univ) (h0 := fun i _ => hpv0 κ p i)
                  (h1 := fun i _ => hpv κ p i hc hbf)
            _ = ρ ^ k := by simp
        have hm0 : 0 ≤ mk κ := Finset.sum_nonneg fun ω _ => mul_nonneg (hP0 ω) (by split_ifs <;> norm_num)
        rw [mul_comm (ρ ^ k)]
        exact mul_le_mul_of_nonneg_left hprod hm0
    split_ifs with h1 h2 h2
    · calc ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0)
          ≤ γ * e p * ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then 1 else 0) := hhit κ p h1.1
        _ ≤ γ * e p * (b κ * mk κ) := mul_le_mul_of_nonneg_left (hesc κ h1.1) (mul_nonneg hγ (he p))
    · exact absurd ⟨h1.1, h1.2.1⟩ h2
    · have hm0 : 0 ≤ mk κ := Finset.sum_nonneg fun ω _ => mul_nonneg (hP0 ω) (by split_ifs <;> norm_num)
      exact mul_nonneg (mul_nonneg hγ (he p)) (mul_nonneg (hb0 κ) hm0)
    · exact le_rfl
  -- step 3: sum over positions, at most `Top_m(e)` in each state
  have step3 : ∑ p, ∑ κ, (if cert κ = true ∧ p ∈ A κ then γ * e p * (b κ * mk κ) else 0) ≤
      γ * topSum m e * ∑ κ, (if cert κ = true then b κ * mk κ else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun κ _ => ?_
    have hm0 : 0 ≤ mk κ := Finset.sum_nonneg fun ω _ => mul_nonneg (hP0 ω) (by split_ifs <;> norm_num)
    by_cases hc : cert κ = true
    · have hsplit : ∑ p, (if cert κ = true ∧ p ∈ A κ then γ * e p * (b κ * mk κ) else 0) =
          γ * (b κ * mk κ) * ∑ p ∈ A κ, e p := by
        have hc' : ∀ q, (if cert κ = true ∧ q ∈ A κ then γ * e q * (b κ * mk κ) else 0) =
            (if q ∈ A κ then γ * e q * (b κ * mk κ) else 0) := fun q => by simp [hc]
        rw [Finset.sum_congr rfl fun q _ => hc' q, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        rw [show γ * (b κ * mk κ) * ∑ p ∈ A κ, e p = ∑ p ∈ A κ, γ * (b κ * mk κ) * e p from Finset.mul_sum _ _ _]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit, if_pos hc]
      have htop := Veil.Measured.sum_le_topSum_of_card_le m e he hm_le (A κ) (hA κ hc)
      have := mul_le_mul_of_nonneg_left htop (mul_nonneg hγ (mul_nonneg (hb0 κ) hm0))
      linarith
    · simp [hc]
  -- step 4: the state's escape bound averages to at most `ρ^k + (1 − ρ^k)·s̄`
  have step4 : ∑ κ, (if cert κ = true then b κ * mk κ else 0) ≤ (ρ ^ k + (1 - ρ ^ k) * sbar) * Z := by
    have hre : ∑ κ, (if cert κ = true then b κ * mk κ else 0) =
        ∑ ω, P ω * (if cert (kn ω) = true then b (kn ω) else 0) := by
      rw [d_fiber kn (fun ω => P ω * (if cert (kn ω) = true then b (kn ω) else 0))]
      refine Finset.sum_congr rfl fun κ _ => ?_
      simp only [hmk]
      split_ifs with hc
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hk : kn ω = κ
        · subst hk; simp [hc]; ring
        · simp [hk]
      · refine (Finset.sum_eq_zero fun ω _ => ?_).symm
        by_cases hk : kn ω = κ
        · subst hk; simp [hc]
        · simp [hk]
    rw [hre]
    have hpt : ∀ ω, P ω * (if cert (kn ω) = true then b (kn ω) else 0) ≤
        ρ ^ k * P ω + (1 - ρ ^ k) * (P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0)) := by
      intro ω
      have h0 := hP0 ω
      simp only [hb]
      by_cases hc : cert (kn ω) = true <;> by_cases hbl : blind (kn ω) = true <;> simp [hc, hbl] <;> nlinarith
    calc ∑ ω, P ω * (if cert (kn ω) = true then b (kn ω) else 0)
        ≤ ∑ ω, (ρ ^ k * P ω + (1 - ρ ^ k) *
            (P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0))) := Finset.sum_le_sum fun ω _ => hpt ω
      _ = ρ ^ k * Z + (1 - ρ ^ k) *
            ∑ ω, P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPZ]
      _ ≤ ρ ^ k * Z + (1 - ρ ^ k) * (sbar * Z) := by
          have := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hρk1)
          linarith
      _ = (ρ ^ k + (1 - ρ ^ k) * sbar) * Z := by ring
  have hsum2 := Finset.sum_le_sum (s := Finset.univ) fun p _ => step2 p
  have h4 := mul_le_mul_of_nonneg_left step4 (mul_nonneg hγ hT0)
  unfold hazard
  have hring : γ * topSum m e * ((ρ ^ k + (1 - ρ ^ k) * sbar) * Z) =
      γ * (sbar + (1 - sbar) * ρ ^ k) * topSum m e * Z := by ring
  rw [add_mul]
  linarith [step1, hsum2, step3, h4, hown, hring]

/-- **Proposition S10.1, one round, in a finite model.** Given what the controller has observed, the round's outcome `ω`
has weights `P` summing to one. Its state and whatever the adversary knows form `kn ω` (any finite type): whether the
round is blind, whether the certificates hold, the set `A` of the adversary's positions (at most `m` where the
certificates hold), and its attempts `att`, any function of what it knows. Each position `p` has `k` verdicts
`verd ω p`; an attempt escapes when all `k` pass, and an escape harms (`hit`) with chance at most `γ·e p` given the
state and the escape. Where the certificates hold in a round that is not blind, the authorizers' verdicts on `p` are
independent given the state and what the adversary knows, the `i`-th passing with chance `pv κ p i ∈ [0, ρ_A]`
(`hind`: the law of the verdict vector given `κ` is the product law). The round is blind while the certificates hold
with chance at most `s̄`, and the parties' own term (`own`) harms while they hold with chance at most `Σ_p u p·e p`.
Then the chance that the certificates hold and a harm passes through the bottleneck, by an adversarial position or by
the parties' own term, is at most `γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)·ρ_A^k`. The union over the
positions and the product of the verdicts are derived here, not assumed. -/
theorem foresight_round_finite (m k : ℕ) (γ ρ sbar : ℝ) (P : Ω → ℝ) (kn : Ω → K) (blind cert : K → Bool)
    (A : K → Finset ι) (att : K → ι → Bool) (pv : K → ι → Fin k → ℝ) (verd : Ω → ι → Fin k → Bool)
    (hit : Ω → ι → Bool) (own : Ω → Bool) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ κ, cert κ = true → (A κ).card ≤ m)
    (hpv0 : ∀ κ p i, 0 ≤ pv κ p i) (hpv : ∀ κ p i, cert κ = true → blind κ = false → pv κ p i ≤ ρ)
    (hind : ∀ κ p (w : Fin k → Bool), cert κ = true → blind κ = false →
      ∑ ω, P ω * (if kn ω = κ ∧ verd ω p = w then 1 else 0) =
        (∑ ω, P ω * (if kn ω = κ then 1 else 0)) * ∏ i, (if w i = true then pv κ p i else 1 - pv κ p i))
    (hhit : ∀ κ p, cert κ = true →
      ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) ≤
        γ * e p * ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then 1 else 0))
    (hown : ∑ ω, P ω * (if cert (kn ω) = true ∧ own ω = true then 1 else 0) ≤ ∑ p, u p * e p) :
    ∑ ω, P ω * (if cert (kn ω) = true ∧ ((∃ p ∈ A (kn ω), att (kn ω) p = true ∧ (∀ i, verd ω p i = true) ∧
        hit ω p = true) ∨ own ω = true) then 1 else 0) ≤
      hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  have h := d_foresight_mass m k γ ρ sbar 1 P kn blind cert A att pv verd hit own u e hm_le hP0 hP1
    (by rw [mul_one]; exact hs) hγ hρ0 hρ1 he hA hpv0 hpv hind hhit (by rw [mul_one]; exact hown)
  rwa [mul_one] at h

end ForesightFinite

section ForesightOverTime

variable {α β ι K : Type} [Fintype α] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- The joint weight, over the round that follows the first `t` rounds, of a quantity `F h x` of that round (`h` the
world history of the `t` rounds, newest first, `x` the round's outcome), together with the first `t` rounds being seen
by the bottleneck as `o`. Divided by `obsMass P obs t o`, it is the mean of `F` given the observed history `o`. -/
def obsRound (P : Process α) (obs : α → β) (t : ℕ) (o : List β) (F : List α → α → ℝ) : ℝ :=
  ∑ f : Fin t → α, ∑ x, if (List.ofFn f).map obs = o then
    Veil.Measured.mass P (List.ofFn f) * P.law (List.ofFn f) x * F (List.ofFn f) x else 0

/-- (helper) `obsRound` as a sum over pairs (history, outcome) with weights. -/
theorem d_obsRound_eq (P : Process α) (obs : α → β) (t : ℕ) (o : List β) (F : List α → α → ℝ) :
    obsRound P obs t o F = ∑ ω : (Fin t → α) × α,
      (if (List.ofFn ω.1).map obs = o then Veil.Measured.mass P (List.ofFn ω.1) * P.law (List.ofFn ω.1) ω.2
        else 0) * F (List.ofFn ω.1) ω.2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **Proposition S10.1 over time, in a finite model, with Corollary 5.2's second form.** The world is a process on a
finite alphabet; the bottleneck sees the image of each outcome under `obs`. In the round after a world history `h`,
`kn h x` is the round's state and whatever the adversary knows (any finite type), and the premises of
`foresight_round_finite` hold given each observed history `o` of every length `t` (written with `obsRound`, the joint
weight with `o`): blind while the certificates hold with chance at most `s̄`; the verdicts independent given the state
and what the adversary knows, each passing with chance at most `ρ_A` where the certificates hold and the round is not
blind; an escape harming with chance at most `γ·e_o(p)`; the parties' own term at most `Σ_p u_o(p)·e_o(p)`; at most `m`
adversarial positions where the certificates hold. A harm in a round after a history in `G` (the certificates hold)
is an escape that harms or the parties' own harm, with the certificates holding in that round. If the allotment `a o`
covers `γ·ῑ·Top_m(e_o) + Σ_p u_o(p)·e_o(p)`, `ῑ = s̄ + (1 − s̄)·ρ_A^k`, and is within what remains of `L₀` along every
reachable history, then the chance of a harm within `T` rounds is at most the chance that the certificates fail within
them plus `L₀`, whatever the adversary knows. -/
theorem foresight_ledger_finite (P : Process α) (obs : α → β) (harm : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List β → ℝ) (m k : ℕ) (γ ρ sbar : ℝ) (u e : List β → ι → ℝ) (kn : List α → α → K)
    (blind cert : K → Bool) (A : K → Finset ι) (att : K → ι → Bool) (pv : K → ι → Fin k → ℝ)
    (verd : List α → α → ι → Fin k → Bool) (hit : List α → α → ι → Bool) (own : List α → α → Bool)
    (hm_le : m ≤ Fintype.card ι) (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ o p, 0 ≤ e o p)
    (hA : ∀ κ, cert κ = true → (A κ).card ≤ m)
    (hpv0 : ∀ κ p i, 0 ≤ pv κ p i) (hpv : ∀ κ p i, cert κ = true → blind κ = false → pv κ p i ≤ ρ)
    (hs : ∀ t o, obsRound P obs t o (fun h x => if blind (kn h x) = true ∧ cert (kn h x) = true then 1 else 0) ≤
      sbar * Veil.Measured.obsMass P obs t o)
    (hind : ∀ t o κ p (w : Fin k → Bool), cert κ = true → blind κ = false →
      obsRound P obs t o (fun h x => if kn h x = κ ∧ verd h x p = w then 1 else 0) =
        obsRound P obs t o (fun h x => if kn h x = κ then 1 else 0) *
          ∏ i, (if w i = true then pv κ p i else 1 - pv κ p i))
    (hhit : ∀ t o κ p, cert κ = true →
      obsRound P obs t o (fun h x => if kn h x = κ ∧ (∀ i, verd h x p i = true) ∧ hit h x p = true then 1 else 0) ≤
        γ * e o p * obsRound P obs t o (fun h x => if kn h x = κ ∧ (∀ i, verd h x p i = true) then 1 else 0))
    (hown : ∀ t o, obsRound P obs t o (fun h x => if cert (kn h x) = true ∧ own h x = true then 1 else 0) ≤
      (∑ p, u o p * e o p) * Veil.Measured.obsMass P obs t o)
    (hharm : ∀ h x, G h = true → harm h x = true → cert (kn h x) = true ∧
      ((∃ p ∈ A (kn h x), att (kn h x) p = true ∧ (∀ i, verd h x p i = true) ∧ hit h x p = true) ∨ own h x = true))
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  refine Veil.Measured.foresight_ledger_joint P obs harm G L₀ a m γ (ρ ^ k) sbar u e ?_ hcap hspend hG T
  intro t o
  -- the round's weights given the observed history `o`
  set W : (Fin t → α) × α → ℝ := fun ω => if (List.ofFn ω.1).map obs = o then
    Veil.Measured.mass P (List.ofFn ω.1) * P.law (List.ofFn ω.1) ω.2 else 0 with hW
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
    simp only [hW]; split_ifs
    · exact mul_nonneg (Veil.Measured.mass_nonneg P _) (P.nonneg _ _)
    · exact le_rfl
  have hWZ : ∑ ω, W ω = Veil.Measured.obsMass P obs t o := by
    simp only [hW, Veil.Measured.obsMass]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · dsimp only
      rw [← Finset.mul_sum, P.total, mul_one]
    · simp
  have hconv : ∀ F, obsRound P obs t o F = ∑ ω, W ω * F (List.ofFn ω.1) ω.2 := fun F => d_obsRound_eq P obs t o F
  have hmain := d_foresight_mass (Ω := (Fin t → α) × α) m k γ ρ sbar (Veil.Measured.obsMass P obs t o) W
    (fun ω => kn (List.ofFn ω.1) ω.2) blind cert A att pv (fun ω => verd (List.ofFn ω.1) ω.2)
    (fun ω => hit (List.ofFn ω.1) ω.2) (fun ω => own (List.ofFn ω.1) ω.2) (u o) (e o) hm_le hW0 hWZ
    (by have := hs t o; rwa [hconv] at this) hγ hρ0 hρ1 (he o) hA hpv0 hpv
    (fun κ p w hc hb => by have := hind t o κ p w hc hb; rwa [hconv, hconv] at this)
    (fun κ p hc => by have := hhit t o κ p hc; rwa [hconv, hconv] at this)
    (by have := hown t o; rwa [hconv] at this)
  refine le_trans ?_ hmain
  -- the joint chance of `G` and a harm is at most the chance of the event of the round
  simp only [Veil.Measured.jointHarm, harmNext]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [hW]
  split_ifs with ho hg
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : harm (List.ofFn f) x = true
    · rw [if_pos hx, if_pos (hharm _ x hg hx)]; ring_nf; exact le_rfl
    · rw [if_neg hx]
      have : 0 ≤ Veil.Measured.mass P (List.ofFn f) * P.law (List.ofFn f) x := mul_nonneg
        (Veil.Measured.mass_nonneg P _) (P.nonneg _ _)
      have h2 : (0 : ℝ) ≤ (if cert (kn (List.ofFn f) x) = true ∧ ((∃ p ∈ A (kn (List.ofFn f) x),
          att (kn (List.ofFn f) x) p = true ∧ (∀ i, verd (List.ofFn f) x p i = true) ∧ hit (List.ofFn f) x p = true) ∨
          own (List.ofFn f) x = true) then 1 else 0) := by split_ifs <;> norm_num
      nlinarith
  · rw [mul_zero]
    refine Finset.sum_nonneg fun x _ => ?_
    exact mul_nonneg (mul_nonneg (Veil.Measured.mass_nonneg P _) (P.nonneg _ _)) (by split_ifs <;> norm_num)
  · simp

end ForesightOverTime

/-! ## Proposition S10.2 in a finite model: the per-attempt premises and the linearity step derived -/

section RemovalFinite

variable {α β S : Type} [Fintype α] [DecidableEq β] [Fintype S] [DecidableEq S]

/-- (helper) A reachable history of a process is reachable on the tree of its law. -/
theorem d_reach_of_race (P : Process α) : ∀ h, raceReach P.law h → Reach P h
  | [] => fun _ => trivial
  | _ :: h => fun hh => ⟨d_reach_of_race P h hh.1, hh.2⟩

/-- (helper) The expected total over `n` rounds is the sum of the means of the next round's expectation. -/
theorem d_expTotal_eq (P : Process α) (g : List α → α → ℝ) : ∀ n h,
    expTotal P.law g n h = ∑ t ∈ Finset.range n,
      Veil.Measured.extMean P t h (fun h' => ∑ x, P.law h' x * g h' x) := by
  intro n
  induction n with
  | zero => intro h; simp [expTotal]
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ']
    simp only [expTotal]
    simp_rw [Veil.Measured.extMean_succ', ih]
    simp only [Veil.Measured.extMean, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    ring

/-- (helper) The mean of a constant is the constant. -/
theorem d_extMean_const (P : Process α) (c : ℝ) : ∀ t h, Veil.Measured.extMean P t h (fun _ => c) = c := by
  intro t
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    rw [Veil.Measured.extMean_succ']
    simp only [ih]
    rw [← Finset.sum_mul, P.total, one_mul]

/-- (helper) If each round is blind with chance at most `s̄` given each observed history, the expected number of blind
rounds among the first `T` is at most `T·s̄`. -/
theorem d_blind_rounds (P : Process α) (obs : α → β) (blind : List α → α → Bool) (sbar : ℝ)
    (hs : ∀ t o, obsRound P obs t o (fun h x => if blind h x = true then 1 else 0) ≤
      sbar * Veil.Measured.obsMass P obs t o) (T : ℕ) :
    expTotal P.law (fun h x => if blind h x = true then 1 else 0) T [] ≤ T * sbar := by
  rw [d_expTotal_eq]
  have hstep : ∀ t, Veil.Measured.extMean P t [] (fun h' => ∑ x, P.law h' x *
      (if blind h' x = true then 1 else 0)) ≤ sbar := by
    intro t
    have hc : ∀ t o, Veil.Measured.jointHarm P obs blind (fun _ => true) t o ≤
        sbar * Veil.Measured.obsMass P obs t o := by
      intro t o
      refine le_trans (le_of_eq ?_) (hs t o)
      simp only [Veil.Measured.jointHarm, obsRound, harmNext, if_true]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      · simp
    have := Veil.Measured.joint_mean_le P obs blind (fun _ => true) (fun _ => sbar) hc t
    simp only [if_true, harmNext] at this
    rwa [d_extMean_const] at this
  calc ∑ t ∈ Finset.range T, Veil.Measured.extMean P t [] (fun h' => ∑ x, P.law h' x *
        (if blind h' x = true then 1 else 0))
      ≤ ∑ _t ∈ Finset.range T, sbar := Finset.sum_le_sum fun t _ => hstep t
    _ = T * sbar := by simp

/-- (helper) A count of flagged units in a round, weighted and restricted to states with `c`, split by state and unit. -/
theorem d_count_split {n : ℕ} (w : α → ℝ) (st : α → S) (c : S → Bool) (fl : α → Fin n → Bool) :
    ∑ x, w x * (if c (st x) = true then (((Finset.univ.filter fun j => fl x j = true).card : ℕ) : ℝ) else 0) =
      ∑ σ, (if c σ = true then ∑ j, ∑ x, w x * (if st x = σ ∧ fl x j = true then 1 else 0) else 0) := by
  rw [d_fiber st]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hc
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : st x = σ
    · subst hx
      simp only [hc, if_true, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, true_and]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp [hx]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : st x = σ
    · subst hx; simp [hc]
    · simp [hx]

omit [Fintype S] in
/-- (helper) Units that do not attempt do not harm: the sum over units of the harms in a state is the sum over the
attempting units. -/
theorem d_sum_attempting {n : ℕ} (w : α → ℝ) (st : α → S) (σ : S) (att : Fin n → Bool) (fl : α → Fin n → Bool)
    (hfl : ∀ x j, st x = σ → fl x j = true → att j = true) :
    ∑ j, ∑ x, w x * (if st x = σ ∧ fl x j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.filter (fun j => att j = true), ∑ x, w x * (if st x = σ ∧ fl x j = true then 1 else 0) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ (st x = σ ∧ fl x j = true) := fun h => hj (hfl x j h.1 h.2)
    simp [this]

/-- **Proposition S10.2 in a finite model (removal without the premise).** The world is a process on a finite alphabet,
seen by the controller through `obs`. The round after the history `h` with outcome `x` has the state `st h x`, which the
adversary knows (blind or not by `blindS`); each of the units `j` attempts (`att h σ j`) as any function of the past and
the state, at most `m_P` of them in any state; a unit harms (`hit`) only if it attempts, and is removed (`rem`). Given
each observed history the round is blind with chance at most `s̄`. Given the past and the state: in a blind round an
attempt harms with chance at most `γ·θ`; in a round that is not blind an attempt harms with chance at most `η'` and ends
in removal with chance at least `κ' > 0`. The removals along every reachable history are at most `M` (each forfeits a
deposit). If every harm is some unit's harm, then these units harm within `T` rounds with chance at most
`T·m_P·s̄·γθ + M·η'/κ'`. The aggregate premise of `Veil.Records.removal_without_premise`
(`κ'·E[harms] ≤ η'·E[removals]` in the rounds that are not blind) is derived here from the per-attempt premises. -/
theorem removal_finite {n : ℕ} (P : Process α) (obs : α → β) (st : List α → α → S) (blindS : S → Bool)
    (att : List α → S → Fin n → Bool) (hit rem : List α → α → Fin n → Bool) (harm : List α → α → Bool)
    (mP : ℕ) (γ θ sbar η κ M : ℝ) (T : ℕ)
    (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hs : ∀ t o, obsRound P obs t o (fun h x => if blindS (st h x) = true then 1 else 0) ≤
      sbar * Veil.Measured.obsMass P obs t o)
    (hatt : ∀ h σ, Reach P h → (Finset.univ.filter fun j => att h σ j = true).card ≤ mP)
    (hhit : ∀ h x j, hit h x j = true → att h (st h x) j = true)
    (hblind : ∀ h σ j, Reach P h → blindS σ = true → att h σ j = true →
      ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0) ≤
        γ * θ * ∑ x, P.law h x * (if st h x = σ then 1 else 0))
    (hharmη : ∀ h σ j, Reach P h → blindS σ = false → att h σ j = true →
      ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0) ≤
        η * ∑ x, P.law h x * (if st h x = σ then 1 else 0))
    (hremκ : ∀ h σ j, Reach P h → blindS σ = false → att h σ j = true →
      κ * ∑ x, P.law h x * (if st h x = σ then 1 else 0) ≤
        ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0))
    (hM : ∀ h, Reach P h →
      catchesAlong (fun h x => (((Finset.univ.filter fun j => rem h x j = true).card : ℕ) : ℝ)) h ≤ M)
    (hharm : ∀ h x, harm h x = true → ∃ j, hit h x j = true) :
    firstHarm P.law harm T [] ≤ T * mP * sbar * γ * θ + η / κ * M := by
  set cnt : List α → α → ℝ := fun h x => (((Finset.univ.filter fun j => hit h x j = true).card : ℕ) : ℝ) with hcnt
  have hcnt0 : ∀ h x, 0 ≤ cnt h x := fun h x => Nat.cast_nonneg _
  have hmass0 : ∀ h σ, 0 ≤ ∑ x, P.law h x * (if st h x = σ then (1 : ℝ) else 0) := fun h σ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
  refine Veil.Records.removal_without_premise P.law harm (fun h x => blindS (st h x))
    (fun h x => if blindS (st h x) = true then cnt h x else 0)
    (fun h x => if blindS (st h x) = false then cnt h x else 0)
    (fun h x => (((Finset.univ.filter fun j => rem h x j = true).card : ℕ) : ℝ))
    mP γ θ sbar η κ M T P.nonneg P.total (Nat.cast_nonneg _) hγ hθ hη hκ
    (fun h x => by split_ifs <;> simp [hcnt0])
    (fun h x => by split_ifs <;> simp [hcnt0])
    ?_ (d_blind_rounds P obs (fun h x => blindS (st h x)) sbar hs T) ?_ ?_
    (fun h hh => hM h (d_reach_of_race P h hh))
  · -- a harm is some unit's harm, so the count is at least one
    intro h x hx
    obtain ⟨j, hj⟩ := hharm h x hx
    have h1 : 1 ≤ cnt h x := by
      simp only [hcnt]
      have : 0 < (Finset.univ.filter fun j => hit h x j = true).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      exact_mod_cast this
    cases hb : blindS (st h x) <;> simp <;> linarith
  · -- blind rounds: each of at most `m_P` attempting units harms with chance at most `γθ`
    intro h hh
    have hR := d_reach_of_race P h hh
    have e1 : ∑ x, P.law h x * (if blindS (st h x) = true then cnt h x else 0) =
        ∑ σ, (if blindS σ = true then ∑ j, ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0)
          else 0) := d_count_split (P.law h) (st h) blindS (hit h)
    have e2 : ∑ x, P.law h x * (if blindS (st h x) = true then 1 else 0) =
        ∑ σ, (if blindS σ = true then ∑ x, P.law h x * (if st h x = σ then 1 else 0) else 0) := by
      rw [d_fiber (st h)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with hc
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : st h x = σ
        · subst hx; simp [hc]
        · simp [hx]
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : st h x = σ
        · subst hx; simp [hc]
        · simp [hx]
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs with hb
    · rw [d_sum_attempting (P.law h) (st h) σ (att h σ) (hit h) (fun x j hx hj => hx ▸ hhit h x j hj)]
      calc ∑ j ∈ Finset.univ.filter (fun j => att h σ j = true),
            ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j => att h σ j = true),
              γ * θ * ∑ x, P.law h x * (if st h x = σ then 1 else 0) :=
            Finset.sum_le_sum fun j hj => hblind h σ j hR hb (by simpa using hj)
        _ = ((Finset.univ.filter fun j => att h σ j = true).card : ℝ) *
              (γ * θ * ∑ x, P.law h x * (if st h x = σ then 1 else 0)) := by simp
        _ ≤ (mP : ℝ) * (γ * θ * ∑ x, P.law h x * (if st h x = σ then 1 else 0)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hatt h σ hR)
              (mul_nonneg (mul_nonneg hγ hθ) (hmass0 h σ))
        _ = (mP : ℝ) * (γ * θ) * ∑ x, P.law h x * (if st h x = σ then 1 else 0) := by ring
    · simp
  · -- the other rounds: by linearity, `κ'·E[harms] ≤ η'·E[removals]`
    intro h hh
    have hR := d_reach_of_race P h hh
    have e1 : ∑ x, P.law h x * (if blindS (st h x) = false then cnt h x else 0) =
        ∑ σ, (if (!blindS σ) = true then ∑ j, ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0)
          else 0) := by
      rw [← d_count_split (P.law h) (st h) (fun σ => !blindS σ) (hit h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Bool.not_eq_true', hcnt]
    have e2 : ∑ x, P.law h x * (((Finset.univ.filter fun j => rem h x j = true).card : ℕ) : ℝ) =
        ∑ σ, (if (fun _ => true) σ = true then ∑ j, ∑ x, P.law h x *
          (if st h x = σ ∧ rem h x j = true then 1 else 0) else 0) := by
      rw [← d_count_split (P.law h) (st h) (fun _ => true) (rem h)]
      simp
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    simp only [if_true]
    split_ifs with hb
    · have hbf : blindS σ = false := by simpa using hb
      rw [d_sum_attempting (P.law h) (st h) σ (att h σ) (hit h) (fun x j hx hj => hx ▸ hhit h x j hj),
        Finset.mul_sum]
      have hrem0 : ∀ j, 0 ≤ ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then (1 : ℝ) else 0) := fun j =>
        Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
      calc ∑ j ∈ Finset.univ.filter (fun j => att h σ j = true),
            κ * ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0)
          ≤ ∑ j ∈ Finset.univ.filter (fun j => att h σ j = true),
              η * ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : att h σ j = true := by simpa using hj
            have a1 := hharmη h σ j hR hbf hj'
            have a2 := hremκ h σ j hR hbf hj'
            calc κ * ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0)
                ≤ κ * (η * ∑ x, P.law h x * (if st h x = σ then 1 else 0)) :=
                  mul_le_mul_of_nonneg_left a1 hκ.le
              _ = η * (κ * ∑ x, P.law h x * (if st h x = σ then 1 else 0)) := by ring
              _ ≤ η * ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0) :=
                  mul_le_mul_of_nonneg_left a2 hη
        _ ≤ ∑ j, η * ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => mul_nonneg hη (hrem0 j)
        _ = η * ∑ j, ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0) :=
            (Finset.mul_sum _ _ _).symm
    · rw [mul_zero]
      exact mul_nonneg hη (Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num))

end RemovalFinite

end

end PartD

section PartE

open scoped ENNReal

open Veil

noncomputable section

/-! ## E1. The race with a ratio that rises, summed over the chains (Section 10, "The guarantee", last paragraph) -/

section RaceSum

variable {α : Type} [Fintype α]

/-- (definition) A chain is live after history `h` while none of the steps along `h` ended in its catch (its
deposit's forfeit). -/
def chainLive (caught : List α → α → Bool) : List α → Bool
  | [] => true
  | x :: h => chainLive caught h && !caught h x

/-- (definition) A chain's harms in the stopped process: an attempt after `h` counts only while the certificates
have held through `h`. -/
def stopHarm (G : List α → Bool) (harm : List α → α → Bool) : List α → α → Bool :=
  fun h x => harm h x && G h

/-- (definition) A chain ends in the stopped process at its catch, or when the process stops (the certificates have
failed). -/
def stopCaught (G : List α → Bool) (caught : List α → α → Bool) : List α → α → Bool :=
  fun h x => caught h x || !G h

/-- (definition) The ratio at which a chain ends along a path: `chainEnd harm caught r xs h` reads the outcomes `xs`
(oldest first) after the history `h`, and is the ratio `r` known at the attempt that ends the chain in a harm or a
catch, or the ratio after the last outcome if neither comes. -/
def chainEnd (harm caught : List α → α → Bool) (r : List α → ℝ) : List α → List α → ℝ
  | [], h => r h
  | x :: xs, h => if harm h x then r h else if caught h x then r h else chainEnd harm caught r xs (x :: h)

/-- (helper) The race's reachability for a process's law is reachability in the process. -/
theorem e_reach_of_raceReach (P : Process α) : ∀ h, raceReach P.law h → Reach P h
  | [] => fun _ => trivial
  | _ :: h => fun hr => ⟨e_reach_of_raceReach P h hr.1, hr.2⟩

/-- (helper) A first-harm chance is nonnegative. -/
theorem e_harmWithin_nonneg (P : Process α) (e : List α → α → Bool) : ∀ n h, 0 ≤ harmWithin P e n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    simp only [harmWithin]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs; exacts [zero_le_one, ih _])

/-- (helper) Stopping at the first failure of a monotone certificate event: a harm comes after a failure, or in a round
entered with the certificates held. -/
theorem e_harm_le_fail_add_stopped (P : Process α) (e : List α → α → Bool) (G : List α → Bool) :
    ∀ n h, G h = true → harmWithin P e n h ≤ failWithin P G n h + harmWithin P (fun h x => e h x && G h) n h := by
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin, failWithin]
  | succ n ih =>
    intro h hG
    simp only [harmWithin, failWithin, hG, Bool.and_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    by_cases he : e h x = true
    · simp only [he, if_true]
      have : 0 ≤ (if G (x :: h) = true then failWithin P G n (x :: h) else 1) := by
        split_ifs
        · exact failWithin_nonneg P G n _
        · exact zero_le_one
      linarith
    · simp only [he, if_false, Bool.false_eq_true]
      by_cases hg : G (x :: h) = true
      · simp only [hg, if_true]; exact ih _ hg
      · simp only [hg, if_false, Bool.false_eq_true]
        have := harmWithin_le_one P e n (x :: h)
        have := e_harmWithin_nonneg P (fun h x => e h x && G h) n (x :: h)
        linarith

/-- (helper) A first harm by one of several events is at most the sum of the first-harm chances of the events. -/
theorem e_harmWithin_union {ι : Type} (P : Process α) (e : List α → α → Bool) (C : Finset ι)
    (f : ι → List α → α → Bool) (g : List α → α → Bool)
    (hcov : ∀ h x, e h x = true → g h x = true ∨ ∃ c ∈ C, f c h x = true) :
    ∀ n h, harmWithin P e n h ≤ harmWithin P g n h + ∑ c ∈ C, harmWithin P (f c) n h := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    simp only [harmWithin]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    have hg0 : 0 ≤ (if g h x then 1 else harmWithin P g n (x :: h)) := by
      split_ifs; exacts [zero_le_one, e_harmWithin_nonneg P g n _]
    have hf0 : ∀ c, 0 ≤ (if f c h x then 1 else harmWithin P (f c) n (x :: h)) := fun c => by
      split_ifs; exacts [zero_le_one, e_harmWithin_nonneg P (f c) n _]
    by_cases he : e h x = true
    · simp only [he, if_true]
      rcases hcov h x he with hg | ⟨c, hc, hfc⟩
      · have := Finset.sum_nonneg fun c (_ : c ∈ C) => hf0 c
        simp only [hg, if_true] at *; linarith
      · have h1 : (1 : ℝ) ≤ ∑ c ∈ C, (if f c h x then 1 else harmWithin P (f c) n (x :: h)) := by
          have := Finset.single_le_sum (fun c (_ : c ∈ C) => hf0 c) hc
          simp only [hfc, if_true] at this; exact this
        linarith
    · simp only [he, if_false, Bool.false_eq_true]
      have h1 := ih (x :: h)
      have h2 : harmWithin P g n (x :: h) ≤ (if g h x then 1 else harmWithin P g n (x :: h)) := by
        split_ifs
        · exact harmWithin_le_one P g n _
        · exact le_rfl
      have h3 : ∀ c, harmWithin P (f c) n (x :: h) ≤ (if f c h x then 1 else harmWithin P (f c) n (x :: h)) :=
        fun c => by
          split_ifs
          · exact harmWithin_le_one P (f c) n _
          · exact le_rfl
      have := Finset.sum_le_sum fun c (_ : c ∈ C) => h3 c
      linarith

/-- (helper) A first-harm chance is at most the sum over the rounds of the chance of a harm in each. -/
theorem e_harmWithin_le_sum (P : Process α) (e : List α → α → Bool) :
    ∀ n h, harmWithin P e n h ≤ ∑ t ∈ Finset.range n, Measured.extMean P t h (harmNext P e) := by
  intro n
  induction n with
  | zero => intro h; simp [harmWithin]
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ']
    have e0 : Measured.extMean P 0 h (harmNext P e) = harmNext P e h := rfl
    simp only [harmWithin, Measured.extMean_succ', e0]
    have : ∑ i ∈ Finset.range n, ∑ x, P.law h x * Measured.extMean P i (x :: h) (harmNext P e) =
        ∑ x, P.law h x * ∑ i ∈ Finset.range n, Measured.extMean P i (x :: h) (harmNext P e) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    rw [this, harmNext, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    have h1 := ih (x :: h)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) =>
      Measured.extMean_nonneg P i (x :: h) (harmNext P e) fun h' =>
        Finset.sum_nonneg fun y _ => mul_nonneg (P.nonneg h' y) (by split_ifs <;> norm_num)
    split_ifs
    · linarith
    · linarith

/-- (helper) A live chain's first harm in the process is its race. -/
theorem e_chain_race (P : Process α) (harm caught : List α → α → Bool) :
    ∀ n h, chainLive caught h = true →
      harmWithin P (fun h x => harm h x && chainLive caught h) n h = raceHarm P.law harm caught n h := by
  have hdead : ∀ n h, chainLive caught h = false →
      harmWithin P (fun h x => harm h x && chainLive caught h) n h = 0 := by
    intro n
    induction n with
    | zero => intro h _; simp [harmWithin]
    | succ n ih =>
      intro h hd
      simp only [harmWithin, hd, Bool.and_false]
      refine Finset.sum_eq_zero fun x _ => ?_
      have : chainLive caught (x :: h) = false := by simp [chainLive, hd]
      simp [ih _ this]
  intro n
  induction n with
  | zero => intro h _; simp [harmWithin, raceHarm]
  | succ n ih =>
    intro h hl
    simp only [harmWithin, raceHarm, hl, Bool.and_true]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    by_cases hh : harm h x = true
    · simp [hh]
    · by_cases hc : caught h x = true
      · have : chainLive caught (x :: h) = false := by simp [chainLive, hc]
        simp [hh, hc, hdead n _ this]
      · have : chainLive caught (x :: h) = true := by simp [chainLive, hl, hc]
        simp [hh, hc, ih _ this]

/-- (helper) The mean over the next `n` rounds reads only the histories that extend `h` by `n` outcomes. -/
theorem e_extMean_congr (P : Process α) : ∀ (n : ℕ) (h : List α) (F F' : List α → ℝ),
    (∀ ys : List α, ys.length = n → F (ys ++ h) = F' (ys ++ h)) →
    Measured.extMean P n h F = Measured.extMean P n h F' := by
  intro n
  induction n with
  | zero => intro h F F' hF; exact hF [] rfl
  | succ n ih =>
    intro h F F' hF
    rw [Measured.extMean_succ', Measured.extMean_succ']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih (x :: h) F F' fun ys hys => by
      have := hF (ys ++ [x]) (by simp [hys])
      simpa using this]

/-- (helper) The mean of a constant is the constant, from any history. -/
theorem e_extMean_const (P : Process α) : ∀ (n : ℕ) (h : List α) (c : ℝ), Measured.extMean P n h (fun _ => c) = c := by
  intro n
  induction n with
  | zero => intro h c; rfl
  | succ n ih =>
    intro h c
    rw [Measured.extMean_succ']
    simp only [ih, ← Finset.sum_mul, P.total, one_mul]

/-- (helper) The expected end ratio is the mean over paths of the ratio at which the chain ends. -/
theorem e_endRatio_eq (P : Process α) (harm caught : List α → α → Bool) (r : List α → ℝ) :
    ∀ n h, Guarantee2.endRatio P.law harm caught r n h =
      Measured.extMean P n h (fun h' => chainEnd harm caught r (h'.take n).reverse h) := by
  intro n
  induction n with
  | zero => intro h; simp [Guarantee2.endRatio, Measured.extMean, chainEnd]
  | succ n ih =>
    intro h
    rw [Guarantee2.endRatio, Measured.extMean_succ']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [ih (x :: h)]
    have e1 : Measured.extMean P n (x :: h) (fun h' => chainEnd harm caught r (h'.take (n + 1)).reverse h) =
        Measured.extMean P n (x :: h)
          (fun h' => if harm h x then r h else if caught h x then r h else
            chainEnd harm caught r (h'.take n).reverse (x :: h)) := by
      refine e_extMean_congr P n (x :: h) _ _ fun ys hys => ?_
      have t1 : (ys ++ x :: h).take (n + 1) = ys ++ [x] := by
        rw [show ys ++ x :: h = (ys ++ [x]) ++ h by simp]
        exact List.take_left' (by simp [hys])
      have t2 : (ys ++ x :: h).take n = ys := List.take_left' hys
      simp only [t1, t2, List.reverse_append, List.reverse_singleton, List.singleton_append, chainEnd]
    rw [e1]
    by_cases hh : harm h x = true
    · simp only [hh, if_true]; exact (e_extMean_const P n (x :: h) (r h)).symm
    · by_cases hc : caught h x = true
      · simp only [hh, hc, if_true, if_false, Bool.false_eq_true]
        exact (e_extMean_const P n (x :: h) (r h)).symm
      · simp only [hh, hc, if_false, Bool.false_eq_true]

/-- (helper) Means are monotone in the function averaged. -/
theorem e_extMean_mono (P : Process α) : ∀ (n : ℕ) (h : List α) (F F' : List α → ℝ), (∀ h', F h' ≤ F' h') →
    Measured.extMean P n h F ≤ Measured.extMean P n h F' := by
  intro n
  induction n with
  | zero => intro h F F' hF; exact hF h
  | succ n ih =>
    intro h F F' hF
    rw [Measured.extMean_succ', Measured.extMean_succ']
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _ F F' hF) (P.nonneg h x)

/-- (helper) Means add. -/
theorem e_extMean_add (P : Process α) : ∀ (n : ℕ) (h : List α) (F F' : List α → ℝ),
    Measured.extMean P n h (fun h' => F h' + F' h') = Measured.extMean P n h F + Measured.extMean P n h F' := by
  intro n
  induction n with
  | zero => intro h F F'; rfl
  | succ n ih =>
    intro h F F'
    rw [Measured.extMean_succ', Measured.extMean_succ', Measured.extMean_succ', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [ih, mul_add]

/-- (helper) Means of a finite sum. -/
theorem e_extMean_sum {ι : Type} (P : Process α) (C : Finset ι) (n : ℕ) (h : List α) (F : ι → List α → ℝ) :
    Measured.extMean P n h (fun h' => ∑ c ∈ C, F c h') = ∑ c ∈ C, Measured.extMean P n h (F c) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa using e_extMean_const P n h 0
  | insert c C hc ih =>
    simp only [Finset.sum_insert hc]
    rw [e_extMean_add, ih]

/-- **The race with a ratio that rises, summed over the chains, in expectation (Section 10, "The guarantee", the last
paragraph).** A process `P` with outcomes in a finite set; the bottleneck sees each outcome through `obs`; `G h` says
that the certificates have held through `h` (it holds at the start and, once false, stays false: `hGmono`). Every harm
in a round entered with the certificates held is a harm `harmO` that the ledger covers, or the attempt of a chain
`c ∈ C` (the identities one deposit backs in turn) not yet caught (`hsplit`). At every reachable history where the
certificates hold, chain `c`'s next attempt harms with chance `H` and is caught without a harm with chance `C'` where
`H ≤ r_c·(H + C')`, with `r_c ≥ 0` the ratio known then (`hratio`; with `r_c` the largest ratio certified so far it
rises along a path). The ledger covers the joint event at the bottleneck's histories with the allotments `a`
(`hcover`, Corollary 5.2's second form). Then the chance of a harm within `T` rounds is at most the chance that the
certificates fail within `T` plus the mean, over the paths of `T` rounds, of the allotments of the rounds before `T`
plus, summed over the chains, the ratio at which each chain ends in the process stopped when the certificates fail
(its harm, its catch, the stop, or `T`). -/
theorem race_chains_expect {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o) :
    harmWithin P harm T [] ≤ failWithin P G T [] +
      Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) +
        ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse []) := by
  -- the stopped chains
  set hs : ι → List α → α → Bool := fun c => stopHarm G (harmc c)
  set cs : ι → List α → α → Bool := fun c => stopCaught G (caught c)
  -- live in the stopped sense agrees with live while the certificates hold
  have hlive : ∀ c h, G h = true → chainLive (cs c) h = chainLive (caught c) h := by
    intro c h
    induction h with
    | nil => intro _; rfl
    | cons x h ih =>
      intro hg
      have hg' := hGmono h x hg
      simp [chainLive, cs, stopCaught, ih hg', hg']
  have h1 := e_harm_le_fail_add_stopped P harm G T [] hG
  have h2 := e_harmWithin_union P (fun h x => harm h x && G h) C
    (fun c h x => hs c h x && chainLive (cs c) h) (fun h x => harmO h x && G h)
    (fun h x hx => by
      simp only [Bool.and_eq_true] at hx
      rcases hsplit h x hx.2 hx.1 with ho | ⟨c, hc, hhc, hlc⟩
      · left; simp [ho, hx.2]
      · right; refine ⟨c, hc, ?_⟩
        simp [hs, stopHarm, hhc, hx.2, hlive c h hx.2, hlc]) T []
  -- the ledger's part
  have h3 := e_harmWithin_le_sum P (fun h x => harmO h x && G h) T []
  have h3' : ∀ t, Measured.extMean P t [] (harmNext P (fun h x => harmO h x && G h)) ≤
      Measured.extMean P t [] (fun h' => a (h'.map obs)) := by
    intro t
    refine le_trans (le_of_eq ?_) (Measured.joint_mean_le P obs harmO G a hcover t)
    congr 1
    funext h'
    by_cases hg : G h' = true
    · simp only [harmNext, hg, Bool.and_true, if_true]
    · simp only [harmNext, hg, Bool.and_false, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero]
  have hlin : Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs)) =
      ∑ s ∈ Finset.range T, Measured.extMean P s [] (fun h' => a (h'.map obs)) := by
    rw [Measured.extMean_root]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + (T - s) = T := Nat.add_sub_cancel' (Finset.mem_range.mp hs).le
    have := Guarantee2.extMean_drop P s (T - s) (fun h' => a (h'.map obs))
    rw [hsT, Measured.extMean_root] at this
    exact this
  -- the chains' part
  have h4 : ∀ c ∈ C, harmWithin P (fun h x => hs c h x && chainLive (cs c) h) T [] ≤
      Measured.extMean P T [] (fun h => chainEnd (hs c) (cs c) (r c) h.reverse []) := by
    intro c hc
    rw [e_chain_race P (hs c) (cs c) T [] rfl]
    have hrace := Guarantee2.race_running_max P.law (hs c) (cs c) (r c) P.nonneg (hr0 c) (fun h hh => by
      by_cases hg : G h = true
      · have hr := hratio c hc h (e_reach_of_raceReach P h hh) hg
        have e1 : raceHarmNext P.law (hs c) h = raceHarmNext P.law (harmc c) h := by
          simp [raceHarmNext, hs, stopHarm, hg]
        have e2 : raceCatchNext P.law (hs c) (cs c) h = raceCatchNext P.law (harmc c) (caught c) h := by
          simp [raceCatchNext, hs, cs, stopHarm, stopCaught, hg]
        rw [e1, e2]; exact hr
      · have e1 : raceHarmNext P.law (hs c) h = 0 := by
          simp [raceHarmNext, hs, stopHarm, hg]
        rw [e1, zero_add]
        exact mul_nonneg (hr0 c h) (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x)
          (by split_ifs <;> norm_num))) T [] trivial
    refine hrace.trans (le_of_eq ?_)
    rw [e_endRatio_eq P (hs c) (cs c) (r c) T []]
    refine e_extMean_congr P T [] _ _ fun ys hys => ?_
    simp [List.take_of_length_le (le_of_eq hys)]
  rw [e_extMean_add, hlin, e_extMean_sum]
  have h4' := Finset.sum_le_sum h4
  have h3s := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => h3' t
  linarith

/-- **The race with a ratio that rises, summed over the chains (Section 10, "The guarantee", the last paragraph):
`Pr(severe harm by T) ≤ Pr(G fails) + L₀`.** With the premises of `race_chains_expect`, let `D h` be the lives the
ledger debits along a path `h` of `T` rounds when step 3 debits each rise for the lives still able to harm, so that on
every reachable path the lives debited are at least the sum over the chains of the ratios at which they end
(`hlives`), and let the allotments of the rounds before `T` and the lives debited sum to at most `L₀` on every
reachable path (`hledger`: the ledger debits at most `L₀`). Then the chance of a harm within `T` rounds is at most the
chance that the certificates fail within `T` plus `L₀`. -/
theorem race_chains_guarantee {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (D : List α → ℝ) (L₀ : ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o)
    (hlives : ∀ h, Reach P h → h.length = T →
      ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse [] ≤ D h)
    (hledger : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) + D h ≤ L₀) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  have h1 := race_chains_expect P obs G harm harmO C harmc caught r a T hG hGmono hsplit hr0 hratio hcover
  have h2 : Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) +
      ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse []) ≤ L₀ := by
    have hc := e_extMean_const P T [] L₀
    rw [Measured.extMean_root] at hc ⊢
    rw [← hc]
    refine Finset.sum_le_sum fun f _ => ?_
    rcases (Measured.mass_nonneg P (List.ofFn f)).lt_or_eq with hpos | hzero
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have hr := Guarantee2.reach_of_mass_pos P _ hpos
      have := hlives _ hr List.length_ofFn
      have := hledger _ hr List.length_ofFn
      linarith
    · rw [← hzero, zero_mul, zero_mul]
  linarith

end RaceSum

/-! ## E2. The confidence level exists on all of `[0, 1]` (Section 10, "The confidence level") -/

section Level

/-- (definition) Round `t`'s least hazard at the level `δ`: the least of `H_λ` over the round's plans `K t`, with the
upper ends `u t δ`. -/
def leastAtLevel {Λ U : Type} (K : ℕ → Set Λ) (Hl : ℕ → Λ × U → ℝ) (u : ℕ → ℝ → U) (t : ℕ) (δ : ℝ) : ℝ :=
  sInf ((fun p => Hl t (p, u t δ)) '' K t)

/-- (helper) The least over a compact set of a jointly continuous function is continuous in the parameter. -/
theorem e_leastAt_continuous {Λ U : Type} [TopologicalSpace Λ] [TopologicalSpace U] (K : Set Λ) (hK : IsCompact K)
    (H : Λ × U → ℝ) (hH : ContinuousOn H (K ×ˢ Set.univ)) :
    Continuous fun y : U => sInf ((fun p => H (p, y)) '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (Function.uncurry fun (y : U) (p : K) => H (p.1, y)) := by
    refine hH.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst) ?_
    intro q; exact ⟨q.2.2, Set.mem_univ _⟩
  have := (isCompact_univ (X := K)).continuous_sInf (f := fun (y : U) (p : K) => H (p.1, y)) hf
  refine this.congr fun y => ?_
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, exists_prop]

/-- **Each round's least hazard is continuous in the level, and attained.** If round `t`'s plans form a fixed nonempty
compact set `K t`, `H_λ` is continuous in the plan and the upper ends jointly on `K t` (`ContinuousOn` on
`K t ×ˢ univ`), and the upper ends `u t` are continuous in the level on `[0, 1]`, then the least hazard
`leastAtLevel` is continuous on `[0, 1]`, and at every level some plan of `K t` attains it. -/
theorem leastAtLevel_continuousOn {Λ U : Type} [TopologicalSpace Λ] [TopologicalSpace U] (K : ℕ → Set Λ)
    (hK : ∀ t, IsCompact (K t)) (hKne : ∀ t, (K t).Nonempty) (Hl : ℕ → Λ × U → ℝ)
    (hH : ∀ t, ContinuousOn (Hl t) (K t ×ˢ Set.univ)) (u : ℕ → ℝ → U)
    (hu : ∀ t, ContinuousOn (u t) (Set.Icc 0 1)) (t : ℕ) :
    ContinuousOn (leastAtLevel K Hl u t) (Set.Icc 0 1) ∧
      ∀ δ, ∃ p ∈ K t, Hl t (p, u t δ) = leastAtLevel K Hl u t δ := by
  refine ⟨(e_leastAt_continuous (K t) (hK t) (Hl t) (hH t)).comp_continuousOn (hu t), fun δ => ?_⟩
  have hc : ContinuousOn (fun p => Hl t (p, u t δ)) (K t) :=
    (hH t).comp (Continuous.continuousOn (continuous_id.prodMk continuous_const)) fun p hp => ⟨hp, Set.mem_univ _⟩
  obtain ⟨p, hp, hmin⟩ := (hK t).exists_isMinOn (hKne t) hc
  refine ⟨p, hp, ?_⟩
  unfold leastAtLevel
  refine le_antisymm ?_ (csInf_le ((hK t).bddBelow_image hc) ⟨p, hp, rfl⟩)
  exact le_csInf ((hKne t).image _) fun v ⟨q, hq, hv⟩ => hv ▸ isMinOn_iff.mp hmin q hq

/-- **The confidence level exists on all of `[0, 1]` (Section 10, "The confidence level"), from the paper's premises.**
With each round's plans a fixed nonempty compact set on which `H_λ` is continuous in the plan and the upper ends, and
the upper ends continuous in the level, the level's part of the certified bound,
`E(δ) = Σ_t (H*_t(δ) − H*_t(1))⁺ + δ` in `[0, ∞]` with `H*_t = leastAtLevel`, has a least point on `[0, 1]`, and its
value there is at most `E(1) = 1`. That the upper ends are nonincreasing in the level and trivial at `0` is not
used. -/
theorem level_exists_compact {Λ U : Type} [TopologicalSpace Λ] [TopologicalSpace U] (K : ℕ → Set Λ)
    (hK : ∀ t, IsCompact (K t)) (hKne : ∀ t, (K t).Nonempty) (Hl : ℕ → Λ × U → ℝ)
    (hH : ∀ t, ContinuousOn (Hl t) (K t ×ˢ Set.univ)) (u : ℕ → ℝ → U)
    (hu : ∀ t, ContinuousOn (u t) (Set.Icc 0 1)) :
    ∃ δ ∈ Set.Icc (0 : ℝ) 1, (∀ δ' ∈ Set.Icc (0 : ℝ) 1,
      (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ' - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ') ∧
      (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ ≤ 1 := by
  exact Guarantee2.level_exists (leastAtLevel K Hl u) fun t =>
    (leastAtLevel_continuousOn K hK hKne Hl hH u hu t).1

end Level

end

end PartE

end Veil.Leftovers
