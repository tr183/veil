/-
veil: the common-cause floor for findings (V4′). PROOFS, 4 December 2026.
The statements are those of statements/Judges_Statements.lean, word for word.
An honest party faces trials `j = 0, 1, …, J − 1`; in trial `j` it is wrongly found against with chance `p j`. If in
every trial all the judges of the panel are wrong at once with chance at least `sJ` (a common cause, as a blind round
is for interception), and the panel finds against the party whenever all its judges are wrong, then `p j ≥ sJ`
however large the panel. The Lean below is algebra on the numbers `p j`; trials, panels and judges are not modeled.
Two readings of the lifetime chance: if the trials are independent it is `1 − ∏_j (1 − p j)` (the first four
theorems); whatever the dependence between trials it is at most `∑_j p j`, the union bound, which is attained when
wrongful findings in different trials exclude one another (the last three).
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **V4′, the floor under independent trials.** If every trial's chance of a wrongful finding is between `sJ ≥ 0` and
`1`, the chance of at least one wrongful finding in `J` independent trials is at least `1 − (1 − sJ)^J`. -/
theorem common_failure_floor (sJ : ℝ) (p : ℕ → ℝ) (J : ℕ) (hs : 0 ≤ sJ) (hp0 : ∀ j, sJ ≤ p j)
    (hp1 : ∀ j, p j ≤ 1) :
    1 - (1 - sJ) ^ J ≤ 1 - ∏ j ∈ Finset.range J, (1 - p j) := by
  have h : ∏ j ∈ Finset.range J, (1 - p j) ≤ ∏ _j ∈ Finset.range J, (1 - sJ) := by
    apply Finset.prod_le_prod₀
    · intro j _
      linarith [hp1 j]
    · intro j _
      linarith [hp0 j]
  rw [Finset.prod_const, Finset.card_range] at h
  linarith

/-- **V4′, the floor within the tolerance.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the floor `1 − (1 − sJ)^J` stays
within `εW` exactly when `J ≤ log(1 − εW)/log(1 − sJ)`. For independent trials this bound on `J` is necessary for a
lifetime chance within `εW`, not sufficient: the actual chances may exceed `sJ`. -/
theorem trials_cap_iff (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) (J : ℕ) :
    1 - (1 - sJ) ^ J ≤ εW ↔ (J : ℝ) ≤ Real.log (1 - εW) / Real.log (1 - sJ) := by
  have hx : 0 < 1 - sJ := by linarith
  have hlx : Real.log (1 - sJ) < 0 := Real.log_neg hx (by linarith)
  have hy : 0 < 1 - εW := by linarith
  rw [le_div_iff_of_neg hlx, ← Real.log_pow, Real.log_le_log_iff hy (pow_pos hx J)]
  constructor <;> intro h <;> linarith

/-- **V4′, an upper bound on that cap.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the cap `log(1 − εW)/log(1 − sJ)` is
at most `−log(1 − εW)/sJ`. -/
theorem trials_cap_le (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) :
    Real.log (1 - εW) / Real.log (1 - sJ) ≤ -Real.log (1 - εW) / sJ := by
  have hx : 0 < 1 - sJ := by linarith
  have hy : 0 < 1 - εW := by linarith
  have ha : 0 ≤ -Real.log (1 - εW) := by
    have : Real.log (1 - εW) ≤ 0 := Real.log_nonpos hy.le (by linarith)
    linarith
  have hb : sJ ≤ -Real.log (1 - sJ) := by
    have := Real.log_le_sub_one_of_pos hx
    linarith
  have hb0 : 0 < -Real.log (1 - sJ) := lt_of_lt_of_le hs0 hb
  rw [show Real.log (1 - εW) / Real.log (1 - sJ) = (-Real.log (1 - εW)) / (-Real.log (1 - sJ)) from
    (neg_div_neg_eq _ _).symm, div_le_div_iff₀ hb0 hs0]
  exact mul_le_mul_of_nonneg_left hb ha

/-- **V4′, a lower bound on that cap.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the cap `log(1 − εW)/log(1 − sJ)` is at
least `(1 − sJ)·(−log(1 − εW))/sJ`. With `trials_cap_le`, the cap lies in an interval of width `−log(1 − εW)`, less than
one trial when `εW < 1 − 1/e`; relative to `εW/sJ` its ends are `(1 − sJ)·L` and `L`, where
`L = −log(1 − εW)/εW ∈ [1, 1/(1 − εW))` for `εW > 0`. (By `trials_cap_iff` at `J = 1`, the cap is below `1`, so no
trial fits, exactly when `εW < sJ`.) -/
theorem trials_cap_ge (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) :
    (1 - sJ) * (-Real.log (1 - εW)) / sJ ≤ Real.log (1 - εW) / Real.log (1 - sJ) := by
  have hx : 0 < 1 - sJ := by linarith
  have hy : 0 < 1 - εW := by linarith
  have ha : 0 ≤ -Real.log (1 - εW) := by
    have : Real.log (1 - εW) ≤ 0 := Real.log_nonpos hy.le (by linarith)
    linarith
  have hb0 : 0 < -Real.log (1 - sJ) := by
    have : Real.log (1 - sJ) < 0 := Real.log_neg hx (by linarith)
    linarith
  have hkey : (1 - sJ) * (-Real.log (1 - sJ)) ≤ sJ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h1
    have h2 : (1 - sJ) * (1 - sJ)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hx.le
    nlinarith [h2, h3]
  rw [show Real.log (1 - εW) / Real.log (1 - sJ) = (-Real.log (1 - εW)) / (-Real.log (1 - sJ)) from
    (neg_div_neg_eq _ _).symm, div_le_div_iff₀ hs0 hb0]
  have h4 := mul_le_mul_of_nonneg_left hkey ha
  nlinarith [h4]

/-- **V4′, the cap under any dependence.** If each of the first `J` trials has `p j` at least `sJ` (`sJ ≤ p j` for
`j < J`), where `p j` is its chance or a charge bounding its chance, and these sum to at most `εW`, then `J·sJ ≤ εW`.
So for `sJ > 0` a lifetime tolerance kept by the union bound, the bound that holds whatever the dependence between
trials, allows at most `εW/sJ` trials. -/
theorem trials_cap_union (sJ εW : ℝ) (p : ℕ → ℝ) (J : ℕ) (hp : ∀ j < J, sJ ≤ p j)
    (hsum : ∑ j ∈ Finset.range J, p j ≤ εW) :
    (J : ℝ) * sJ ≤ εW := by
  have h : ∑ _j ∈ Finset.range J, sJ ≤ ∑ j ∈ Finset.range J, p j :=
    Finset.sum_le_sum (fun j hj => hp j (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- **V4′, decaying charges stop early.** V4 charges its `n`-th trial `εW/(n(n + 1))`, so trial `j` (the `(j + 1)`-th)
is charged `εW/((j + 1)(j + 2))`. If that charge is still at least the floor `sJ > 0`, then `(j + 1)(j + 2) ≤ εW/sJ`,
so `j + 1 < √(εW/sJ)`. The charges fall, so under V4's sequence fewer than `√(εW/sJ)` trials have charges covering
the floor, against `⌊εW/sJ⌋₊` with even charges, which need the number of trials fixed in advance. -/
theorem decaying_charge_stops (sJ εW : ℝ) (hs : 0 < sJ) (j : ℕ)
    (h : sJ ≤ εW / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :
    ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ εW / sJ := by
  have hD : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
  rw [le_div_iff₀ hD] at h
  rw [le_div_iff₀ hs]
  linarith [mul_comm sJ (((j : ℝ) + 1) * ((j : ℝ) + 2))]

/-- **V4′, even charges cover the floor up to the cap; they cover the trials only if each also covers the trial's
chance.** Charging each of `J ≥ 1` trials `εW/J` spends exactly `εW`, and each charge is at least the floor `sJ`
exactly when `J·sJ ≤ εW`. -/
theorem even_charges (sJ εW : ℝ) (J : ℕ) (hJ : 0 < J) :
    (∑ _j ∈ Finset.range J, εW / J) = εW ∧ (sJ ≤ εW / J ↔ (J : ℝ) * sJ ≤ εW) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hne : (J : ℝ) ≠ 0 := hJr.ne'
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * (εW / J) = εW * (J / J) := by ring
      _ = εW := by rw [div_self hne, mul_one]
  · rw [le_div_iff₀ hJr]
    constructor <;> intro h <;> linarith [mul_comm sJ (J : ℝ)]

end Veil
