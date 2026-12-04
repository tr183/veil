/-
veil: a wrongful-finding ledger for every honest party (V4). PROOFS, 4 December 2026.
The statements are those of statements/Findings_Statements.lean, word for word.
Trial `j = 1, 2, …` of one party is charged `ε/(j(j + 1))` of that party's tolerance `ε`; here trial `j + 1` is
indexed by `j = 0, 1, …`.
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **V4, the charges add up.** Charging trial `j + 1` the amount `ε/((j + 1)(j + 2))` spends `ε(1 − 1/(J + 1))` on
the first `J` trials. -/
theorem trial_charges_sum (ε : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, ε / (((j : ℝ) + 1) * ((j : ℝ) + 2)) = ε * (1 - 1 / ((J : ℝ) + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (J : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (J : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (J : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **V4, never more than the tolerance.** For `ε ≥ 0`, those charges never exceed `ε`, however many trials. -/
theorem trial_charges_le (ε : ℝ) (hε : 0 ≤ ε) (J : ℕ) :
    ∑ j ∈ Finset.range J, ε / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ ε := by
  rw [trial_charges_sum]
  have h : 0 ≤ 1 / ((J : ℝ) + 1) := by positivity
  nlinarith

/-- **V4, panel size.** If a wrongful finding needs all `k` judges wrong, each independently with chance `q` in
`(0, 1)`, then `k` judges keep it within a charge `c > 0` (`q^k ≤ c`) exactly when `k ≥ log(1/c)/log(1/q)`. -/
theorem panel_size_iff (q c : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (k : ℕ) :
    q ^ k ≤ c ↔ Real.log (1 / c) / Real.log (1 / q) ≤ k := by
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hl1q : 0 < Real.log (1 / q) := by rw [one_div, Real.log_inv]; linarith
  have hqk : 0 < q ^ k := pow_pos hq0 k
  rw [div_le_iff₀ hl1q, one_div, one_div, Real.log_inv, Real.log_inv,
    ← Real.log_le_log_iff hqk hc, Real.log_pow]
  constructor <;> intro h <;> linarith

end Veil
