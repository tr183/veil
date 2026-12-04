/-
veil: interception by several authorizers (V5). PROOFS, 4 December 2026.
The statements are those of statements/Authorization_Statements.lean, word for word.
An attempt passes an authorizer if the authorizer is adversarial or is honest and misses it. In a blind round every
check misses at once (chance `s`); outside it the `k` authorizers are drawn independently.
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **V5, one authorizer.** An authorizer that is adversarial with chance `q'` at most `q`, and otherwise misses with
chance `1 − d`, `d ∈ [0, 1]`, lets an attempt pass with chance at most `q + (1 − q)(1 − d)`. -/
theorem one_pass_le (q' q d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hq : q' ≤ q) :
    q' + (1 - q') * (1 - d) ≤ q + (1 - q) * (1 - d) := by
  nlinarith

/-- **V5, independent authorizers.** If each of `k` authorizers lets an attempt pass with chance at most `ρ`, and the
chances multiply, all `k` let it pass with chance at most `ρ^k`. -/
theorem all_pass_le (k : ℕ) (π : Fin k → ℝ) (ρ : ℝ) (h0 : ∀ i, 0 ≤ π i) (h : ∀ i, π i ≤ ρ) :
    ∏ i, π i ≤ ρ ^ k := by
  calc ∏ i, π i ≤ ∏ _i : Fin k, ρ := Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => h i
    _ = ρ ^ k := by simp

/-- **V5, the least number of authorizers.** With blind rounds of chance `s ∈ [0, 1)`, a pass chance `ρ ∈ (0, 1)`
outside them, and a target `ι` above `s`, `k` authorizers keep the escape chance `s + (1 − s)ρ^k` within `ι` exactly
when `k ≥ log((ι − s)/(1 − s))/log ρ`. -/
theorem least_authorizers_iff (s ρ ι : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hι : s < ι) (k : ℕ) :
    s + (1 - s) * ρ ^ k ≤ ι ↔ Real.log ((ι - s) / (1 - s)) / Real.log ρ ≤ k := by
  have hs1' : 0 < 1 - s := by linarith
  have hc : 0 < (ι - s) / (1 - s) := div_pos (by linarith) hs1'
  have hlρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hρk : 0 < ρ ^ k := pow_pos hρ0 k
  have step1 : s + (1 - s) * ρ ^ k ≤ ι ↔ ρ ^ k ≤ (ι - s) / (1 - s) := by
    rw [le_div_iff₀ hs1']; constructor <;> intro h <;> linarith
  rw [step1, ← Real.log_le_log_iff hρk hc, Real.log_pow, div_le_iff_of_neg hlρ]

/-- **V5, the blind-round floor.** No number of authorizers brings the escape chance to a target at or below `s`,
when `s < 1` and `ρ > 0`. -/
theorem no_authorizers_below_floor (s ρ ι : ℝ) (hs1 : s < 1) (hρ0 : 0 < ρ) (hι : ι ≤ s) (k : ℕ) :
    ι < s + (1 - s) * ρ ^ k := by
  have : 0 < (1 - s) * ρ ^ k := mul_pos (by linarith) (pow_pos hρ0 k)
  linarith

/-- **V5, what authorization costs the honest.** If each of `k` honest authorizers wrongly refuses with chance `f` in
`[0, 1]`, independently, an honest action is refused with chance `1 − (1 − f)^k`, which is at most `k·f`. -/
theorem honest_refusal_le (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k : ℕ) :
    1 - (1 - f) ^ k ≤ k * f := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -f by linarith) k
  rw [show (1 : ℝ) + -f = 1 - f by ring] at this
  linarith

end Veil
