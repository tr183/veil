/-
veil: interception by several authorizers (V5). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Authorization.lean` repeats every statement word for word.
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
  sorry

/-- **V5, independent authorizers.** If each of `k` authorizers lets an attempt pass with chance at most `ρ`, and the
chances multiply, all `k` let it pass with chance at most `ρ^k`. -/
theorem all_pass_le (k : ℕ) (π : Fin k → ℝ) (ρ : ℝ) (h0 : ∀ i, 0 ≤ π i) (h : ∀ i, π i ≤ ρ) :
    ∏ i, π i ≤ ρ ^ k := by
  sorry

/-- **V5, the least number of authorizers.** With blind rounds of chance `s ∈ [0, 1)`, a pass chance `ρ ∈ (0, 1)`
outside them, and a target `ι` above `s`, `k` authorizers keep the escape chance `s + (1 − s)ρ^k` within `ι` exactly
when `k ≥ log((ι − s)/(1 − s))/log ρ`. -/
theorem least_authorizers_iff (s ρ ι : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hι : s < ι) (k : ℕ) :
    s + (1 - s) * ρ ^ k ≤ ι ↔ Real.log ((ι - s) / (1 - s)) / Real.log ρ ≤ k := by
  sorry

/-- **V5, the blind-round floor.** No number of authorizers brings the escape chance to a target at or below `s`,
when `s < 1` and `ρ > 0`. -/
theorem no_authorizers_below_floor (s ρ ι : ℝ) (hs1 : s < 1) (hρ0 : 0 < ρ) (hι : ι ≤ s) (k : ℕ) :
    ι < s + (1 - s) * ρ ^ k := by
  sorry

/-- **V5, what authorization costs the honest.** If each of `k` honest authorizers wrongly refuses with chance `f` in
`[0, 1]`, independently, an honest action is refused with chance `1 − (1 − f)^k`, which is at most `k·f`. -/
theorem honest_refusal_le (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k : ℕ) :
    1 - (1 - f) ^ k ≤ k * f := by
  sorry

end Veil
