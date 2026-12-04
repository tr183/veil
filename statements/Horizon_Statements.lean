/-
veil: no finite horizon. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Horizon.lean` repeats every definition and statement word for word.
The premise: one severe harm may be total and permanent, so the objective is the chance of a severe harm ever. Write
`S t` for the chance that no severe harm has happened in the first `t` rounds. If, after every history free of harm,
the next round carries a chance at least `q` of one, then `S (t + 1) ≤ (1 − q)·S t`, and the chance of a harm within
`t` rounds is at least `1 − (1 − q)^t`, which tends to one and so exceeds every lifetime budget below one. Conversely,
with chances `h t ∈ [0, 1]` of harm in successive rounds given no harm before, the chance of none is a product of the
`1 − h t`, at least `1 − Σ h t` and at most `exp (−Σ h t)`. For the wrongful-finding rate: a party referred in each
round with chance at least `r > 0` reaches every finite trial cap; the core is that fewer than `J` successes in `t`
independent trials of chance `r` become ever less likely. `prod_bdd_below_of_bdd`, the converse of
`prod_tendsto_zero_of_not_bdd` for chances below one, was added after the blind read, which proposed and
proved it.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace Veil

/-- **Proposition 10.8(a), the floor.** If the chance `S t` of no harm in the first `t` rounds starts at most `1` and
each round keeps at most the share `1 − q` of it (`0 ≤ q ≤ 1`: after every history free of harm the next round
carries a chance at least `q` of one), then `S t ≤ (1 − q)^t` for every `t`. No independence is assumed: the step is
the conditional chance given the past. -/
theorem survival_floor (S : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (t : ℕ) :
    S t ≤ (1 - q) ^ t := by
  sorry

/-- **Proposition 10.8(a), the floor makes harm certain.** For `0 < q ≤ 1`, the lower bound `1 − (1 − q)^t` on the
chance of a harm within `t` rounds tends to `1` as `t` grows. -/
theorem floor_tendsto_one (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun t : ℕ => 1 - (1 - q) ^ t) atTop (𝓝 1) := by
  sorry

/-- **Proposition 10.8(a), every lifetime budget below one is exceeded.** For `0 < q ≤ 1` and any `L < 1`, some
number of rounds `t` has `1 − (1 − q)^t > L`. -/
theorem floor_exceeds_budget (q L : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hL : L < 1) :
    ∃ t : ℕ, L < 1 - (1 - q) ^ t := by
  sorry

/-- **Proposition 10.8(b), Weierstrass's product inequality.** For chances `h i ∈ [0, 1]`,
`1 − (h 0 + … + h (t − 1)) ≤ (1 − h 0)·…·(1 − h (t − 1))`: the chance of no harm is at least one minus the sum of the
rounds' chances. -/
theorem one_sub_sum_le_prod (h : ℕ → ℝ) (t : ℕ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    1 - ∑ i ∈ Finset.range t, h i ≤ ∏ i ∈ Finset.range t, (1 - h i) := by
  sorry

/-- **Proposition 10.8(b), the other side.** For chances `h i ∈ [0, 1]`,
`(1 − h 0)·…·(1 − h (t − 1)) ≤ exp (−(h 0 + … + h (t − 1)))`: if the sum has no bound, the chance of no harm tends to
zero. -/
theorem prod_le_exp_neg_sum (h : ℕ → ℝ) (t : ℕ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    ∏ i ∈ Finset.range t, (1 - h i) ≤ Real.exp (-(∑ i ∈ Finset.range t, h i)) := by
  sorry

/-- **Proposition 10.8(b), survival forever needs a finite sum.** For chances `h i ∈ [0, 1]` whose partial sums have
no upper bound, the products `∏_{i < t} (1 − h i)` tend to `0`. -/
theorem prod_tendsto_zero_of_not_bdd (h : ℕ → ℝ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range t, h i) :
    Tendsto (fun t : ℕ => ∏ i ∈ Finset.range t, (1 - h i)) atTop (𝓝 0) := by
  sorry

/-- **Proposition 10.8(b), the converse.** For chances `h i ∈ [0, 1)` whose partial sums have an upper bound, the
products `∏_{i < t} (1 − h i)` stay above a positive constant: survival forever has positive chance. The strict
`h i < 1` is needed: `h 0 = 1` makes every product from `t = 1` on zero. -/
theorem prod_bdd_below_of_bdd (h : ℕ → ℝ) (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i < 1)
    (hbdd : ∃ M : ℝ, ∀ t : ℕ, ∑ i ∈ Finset.range t, h i ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, c ≤ ∏ i ∈ Finset.range t, (1 - h i) := by
  sorry

/-- **Proposition 7.15(c), the core.** For `0 < r ≤ 1` and any cap `J`, the chance of fewer than `J` successes in `t`
independent trials of chance `r`, `Σ_{j < J} C(t, j)·r^j·(1 − r)^(t − j)`, tends to `0` as `t` grows. -/
theorem binomial_lower_tail_tendsto_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (J : ℕ) :
    Tendsto (fun t : ℕ => ∑ j ∈ Finset.range J, (t.choose j : ℝ) * r ^ j * (1 - r) ^ (t - j)) atTop (𝓝 0) := by
  sorry

/-- **Negative control.** The floor needs `q > 0`: with `q = 0` the bound `1 − (1 − q)^t` stays at `0` and exceeds no
budget `L ≥ 0`. -/
theorem floor_zero_exceeds_nothing (L : ℝ) (hL : 0 ≤ L) : ¬ ∃ t : ℕ, L < 1 - (1 - (0 : ℝ)) ^ t := by
  sorry

end Veil
