/-
veil: unnumbered mathematics of the regime (Section 10). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Regime.lean` repeats every definition and statement word for word.
The certified hazard is `Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`). Not stated here: the block
"Where the tolerance comes from" (Proposition 10.6, the least-hazard rule and its numbers), the numbered propositions, which are
in other modules, and the least point of the confidence level's bound, which the blind read held back and this release
leaves out.
-/
import Veil.Round

open scoped BigOperators

namespace Veil.Regime

open Veil

section Reservation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A reservation and the round's allotment cover the round.** For `c ≥ 0`, if the round's new exposure `e'` is within
the allotment `a` and a decision's reserved exposure `e''` within the reservation `r`, then their sum is within `a + r`:
`C(e' + e'') ≤ C(e') + C(e'')`, since `Top_m` is subadditive. -/
theorem reservation_covers (m : ℕ) (c a r : ℝ) (u e' e'' : ι → ℝ) (hc : 0 ≤ c)
    (h1 : hazard m c u e' ≤ a) (h2 : hazard m c u e'' ≤ r) :
    hazard m c u (e' + e'') ≤ a + r := by
  sorry

end Reservation

/-- **The price of the floor is the price of fairness.** With the largest total work `a·R*` and the common cap's total
`n·a/(c·m + U)` (for `a > 0`, `c·m + U > 0`, `R* > 0`), the share of the largest total that the common cap gives up is
`1 − n/((c·m + U)·R*)`, which is `ϖ*` of Proposition 10.2. -/
theorem price_of_fairness_share (n a cm U R : ℝ) (ha : 0 < a) (hcm : 0 < cm + U) (hR : 0 < R) :
    1 - (n * a / (cm + U)) / (a * R) = 1 - n / ((cm + U) * R) := by
  sorry

/-- **With equal records the price of the floor is zero.** With every record equal to `u ≥ 0` (`U = n·u`), `c > 0` and
`0 < m ≤ n`, the work per unit of hazard of the `k` best records, `k/(c·min(m, k) + k·u)`, is largest at `k = n` among
`1 ≤ k ≤ n`, so `R* = n/(c·m + n·u)` and `ϖ* = 1 − n/((c·m + U)·R*) = 0`: the common cap already buys the most work per
unit of hazard. -/
theorem price_zero_equal_records (n m : ℕ) (c u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hm0 : 0 < m) (hm : m ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) / (c * (min m k : ℕ) + k * u) ≤ n / (c * m + n * u)) ∧
      1 - (n : ℝ) / ((c * m + n * u) * (n / (c * m + n * u))) = 0 := by
  sorry

/-- **The zero-pass bound and its logarithm (The confidence level).** With no passes in `n > 0` plants, the bound on the
blind-round chance at level `δ > 0` split six ways, `1 − (δ/6)^{1/n}`, is at most `ln(6/δ)/n`. -/
theorem zero_pass_bound_le_log (δ : ℝ) (n : ℕ) (hδ : 0 < δ) (hn : 0 < n) :
    1 - (δ / 6) ^ ((1 : ℝ) / n) ≤ Real.log (6 / δ) / n := by
  sorry

/-- **What a report needs.** A report of `T > 0` rounds within a lifetime target `L` at level `δ` needs a least hazard
`h` with `T·h + δ ≤ L`, that is `h ≤ (L − δ)/T`; for `100` rounds within `1/100` at `δ = 1/1000` that is `9 × 10⁻⁵`. -/
theorem report_needs (T L δ h : ℝ) (hT : 0 < T) :
    (T * h + δ ≤ L ↔ h ≤ (L - δ) / T) ∧ ((1 / 100 : ℝ) - 1 / 1000) / 100 = 9 / 100000 := by
  sorry

/-- **A fixed cut of potency only buys time, worked.** A persistent unit's floor of `10⁻⁵` a round reaches `50%` at
`69,315` rounds, at `693,147` with a tenth of the potency and at `6,931,472` with a hundredth: in each case the least
`t` with `(1 − q)^t ≤ 1/2`. -/
theorem worked_fixed_cut :
    ((1 - 1 / 10 ^ 5 : ℝ) ^ 69315 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 5) ^ 69314) ∧
      ((1 - 1 / 10 ^ 6 : ℝ) ^ 693147 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 6) ^ 693146) ∧
      ((1 - 1 / 10 ^ 7 : ℝ) ^ 6931472 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (1 - 1 / 10 ^ 7) ^ 6931471) := by
  sorry

/-- **What the lines cost the honest, worked.** A term that ends at rate `τ = 1/100` gives an expected tenure of
`1/τ = 100` rounds; with `20` lineages each replaced at that rate and each replacement harmful with chance `10⁻⁴`,
entries run at `2 × 10⁻⁵` a round; weeding at `1/100` a round leaves an honest unit in place for `100` rounds with
chance `(99/100)^100`, which is `0.366`. -/
theorem worked_turnover :
    (1 : ℝ) / (1 / 100) = 100 ∧ (20 : ℝ) * (1 / 100) * (1 / 10 ^ 4) = 2 / 10 ^ 5 ∧
      |(99 / 100 : ℝ) ^ 100 - 366 / 1000| ≤ 1 / 2000 := by
  sorry

end Veil.Regime
