/-
veil: negative controls for `Veil.Regime`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/RegimeControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Regime

open scoped BigOperators

namespace Veil.RegimeControls

open Veil Veil.Regime

/-- **Control for `reservation_covers`: a negative charge breaks subadditivity.** With `c = −1`, `m = 1`, no records,
and two parties, `e' = (1, 0)` and `e'' = (0, 1)` each have hazard `−1`, while their sum `(1, 1)` also has hazard `−1`,
more than `−1 + −1`. -/
theorem reservation_needs_c_nonneg :
    ¬ (hazard 1 (-1) (fun _ : Fin 2 => (0 : ℝ)) ((fun p : Fin 2 => if p = 0 then (1 : ℝ) else 0) +
        (fun p : Fin 2 => if p = 1 then (1 : ℝ) else 0)) ≤ -1 + -1) := by
  sorry

/-- **Control for `price_zero_equal_records`: with unequal records the price can be positive.** Two parties, `m = 1`,
`c = 1`, records `0` and `3` (`U = 3`): the better record alone buys `1/(1·1 + 0) = 1` unit of work per unit of
hazard, the common cap `2/(1·1 + 3) = 1/2`; so `R* ≥ 1` and `ϖ* = 1 − n/((c·m + U)·R*) ≥ 1/2 > 0`. -/
theorem price_positive_unequal :
    (2 : ℝ) / (1 * 1 + (0 + 3)) < 1 / (1 * 1 + 0) ∧ 0 < 1 - (2 : ℝ) / ((1 * 1 + (0 + 3)) * (1 / (1 * 1 + 0))) := by
  sorry

end Veil.RegimeControls
