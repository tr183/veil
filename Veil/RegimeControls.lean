/-
veil: negative controls for `Veil.Regime`. PROOFS, 4 December 2026.
The statements are those of statements/RegimeControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Regime

open scoped BigOperators

namespace Veil.RegimeControls

open Veil Veil.Regime

/-- (helper) `Top_1` of the allocation `(1, 1)` on two parties is `1`. -/
theorem top1_ones :
    topSum 1 ((fun p : Fin 2 => if p = 0 then (1 : ℝ) else 0) + (fun p : Fin 2 => if p = 1 then (1 : ℝ) else 0)) =
      1 := by
  have hm : 1 ≤ Fintype.card (Fin 2) := by simp
  have h := topSum_const (ι := Fin 2) 1 (1 : ℝ) hm
  have hf : ((fun p : Fin 2 => if p = 0 then (1 : ℝ) else 0) + (fun p : Fin 2 => if p = 1 then (1 : ℝ) else 0)) =
      fun _ => (1 : ℝ) := by
    funext p
    fin_cases p <;> simp
  rw [hf, h]
  norm_num

/-- **Control for `reservation_covers`: a negative charge breaks subadditivity.** With `c = −1`, `m = 1`, no records,
and two parties, `e' = (1, 0)` and `e'' = (0, 1)` each have hazard `−1`, while their sum `(1, 1)` also has hazard `−1`,
more than `−1 + −1`. -/
theorem reservation_needs_c_nonneg :
    ¬ (hazard 1 (-1) (fun _ : Fin 2 => (0 : ℝ)) ((fun p : Fin 2 => if p = 0 then (1 : ℝ) else 0) +
        (fun p : Fin 2 => if p = 1 then (1 : ℝ) else 0)) ≤ -1 + -1) := by
  unfold hazard
  rw [top1_ones]
  norm_num

/-- **Control for `price_zero_equal_records`: with unequal records the price can be positive.** Two parties, `m = 1`,
`c = 1`, records `0` and `3` (`U = 3`): the better record alone buys `1/(1·1 + 0) = 1` unit of work per unit of
hazard, the common cap `2/(1·1 + 3) = 1/2`; so `R* ≥ 1` and `ϖ* = 1 − n/((c·m + U)·R*) ≥ 1/2 > 0`. -/
theorem price_positive_unequal :
    (2 : ℝ) / (1 * 1 + (0 + 3)) < 1 / (1 * 1 + 0) ∧ 0 < 1 - (2 : ℝ) / ((1 * 1 + (0 + 3)) * (1 / (1 * 1 + 0))) := by
  constructor <;> norm_num

end Veil.RegimeControls
