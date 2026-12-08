/-
veil: negative controls for `Veil.Final`. PROOFS, 5 December 2026.
The statements are those of statements/FinalControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample from the paper's examples. Its docstring names the instance.
-/

import Mathlib
import Veil.Stock2
import Veil.Final

open scoped BigOperators

namespace Veil.FinalControls

open Veil.Stock2 Veil.Final

section Controls

open Matrix

/-- **The start premise of Proposition 11.5(d) carries weight.** Three stocks with the upper matrix `coupledA3` (the
second taking all of the first, the third half of each), thresholds `(1, 1, 2/5)` and the start `X 0 = X̄ 0 =
(1, 0, 0)`, below the thresholds: with the rates at their bounds and no exposure landing (`b t = 0`), whatever the
gate admits, the third stock is `1/2 > 2/5` in round `1`. The start's orbit passes the thresholds at `k = 1`. -/
theorem coupled_start_needed (adm : ℕ → ℝ) (X : ℕ → Fin 3 → ℝ) (hX0 : X 0 = ![1, 0, 0])
    (hX : ∀ t i, X (t + 1) i = ∑ j, coupledA3 i j * X t j + adm t * (0 : Fin 3 → ℝ) i) :
    (∀ i, X 0 i ≤ (![1, 1, 2 / 5] : Fin 3 → ℝ) i) ∧ (2 / 5 : ℝ) < X 1 2 ∧
      (2 / 5 : ℝ) < (coupledA3 ^ 1 *ᵥ ![1, 0, 0]) 2 := by
  have h1 : X 1 2 = 1 / 2 := by
    rw [hX 0 2, hX0]
    simp [coupledA3, Fin.sum_univ_three]
  refine ⟨fun i => ?_, by rw [h1]; norm_num, ?_⟩
  · rw [hX0]; fin_cases i <;> norm_num
  · simp [coupledA3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

/-- **A rate certified from empty is not safe from a higher start (Proposition 11.5(e)).** In the worked example,
`21/50` is admitted forever from empty, but from a start known only to lie below `(1, 1/2)` the worst path passes the
first threshold in round `1` (`1002/1000 > 1`): the start counts. -/
theorem rate_from_empty_not_from_start :
    1 < worstPath coupledAbarEx coupledBEx coupledXEx (21 / 50) 1 0 := by
  rw [(worstPath_succ _ _ _ _ 0).2, (worstPath_succ _ _ _ _ 0).1]
  simp [coupledAbarEx, coupledBEx, coupledXEx]
  norm_num

/-- **The condition of part 3 is not that of part 2 (Proposition 11.1).** Ages `1` and `2` with weights `9/10` and
`1/10`, `U = 1/10` and `d = 1/5` meet `U ≥ d (w − 1)/2`, yet the sharp bound `14/45` is below the simple bound
`8/25` of part 2. -/
theorem window_part3_condition_not_part2 :
    (1 / 5 : ℝ) * ((2 : ℝ) - 1) / 2 ≤ 1 / 10 ∧
    IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧
      windowPhi (1 / 5) 0 {0, -1} (fun s => if s = 0 then 9 / 10 else 1 / 10) q ≤ 1 / 10} (14 / 45) ∧
    (14 / 45 : ℝ) ≠ 8 / 25 := by
  obtain ⟨-, -, -, -, h, -⟩ := worked_window_sharp
  exact ⟨by norm_num, h, by norm_num⟩

/-- **A fixed-look plan is not uniform below the bound (Proposition 10.17(4), examples/renewal_designs.out part D).**
The plan of `1080` plants renewing on at most `63` passes, valid at `1/80000` for the bound `47/500`, renews with
chance below `9/10` (below `1/70000`) at the pass chance `939/10000 < 47/500`. -/
theorem fixed_plan_not_uniform :
    (939 / 10000 : ℝ) < 47 / 500 ∧ binCdf 1080 63 (939 / 10000) < 1 / 70000 ∧ (1 / 70000 : ℝ) < 9 / 10 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  exact binCdf_lt_of_nat 1080 63 939 9061 1 70000 _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- **Whole units can buy fewer draws than divisible exposure (Proposition 10.17(3)).** At `B = 1/2`, `r = 1`,
`K = 2`, the whole-unit screen `E0 + P + K ⌊B/r⌋` is below the divisible one `E0 + P + ⌊K B/r⌋`: the divisible bound
is not the whole-unit bound. -/
theorem divisible_exceeds_whole : 2 * ⌊(1 / 2 : ℝ) / 1⌋₊ < ⌊(2 : ℝ) * (1 / 2) / 1⌋₊ := by
  obtain ⟨h1, h2⟩ := worked_divisible
  rw [h1, h2]; norm_num

end Controls

end Veil.FinalControls
