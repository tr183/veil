/-
veil: negative controls for `Veil.Shares`. PROOFS, 4 December 2026.
The statements are those of statements/SharesControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Shares

open scoped BigOperators

namespace Veil.SharesControls

open Veil Veil.Shares

/-- **Control for `prop_share`: the others must be at least `m`.** With two parties and `m = 2` (no party outside the
`m` largest), `p` demanding `1` and the other `M = 2`, `K = 2`: `Top_2 = 3`, so `p` receives `2/3`, not
`K/(m·M) = 1/2`. -/
theorem prop_share_needs_m_lt_card :
    propRule 2 2 (Function.update (fun _ : Fin 2 => (2 : ℝ)) 0 1) 0 ≠ 2 / (2 * 2) := by
  have h := topSum_card_eq_sum (Function.update (fun _ : Fin 2 => (2 : ℝ)) 0 1)
  rw [Fintype.card_fin, Fin.sum_univ_two] at h
  have h0 : Function.update (fun _ : Fin 2 => (2 : ℝ)) 0 1 0 = 1 := Function.update_self _ _ _
  have h1 : Function.update (fun _ : Fin 2 => (2 : ℝ)) 0 1 1 = 2 :=
    Function.update_of_ne (by decide) _ _
  rw [h0, h1] at h
  simp only [propRule, h, h0]
  rw [min_eq_right (by norm_num : (2 : ℝ) / (1 + 2) ≤ 1)]
  norm_num

/-- **Control for `topSum_card_eq_sum`: below `n` the identity fails.** Two parties with exposures `(1, 1)` and
`m = 1`: `Top_1 = 1 ≠ 2`. -/
theorem topSum_below_card_ne :
    topSum 1 (fun _ : Fin 2 => (1 : ℝ)) ≠ ∑ _p : Fin 2, (1 : ℝ) := by
  rw [topSum_const (ι := Fin 2) 1 (1 : ℝ) (by simp)]
  norm_num

end Veil.SharesControls
