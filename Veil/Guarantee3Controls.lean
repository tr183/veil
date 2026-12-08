/-
veil: negative controls for `Veil.Guarantee3`. PROOFS, 5 December 2026.
The statements are those of statements/Guarantee3Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample. Its docstring names the instance.
-/

import Mathlib
import Veil.Guarantee3

open scoped BigOperators

namespace Veil.Guarantee3Controls

open Veil.Guarantee3

noncomputable section

/-- **The price of recovery needs the first event before the clean crossing (`recovery_price`, premise `hfirst`).**
With `δ = 1/2` and `x = 3/5`, the running minimum of the sequence of part 2 is adapted and valid for every `n` at once,
lies below `x` on the clean record at `N = 1` and, on the record clean at the first draw with an event at the second,
at `m = 2` (one event); but its first event is not before draw `N + 1`, and the inequality
`(1 − x)^N ≤ δ − x^k (1 − x)^(m − k)` fails: `2/5 > 13/50`. -/
theorem recovery_needs_first_event :
    let U := runMin (partSeq (1 / 2))
    let h : ℕ → Bool := fun i => decide (i = 1)
    Adapted U ∧ AnytimeValid (1 / 2) U ∧ U 1 (fun _ => false) < 3 / 5 ∧ U 2 h < 3 / 5 ∧ evCount h 2 = 1 ∧
      ¬ (∃ i < 1, i < 2 ∧ h i = true) ∧
      ¬ ((1 - 3 / 5 : ℝ) ^ 1 ≤ 1 / 2 - (3 / 5) ^ evCount h 2 * (1 - 3 / 5) ^ (2 - evCount h 2)) := by
  intro U h
  have hk : evCount h 2 = 1 := by decide
  have hc : U 1 (fun _ => false) = 1 / 2 := by
    simp only [U]
    rw [runMin_clean _ (partSeq_clean_antitone _ (by norm_num) (by norm_num))]
    simp only [partSeq, zero_lt_one, if_true, Nat.cast_one, inv_one, Real.rpow_one, true_and, implies_true]
    norm_num
  have hr : U 2 h = 1 - 1 / 2 := (runMin_keeps (1 / 2) (by norm_num) h (by decide) (by decide) (by norm_num)).1
  refine ⟨runMin_adapted _ (partSeq_adapted _), runMin_valid _ _ (partSeq_valid _ (by norm_num) (by norm_num)),
    by rw [hc]; norm_num, by rw [hr]; norm_num, hk, by decide, ?_⟩
  rw [hk]
  norm_num

/-- **The running minimum equals the sequence on clean records only when the clean values do not rise
(`runMin_clean`, premise `hanti`).** For `U n r = n`, the running minimum at `n = 1` is `0`, not `1`. -/
theorem runMin_clean_needs_antitone :
    runMin (fun n _ => (n : ℝ)) 1 (fun _ => false) ≠ 1 := by
  have : runMin (fun n _ => (n : ℝ)) 1 (fun _ => false) ≤ 0 :=
    runMin_le (fun n _ => (n : ℝ)) (j := 0) (by norm_num) _ |>.trans (by norm_num)
  intro h; rw [h] at this; norm_num at this

/-- **The binomial bound needs the pass chance capped at `h + q̄` (`renew_ge_binom`).** A plant passed with chance
`1` renews a plan of one plant on no pass with chance `0`, below `P(Bin(1, 1/2) ≤ 0) = 1/2`. -/
theorem renew_needs_cap :
    renewChance (fun _ => 1) 1 0 [] = 0 ∧ binCdf 1 0 (1 / 2) = 1 / 2 := by
  refine ⟨by simp [renewChance], ?_⟩
  rw [binCdf_eq]
  simp [binBelow]
  norm_num

/-- **The counterexample of Proposition 10.15(b) is not upper semicontinuous**, so the premise of
`welfare_least_exists` carries weight: `W(0) = 0`, `W(e) = 1` for `e > 0` fails upper semicontinuity at `0` on
`[0, 1]`. -/
theorem welfare_counterexample_not_usc :
    ¬ UpperSemicontinuousOn (fun e : ℝ => if e = 0 then (0 : ℝ) else 1) (Set.Icc 0 1) := by
  intro hW
  have h := hW 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  set y := min (ε / 2) 1
  have hy0 : 0 < y := lt_min (by linarith) one_pos
  have hyb : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy := hsub ⟨hyb, hy0.le, min_le_right _ _⟩
  simp only [Set.mem_setOf_eq, if_neg hy0.ne'] at hy
  norm_num at hy

end

end Veil.Guarantee3Controls
