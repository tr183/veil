/-
veil: negative controls for `Veil.BottleneckII`. PROOFS, 5 December 2026.
The statements are those of statements/BottleneckIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.BottleneckII

open scoped BigOperators

namespace Veil.BottleneckIIControls

open Veil.Kernel (Params)
open Veil.BottleneckII

/-! ### Premises -/

/-- `cplan_admitted` needs no case outstanding: with one case open against party 0, the plan's admission of party 0 is
refused. -/
theorem cplan_needs_no_case :
    (crun Kernel.P0 ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun p => if p = 0 then {7} else ∅,
      fun _ => false⟩ [.newRound 60 4 (fun _ => 4) Kernel.D1, .admit 0 4]).isNone = true := by
  decide

/-- The hold by case is not the one-bit hold: the trace with two referrals, one resolution and an exit, which
`Veil.Kernel` accepts (`seeded_kernel_exit_one_of_two`), is not accepted by this kernel. -/
theorem cexit_one_of_two_not_accepted :
    ¬ (crun Kernel.P0 cs0 [.newRound 60 4 (fun _ => 4) Kernel.D1, .refer 1 7, .refer 1 8, .resolve 1 7,
      .exit 1]).isSome = true := by
  decide

/-- `offers_turn_event` needs `b ≤ 1`: at `a = 0`, `q̄ = 1/2`, `b = 2`, `a + (1 − a)b = 2 > q̄ + (1 − q̄)b = 3/2`. -/
theorem offers_turn_needs_b_le_one :
    ¬ ∀ a q b : ℝ, 0 ≤ a → a ≤ q → q ≤ 1 → 0 ≤ b → a + (1 - a) * b ≤ q + (1 - q) * b := by
  intro H
  have := H 0 (1 / 2) 2 le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `moment_steps_law` needs `θ ≤ 1`: at `θ = 2` the step `θ − θ²` is negative. -/
theorem moment_steps_need_le_one : ¬ (0 ≤ (2 : ℝ) ^ 1 - 2 ^ 2) := by
  norm_num

/-- `rate_test_le` needs steps that never rise: one class, one unit a review, two units; the steps `0` then `1`; the
allocation of no review passes the test at `ς = 0`, and two reviews save `1 > 0`. -/
theorem rate_test_needs_antitone :
    ¬ ∀ (δ : Fin 1 → ℕ → ℝ) (w k : Fin 1 → ℕ) (ς : ℝ), 0 ≤ ς → (∀ j, 0 < w j) →
      (∀ j, 0 < k j → ς ≤ δ j (k j - 1) / w j) → (∀ j, δ j (k j) / w j ≤ ς) →
      ∀ k' : Fin 1 → ℕ, ∑ j, w j * k' j ≤ 2 →
        Spillover.layerSaving δ k' ≤ Spillover.layerSaving δ k + ς * ((2 : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  intro H
  have := H (fun _ i => if i = 0 then 0 else 1) (fun _ => 1) (fun _ => 0) 0 le_rfl (fun _ => one_pos)
    (fun j h => absurd h (lt_irrefl 0)) (fun j => by simp) (fun _ => 2) (by simp)
  simp [Spillover.layerSaving, Finset.sum_range_succ] at this
  linarith

/-! ### Conclusions -/

/-- Proposition 13.14's chance is not the chance with replacement: two roles of four, `k = 2`, give `C(2,2)/C(4,2) =
1/6`, below `(2/4)² = 1/4`. -/
theorem composite_not_with_replacement :
    ((Nat.choose 2 2 : ℝ) / Nat.choose 4 2) ≠ ((2 : ℝ) / 4) ^ 2 := by
  norm_num [Nat.choose]

/-- Unanimity's "`q̄ ≤ 0.007`" is a rounding: the share `0.00701` meets the target `0.015` and refuses at most `5%`
at three authorizers. -/
theorem unanimity_share_not_0007 :
    ¬ ∀ q : ℝ, (1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 3 ≤ 15 / 1000) →
      1 - (1 - q - (1 - q) * (1 / 100)) ^ 3 ≤ 5 / 100 → q ≤ 0.007 := by
  intro H
  have := H 0.00701 (by norm_num) (by norm_num)
  norm_num at this

/-- Unanimity at `10%`: the necessary bound is not below `0.0247`, which meets both targets at three authorizers. -/
theorem unanimity_share_not_0246 :
    ¬ ∀ q : ℝ, (1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 3 ≤ 15 / 1000) →
      1 - (1 - q - (1 - q) * (1 / 100)) ^ 3 ≤ 1 / 10 → q ≤ 0.0246 := by
  intro H
  have := H 0.0247 (by norm_num) (by norm_num)
  norm_num at this

/-- A restarted allotment that covers every round does not bound the chance over `1,000` rounds by the allotment:
it is above `9/100,000` (`restart_appB`). -/
theorem restart_not_bounded_by_a : ¬ harmWithin coinB harmB 1000 [] ≤ 9 / 100000 := by
  intro h
  have := (restart_appB).2.2.1.1
  norm_num at this
  linarith

/-- Appendix D's ledger does not admit a sixth allotment beyond the five after `100 − 5` more: after `101` rounds at
`9/100,000` the remaining allowance would be negative. -/
theorem appB_no_101st_round :
    ∀ h : List Bool, h.length = 101 → remaining (9 / 1000) (fun _ => 9 / 100000) h < 0 := by
  intro h hl
  rw [(restart_appB).2.2.2.2.1 h, hl]
  norm_num

end Veil.BottleneckIIControls
