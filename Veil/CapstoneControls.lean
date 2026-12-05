/-
veil: negative controls for `Veil.Capstone`. PROOFS, 5 December 2026.
The statements are those of statements/CapstoneControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Capstone

open scoped BigOperators

namespace Veil.CapstoneControls

open Veil Veil.LedgerForever Veil.Capstone Veil.KernelExec

noncomputable section

/-- (definition) The process with one outcome, which occurs every round. -/
def one : Process Unit where
  law _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

/-! ### Premises -/

/-- `capstone_ville` needs plants missed at least as often as attempts escape (`hmean`): one outcome a round; every
plant is caught (score `0`) while the escape bound is `ρ = 1`; bets `1`; `δ = 1/2`. Every other premise holds. The
betting process reaches `2 = 1/δ` in the first round, so the statistical certificate fails, ever, with chance `1`, not
at most `δ`. -/
theorem ville_needs_plant_mean :
    ¬ failEver one (certStat (fun x : Unit => x) (fun _ _ => 0) (fun _ => 1) 1 (1 / 2)) [] ≤ 1 / 2 := by
  intro H
  have h1 : failWithin one (certStat (fun x : Unit => x) (fun _ _ => 0) (fun _ => 1) 1 (1 / 2)) 1 [] = 1 := by
    simp [failWithin, one, certStat, List.tails, Panels3.betM]
    norm_num
  have := failWithin_le_failEver one (certStat (fun x : Unit => x) (fun _ _ => 0) (fun _ => 1) 1 (1 / 2)) 1 []
  linarith

/-- (definition) One party; nothing is certified (`m = c = u = 0`). -/
def P1 : Kernel.Params 1 := ⟨0, 0, fun _ => 0⟩

/-- (definition) A fresh ledger with allowance `1`. -/
def s1 : KernelLimits.State 1 := ⟨1, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- (definition) A broker that allots `1` in every round and admits nothing. -/
def B1 : Broker 1 Unit := ⟨fun _ => 1, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => []⟩

/-- `capstone_spend` needs the kernel's acceptance (`hacc`): a broker that allots `1` in every round from the
allowance `1`, with every other premise kept. The kernel refuses its trace through the second round, and there the
spend premise fails: the allotment `1` exceeds the `0` that remains. -/
theorem spend_needs_acceptance :
    (KernelLimits.run P1 s1 (B1.through [()])).isNone = true ∧
    ¬ ((B1.al ([()].map fun x : Unit => x) : ℝ) / 1 ≤
      remaining ((s1.remaining : ℝ) / 1) (fun h' : List Unit => (B1.al (h'.map fun x => x) : ℝ) / 1) [()]) := by
  refine ⟨by decide, ?_⟩
  simp [remaining, B1, s1]

/-- (definition) The program's reading of `P1`'s parameters. -/
def X1 : XParams 1 := ⟨0, 0, fun _ => 0⟩

/-- (definition) A fresh ledger, read by the program, with allowance `1`. -/
def x1 : XState 1 := ⟨1, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- The program's verdicts are per entry, not the acceptance of the trace that `capstone`'s premise `hacc` asks: a log
that opens a round with allotment `1`, then one with allotment `1` again (refused: nothing remains), then refers the
party. The program accepts the first and third entries and refuses the second; the kernel's run of the same trace is
refused. A log with a refused entry is not an accepted trace. -/
theorem replay_is_not_acceptance :
    (xreplay X1 x1 [.newRound 1 0 (fun _ => 0) (fun _ => 0), .newRound 1 0 (fun _ => 0) (fun _ => 0), .refer 0]).map
        (·.1) = [true, false, true] ∧
    (xrun X1 x1 [.newRound 1 0 (fun _ => 0) (fun _ => 0), .newRound 1 0 (fun _ => 0) (fun _ => 0), .refer 0]).isNone =
      true := by
  decide

end

end Veil.CapstoneControls
