/-
veil: why the ledger debits (V1). STATEMENTS of `VeilCtl/Restart.lean`, 6 December 2026 (release 40).
Every proof here is `sorry`. The proof file `VeilCtl/Restart.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`; the definitions are copied whole.
-/
import Veil.Ledger

namespace VeilCtl
open Veil

/-- Each round is harmful (outcome `true`) with chance 1/10, whatever came before. -/
noncomputable def coin : Process Bool where
  law := fun _ x => if x then 1 / 10 else 9 / 10
  nonneg := by intro h x; cases x <;> norm_num
  total := by intro h; norm_num [Fintype.sum_bool]

/-- A round is harmful when its outcome is `true`. -/
def harmB : List Bool → Bool → Bool := fun _ x => x

/-- The chance of a harm within two rounds is 19/100. -/
theorem restart_value : harmWithin coin harmB 2 [] = 19 / 100 := by
  sorry

/-- An allotment of 1/10 at every history covers every round. -/
theorem restart_covers (h : List Bool) : harmNext coin harmB h ≤ 1 / 10 := by
  sorry

/-- After one round the remaining allowance is 0, below the restarted allotment of 1/10. -/
theorem restart_overspends (x : Bool) :
    remaining (1 / 10) (fun _ : List Bool => (1 / 10 : ℝ)) [x] < 1 / 10 := by
  sorry

end VeilCtl
