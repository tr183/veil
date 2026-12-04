/-
veil: why the ledger debits (V1). Two rounds, each with harm chance 1/10, in the finite model of `Veil.Ledger`. An
allowance restarted at 1/10 at every history covers each round (`hcover` holds) but overspends after the first round
(`hspend` fails), and the chance of a harm within two rounds is 19/100, above the 1/10 a restart would promise.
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
  norm_num [harmWithin, Fintype.sum_bool, coin, harmB]

/-- An allotment of 1/10 at every history covers every round. -/
theorem restart_covers (h : List Bool) : harmNext coin harmB h ≤ 1 / 10 := by
  norm_num [harmNext, Fintype.sum_bool, coin, harmB]

/-- After one round the remaining allowance is 0, below the restarted allotment of 1/10. -/
theorem restart_overspends (x : Bool) :
    remaining (1 / 10) (fun _ : List Bool => (1 / 10 : ℝ)) [x] < 1 / 10 := by
  norm_num [remaining]

end VeilCtl
