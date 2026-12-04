/- veil: negative control, MUST FAIL. The claim that an allowance restarted at 1/10 at every history bounds the
chance of a harm within two rounds by 1/10. `VeilCtl.restart_value` proves the chance is 19/100. -/
import VeilCtl.Restart
open Veil VeilCtl

theorem restart_claim : harmWithin coin harmB 2 [] ≤ 1 / 10 := by
  rw [restart_value]; norm_num
