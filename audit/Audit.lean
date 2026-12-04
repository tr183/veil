/- veil: the axiom audit of the release, from a separate file. Expected: for both tags, axiom_declarations=0,
sorryAx_dependents=0, extern_or_implemented_by=0, nonallowlisted=0; the only unsafe entries are the compiler's
`_unsafe_rec` copies of recursive definitions. -/
import VeilAudit.Core
import Veil.Gate
import Veil.Ledger
import Veil.Continuation
import Veil.TopSum
import Veil.RoleLottery
import Veil.Caps
import Veil.Generations
import Veil.Findings
import Veil.Authorization
import Veil.Restriction
import Veil.Incentives
import Veil.Judges
import Veil.Deposit
import Veil.History
import Veil.Round
import Veil.Removal
import Veil.Bottleneck
import Veil.Defenses
import Veil.Checks
import Veil.Values
import Veil.Risk
import Veil.Horizon
import VeilCtl.Restart

run_cmd VeilAudit.run "veil" #[`Veil.Gate, `Veil.Ledger, `Veil.Continuation, `Veil.TopSum,
  `Veil.RoleLottery, `Veil.Caps, `Veil.Generations, `Veil.Findings, `Veil.Authorization, `Veil.Restriction,
  `Veil.Incentives, `Veil.Judges, `Veil.Deposit, `Veil.History,
  `Veil.Round, `Veil.Removal, `Veil.Bottleneck, `Veil.Defenses, `Veil.Checks, `Veil.Values, `Veil.Risk,
  `Veil.Horizon]
run_cmd VeilAudit.run "restart" #[`VeilCtl.Restart]
