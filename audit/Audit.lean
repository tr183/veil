/- veil: the axiom audit of the release, from a separate file. Expected: for both tags, axiom_declarations=0,
sorryAx_dependents=0, extern_or_implemented_by=0, nonallowlisted=0; the only unsafe entries are the compiler's
`_unsafe_rec` copies of recursive definitions. -/
import VeilAudit.Core
import Veil.Ledger
import Veil.Caps
import Veil.Generations
import Veil.Findings
import Veil.Authorization
import VeilCtl.Restart

run_cmd VeilAudit.run "veil" #[`Veil.Ledger, `Veil.Caps, `Veil.Generations, `Veil.Findings, `Veil.Authorization]
run_cmd VeilAudit.run "restart" #[`VeilCtl.Restart]
