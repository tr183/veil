/- veil: control for the audit. A theorem proved with `sorry`, a new axiom, and a theorem that uses it, audited by the
same code as the release. The audit must report sorryAx_dependents=1, axiom_declarations=1, nonallowlisted=3. -/
import VeilAudit.Core

namespace VeilCtl
theorem ctl_sorry : (1 : Nat) + 1 = 3 := by sorry
axiom ctl_ax : (1 : Nat) = 2
theorem ctl_uses_ax : (2 : Nat) = 1 := ctl_ax.symm
end VeilCtl

run_cmd VeilAudit.check "control" #[``VeilCtl.ctl_sorry, ``VeilCtl.ctl_ax, ``VeilCtl.ctl_uses_ax]
