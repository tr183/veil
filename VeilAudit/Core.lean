/-
veil: the axiom audit, 4 December 2026. `VeilAudit.run` selects the constants declared by the given modules (any
namespace); `VeilAudit.check` audits a given list of constants. For each it reports: the theorems and their axioms,
axiom declarations, constants depending on `sorryAx`, unsafe or partial definitions, extern or implemented_by, and
every constant whose axioms are not among propext, Classical.choice and Quot.sound. Every item is printed on its own
line, as text, so that `scripts/check_audit.py` can read the output.
-/
import Lean
open Lean Elab Command Meta

namespace VeilAudit

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

def isAux (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  u.isInternalDetail || u.isInternal

def showNames (a : Array Name) : String :=
  toString ((a.qsort (fun x y => x.toString < y.toString)).toList.map toString)

def check (tag : String) (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut thms : Array (String × String) := #[]
  let mut bad : Array (String × String) := #[]
  let mut sorryUsers : Array Name := #[]
  let mut axiomDecls : Array Name := #[]
  let mut unsafeOrPartial : Array Name := #[]
  let mut externOrImpl : Array Name := #[]
  for name in names do
    let some info := env.find? name | continue
    total := total + 1
    let k := kindOf info
    if k == "axiom" then axiomDecls := axiomDecls.push name
    if info.isUnsafe then unsafeOrPartial := unsafeOrPartial.push name
    if let .defnInfo d := info then
      if d.safety == .partial then unsafeOrPartial := unsafeOrPartial.push name
    if isExtern env name || (Compiler.getImplementedBy? env name).isSome then
      externOrImpl := externOrImpl.push name
    let axs ← Lean.collectAxioms name
    if k == "theorem" && !isAux name then thms := thms.push (name.toString, showNames axs)
    if axs.contains ``sorryAx then sorryUsers := sorryUsers.push name
    if axs.any (fun a => !(allowed.contains a)) then bad := bad.push (name.toString, showNames axs)
  logInfo m!"VEILAUDIT {tag} constants={total}"
  logInfo m!"VEILAUDIT {tag} named_theorems={thms.size}"
  for (n, a) in thms.qsort (fun a b => a.1 < b.1) do logInfo m!"VEILAUDIT {tag} THEOREM {n} {a}"
  logInfo m!"VEILAUDIT {tag} axiom_declarations={axiomDecls.size}"
  for n in axiomDecls do logInfo m!"VEILAUDIT {tag} AXIOM {n.toString}"
  logInfo m!"VEILAUDIT {tag} sorryAx_dependents={sorryUsers.size}"
  for n in sorryUsers do logInfo m!"VEILAUDIT {tag} SORRY {n.toString}"
  logInfo m!"VEILAUDIT {tag} unsafe_or_partial={unsafeOrPartial.size}"
  for n in unsafeOrPartial do logInfo m!"VEILAUDIT {tag} UNSAFE {n.toString}"
  logInfo m!"VEILAUDIT {tag} extern_or_implemented_by={externOrImpl.size}"
  for n in externOrImpl do logInfo m!"VEILAUDIT {tag} EXTERN {n.toString}"
  logInfo m!"VEILAUDIT {tag} nonallowlisted={bad.size}"
  for (n, a) in bad do logInfo m!"VEILAUDIT {tag} BAD {n} {a}"

def run (tag : String) (mods : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  for m in mods do
    unless modNames.contains m do logError m!"VEILAUDIT {tag} module {m.toString} not imported"
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if mods.contains modNames[idx.toNat]! then names := names.push name
  logInfo m!"VEILAUDIT {tag} modules={mods.size}"
  check tag names

end VeilAudit
