/-
Definitions used by the statements of the hold (DIRECTION §33 and §34). They name things; they add no
rule to the runtime, which is all in `Model.lean`.
-/
import EnforceableCore.Model

namespace AfS.Core

/-- The party an event charges, if it is a charge by an authorized channel: a settlement charges its
obligation's party, an emergency debit or a forfeit the party it names, and a confirmed resolution the
party its report is against. Every other event, a payment in and a dismissal included, charges no one. -/
def chargeTarget (s : State) : Event → Option ℕ
  | .settle i => (s.obls i).map (·.party)
  | .emergency _ q _ => some q
  | .forfeit _ q => some q
  | .resolve r true => (s.reports r).map (·.party)
  | _ => none

/-- Along the events `evs` from `s`, no event charges party `p`, each judged in the state in which it
arrives. Refused events count too: the premise is about what is sent, not what is accepted. -/
def NoChargeAgainst (rules : Rules) (p : ℕ) : State → List Event → Prop
  | _, [] => True
  | s, e :: es => chargeTarget s e ≠ some p ∧ NoChargeAgainst rules p (step rules s e) es

/-- What resolving a report with claim `x.claim` would collect now: for a claim on an obligation, its
whole reservation if it is still active (else nothing: the resolution is refused); for a claim of a
forfeit, the party's whole balance. -/
def claimValue (s : State) (x : Report) : ℕ :=
  match x.claim with
  | .obligation i =>
      match s.obls i with
      | some o => if o.status = .active then o.amount else 0
      | none => 0
  | .forfeit _ => s.bal x.party

/-- The facts about reports that every reachable state has: no report is recorded beyond its counter;
every report was filed at or before the present clock; a claim on an obligation names an obligation of
the report's party; and a claim of a forfeit holds its identifier as used. -/
def HoldInv (s : State) : Prop :=
  (∀ r, s.nextReport ≤ r → s.reports r = none) ∧
  (∀ r x, s.reports r = some x → x.filed ≤ s.clock) ∧
  (∀ r x i, s.reports r = some x → x.claim = .obligation i →
    ∃ o, s.obls i = some o ∧ o.party = x.party) ∧
  (∀ r x k, s.reports r = some x → x.claim = .forfeit k → s.usedCharge k = true)

end AfS.Core
