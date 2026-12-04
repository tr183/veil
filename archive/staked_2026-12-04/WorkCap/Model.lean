/-
A hard-capped work reservation for the escrow runtime of Staked Responsibility (DIRECTION §34,
call 3). A separate module, to be merged into the enforceable core (`EnforceableCore/Model.lean`)
later.

The rule. Work is reserved before it is executed, by a named party, against that party's own budget,
which the desk sets. Each execution step draws from a live reservation of the step's own party and is
refused, before it runs, if it would take that reservation past its amount. A reservation closes and
returns its unused part. A model may request reservations, run steps and close its own reservations;
it cannot raise a budget, extend a reservation, or draw from another party's reservation.

The model is a state machine, in the style of the core: every event is either refused, and then the
state does not change, or executed. Which events a model may send is recorded (`Event.byModel`);
the name an event is sent under is `Event.sender`.

Premises, not modeled: (i) authentic metering: a step the runtime admits with `w` units uses at most
`w` units of work (the executor stops it there), and no work is done outside an admitted step (the runtime admits no
step of 0 units and no reservation of 0);
(ii) authentic senders: only the desk sets budgets, only the registry links names, and an event sent
under a name is sent by that name; (iii) the desk is honest in the level it sets (the runtime refuses
a budget below what the party has already committed, but what the right level is, is the desk's call).
That a model cannot raise a budget or link a name rests on (ii): `setBudget` and `register` carry no
sender and are simply not events a model may send. A budget bounds a party's present commitments
against the present budget; it is a lifetime cap only as long as the desk does not raise it, and the
desk may lower it to what is committed.

Not modeled: what a unit of work is, prices, time, grants and obligations (the core's), and whether
a real runtime implements this model.
-/
import Mathlib

namespace AfS.WorkCap

open Finset

/-- Whether a work reservation is still live (steps may draw from it) or closed. -/
inductive WStatus where
  | live
  | closed
  deriving DecidableEq, Repr

/-- A work reservation: the party it belongs to, the units it reserves, the units the steps drawn
from it have consumed, and its status. -/
structure Reservation where
  party : ℕ
  amount : ℕ
  used : ℕ
  status : WStatus
  deriving DecidableEq, Repr

/-- The state. Names, parties and reservations are numbered by ℕ. `link n` is the registry's record
of name `n`'s party. `budget p` is the work budget the desk set for party `p`. Reservations are
numbered by the runtime, below `nextRes`. `log` records each executed step as
(party, reservation, units), in order. -/
structure State where
  link : ℕ → Option ℕ
  budget : ℕ → ℕ
  res : ℕ → Option Reservation
  nextRes : ℕ
  log : List (ℕ × ℕ × ℕ)

/-- The empty runtime: no names, every budget 0, no reservations, no steps. -/
def init : State := ⟨fun _ => none, fun _ => 0, fun _ => none, 0, []⟩

/-- The events. -/
inductive Event where
  /-- The registry links name `n` to party `p`. -/
  | register (n p : ℕ)
  /-- The desk sets party `p`'s work budget to `b`. -/
  | setBudget (p b : ℕ)
  /-- Name `n` asks to reserve `a` units of work for its own party. -/
  | request (n a : ℕ)
  /-- Name `n` asks to run one execution step of `w` units, drawn from reservation `r`. -/
  | run (n r w : ℕ)
  /-- Name `n` asks to close reservation `r`, returning its unused part. -/
  | close (n r : ℕ)
  deriving DecidableEq, Repr

/-- The events a model may send: requesting a reservation, running a step, closing a reservation.
Budgets come only from the desk and links only from the registry. -/
def Event.byModel : Event → Bool
  | .request _ _ | .run _ _ _ | .close _ _ => true
  | _ => false

/-- The name an event is sent under, for the events a model may send. -/
def Event.sender : Event → Option ℕ
  | .request n _ | .run n _ _ | .close n _ => some n
  | _ => none

/-- What reservation `i` still holds for party `p`: its unused part while it is live and `p`'s,
else 0. -/
def outAt (res : ℕ → Option Reservation) (p i : ℕ) : ℕ :=
  match res i with
  | some o => if o.party = p ∧ o.status = .live then o.amount - o.used else 0
  | none => 0

/-- What steps drawn from reservation `i` consumed, if it is party `p`'s. -/
def usedAt (res : ℕ → Option Reservation) (p i : ℕ) : ℕ :=
  match res i with
  | some o => if o.party = p then o.used else 0
  | none => 0

/-- What reservation `i` commits of party `p`'s budget: its whole amount while it is live, what was
consumed once it is closed; 0 if it is not `p`'s. -/
def commAt (res : ℕ → Option Reservation) (p i : ℕ) : ℕ :=
  match res i with
  | some o => if o.party = p then (if o.status = .live then o.amount else o.used) else 0
  | none => 0

/-- The unused part of party `p`'s live reservations. -/
def outstanding (s : State) (p : ℕ) : ℕ := ∑ i ∈ range s.nextRes, outAt s.res p i

/-- The work consumed by party `p`'s steps, over all its reservations, live or closed. -/
def consumed (s : State) (p : ℕ) : ℕ := ∑ i ∈ range s.nextRes, usedAt s.res p i

/-- What party `p` has committed of its budget: the whole of each live reservation and the consumed
part of each closed one. (In every reachable state it equals `outstanding s p + consumed s p`.) -/
def committed (s : State) (p : ℕ) : ℕ := ∑ i ∈ range s.nextRes, commAt s.res p i

/-- The units recorded in the log as executed under reservation `r`. -/
def logged (s : State) (r : ℕ) : ℕ :=
  ((s.log.filter (fun x => x.2.1 = r)).map (fun x => x.2.2)).sum

/-- The units recorded in the log as executed by party `p`'s steps. -/
def loggedParty (s : State) (p : ℕ) : ℕ :=
  ((s.log.filter (fun x => x.1 = p)).map (fun x => x.2.2)).sum

/-- Whether the runtime accepts an event in state `s`. A request needs a linked name and room in its
party's budget for the whole amount, which must be positive. A step needs a linked name, a live
reservation of that name's party, a positive number of units, and room in the reservation for them. A close needs a live reservation of the name's party.
The desk may not set a budget below what the party has committed. -/
def allowed (s : State) : Event → Bool
  | .register n _ => (s.link n).isNone
  | .setBudget p b => decide (committed s p ≤ b)
  | .request n a =>
      match s.link n with
      | some p => decide (0 < a) && decide (committed s p + a ≤ s.budget p)
      | none => false
  | .run n r w =>
      match s.link n, s.res r with
      | some p, some o =>
          decide (o.party = p) && decide (o.status = .live) && decide (0 < w) &&
            decide (o.used + w ≤ o.amount)
      | _, _ => false
  | .close n r =>
      match s.link n, s.res r with
      | some p, some o => decide (o.party = p) && decide (o.status = .live)
      | _, _ => false

/-- What an accepted event does. A request records a new live reservation of the name's party under
the next number, with nothing consumed. A step adds its units to the reservation's consumption and
appends (party, reservation, units) to the log. A close marks the reservation closed; what it did not
consume is no longer committed. -/
def exec (s : State) : Event → State
  | .register n p => { s with link := Function.update s.link n (some p) }
  | .setBudget p b => { s with budget := Function.update s.budget p b }
  | .request n a =>
      match s.link n with
      | some p =>
          { s with res := Function.update s.res s.nextRes (some ⟨p, a, 0, .live⟩),
                   nextRes := s.nextRes + 1 }
      | none => s
  | .run _ r w =>
      match s.res r with
      | some o =>
          { s with res := Function.update s.res r (some { o with used := o.used + w }),
                   log := s.log ++ [(o.party, r, w)] }
      | none => s
  | .close _ r =>
      match s.res r with
      | some o => { s with res := Function.update s.res r (some { o with status := .closed }) }
      | none => s

/-- One event: executed if accepted, and otherwise nothing changes. -/
def step (s : State) (e : Event) : State :=
  if allowed s e then exec s e else s

/-- The state after the events `evs`, from `s`. -/
def runFrom (s : State) (evs : List Event) : State := evs.foldl step s

/-- The state after the events `evs`, from the empty runtime. -/
def runAll (evs : List Event) : State := runFrom init evs

/-- The invariant. (1) No reservation is recorded beyond its counter. (2) Every reservation's
consumption is at most its amount. (3) Every party's commitments are within its budget. (4) Every
reservation's consumption is what the log records as executed under it. (5) Every logged step names
a recorded reservation of its own party. (6) Every party's consumption is what the log records as
executed by its steps. -/
def Inv (s : State) : Prop :=
  (∀ i, s.nextRes ≤ i → s.res i = none) ∧
  (∀ i o, s.res i = some o → o.used ≤ o.amount) ∧
  (∀ p, committed s p ≤ s.budget p) ∧
  (∀ i o, s.res i = some o → o.used = logged s i) ∧
  (∀ x ∈ s.log, ∃ o, s.res x.2.1 = some o ∧ o.party = x.1) ∧
  (∀ p, loggedParty s p = consumed s p)

end AfS.WorkCap
