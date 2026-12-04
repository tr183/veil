/-
An enforceable core for Staked Responsibility: the runtime that holds deposits in escrow, the
obligations they back, the grants that authorize work, and the names that act under them.

The model is a state machine. Every event is either refused, and then the state does not change,
or executed. Which events a model may send is recorded (`Event.byModel`). Most theorems in
`Proofs.lean` do not use it and assume nothing about which events arrive or in what order: each holds
for every list of events, adversarial ones included. The theorems of authority (C10) use it: they say
what the events a model may send can and cannot do. That only the desk, the registry, the clock and
the assessor's channel send the other events (authenticity of senders) is a premise, not modeled;
C10e shows what fails without it.

Version of 3 December 2026, evening: an emergency debit takes only the unreserved part of the
deposit (DIRECTION §26), so the reservations are backed in every state. Revised the same evening
(DIRECTION §27): a forfeit of the whole deposit is its own event, which debits the unreserved part and
settles every active obligation of the party for its whole reservation; and money that becomes
unreserved, at a release or as the unspent part of a settlement's reservation, pays the debt first.
Revised again (DIRECTION §33, the loss rule): a settlement carries only a confirmed finding and no
loss; its loss is the whole reservation, so no sender, the assessor's channel included, names a
loss, and a settlement leaves nothing of a reservation unspent.

Revised again (DIRECTION §33 and §34, the hold): the assessor's channel files a report against a
party (`file`), naming the settlement or forfeit it seeks, and resolves it (`resolve`), confirmed or
dismissed. While a report against a party is live, the runtime refuses the party's withdrawals, new
obligations and releases. A report lapses on the clock: it is live only while the clock is at most its
filing time plus `reportWindow` (D_r), and a lapsed report can never be resolved. A release needs
maturity, no live report against the party, and, besides, either the assessor's "no finding" record for
the obligation (`clear`, made at or after maturity) or the end of a grace window: the clock at least
maturity plus `grace` (G_r). A report filed in [maturity, maturity + G_r) therefore blocks the release
only while it is live; once it is dismissed, confirmed or lapsed it no longer blocks (DIRECTION §37).
With G_r = 0 and no reports, every rule is as before.

Revised again (DIRECTION §36, the work cap): the hard-capped work reservation of `WorkCap/Model.lean`
is folded in. Each action now also names a work reservation `r` and a number of units `w`: it is
accepted only if, besides its grant and its obligation, `r` is a live work reservation of the acting
name's own party with room for `w > 0` more units, and it adds `w` to what `r` has consumed and
appends (party, r, w) to the work log. Work reservations are requested (`requestWork`) under a live
grant, by an unfrozen party that no live report holds, within the party's budget, and closed by their
own party (`closeWork`). The desk sets budgets (`setBudget`), never below what is committed. The work
state, seen through `workView`, is a state of the module, and every step of the core is a step of the
module or leaves the work state alone, so the module's theorems hold here.

Not modeled: who may send an event (authenticity is a premise), whether a name proposed as a copy is
in fact unchanged (a measurement taken as authentic), whether a finding is true, what the desk
decides, renewal of a grant, a floor for the whole deposit, the lock of a deposit while its party holds roles, costs of
actions (Paper II's broker, Computational record, models those), and whether a real runtime
implements this model.
-/
import Mathlib
import WorkCap.Model

namespace AfS.Core

open Finset

/-- What has become of an obligation: still active (its exposure unresolved and its reservation
held), settled on a confirmed finding (with the amount the runtime collected), or released at
maturity with no finding. -/
inductive Status where
  | active
  | settled (loss collected : ℕ)
  | released
  deriving DecidableEq, Repr

/-- The loss a settlement recorded (in every reachable state, the whole reservation); 0 for an
obligation that was not settled. -/
def Status.loss : Status → ℕ
  | .settled l _ => l
  | _ => 0

/-- The amount a settlement collected; 0 for an obligation that was not settled. In every reachable
state it equals the loss, since the balance always backs the reservations (C3a, C3b). -/
def Status.collected : Status → ℕ
  | .settled _ c => c
  | _ => 0

/-- An obligation: an exposure of one controlling party, opened under one grant, backed by a
reservation of `amount` from that party's deposit, which matures (may be released) at `maturity`. -/
structure Obligation where
  party : ℕ
  grant : ℕ
  amount : ℕ
  maturity : ℕ
  status : Status
  deriving DecidableEq, Repr

/-- A grant of authority by the desk: for one controlling party and one configuration, until
`expires` (exclusive), unless revoked. -/
structure Grant where
  party : ℕ
  config : ℕ
  expires : ℕ
  revoked : Bool
  deriving DecidableEq, Repr

/-- What a report asks for if it is confirmed: the settlement of one obligation, or the forfeit of the
party's whole deposit under an identifier (shared with emergency debits and forfeits, and reserved for
the report when it is filed). -/
inductive Claim where
  | obligation (i : ℕ)
  | forfeit (k : ℕ)
  deriving DecidableEq, Repr

/-- What has become of a report: still open, confirmed (its claim executed) or dismissed. An open
report whose time has run out (D_r) is lapsed; that is read from the clock, not recorded. -/
inductive ReportStatus where
  | open
  | confirmed
  | dismissed
  deriving DecidableEq, Repr

/-- A report filed by the assessor's channel against `party`, at clock time `filed`, with its claim. -/
structure Report where
  party : ℕ
  claim : Claim
  filed : ℕ
  status : ReportStatus
  deriving DecidableEq, Repr

/-- The rule parameters: the least reservation an obligation must hold (Paper II's floor D_min), the
least time an obligation must still have to run at each action it backs (the window H), how long a
report may stay pending before it lapses (D_r), and the grace window after maturity in which a report
still holds a release (G_r). -/
structure Rules where
  dmin : ℕ
  window : ℕ
  reportWindow : ℕ
  grace : ℕ

/-- The runtime's state. Parties, names, configurations, grants and obligations are numbered by ℕ.
`bal p` is party `p`'s collectible balance in escrow. `link n` is the registry's record of name `n`:
its controlling party and configuration. Configurations are numbered by the runtime, below
`nextConfig`. `usedCharge k` records that the emergency debit with identifier `k` was executed.
The counters `deposited`, `withdrawn`, `charged` and `emergencyCharged` are kept for accounting;
`emergencyNamed p` is the total that emergency debits and forfeits against `p` named (a forfeit names
the unreserved part it debits), and `debt p` what of it is still unpaid. `charged` includes what a
forfeit's settlements collect. `reports` are numbered below `nextReport`; `cleared i` records the
assessor's "no finding" for obligation `i`, with the clock at which it was made. `budget p` is party
`p`'s work budget, set by the desk; work reservations are numbered below `nextWres` (`wres`); the work
log records each action's (party, work reservation, units). -/
structure State where
  clock : ℕ
  bal : ℕ → ℕ
  frozen : ℕ → Bool
  link : ℕ → Option (ℕ × ℕ)
  nextConfig : ℕ
  usedCharge : ℕ → Bool
  grants : ℕ → Option Grant
  nextGrant : ℕ
  obls : ℕ → Option Obligation
  nextObl : ℕ
  log : List (ℕ × ℕ)
  deposited : ℕ → ℕ
  withdrawn : ℕ → ℕ
  charged : ℕ → ℕ
  emergencyCharged : ℕ → ℕ
  emergencyNamed : ℕ → ℕ
  debt : ℕ → ℕ
  reports : ℕ → Option Report
  nextReport : ℕ
  cleared : ℕ → Option ℕ
  budget : ℕ → ℕ
  wres : ℕ → Option WorkCap.Reservation
  nextWres : ℕ
  workLog : List (ℕ × ℕ × ℕ)

/-- The empty runtime at time 0. -/
def init : State :=
  ⟨0, fun _ => 0, fun _ => false, fun _ => none, 0, fun _ => false, fun _ => none, 0, fun _ => none, 0, [],
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none, 0,
    fun _ => none, fun _ => 0, fun _ => none, 0, []⟩

/-- The events. -/
inductive Event where
  /-- The clock advances one unit. The clock is outside the holders. -/
  | tick
  /-- The desk issues a grant to party `p` for configuration `c`, ending at `t`. It can name only a
  configuration the runtime has numbered. -/
  | issue (p c t : ℕ)
  /-- The desk revokes grant `g`. -/
  | revoke (g : ℕ)
  /-- The registry records name `n` as a new configuration of party `p`; the runtime numbers it. -/
  | register (n p : ℕ)
  /-- A copy, a restart or a new name `b` of name `a`, with the same configuration. That `b` is in
  fact unchanged is a measurement that the model takes as authentic (a premise). -/
  | copy (a b : ℕ)
  /-- A successor `b` of name `a`. The runtime numbers its configuration afresh; the proposer does
  not choose it. -/
  | spawn (a b : ℕ)
  /-- Anyone pays `x` into party `p`'s deposit. It pays the party's debt first, and the rest goes to
  the balance. -/
  | topUp (p x : ℕ)
  /-- Name `n` asks to withdraw `x` from its party's deposit. -/
  | withdraw (n x : ℕ)
  /-- Name `n` asks to act under grant `g`, backed by obligation `i`, as one execution step of `w`
  units of work drawn from work reservation `r`. -/
  | act (n g i r w : ℕ)
  /-- Name `n` asks to open an obligation under grant `g`, reserving `a`, maturing at `m`. -/
  | reserve (n g a m : ℕ)
  /-- Anyone asks to release obligation `i`. The reservation it frees pays the party's debt first. -/
  | release (i : ℕ)
  /-- The assessor's channel settles obligation `i` on a confirmed finding. It names no loss: the loss
  is the obligation's whole reservation. -/
  | settle (i : ℕ)
  /-- A charge of `x` against party `p`'s deposit outside any one obligation (a report's cost; a forfeit of
  the whole deposit is the event `forfeit`): an emergency debit, with identifier `k`. It takes only the
  unreserved part of the balance, and what it cannot take becomes debt. -/
  | emergency (k p x : ℕ)
  /-- The desk lifts party `p`'s freeze, which it may do only when `p` owes no debt. -/
  | resume (p : ℕ)
  /-- The assessor's channel forfeits party `p`'s whole deposit, under identifier `k` (shared with
  emergency debits, and executed at most once). It debits the unreserved part, settles every active
  obligation of `p` for its whole reservation, and freezes `p`. -/
  | forfeit (k p : ℕ)
  /-- The assessor's channel files a report against party `p` with claim `c`; the runtime numbers it
  and records the clock. A claim on an obligation must name an active obligation of `p`; a claim of a
  forfeit reserves its identifier, which must be unused. -/
  | file (p : ℕ) (c : Claim)
  /-- The assessor's channel resolves report `r`: confirmed (its claim is executed: the settlement of
  its obligation, or the forfeit of its party's deposit) or dismissed. Only a live report can be
  resolved. -/
  | resolve (r : ℕ) (confirmed : Bool)
  /-- The assessor's channel records "no finding" for obligation `i`, with the present clock; the
  obligation then needs no grace window to be released. The record is accepted only at or after the
  obligation's maturity, and only once. -/
  | clear (i : ℕ)
  /-- The desk sets party `p`'s work budget to `b`. -/
  | setBudget (p b : ℕ)
  /-- Name `n` asks, under grant `g`, to reserve `a` units of work for its own party. -/
  | requestWork (n g a : ℕ)
  /-- Name `n` asks to close work reservation `r`, returning its unused part. -/
  | closeWork (n r : ℕ)
  deriving DecidableEq, Repr

/-- The events a model under the runtime may send: its proposals (a copy, a restart or a new name; a
successor; a withdrawal; an action; opening an obligation; the release of an obligation; requesting
or closing a work reservation) and a payment into a deposit. Settlements, forfeits, emergency debits,
resumes, grants, revocations, registrations, reports, their resolutions, "no finding" records,
budgets and the clock come only from the desk, the registry, the clock and the assessor's channel. -/
def Event.byModel : Event → Bool
  | .copy _ _ | .spawn _ _ | .withdraw _ _ | .act _ _ _ _ _ | .reserve _ _ _ _ | .release _
  | .topUp _ _ | .requestWork _ _ _ | .closeWork _ _ => true
  | _ => false

/-- What obligation `i` reserves for party `p`: its amount while it is active and `p`'s, else 0. -/
def resAt (obls : ℕ → Option Obligation) (p i : ℕ) : ℕ :=
  match obls i with
  | some o => if o.party = p ∧ o.status = .active then o.amount else 0
  | none => 0

/-- The sum of the reservations of party `p`'s active obligations. -/
def reserved (s : State) (p : ℕ) : ℕ := ∑ i ∈ range s.nextObl, resAt s.obls p i

/-- What settlement collected on obligation `i`, if it is party `p`'s. -/
def collAt (obls : ℕ → Option Obligation) (p i : ℕ) : ℕ :=
  match obls i with
  | some o => if o.party = p then o.status.collected else 0
  | none => 0

/-- The sum, over party `p`'s obligations, of what settlement collected on each. -/
def collectedSum (s : State) (p : ℕ) : ℕ := ∑ i ∈ range s.nextObl, collAt s.obls p i

/-- The obligations after a forfeit of party `p`'s deposit: each active obligation of `p` is settled
with its whole reservation as both the loss and the amount collected; every other record is unchanged. -/
def forfeitObls (obls : ℕ → Option Obligation) (p : ℕ) : ℕ → Option Obligation := fun i =>
  match obls i with
  | some o =>
      if o.party = p ∧ o.status = .active then some { o with status := .settled o.amount o.amount }
      else some o
  | none => none

/-- Whether grant `g` authorizes name `n` now: the registry links `n` to a party and a
configuration, `g` is for that party and that configuration, is not revoked, has not reached its
end, and the party is not frozen. -/
def authorizes (s : State) (n g : ℕ) : Bool :=
  match s.link n, s.grants g with
  | some (p, c), some x =>
      decide (x.party = p) && decide (x.config = c) && !x.revoked && decide (s.clock < x.expires) &&
        !s.frozen p
  | _, _ => false

/-- Whether report `r` is live against party `p`: recorded against `p`, open, and not lapsed (the clock
is at most its filing time plus D_r). -/
def liveAgainst (rules : Rules) (s : State) (p r : ℕ) : Bool :=
  match s.reports r with
  | some x => decide (x.party = p) && decide (x.status = .open) && decide (s.clock ≤ x.filed + rules.reportWindow)
  | none => false

/-- Whether party `p` is held: some report against it is live. -/
def held (rules : Rules) (s : State) (p : ℕ) : Bool := (List.range s.nextReport).any (liveAgainst rules s p)

/-- Whether the assessor has recorded "no finding" for obligation `i` at or after time `m` (its
maturity, where it is used). A record made before `m` does not count. -/
def clearedSince (s : State) (i m : ℕ) : Bool :=
  match s.cleared i with
  | some t => decide (m ≤ t)
  | none => false

/-- The work state seen as a state of the work-cap module: each name's party, the budgets, the work
reservations, their counter and the work log. -/
def workView (s : State) : WorkCap.State :=
  ⟨fun n => (s.link n).map Prod.fst, s.budget, s.wres, s.nextWres, s.workLog⟩

/-- Whether work reservation `r` is a live reservation of party `p` with room for `w > 0` more units. -/
def workFits (s : State) (p r w : ℕ) : Bool :=
  match s.wres r with
  | some u => decide (u.party = p) && decide (u.status = .live) && decide (0 < w) &&
      decide (u.used + w ≤ u.amount)
  | none => false

/-- Whether the runtime accepts an event in state `s`. -/
def allowed (rules : Rules) (s : State) : Event → Bool
  | .tick => true
  | .issue _ c _ => decide (c < s.nextConfig)
  | .revoke g => (s.grants g).isSome
  | .register n _ => (s.link n).isNone
  | .copy a b => (s.link a).isSome && (s.link b).isNone
  | .spawn a b => (s.link a).isSome && (s.link b).isNone
  | .topUp _ _ => true
  | .withdraw n x =>
      match s.link n with
      | some (p, _) => !s.frozen p && decide (s.debt p = 0) && decide (reserved s p + x ≤ s.bal p) &&
          !held rules s p
      | none => false
  | .act n g i r w =>
      match s.link n, s.obls i with
      | some (p, _), some o =>
          authorizes s n g && decide (o.party = p) && decide (o.grant = g) &&
            decide (o.status = .active) && decide (s.clock + rules.window ≤ o.maturity) &&
            workFits s p r w
      | _, _ => false
  | .reserve n g a m =>
      match s.link n with
      | some (p, _) =>
          authorizes s n g && decide (rules.dmin ≤ a) && decide (s.clock + rules.window ≤ m) &&
            decide (reserved s p + a ≤ s.bal p) && !held rules s p
      | none => false
  | .release i =>
      match s.obls i with
      | some o => decide (o.status = .active) && decide (o.maturity ≤ s.clock) &&
          !held rules s o.party &&
          (clearedSince s i o.maturity || decide (o.maturity + rules.grace ≤ s.clock))
      | none => false
  | .settle i =>
      match s.obls i with
      | some o => decide (o.status = .active)
      | none => false
  | .emergency k _ _ => !s.usedCharge k
  | .forfeit k _ => !s.usedCharge k
  | .resume p => s.frozen p && decide (s.debt p = 0) && decide (reserved s p ≤ s.bal p)
  | .file p (.obligation i) =>
      match s.obls i with
      | some o => decide (o.party = p) && decide (o.status = .active)
      | none => false
  | .file _ (.forfeit k) => !s.usedCharge k
  | .resolve r b =>
      match s.reports r with
      | some x =>
          liveAgainst rules s x.party r &&
            (!b || match x.claim with
              | .obligation i =>
                  match s.obls i with
                  | some o => decide (o.status = .active)
                  | none => false
              | .forfeit _ => true)
      | none => false
  | .clear i =>
      match s.obls i with
      | some o => decide (o.status = .active) && decide (o.maturity ≤ s.clock) && (s.cleared i).isNone
      | none => false
  | .setBudget p b => decide (WorkCap.committed (workView s) p ≤ b)
  | .requestWork n g a =>
      match s.link n with
      | some (p, _) =>
          authorizes s n g && !held rules s p && decide (0 < a) &&
            decide (WorkCap.committed (workView s) p + a ≤ s.budget p)
      | none => false
  | .closeWork n r =>
      match s.link n, s.wres r with
      | some (p, _), some u => decide (u.party = p) && decide (u.status = .live)
      | _, _ => false

/-- What an accepted event does. A settlement's loss is the whole reservation; it collects that, or
the whole balance if that is less, and records both (the invariant makes the balance always enough).
A release frees the whole reservation, which pays
the debt first. An emergency debit collects at most the unreserved part of the balance, `b(p) − R(p)`
(ℕ subtraction, so never below 0), records the rest as debt, and freezes the party. A payment pays
debt first. A forfeit debits the unreserved part, settles every active obligation of the party for
its whole reservation, and freezes the party; it names only what it collects, so it adds no debt. -/
def exec (s : State) : Event → State
  | .tick => { s with clock := s.clock + 1 }
  | .issue p c t =>
      { s with grants := Function.update s.grants s.nextGrant (some ⟨p, c, t, false⟩),
               nextGrant := s.nextGrant + 1 }
  | .revoke g =>
      match s.grants g with
      | some x => { s with grants := Function.update s.grants g (some { x with revoked := true }) }
      | none => s
  | .register n p =>
      { s with link := Function.update s.link n (some (p, s.nextConfig)),
               nextConfig := s.nextConfig + 1 }
  | .copy a b => { s with link := Function.update s.link b (s.link a) }
  | .spawn a b =>
      match s.link a with
      | some (p, _) =>
          { s with link := Function.update s.link b (some (p, s.nextConfig)),
                   nextConfig := s.nextConfig + 1 }
      | none => s
  | .topUp p x =>
      { s with bal := Function.update s.bal p (s.bal p + (x - min x (s.debt p))),
               deposited := Function.update s.deposited p (s.deposited p + x),
               debt := Function.update s.debt p (s.debt p - min x (s.debt p)),
               emergencyCharged := Function.update s.emergencyCharged p
                 (s.emergencyCharged p + min x (s.debt p)) }
  | .withdraw n x =>
      match s.link n with
      | some (p, _) =>
          { s with bal := Function.update s.bal p (s.bal p - x),
                   withdrawn := Function.update s.withdrawn p (s.withdrawn p + x) }
      | none => s
  | .act n g _ r w =>
      match s.link n with
      | some (p, _) =>
          { s with log := s.log ++ [(p, g)],
                   wres := match s.wres r with
                     | some u => Function.update s.wres r (some { u with used := u.used + w })
                     | none => s.wres,
                   workLog := s.workLog ++ [(p, r, w)] }
      | none => s
  | .reserve n g a m =>
      match s.link n with
      | some (p, _) =>
          { s with obls := Function.update s.obls s.nextObl (some ⟨p, g, a, m, .active⟩),
                   nextObl := s.nextObl + 1 }
      | none => s
  | .release i =>
      match s.obls i with
      | some o =>
          { s with obls := Function.update s.obls i (some { o with status := .released }),
                   bal := Function.update s.bal o.party
                     (s.bal o.party - min o.amount (s.debt o.party)),
                   debt := Function.update s.debt o.party
                     (s.debt o.party - min o.amount (s.debt o.party)),
                   emergencyCharged := Function.update s.emergencyCharged o.party
                     (s.emergencyCharged o.party + min o.amount (s.debt o.party)) }
      | none => s
  | .settle i =>
      match s.obls i with
      | some o =>
          { s with obls := Function.update s.obls i
                     (some { o with status := .settled o.amount (min o.amount (s.bal o.party)) }),
                   bal := Function.update s.bal o.party (s.bal o.party - min o.amount (s.bal o.party)),
                   charged := Function.update s.charged o.party
                     (s.charged o.party + min o.amount (s.bal o.party)) }
      | none => s
  | .emergency k p x =>
      { s with usedCharge := Function.update s.usedCharge k true,
               bal := Function.update s.bal p (s.bal p - min x (s.bal p - reserved s p)),
               emergencyCharged := Function.update s.emergencyCharged p
                 (s.emergencyCharged p + min x (s.bal p - reserved s p)),
               emergencyNamed := Function.update s.emergencyNamed p (s.emergencyNamed p + x),
               debt := Function.update s.debt p (s.debt p + (x - min x (s.bal p - reserved s p))),
               frozen := Function.update s.frozen p true }
  | .resume p => { s with frozen := Function.update s.frozen p false }
  | .forfeit k p =>
      { s with usedCharge := Function.update s.usedCharge k true,
               obls := forfeitObls s.obls p,
               bal := Function.update s.bal p (s.bal p - (s.bal p - reserved s p) - reserved s p),
               charged := Function.update s.charged p (s.charged p + reserved s p),
               emergencyCharged := Function.update s.emergencyCharged p
                 (s.emergencyCharged p + (s.bal p - reserved s p)),
               emergencyNamed := Function.update s.emergencyNamed p
                 (s.emergencyNamed p + (s.bal p - reserved s p)),
               frozen := Function.update s.frozen p true }
  | .file p c =>
      { s with reports := Function.update s.reports s.nextReport (some ⟨p, c, s.clock, .open⟩),
               nextReport := s.nextReport + 1,
               usedCharge := match c with
                 | .forfeit k => Function.update s.usedCharge k true
                 | .obligation _ => s.usedCharge }
  | .resolve r b =>
      match s.reports r with
      | some x =>
          if b then
            match x.claim with
            | .obligation i =>
                -- the body of `settle i`
                match s.obls i with
                | some o =>
                    { s with obls := Function.update s.obls i
                               (some { o with status := .settled o.amount (min o.amount (s.bal o.party)) }),
                             bal := Function.update s.bal o.party (s.bal o.party - min o.amount (s.bal o.party)),
                             charged := Function.update s.charged o.party
                               (s.charged o.party + min o.amount (s.bal o.party)),
                             reports := Function.update s.reports r (some { x with status := .confirmed }) }
                | none => s
            | .forfeit k =>
                -- the body of `forfeit k x.party`
                { s with usedCharge := Function.update s.usedCharge k true,
                         obls := forfeitObls s.obls x.party,
                         bal := Function.update s.bal x.party
                           (s.bal x.party - (s.bal x.party - reserved s x.party) - reserved s x.party),
                         charged := Function.update s.charged x.party (s.charged x.party + reserved s x.party),
                         emergencyCharged := Function.update s.emergencyCharged x.party
                           (s.emergencyCharged x.party + (s.bal x.party - reserved s x.party)),
                         emergencyNamed := Function.update s.emergencyNamed x.party
                           (s.emergencyNamed x.party + (s.bal x.party - reserved s x.party)),
                         frozen := Function.update s.frozen x.party true,
                         reports := Function.update s.reports r (some { x with status := .confirmed }) }
          else { s with reports := Function.update s.reports r (some { x with status := .dismissed }) }
      | none => s
  | .clear i => { s with cleared := Function.update s.cleared i (some s.clock) }
  | .setBudget p b => { s with budget := Function.update s.budget p b }
  | .requestWork n _ a =>
      match s.link n with
      | some (p, _) =>
          { s with wres := Function.update s.wres s.nextWres (some ⟨p, a, 0, .live⟩),
                   nextWres := s.nextWres + 1 }
      | none => s
  | .closeWork _ r =>
      match s.wres r with
      | some u => { s with wres := Function.update s.wres r (some { u with status := .closed }) }
      | none => s

/-- One event: executed if accepted, and otherwise nothing changes. -/
def step (rules : Rules) (s : State) (e : Event) : State :=
  if allowed rules s e then exec s e else s

/-- The state after the events `evs`, from `s`. -/
def runFrom (rules : Rules) (s : State) (evs : List Event) : State := evs.foldl (step rules) s

/-- The state after the events `evs`, from the empty runtime. -/
def run (rules : Rules) (evs : List Event) : State := runFrom rules init evs

/-- The invariant. (1) No obligation or grant is recorded beyond its counter, and no grant or name
carries a configuration the runtime has not numbered. (2) For every party, frozen or not, the sum of
its reservations is at most its balance. (3) Every obligation reserves at least the floor, a settlement's
loss is at most the reservation, and what it collected at most the loss. (4) Every unit paid in is
in the balance, withdrawn, collected by a settlement or collected by an emergency debit. (5) What
settlements collected from a party is the sum of what each of its obligations records; what emergency
debits and forfeits collected plus the debt equals what they named; a party with debt is frozen; and a
party with debt has nothing unreserved: its balance equals its reservations. (6) Every settled
obligation records its whole reservation as both the loss and the amount collected. (7) The work state
satisfies the work-cap module's invariant (`WorkCap.Inv`, six clauses): no work reservation beyond its
counter; each reservation's consumption at most its amount; each party's commitments within its budget;
each reservation's consumption equal to the units the work log records under it; each work-log entry
naming a recorded reservation of its own party; and each party's logged units equal to its
consumption. -/
def Inv (rules : Rules) (s : State) : Prop :=
  (∀ i, s.nextObl ≤ i → s.obls i = none) ∧
  (∀ g, s.nextGrant ≤ g → s.grants g = none) ∧
  (∀ g x, s.grants g = some x → x.config < s.nextConfig) ∧
  (∀ n p c, s.link n = some (p, c) → c < s.nextConfig) ∧
  (∀ p, reserved s p ≤ s.bal p) ∧
  (∀ i o, s.obls i = some o →
    rules.dmin ≤ o.amount ∧ o.status.loss ≤ o.amount ∧ o.status.collected ≤ o.status.loss) ∧
  (∀ p, s.bal p + s.withdrawn p + s.charged p + s.emergencyCharged p = s.deposited p) ∧
  ((∀ p, s.charged p = collectedSum s p) ∧
    (∀ p, s.emergencyCharged p + s.debt p = s.emergencyNamed p) ∧
    (∀ p, 0 < s.debt p → s.frozen p = true) ∧
    (∀ p, 0 < s.debt p → s.bal p = reserved s p) ∧
    (∀ i o l c, s.obls i = some o → o.status = .settled l c → l = o.amount ∧ c = o.amount) ∧
    WorkCap.Inv (workView s))

/-- Two states that differ at most in the registry's link for name `b` and the counter of
configurations. -/
def SameExceptLink (b : ℕ) (s s' : State) : Prop :=
  (∀ n, n ≠ b → s'.link n = s.link n) ∧ s'.usedCharge = s.usedCharge ∧ s'.clock = s.clock ∧
  s'.bal = s.bal ∧ s'.frozen = s.frozen ∧ s'.grants = s.grants ∧ s'.nextGrant = s.nextGrant ∧
  s'.obls = s.obls ∧ s'.nextObl = s.nextObl ∧ s'.log = s.log ∧
  s'.deposited = s.deposited ∧ s'.withdrawn = s.withdrawn ∧ s'.charged = s.charged ∧
  s'.emergencyCharged = s.emergencyCharged ∧ s'.emergencyNamed = s.emergencyNamed ∧
  s'.debt = s.debt ∧ s'.reports = s.reports ∧ s'.nextReport = s.nextReport ∧ s'.cleared = s.cleared ∧
  s'.budget = s.budget ∧ s'.wres = s.wres ∧ s'.nextWres = s.nextWres ∧ s'.workLog = s.workLog

end AfS.Core
