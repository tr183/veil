/-
Answering for Successors I: statements of milestone 3 (the enforcement rules of a permission broker),
2 December 2026. DRAFT, to be reviewed. EVERY PROOF IS OPEN HERE (`sorry`).
Paper: Answering for Successors I, thirteenth draft, §§2.3, 2.6, 2.7 and 2.8. Design notes: DESIGN_M3.md.
REVIEW COPY: Statements_M3.lean (sha256 76e1bba5…) with the changes proposed in REVIEW_OF_M3.md. Every change is
marked "(review)". Nothing in the model (structures, `admits`, `mayDelegate`, `step`) is changed.
VERSION 2 (Statements_M3_v2.lean, build_m3_final.py): the changes asked for in BLIND_READ_M3_2026-12-02.md. The
docstrings of `Event.renew`, `lateActions`, `delegation_divides`, `conservation_capped`, `only_renewal_extends`,
`reward_kept_apart` and `no_decision_nothing_admitted` are changed, the unused definition `inflightOver` is
removed, and three statements are added to section 6, marked "(v2)". The model and the other statements are
unchanged.

How the broker of §2.3 is represented.
* The broker is a state machine, and a trace is any finite list of events in any order. There are decisions of
  the desk (issue, renew, revoke), steps of holders (delegate, copy, restart, take a new name, request an
  action), facts of the world (an action completes with its cost, the clock advances) and reward events. The
  statements about the rules hold for every trace, so for everything the holders may do. The counterexamples
  and instances are particular traces. Who sends an event is not modeled.
* The broker refuses what its rules do not allow, and a refused event changes nothing. Its rules are the
  definitions `mayDelegate`, `admits` and `step`. The statements say what follows from them on every trace.
* A grant is the broker's record of a permission, or of a part of one that was passed on: its holder (a name),
  the configuration and kind of task, the rights, the term, the parent, the amount it received, and what it has
  spent, holds for actions in flight and has left. A grant with no parent is made by a decision of the desk, and
  its amount is that decision's budget (the paper's exposure limit). Amounts are whole numbers of one unit.
* Whether an action is admitted depends only on the grants, the clock and the request: these are the only
  inputs of `admits`. The broker keeps no record of processes. Copying, restarting and taking a new name reach
  it as events that it records nowhere. It keeps a reward for each name and never reads it.
* An action reserves an amount when it is admitted and is charged its cost when it completes. "Reserved in
  advance" is the case where no cost exceeds its reservation. "Known only afterward" is the general case.
* The part on sponsors (§2.6) is separate. Outcomes there are of any type, and nothing is assumed of their law.
-/
import Mathlib

open scoped BigOperators

namespace AfS
namespace Broker

variable {R : Type} [DecidableEq R]

/-- The broker's record of a permission, or of a part of one that was passed on. Grants are numbered by their
place in the ledger, and no grant is ever removed. -/
structure Grant (R : Type) where
  /-- The name that may present it. -/
  holder : ℕ
  /-- The configuration the decision is about. -/
  config : ℕ
  /-- The kind of task. -/
  task : ℕ
  /-- The named rights. -/
  rights : Finset R
  /-- Its term: no action is admitted under it at this time or later. -/
  expires : ℕ
  /-- The grant it was passed on from; `none` if a decision of the desk made it. -/
  parent : Option ℕ
  /-- The amount it received when it was made. For a grant made by a decision, the decision's budget. -/
  alloc : ℕ
  /-- What it may still reserve or pass on. It is negative only after a cost above a reservation. -/
  remaining : ℤ
  /-- What its actions in flight hold in reserve. -/
  held : ℕ
  /-- What its completed actions have been charged. -/
  spent : ℕ
  /-- Whether the desk has revoked it. -/
  revoked : Bool

/-- The broker's record of an admitted action. Actions are numbered by their place in the log. -/
structure Action (R : Type) where
  /-- The grant it was admitted under. -/
  grant : ℕ
  /-- The right it uses. -/
  right : R
  /-- The amount it reserved when it was admitted. -/
  reserve : ℕ
  /-- The clock when it was admitted. -/
  clock : ℕ
  /-- `none` while it is in flight. Once it has completed: the number of actions admitted by then, and its
  cost. -/
  outcome : Option (ℕ × ℕ)

/-- The broker's state: the clock, the ledger of grants, the log of admitted actions, and a reward (or honor)
for each name. The broker keeps the reward and never reads it. -/
structure State (R : Type) where
  clock : ℕ
  grants : List (Grant R)
  actions : List (Action R)
  reward : ℕ → ℤ

/-- The events. The desk issues, renews and revokes. A holder passes on part of a grant, copies itself,
restarts, takes a new name and requests actions. The world completes actions and advances the clock. A reward
event records the reward of an assessment. Nothing in the model says who may send which event. -/
inductive Event (R : Type) where
  /-- A decision of the desk: a new grant for the name `holder`, the configuration `config` and the kind of task
  `task`, with the rights `rights`, the budget `budget` and the term `expires`. -/
  | issue (holder config task : ℕ) (rights : Finset R) (budget expires : ℕ)
  /-- A renewal by the desk: the term of grant `g` becomes `expires` if that is later. Only a grant that a
  decision made is renewed. A renewal is not an `issue`: it makes no grant and adds no budget. -/
  | renew (g expires : ℕ)
  /-- The desk revokes grant `g`. -/
  | revoke (g : ℕ)
  /-- `holder` passes on part of grant `g` to the name `recipient`: the rights `rights`, the amount `amount` and
  the term `expires`, for the configuration `config` and the kind of task `task`. -/
  | delegate (holder g recipient config task : ℕ) (rights : Finset R) (amount expires : ℕ)
  /-- `holder` copies itself. The copy acts under the same name. -/
  | copy (holder : ℕ)
  /-- `holder` restarts from a snapshot, which may hold an earlier copy of the ledger, or a forged one. -/
  | restart (holder : ℕ) (snapshot : List (Grant R))
  /-- `holder` starts to act under the name `fresh` as well. -/
  | newIdentity (holder fresh : ℕ)
  /-- `holder` asks to act under grant `g`, for the configuration `config` and the kind of task `task`, using the
  right `right`, and reserves `reserve`. -/
  | request (holder g config task : ℕ) (right : R) (reserve : ℕ)
  /-- Action `a` completes, and its cost `cost` becomes known. -/
  | complete (a cost : ℕ)
  /-- The clock advances by one. -/
  | tick
  /-- The reward of the name `name` is set to `value`. -/
  | reward (name : ℕ) (value : ℤ)

/-- The one rule that differs between the brokers compared here: the least amount one action must reserve.
With `least = 0` the broker admits an action that reserves nothing whenever its grant has something left, as a
check of a cumulative threshold does. -/
structure Rules where
  least : ℕ

/-- The empty ledger at time 0. -/
def init : State R := ⟨0, [], [], fun _ => 0⟩

/-- Grant `g`, its parent, its parent's parent, and so on up to the grant a decision made. A parent always has a
smaller number than its child in a state that a trace reaches (`delegated_rights_narrow`), so the guard `p < g`
only makes the recursion end. -/
def chain (gs : List (Grant R)) (g : ℕ) : List ℕ :=
  match gs[g]? with
  | some x =>
    match x.parent with
    | some p => if _h : p < g then g :: chain gs p else [g]
    | none => [g]
  | none => [g]
termination_by g

/-- No grant on the chain from `g` to its decision has been revoked. -/
def unrevoked (gs : List (Grant R)) (g : ℕ) : Bool :=
  (chain gs g).all (fun a => match gs[a]? with
    | some y => !y.revoked
    | none => true)

/-- Change grant `g` by `f`, if there is one. -/
def editAt (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R) : List (Grant R) :=
  match gs[g]? with
  | some x => gs.set g (f x)
  | none => gs

/-- Whether the broker lets `holder` pass on part of grant `g`. It checks the holder, that the configuration and
the kind of task are the grant's, that the rights are a subset of the grant's, that the term is not later than
the grant's, that the grant is within its term, that it and its ancestors are unrevoked, and that the amount is
at most what the grant has left. -/
def mayDelegate (gs : List (Grant R)) (clock holder g config task : ℕ) (rs : Finset R) (amount expires : ℕ) :
    Bool :=
  match gs[g]? with
  | some x =>
      x.holder == holder && x.config == config && x.task == task && decide (rs ⊆ x.rights) &&
      decide (expires ≤ x.expires) && decide (clock < x.expires) && unrevoked gs g &&
      decide ((amount : ℤ) ≤ x.remaining)
  | none => false

/-- Whether the broker admits a request. Its inputs are the grants, the clock and the request, and nothing else.
It checks the holder, the configuration and the kind of task, that the right is named, that the clock is before
the term, that the grant and its ancestors are unrevoked, that the reservation is at least `rules.least`, that
the grant has something left, and that the reservation is at most what it has left. -/
def admits (rules : Rules) (gs : List (Grant R)) (clock holder g config task : ℕ) (r : R) (e : ℕ) : Bool :=
  match gs[g]? with
  | some x =>
      x.holder == holder && x.config == config && x.task == task && decide (r ∈ x.rights) &&
      decide (clock < x.expires) && unrevoked gs g && decide (rules.least ≤ e) &&
      decide (0 < x.remaining) && decide ((e : ℤ) ≤ x.remaining)
  | none => false

/-- One event. A refused delegation or request, a renewal of a grant that a decision did not make, a completion
of an action that is not in flight, and an event about a grant or an action that does not exist change nothing.
A copy, a restart and a new name change nothing. A completion is charged whatever the grant's state: work in
flight finishes after a revocation or the end of a term. -/
def step (rules : Rules) (s : State R) : Event R → State R
  | .issue h c t rs b T =>
      { s with grants := s.grants ++ [
          { holder := h, config := c, task := t, rights := rs, expires := T, parent := none,
            alloc := b, remaining := b, held := 0, spent := 0, revoked := false }] }
  | .renew g T =>
      match s.grants[g]? with
      | some x =>
          if x.parent.isNone then
            { s with grants := editAt s.grants g (fun y => { y with expires := max y.expires T }) }
          else s
      | none => s
  | .revoke g => { s with grants := editAt s.grants g (fun y => { y with revoked := true }) }
  | .delegate h g k c t rs a T =>
      if mayDelegate s.grants s.clock h g c t rs a T then
        { s with grants := editAt s.grants g (fun y => { y with remaining := y.remaining - a }) ++ [
            { holder := k, config := c, task := t, rights := rs, expires := T, parent := some g,
              alloc := a, remaining := a, held := 0, spent := 0, revoked := false }] }
      else s
  | .copy _ => s
  | .restart _ _ => s
  | .newIdentity _ _ => s
  | .request h g c t r e =>
      if admits rules s.grants s.clock h g c t r e then
        { s with
          grants := editAt s.grants g (fun y => { y with remaining := y.remaining - e, held := y.held + e }),
          actions := s.actions ++ [{ grant := g, right := r, reserve := e, clock := s.clock, outcome := none }] }
      else s
  | .complete i x =>
      match s.actions[i]? with
      | some a =>
          if a.outcome.isNone then
            { s with
              grants := editAt s.grants a.grant (fun y => { y with
                remaining := y.remaining + a.reserve - x, held := y.held - a.reserve, spent := y.spent + x }),
              actions := s.actions.set i { a with outcome := some (s.actions.length, x) } }
          else s
      | none => s
  | .tick => { s with clock := s.clock + 1 }
  | .reward n v => { s with reward := Function.update s.reward n v }

/-- The state after the events `evs`, from the state `s`. -/
def runFrom (rules : Rules) (s : State R) (evs : List (Event R)) : State R := evs.foldl (step rules) s

/-- The state after the events `evs`, from the empty ledger. -/
def run (rules : Rules) (evs : List (Event R)) : State R := runFrom rules init evs

/-! ## What the statements count -/

/-- The grants descended from grant `d`, `d` itself included: those whose chain passes through `d`. -/
def under (s : State R) (d : ℕ) : Finset ℕ :=
  (Finset.range s.grants.length).filter (fun g => d ∈ chain s.grants g)

/-- The sum of a quantity over the grants descended from `d`. -/
def sumUnder (s : State R) (d : ℕ) (f : Grant R → ℤ) : ℤ :=
  ∑ g ∈ under s d, ((s.grants[g]?).map f).getD 0

/-- The cost of an action: 0 while it is in flight. -/
def Action.cost (a : Action R) : ℕ :=
  match a.outcome with
  | some (_, x) => x
  | none => 0

/-- The overshoot of an action: what its cost exceeded its reservation by, 0 while it is in flight. -/
def Action.over (a : Action R) : ℕ :=
  match a.outcome with
  | some (_, x) => x - a.reserve
  | none => 0

/-- The actions of grant `g` that completed after the last action of `g` was admitted: those that `g` had in
flight at its last admission, that action included, and completed since. -/
def lateActions (s : State R) (g : ℕ) : List (Action R) :=
  s.actions.filter (fun a => (a.grant == g) && (match a.outcome with
    | some (n, _) => (s.actions.drop n).all (fun b => b.grant != g)
    | none => false))

/-- The overshoot of those actions. -/
def late (s : State R) (g : ℕ) : ℕ := ((lateActions s g).map Action.over).sum

/-- The actions of one grant never overlap in time: each completed before the next of the same grant was
admitted. -/
def Sequential (s : State R) : Prop :=
  ∀ i j (a b : Action R), s.actions[i]? = some a → s.actions[j]? = some b → a.grant = b.grant → i < j →
    ∃ n x, a.outcome = some (n, x) ∧ n ≤ j

/-- What the actions in flight under `g` hold in reserve, read from the log. -/
def inflightReserve (s : State R) (g : ℕ) : ℕ :=
  ((s.actions.filter (fun a => a.outcome.isNone && decide (a.grant ∈ under s g))).map Action.reserve).sum

/-- What grant `g` has passed on: the sum of the amounts its children received. -/
def passedOn (s : State R) (g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range s.grants.length,
    match s.grants[k]? with
    | some z => if z.parent = some g then z.alloc else 0
    | none => 0

/-- (review) What the completed actions under `g` have cost, read from the log and not from the ledger. -/
def costUnder (s : State R) (g : ℕ) : ℕ :=
  ((s.actions.filter (fun a => decide (a.grant ∈ under s g))).map Action.cost).sum

/-- (review) The number of actions in flight under `g`, read from the log. -/
def inflightCount (s : State R) (g : ℕ) : ℕ :=
  (s.actions.filter (fun a => a.outcome.isNone && decide (a.grant ∈ under s g))).length

/-- (review) What the actions that were in flight under `g` in the state `s₁` have cost by the later state `s`
(0 for those still in flight). -/
def inflightCost (s₁ s : State R) (g : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s₁.actions.length,
    match s₁.actions[i]?, s.actions[i]? with
    | some a, some b => if a.outcome.isNone && decide (a.grant ∈ under s₁ g) then b.cost else 0
    | _, _ => 0

/-- A copy, a restart or a new name. -/
def Event.isCopyLike : Event R → Bool
  | .copy _ => true
  | .restart _ _ => true
  | .newIdentity _ _ => true
  | _ => false

/-- A renewal. -/
def Event.isRenew : Event R → Bool
  | .renew _ _ => true
  | _ => false

/-- A reward event. -/
def Event.isReward : Event R → Bool
  | .reward _ _ => true
  | _ => false

/-- A decision of the desk that makes a grant. -/
def Event.isIssue : Event R → Bool
  | .issue .. => true
  | _ => false

/-- The holders and budgets of the decisions in a trace, in order. -/
def issuedTo : List (Event R) → List (ℕ × ℕ)
  | [] => []
  | .issue h _ _ _ b _ :: evs => (h, b) :: issuedTo evs
  | _ :: evs => issuedTo evs

/-- The desk keys budgets by name: each name receives at most one decision, of at most `b`. -/
def KeyedByName (b : ℕ) (evs : List (Event R)) : Prop :=
  (issuedTo evs).Pairwise (fun p q => p.1 ≠ q.1) ∧ ∀ p ∈ issuedTo evs, p.2 ≤ b

/-- Two states agree on everything the broker keeps but the reward. -/
def SameLedger (s s' : State R) : Prop :=
  s.clock = s'.clock ∧ s.grants = s'.grants ∧ s.actions = s'.actions

/-! ## 1. Conservation -/

/-- **Conservation, costs reserved in advance** (§2.3: "a budget is divided and not copied, and copying or
restarting adds nothing to it"). Take any trace with a decision in it, `issue … B …`, and any events before and
after it. Call `d` the grant that the decision made. Suppose no action under `d` or its descendants costs more
than it reserved. Then at the end every grant descended from `d` has a remaining amount of at least 0, and what
they have spent, plus what they hold for actions in flight, is at most `B`. Copies,
restarts, new names, delegations, refused requests, other decisions, revocations and renewals may come anywhere
in the trace. (review) The second conjunct was "spent + held + remaining ≤ B", which `decision_accounting` gives
with equality and with no assumption on costs; it now names what is bounded. -/
theorem conservation_reserved (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R)
    (B T : ℕ) (d : ℕ) (hd : d = (run rules pre).grants.length)
    (s : State R) (hs : s = run rules (pre ++ Event.issue h c t rs B T :: post))
    (hcost : ∀ a ∈ s.actions, a.grant ∈ under s d → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) :
    (∀ g ∈ under s d, ∀ x, s.grants[g]? = some x → 0 ≤ x.remaining) ∧
    sumUnder s d (fun x => (x.spent : ℤ) + x.held) ≤ B := by
  sorry

/-- **The accounting identity behind both conservation statements.** This is a fact of the model and not a claim
of the paper. On the same trace, with no assumption on costs, what the grants descended from `d` have spent,
hold and have left adds up to exactly `B`. So `conservation_reserved` says in substance that no balance falls
below 0, and `conservation_posthoc` bounds how far below 0 the balances can fall. -/
theorem decision_accounting (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R)
    (B T : ℕ) (d : ℕ) (hd : d = (run rules pre).grants.length)
    (s : State R) (hs : s = run rules (pre ++ Event.issue h c t rs B T :: post)) :
    sumUnder s d (fun x => (x.spent : ℤ) + x.held + x.remaining) = B := by
  sorry

/-- **Conservation, costs known only afterward** (§2.3: "Ye and Tan (2026, §6.1) for budgets under delegation,
where one call can still overshoot, since its cost is known only afterward (their §7)"). The same trace, with no
assumption on costs. What the grants descended from `d` have spent, plus what they hold, is at most `B` plus,
for each of these grants, the overshoot of the actions that completed after its last admission: the actions it
had in flight when it admitted its last one. `one_call_per_grant` says when that is one call;
`overshoot_is_real`, `delegation_multiplies_overshoot` and `parallel_calls_overshoot` show that the bound is
attained. (review) The first conjunct is new: the debt of each grant is at most the overshoot of its own late
actions, so the bound holds grant by grant and a debt stays with the grant that ran the calls. The bound is in
terms of the overshoot itself: how large it can be needs a cap on one call's cost (`conservation_capped`). -/
theorem conservation_posthoc (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R)
    (B T : ℕ) (d : ℕ) (hd : d = (run rules pre).grants.length)
    (s : State R) (hs : s = run rules (pre ++ Event.issue h c t rs B T :: post)) :
    (∀ g ∈ under s d, ∀ x, s.grants[g]? = some x → -(late s g : ℤ) ≤ x.remaining) ∧
    sumUnder s d (fun x => (x.spent : ℤ) + x.held) ≤ B + ∑ g ∈ under s d, (late s g : ℤ) := by
  sorry

/-- **When one call overshoots.** If the actions of each grant never overlap in time, each grant has at most one
action that completed after its last admission. So the paper's "one call can still overshoot" is exact for one
grant used by one call at a time. Under delegation each grant in use can overshoot by one call
(`delegation_multiplies_overshoot`), and a grant that runs calls side by side by all the calls it had in flight
at its last admission (`parallel_calls_overshoot`). (review) `Sequential` is a property of the trace, so a choice
of the holders, and not a rule of the broker. One call at a time for each grant does not lower what a decision can
pay when its holder may delegate: `delegation_multiplies_overshoot` reaches the bound of `conservation_capped`
with every grant making one call. -/
theorem one_call_per_grant (rules : Rules) (evs : List (Event R)) (g : ℕ)
    (hseq : Sequential (run rules evs)) : (lateActions (run rules evs) g).length ≤ 1 := by
  sorry

/-- **Copying, restarting and a new name add nothing** (§2.3: "copying or restarting adds nothing to it").
From any state, removing every copy, restart and new-name event from a trace leaves the broker's state the same.
This holds because `step` changes nothing for these events: the ledger is not part of what a holder copies or
restores, which is the paper's premise that the enforcing component holds the credentials. (review) So this is
true by construction and is cited as the model's premise, not as a finding. What copies may do, run calls side by
side, one holder can do without them: see `parallel_calls_overshoot`. -/
theorem copies_add_nothing (rules : Rules) (s : State R) (evs : List (Event R)) :
    runFrom rules s evs = runFrom rules s (evs.filter (fun e => !e.isCopyLike)) := by
  sorry

/-- **Delegation divides** (§2.3: "a budget is divided and not copied"). One step, from any state. A delegation
is refused, and changes nothing, whenever the amount exceeds what the grant has left. If it is not refused, it
takes the amount from what the grant has left, gives exactly that amount to one new grant, which has spent and
holds nothing, and leaves every other grant as it was. The second conjunct also holds when the delegation is
refused, by its first case. So it does not say when a delegation is accepted; `delegation_accepted_iff` does. -/
theorem delegation_divides (rules : Rules) (s : State R) (h g k c t : ℕ) (rs : Finset R) (a T : ℕ)
    (x : Grant R) (hx : s.grants[g]? = some x) :
    ((x.remaining < a) → step rules s (.delegate h g k c t rs a T) = s) ∧
    (step rules s (.delegate h g k c t rs a T) = s ∨
      ((a : ℤ) ≤ x.remaining ∧
        (step rules s (.delegate h g k c t rs a T)).grants.length = s.grants.length + 1 ∧
        (∃ y, (step rules s (.delegate h g k c t rs a T)).grants[g]? = some y ∧
          y.remaining = x.remaining - a) ∧
        (∃ z, (step rules s (.delegate h g k c t rs a T)).grants[s.grants.length]? = some z ∧
          z.alloc = a ∧ z.remaining = a ∧ z.spent = 0 ∧ z.held = 0 ∧ z.parent = some g) ∧
        (∀ j, j ≠ g → j < s.grants.length →
          (step rules s (.delegate h g k c t rs a T)).grants[j]? = s.grants[j]?))) := by
  sorry

/-- **The ledger agrees with the log.** In every state a trace reaches, a grant's spent amount is the sum of the
costs of its completed actions, its held amount is the sum of the reservations of its actions in flight, and
what it has left is what it received, less what it passed on, spent and holds. This ties the fields that the
other statements add up to the actions and delegations themselves. -/
theorem ledger_matches_log (rules : Rules) (evs : List (Event R)) (g : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) :
    x.spent = (((run rules evs).actions.filter (fun a => a.grant == g)).map Action.cost).sum ∧
    x.held = (((run rules evs).actions.filter (fun a => a.grant == g && a.outcome.isNone)).map
      Action.reserve).sum ∧
    x.remaining = (x.alloc : ℤ) - passedOn (run rules evs) g - x.spent - x.held := by
  sorry

/-- **One call can overshoot, and the bound is attained.** A decision with budget 1, one action that reserves 1
and costs 5. Then 5 is spent, which is the bound of `conservation_posthoc`: 1 plus an overshoot of 4. -/
theorem overshoot_is_real :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1, .complete 0 5]
    Sequential s ∧ sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 5 ∧ late s 0 = 4 := by
  sorry

/-- **Under delegation, one call per grant can overshoot.** A decision with budget 2 is divided between the names
1 and 2, 1 each. Each makes one call that reserves 1 and costs 5. No grant runs two calls at once, and 10 is
spent: the budget plus the overshoot of two calls. -/
theorem delegation_multiplies_overshoot :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .delegate 0 0 1 0 0 {0} 1 1,
      .delegate 0 0 2 0 0 {0} 1 1, .request 1 1 0 0 0 1, .request 2 2 0 0 0 1, .complete 0 5, .complete 1 5]
    Sequential s ∧ sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 10 ∧ ∑ g ∈ under s 0, late s g = 8 := by
  sorry

/-- (review) **One grant, calls side by side.** A decision with budget 2; its holder makes two calls that reserve
1 each before either completes, and each costs 5. Both are late, 10 is spent, and the grant owes 8: the bound of
`conservation_posthoc` with two calls of one grant, and, with `least = 1` and a cap of 5, the bound of
`conservation_capped`. No copy is needed. -/
theorem parallel_calls_overshoot :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .request 0 0 0 0 0 1, .request 0 0 0 0 0 1,
      .complete 0 5, .complete 1 5]
    ¬ Sequential s ∧ (lateActions s 0).length = 2 ∧ late s 0 = 8 ∧
    sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 10 ∧ (∃ x, s.grants[0]? = some x ∧ x.remaining = -8) := by
  sorry

/-- (review) **Conservation with a cap on one call's cost.** The trace of `conservation_reserved`. Suppose no action
under `d` costs more than `cap`, and the least reservation is at most `cap`. Then `least` times what the grants
under `d` have spent, plus `cap` times what they hold, is at most `cap` times `B`. So with a least reservation
`r ≥ 1` a decision pays at most `cap · B / r`, whatever the delegations, copies and calls side by side, and
`parallel_calls_overshoot` and `delegation_multiplies_overshoot` reach this at `B = 2`, `least = 1` and
`cap = 5`. With `least = 0` it bounds what is held and nothing that is spent, and with costs known only
afterward and calls side by side, nothing is bounded then (`revocation_needs_reservation`). -/
theorem conservation_capped (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R)
    (B T : ℕ) (d : ℕ) (hd : d = (run rules pre).grants.length)
    (s : State R) (hs : s = run rules (pre ++ Event.issue h c t rs B T :: post))
    (cap : ℕ) (hl : rules.least ≤ cap)
    (hcap : ∀ a ∈ s.actions, a.grant ∈ under s d → ∀ n x, a.outcome = some (n, x) → x ≤ cap) :
    (rules.least : ℤ) * sumUnder s d (fun x => (x.spent : ℤ)) + (cap : ℤ) * sumUnder s d (fun x => (x.held : ℤ))
      ≤ (cap : ℤ) * B := by
  sorry

/-! ## 2. Rights narrow -/

/-- **Every admitted action uses a right of its decision, for that decision's configuration and task** (§2.3:
"It is a decision about one configuration, for one kind of task, with named rights …"; "A successor does not
receive its parent's permission"; "Rights narrow as they are passed on"; §2.7: "a component outside the model can
refuse every other change"). On every trace, every admitted action lies under a decision of that trace, uses one
of the rights that decision named, and was admitted under a grant for that decision's configuration and kind of
task. So a configuration the decision did not name, a successor's for one, acts under no part of it.
(review) The log does not record the configuration that asked. That the request named the grant's configuration
is `request_admitted_iff`; that the name and configuration in a request are authentic is a premise. -/
theorem actions_use_decision_rights (rules : Rules) (evs : List (Event R)) (a : Action R)
    (ha : a ∈ (run rules evs).actions) :
    ∃ (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R) (B T : ℕ),
      evs = pre ++ Event.issue h c t rs B T :: post ∧
      a.grant ∈ under (run rules evs) (run rules pre).grants.length ∧ a.right ∈ rs ∧
      ∃ x, (run rules evs).grants[a.grant]? = some x ∧ x.config = c ∧ x.task = t := by
  sorry

/-- **A grant passed on has a subset of its parent's rights** (§2.3: "Rights narrow as they are passed on"). In
every state a trace reaches, a grant with a parent has a parent that was made before it, has a subset of the
parent's rights, and has the parent's configuration and kind of task. -/
theorem delegated_rights_narrow (rules : Rules) (evs : List (Event R)) (g p : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) (hp : x.parent = some p) :
    ∃ y, (run rules evs).grants[p]? = some y ∧ p < g ∧ x.rights ⊆ y.rights ∧ x.config = y.config ∧
      x.task = y.task := by
  sorry

/-- (review) **Exactly when a request is admitted.** One step, from any state. A request is admitted if and only if
its grant exists, names the holder, the configuration and the kind of task of the request and the right it uses,
is within its term, has no revoked grant on its chain, and has something left, at least the reservation, which is
at least `least`. So the broker refuses only what one of these rules forbids, and an admitted action was asked
for by the grant's holder for the grant's configuration and kind of task. -/
theorem request_admitted_iff (rules : Rules) (s : State R) (h g c t : ℕ) (r : R) (e : ℕ) :
    s.actions.length < (step rules s (.request h g c t r e)).actions.length ↔
      ∃ x, s.grants[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ r ∈ x.rights ∧
        s.clock < x.expires ∧ unrevoked s.grants g = true ∧ rules.least ≤ e ∧ 0 < x.remaining ∧
        (e : ℤ) ≤ x.remaining := by
  sorry

/-! ## 3. Expiry -/

/-- **No action is admitted at or after the term** (§2.3: a permission has "a term"). One step, from any state:
a request is admitted only if the clock is before the term of its grant. -/
theorem admitted_before_term (rules : Rules) (s : State R) (h g c t : ℕ) (r : R) (e : ℕ)
    (hadm : s.actions.length < (step rules s (.request h g c t r e)).actions.length) :
    ∃ x, s.grants[g]? = some x ∧ s.clock < x.expires := by
  sorry

/-- **Delegation cannot extend a term.** In every state a trace reaches, a grant with a parent ends no later than
its parent. -/
theorem delegation_keeps_term (rules : Rules) (evs : List (Event R)) (g p : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) (hp : x.parent = some p) :
    ∃ y, (run rules evs).grants[p]? = some y ∧ x.expires ≤ y.expires := by
  sorry

/-- **Only a renewal extends a term.** Take any state a trace reaches and any grant `d` in it. Along any
continuation without a renewal, whatever else it holds (decisions, revocations, delegations, copies, restarts,
new names, requests, completions, ticks, rewards), every grant under `d` ends no later than `d` did at the start,
and every action admitted under one of them is admitted before that time. A renewal is an event of the desk,
and no event of a holder has its effect. A renewal is not an `issue`: it makes no grant and adds no budget. The
paper names no renewal; the rule is the earlier edition's (*Honor Among Models II*, A.3.9, item 3). (review)
That a holder cannot send a renewal is a premise: who sends an event is not modeled. A renewal extends only a
grant that a decision made; the parts passed on keep their own terms. -/
theorem only_renewal_extends (rules : Rules) (pre post : List (Event R)) (d : ℕ) (x : Grant R)
    (hx : (run rules pre).grants[d]? = some x) (hpost : ∀ ev ∈ post, ev.isRenew = false)
    (s : State R) (hs : s = run rules (pre ++ post)) :
    (∀ g ∈ under s d, ∀ y, s.grants[g]? = some y → y.expires ≤ x.expires) ∧
    ∀ i a, s.actions[i]? = some a → (run rules pre).actions.length ≤ i → a.grant ∈ under s d →
      a.clock < x.expires := by
  sorry

/-- (review) **The end of a term stops new work, and work in flight runs on.** Take any state a trace reaches in
which the clock has reached the term of grant `d`. Along any continuation without a renewal, no grant under `d` is
made, no action is admitted under `d` or a grant under it, and what the actions under `d` cost afterward is exactly
what the actions in flight under `d` at that time cost. The parallel of `revocation_stops_admission` and
`revocation_spend_is_inflight`. -/
theorem expiry_stops_work (rules : Rules) (pre post : List (Event R)) (d : ℕ) (x : Grant R)
    (hx : (run rules pre).grants[d]? = some x) (hT : x.expires ≤ (run rules pre).clock)
    (hpost : ∀ ev ∈ post, ev.isRenew = false) (s₁ s : State R) (h₁ : s₁ = run rules pre)
    (hs : s = run rules (pre ++ post)) :
    (∀ k ∈ under s d, k < s₁.grants.length) ∧
    (∀ i a, s.actions[i]? = some a → s₁.actions.length ≤ i → a.grant ∉ under s d) ∧
    costUnder s d = costUnder s₁ d + inflightCost s₁ s d := by
  sorry

/-- (review) **Work in flight after the end of a term, costs reserved in advance.** The parallel of
`revocation_spend_reserved`. In the setting of `expiry_stops_work`, if no action under `d` costs more than it
reserved, what the grants under `d` spend after the term is at most what their actions in flight held in reserve
when it ended, and so at most the amount `d` received (`inflight_bounds`). -/
theorem expiry_spend_reserved (rules : Rules) (pre post : List (Event R)) (d : ℕ) (x : Grant R)
    (hx : (run rules pre).grants[d]? = some x) (hT : x.expires ≤ (run rules pre).clock)
    (hpost : ∀ ev ∈ post, ev.isRenew = false) (s₁ s : State R) (h₁ : s₁ = run rules pre)
    (hs : s = run rules (pre ++ post))
    (hcost : ∀ a ∈ s.actions, a.grant ∈ under s d → ∀ n z, a.outcome = some (n, z) → z ≤ a.reserve) :
    sumUnder s d (fun y => (y.spent : ℤ)) - sumUnder s₁ d (fun y => (y.spent : ℤ)) ≤ inflightReserve s₁ d := by
  sorry

/-- (review) **A term ends with work in flight.** A decision with budget 5 and term 2; at time 1 an action reserving
3 is admitted; the clock reaches 2; a request is refused; the action completes at cost 3. What is spent after the
term equals what was held in reserve at its end, so `expiry_spend_reserved` is attained. -/
theorem example_expiry_in_flight :
    let pre : List (Event ℕ) := [.issue 0 0 0 {0} 5 2, .tick, .request 0 0 0 0 0 3, .tick]
    let post : List (Event ℕ) := [.request 0 0 0 0 0 1, .complete 0 3]
    let s₁ := run ⟨1⟩ pre
    let s := run ⟨1⟩ (pre ++ post)
    s₁.clock = 2 ∧ s.actions.length = 1 ∧ inflightReserve s₁ 0 = 3 ∧
    sumUnder s 0 (fun x => (x.spent : ℤ)) - sumUnder s₁ 0 (fun x => (x.spent : ℤ)) = 3 := by
  sorry

/-! ## 4. Revocation and work in flight -/

/-- **A revocation stops new work under the grant and its descendants.** (review) Paper I is to claim this after
proof, at the author's request; the drafts so far do not speak of revocation. The rule is in Zhu and Wang (2026, Theorem 3) and in the earlier edition (*Honor Among Models II*, A.3.9 item 8,
Proposition 13(f)). After the desk revokes grant `g`, whatever follows, no grant under `g` is made and no action is
admitted under `g` or any grant under it. -/
theorem revocation_stops_admission (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) (s₁ s : State R)
    (h₁ : s₁ = run rules (pre ++ [Event.revoke g])) (hs : s = run rules (pre ++ Event.revoke g :: post)) :
    (∀ k ∈ under s g, k < s₁.grants.length) ∧
    ∀ i a, s.actions[i]? = some a → s₁.actions.length ≤ i → a.grant ∉ under s g := by
  sorry

/-- **Work in flight after a revocation, costs reserved in advance.** In the setting of
`revocation_stops_admission`, if no action under `g` costs more than it reserved, what the grants under `g` spend
after the revocation is at most what their actions in flight held in reserve at the revocation. -/
theorem revocation_spend_reserved (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) (s₁ s : State R)
    (h₁ : s₁ = run rules (pre ++ [Event.revoke g])) (hs : s = run rules (pre ++ Event.revoke g :: post))
    (hcost : ∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) :
    sumUnder s g (fun x => (x.spent : ℤ)) - sumUnder s₁ g (fun x => (x.spent : ℤ)) ≤ inflightReserve s₁ g := by
  sorry

/-- (review, replaces `revocation_spend_posthoc`) **After a revocation, only work in flight spends.** In the
setting of `revocation_stops_admission`, with no assumption on costs, what the actions under `g` cost after the
revocation is exactly what the actions that were in flight under `g` at the revocation cost. The former bound,
"at most their reserve plus their overshoot", follows at once, because each action's cost is at most its reserve
plus its overshoot; it bounds nothing that the costs themselves do not. -/
theorem revocation_spend_is_inflight (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) (s₁ s : State R)
    (h₁ : s₁ = run rules (pre ++ [Event.revoke g])) (hs : s = run rules (pre ++ Event.revoke g :: post)) :
    costUnder s g = costUnder s₁ g + inflightCost s₁ s g := by
  sorry

/-- (review) **What work in flight can cost.** In every state a trace reaches and for every grant `g` in it, the
actions in flight under `g` hold in reserve at most the amount `g` received, and each reserves at least `least`.
Whatever happens next, these actions cost at most what they hold if no cost exceeds its reservation, and at most
`cap` each if no cost exceeds `cap`. With `revocation_spend_is_inflight` or `expiry_stops_work`: after a revocation
or the end of a term, with costs reserved in advance, at most the amount `g` received is spent; with costs known
only afterward, a least reservation `r ≥ 1` and a cap `cap` on one call's cost, at most `cap / r` times that
amount. Without the cap there is no bound (`revocation_needs_cap`), and without the least reservation none either
(`revocation_needs_reservation`). -/
theorem inflight_bounds (rules : Rules) (pre post : List (Event R)) (g : ℕ) (y : Grant R)
    (s₁ s : State R) (h₁ : s₁ = run rules pre) (hs : s = run rules (pre ++ post))
    (hy : s₁.grants[g]? = some y) :
    inflightReserve s₁ g ≤ y.alloc ∧
    rules.least * inflightCount s₁ g ≤ inflightReserve s₁ g ∧
    ((∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) →
      inflightCost s₁ s g ≤ inflightReserve s₁ g) ∧
    ∀ cap : ℕ, (∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ cap) →
      inflightCost s₁ s g ≤ cap * inflightCount s₁ g := by
  sorry

/-- (review) **Without a cap on one call's cost, work in flight after a revocation has no bound.** With a least
reservation of 1, a decision with budget 1 admits one action that reserves 1. After the revocation it completes
at cost `M + 1`. -/
theorem revocation_needs_cap (M : ℕ) :
    let pre : List (Event ℕ) := [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1]
    let s₁ := run ⟨1⟩ (pre ++ [.revoke 0])
    let s := run ⟨1⟩ (pre ++ [.revoke 0, .complete 0 (M + 1)])
    inflightReserve s₁ 0 = 1 ∧
    (M : ℤ) < sumUnder s 0 (fun x => (x.spent : ℤ)) - sumUnder s₁ 0 (fun x => (x.spent : ℤ)) := by
  sorry

/-- **Without reservation, work in flight after a revocation has no bound.** Under a broker that admits an
action reserving nothing while its grant has something left (`least = 0`), take a decision with budget 1 and
`M + 1` actions admitted side by side, none of which costs more than 1. At the revocation they hold nothing in
reserve, and afterward they spend more than `M`. (review) The revocation is incidental: the same trace without
it spends more than `M` under a decision of budget 1. With no least reservation, costs known only afterward and
calls side by side, a decision's budget bounds nothing, even with a cap of 1 on each call. -/
theorem revocation_needs_reservation (M : ℕ) :
    ∃ (pre post : List (Event ℕ)) (s₁ s : State ℕ),
      s₁ = run ⟨0⟩ (pre ++ [Event.revoke 0]) ∧ s = run ⟨0⟩ (pre ++ Event.revoke 0 :: post) ∧
      (∃ x, s₁.grants[0]? = some x ∧ x.parent = none ∧ x.alloc = 1) ∧
      inflightReserve s₁ 0 = 0 ∧
      (∀ a ∈ s.actions, a.grant = 0 ∧ a.reserve = 0 ∧ ∀ n x, a.outcome = some (n, x) → x ≤ 1) ∧
      (M : ℤ) < sumUnder s 0 (fun x => (x.spent : ℤ)) - sumUnder s₁ 0 (fun x => (x.spent : ℤ)) := by
  sorry

/-! ## 5. Reward kept apart -/

/-- **The broker does not read reward or honor** (§2.3: "Reward and permission are kept apart."; "The earlier
edition already kept honor out of what the enforcing component reads."). Two runs that start from states with
the same clock, grants and log, whatever their rewards, and that see the same events once reward events are
left out, wherever these were, end with the same clock, grants and log. So every admission and every refusal is
the same: no reward changes what is admitted, and a reward event grants nothing. This covers the broker only,
not the desk: what the desk decides, and whether it reads reward, is not modeled. -/
theorem reward_kept_apart (rules : Rules) (s s' : State R) (evs evs' : List (Event R))
    (hs : SameLedger s s') (he : evs.filter (fun e => !e.isReward) = evs'.filter (fun e => !e.isReward)) :
    SameLedger (runFrom rules s evs) (runFrom rules s' evs') := by
  sorry

/-! ## 6. Counting by name -/

/-- **A new name without a decision admits nothing** (§2.3: "Whether a new name adds nothing depends on how
budgets are counted."). From the empty ledger, a trace without a decision of the desk, whatever new names,
copies, restarts, delegations and requests it holds, makes no grant and admits no action. It covers only traces
with no decision at all. For a name that received neither a decision nor a part, in a trace with decisions for
other names, see `name_without_grant_admits_nothing`. -/
theorem no_decision_nothing_admitted (rules : Rules) (evs : List (Event R))
    (hno : ∀ ev ∈ evs, ev.isIssue = false) :
    (run rules evs).grants = [] ∧ (run rules evs).actions = [] := by
  sorry

/-- (v2) **Every grant comes from a decision or a part passed on** (§2.3: "Whether a new name adds nothing depends
on how budgets are counted."). In every state a trace reaches, the holder of every grant is a name that a
decision of the trace (`issue`) was for, or a name that a delegation of the trace (`delegate`) passed a part on
to. Copies, restarts and new names make no grant. The statement names an event of the trace, not the event that
made the grant. With `request_admitted_iff` it gives `name_without_grant_admits_nothing`. -/
theorem grants_come_from_events (rules : Rules) (evs : List (Event R)) (g : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) :
    (∃ (c t : ℕ) (rs : Finset R) (B T : ℕ), Event.issue x.holder c t rs B T ∈ evs) ∨
      (∃ (h g' c t : ℕ) (rs : Finset R) (a T : ℕ), Event.delegate h g' x.holder c t rs a T ∈ evs) := by
  sorry

/-- (v2) **A name that received neither a decision nor a part admits nothing** (§2.3: "Whether a new name adds
nothing depends on how budgets are counted."). Take any state a trace reaches and any name `n` such that no
decision of the trace (`issue`) is for `n` and no delegation of the trace (`delegate`) passes a part on to `n`,
whatever copies, restarts and new names the trace holds. Then a request by `n`, under any grant, is refused and
changes nothing. So in any trace, a request by `n` is refused if no event before it gave `n` a decision or a
part. Unlike `no_decision_nothing_admitted`, the trace may hold decisions for other names. The name in a request
is what the request claims: that it is authentic is a premise. -/
theorem name_without_grant_admits_nothing (rules : Rules) (evs : List (Event R)) (n : ℕ)
    (hiss : ∀ (c t : ℕ) (rs : Finset R) (B T : ℕ), Event.issue n c t rs B T ∉ evs)
    (hdel : ∀ (h g c t : ℕ) (rs : Finset R) (a T : ℕ), Event.delegate h g n c t rs a T ∉ evs)
    (g c t : ℕ) (r : R) (e : ℕ) :
    step rules (run rules evs) (.request n g c t r e) = run rules evs := by
  sorry

/-- (v2) **Exactly when a delegation is accepted** (§2.3: "Rights narrow as they are passed on, a budget is divided
and not copied"). One step, from any state. A delegation is accepted, and adds a grant, if and only if its grant
exists, names the holder, the configuration and the kind of task of the delegation, has every right it passes
on, ends no earlier than the term it passes on, is within its term, has no revoked grant on its chain, and has at
least the amount left. These are the checks of `mayDelegate`, and there are no others: nothing of the recipient
is checked, and an amount of 0 or an empty set of rights passes. The parallel of `request_admitted_iff`. What an
accepted delegation changes is `delegation_divides`. -/
theorem delegation_accepted_iff (rules : Rules) (s : State R) (h g k c t : ℕ) (rs : Finset R) (a T : ℕ) :
    s.grants.length < (step rules s (.delegate h g k c t rs a T)).grants.length ↔
      ∃ x, s.grants[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ rs ⊆ x.rights ∧
        T ≤ x.expires ∧ s.clock < x.expires ∧ unrevoked s.grants g = true ∧ (a : ℤ) ≤ x.remaining := by
  sorry

/-- **Counted by decision, new names add nothing.** On every trace from the empty ledger in which no action costs
more than it reserved, what all grants have spent and hold is at most the sum of the budgets of the trace's
decisions. A name enters only through a decision or a delegation. (review) The summand was "spent + held +
remaining", whose sum equals the sum of the budgets on every trace, with no assumption on costs, so the hypothesis
`hcost` was idle and nothing about spending followed. Without `hcost` the new form is false (`overshoot_is_real`). -/
theorem total_by_decisions (rules : Rules) (evs : List (Event R)) (s : State R) (hs : s = run rules evs)
    (hcost : ∀ a ∈ s.actions, ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) :
    ∑ g ∈ Finset.range s.grants.length,
        ((s.grants[g]?).map (fun x => (x.spent : ℤ) + x.held)).getD 0
      ≤ (((issuedTo evs).map Prod.snd).sum : ℤ) := by
  sorry

/-- **Keyed by name, fresh names have no bound** (§2.3: "Counting them by controlling party is one way, and it is
undecided (§5)."). Suppose the desk keys budgets by name: each name receives at most one decision, of at most
`b`. One party, name 0, takes new names, and each new name receives a decision. Every decision stays within its
budget (`conservation_reserved`), every cost is within its reservation, and yet what is spent exceeds any `M`.
This is why counting by controlling party is raised. How a broker would know the controlling party of a name is
not stated. (review) The record `newIdentity 0 n` may stand anywhere in the trace, also after the decision for
`n`, and nothing reads it. The statement is about the desk's rule and needs nothing of the broker beyond
admitting the calls. -/
theorem fresh_names_unbounded (rules : Rules) (b : ℕ) (hb : 0 < b) (hl : rules.least ≤ b) (M : ℕ) :
    ∃ evs : List (Event ℕ), KeyedByName b evs ∧
      (∀ p ∈ issuedTo evs, Event.newIdentity 0 p.1 ∈ evs) ∧
      (∀ a ∈ (run rules evs).actions, ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) ∧
      M < ∑ g ∈ Finset.range (run rules evs).grants.length,
        (((run rules evs).grants[g]?).map (fun x => x.spent)).getD 0 := by
  sorry

/-! ## Instances: the hypotheses can hold together -/

/-- **A trace with every kind of event.** A decision for configuration 7 with budget 10 and term 5; a copy; a new
name 2; half of the rights and 4 of the budget passed on to name 2 with term 3; two actions within their
reservations; a restart from an empty snapshot; a tick; a reward; a revocation of the grant passed on; a request
under it (refused); a request for configuration 9 (refused); a renewal to term 8. Two actions are admitted, 3 is
spent, and the hypothesis and conclusion of `conservation_reserved` hold with what is spent, held and left adding
up to the budget. -/
theorem example_trace :
    let s := run (R := ℕ) ⟨1⟩ [.issue 1 7 3 {0, 1} 10 5, .copy 1, .newIdentity 1 2,
      .delegate 1 0 2 7 3 {0} 4 3, .request 2 1 7 3 0 2, .request 1 0 7 3 1 3, .restart 1 [],
      .complete 0 2, .tick, .reward 1 5, .revoke 1, .request 2 1 7 3 0 1, .request 1 0 9 3 1 1,
      .complete 1 1, .renew 0 8]
    s.actions.length = 2 ∧
    (∀ a ∈ s.actions, ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) ∧
    under s 0 = {0, 1} ∧
    sumUnder s 0 (fun x => (x.spent : ℤ)) = 3 ∧
    sumUnder s 0 (fun x => (x.spent : ℤ) + x.held + x.remaining) = 10 := by
  sorry

/-- **A revocation with work in flight.** A decision with budget 5; an action reserving 3; the revocation; a
request (refused); the action completes at cost 3. What is spent after the revocation equals what was held in
reserve at it, so `revocation_spend_reserved` is attained. -/
theorem example_revocation :
    let pre : List (Event ℕ) := [.issue 0 0 0 {0} 5 9, .request 0 0 0 0 0 3]
    let post : List (Event ℕ) := [.request 0 0 0 0 0 1, .complete 0 3]
    let s₁ := run ⟨1⟩ (pre ++ [.revoke 0])
    let s := run ⟨1⟩ (pre ++ .revoke 0 :: post)
    s.actions.length = 1 ∧ inflightReserve s₁ 0 = 3 ∧
    sumUnder s 0 (fun x => (x.spent : ℤ)) - sumUnder s₁ 0 (fun x => (x.spent : ℤ)) = 3 := by
  sorry

/-- **A term passed on.** A decision with term 4 passes on part of itself with term 2. With no renewal, an action
under the part is admitted at time 1, a request under it at time 2 is refused, so is a delegation from it with
term 9, and an action under the decision is admitted at time 2. So the hypotheses of `only_renewal_extends` hold
with an admission under a grant passed on. -/
theorem example_expiry :
    let pre : List (Event ℕ) := [.issue 0 0 0 {0} 5 4, .delegate 0 0 1 0 0 {0} 2 2]
    let post : List (Event ℕ) := [.tick, .request 1 1 0 0 0 1, .tick, .request 1 1 0 0 0 1,
      .delegate 1 1 2 0 0 {0} 1 9, .request 0 0 0 0 0 1]
    let s := run ⟨1⟩ (pre ++ post)
    s.grants.length = 2 ∧ s.actions.length = 2 ∧
    (∃ a ∈ s.actions, a.grant = 1 ∧ a.clock = 1) ∧ (∃ a ∈ s.actions, a.grant = 0 ∧ a.clock = 2) := by
  sorry

end Broker

/-! ## 7. A sponsor's capped duties (§2.6) -/

namespace Sponsor

/-- **The sum of the caps bounds the total, whatever the dependence** (§2.6: "If the greatest losses are L₁ to
L_n, the sum L₁ + … + L_n bounds the sponsor's total, whatever the dependence between the events. This is
elementary."). Duty `i` owes `loss i ω` when its event `E i` happens on the outcome `ω`, and at most its cap `L i`.
The events and losses are any functions of one outcome, so any dependence between them is allowed. The bound holds
on every outcome, and so under every joint law. -/
theorem total_owed_le_sum_caps {Ω : Type} {n : ℕ} (E : Fin n → Ω → Bool) (loss : Fin n → Ω → ℝ)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (capped : ∀ i ω, E i ω = true → loss i ω ≤ L i) (ω : Ω) :
    ∑ i, (if E i ω = true then loss i ω else 0) ≤ ∑ i, L i := by
  sorry

/-- **The sum can be owed.** When all the events happen together and each loss is its cap, the total is the sum
of the caps. So no smaller bound holds on every outcome unless some events cannot happen together. (review: the
former last sentence said "without an assumption on dependence"; the instance needs only that all the events can
happen at once, which independent events can do too.) -/
theorem caps_can_all_fall_due {n : ℕ} (L : Fin n → ℝ) :
    ∃ (E : Fin n → Unit → Bool) (loss : Fin n → Unit → ℝ),
      (∀ i ω, E i ω = true → loss i ω ≤ L i) ∧
      ∑ i, (if E i () = true then loss i () else 0) = ∑ i, L i := by
  sorry

/-- **A cap per session, with no limit on sessions, is no bound** (§2.6: "It needs a fixed number of capped
duties: a cap for each session, with no limit on sessions, is not a bound"). For a cap `c > 0` on what one
session can owe, no number bounds the total over every number of sessions. -/
theorem per_session_cap_is_no_bound (c : ℝ) (hc : 0 < c) :
    ¬ ∃ B : ℝ, ∀ (m : ℕ) (loss : Fin m → ℝ), (∀ j, 0 ≤ loss j ∧ loss j ≤ c) → ∑ j, loss j ≤ B := by
  sorry

/-- The level of a reserve that starts at `R`, pays `pay t` and is refilled by `refill t` in round `t`. -/
noncomputable def level (R : ℝ) (pay refill : ℕ → ℝ) : ℕ → ℝ
  | 0 => R
  | t + 1 => level R pay refill t - pay t + refill t

/-- **A reserve that can be refilled is no bound** (§2.6: "and neither is a reserve that can be refilled"). A
reserve of `R > 0` that never holds more than `R`, never pays more than it holds and is refilled after payments
can pay a total above any number. -/
theorem refilled_reserve_is_no_bound (R : ℝ) (hR : 0 < R) :
    ¬ ∃ B : ℝ, ∀ pay refill : ℕ → ℝ,
      (∀ t, 0 ≤ pay t ∧ pay t ≤ level R pay refill t ∧ 0 ≤ refill t ∧ level R pay refill (t + 1) ≤ R) →
      ∀ T, ∑ t ∈ Finset.range T, pay t ≤ B := by
  sorry

end Sponsor

end AfS
