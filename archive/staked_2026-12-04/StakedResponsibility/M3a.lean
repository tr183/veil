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

/-! PROOFS, part A (Proofs_M3a_v2.lean), 2 December 2026. The header above, the imports and every definition are
those of Statements_M3_v2.lean (sha256 26605b65…), word for word, and so is the statement of each theorem proved
here. This file proves sections 1, 2, 5 and 6, with the three statements that version 2 adds to section 6, and
the instance `example_trace`. Sections 3, 4 and 7 and the other instances are proved in Proofs_M3b_v2.lean and
are left out here. "EVERY PROOF IS OPEN HERE" in the header describes
the statements file; no proof here is open. The helper lemmas come first; the one that carries the rest is
`good_run`, an invariant of every state a trace reaches (`Good`). Version 2 adds the lemmas under "Who a grant
names", for its new statements. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

/-! ## Helper lemmas of part A -/

theorem lt_of_get_some {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : i < l.length := by
  by_contra hc
  have : l[i]? = none := List.getElem?_eq_none_iff.2 (by omega)
  rw [this] at h
  exact absurd h (by simp)

theorem get_some_of_lt {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : ∃ a, l[i]? = some a :=
  ⟨l[i], List.getElem?_eq_getElem h⟩

theorem get_append_single {α : Type} {l : List α} {z x : α} {k : ℕ} (h : (l ++ [z])[k]? = some x)
    (hk : ¬ k < l.length) : k = l.length ∧ x = z := by
  have hlt := lt_of_get_some h
  simp only [List.length_append, List.length_singleton] at hlt
  have hk' : k = l.length := by omega
  subst hk'
  simp at h
  exact ⟨rfl, h.symm⟩

theorem runFrom_cons' (rules : Rules) (s : State R) (e : Event R) (evs : List (Event R)) :
    runFrom rules s (e :: evs) = runFrom rules (step rules s e) evs := rfl

theorem runFrom_append' (rules : Rules) (s : State R) (l₁ l₂ : List (Event R)) :
    runFrom rules s (l₁ ++ l₂) = runFrom rules (runFrom rules s l₁) l₂ := by
  simp [runFrom, List.foldl_append]

theorem run_snoc (rules : Rules) (evs : List (Event R)) (e : Event R) :
    run rules (evs ++ [e]) = step rules (run rules evs) e := by
  simp [run, runFrom, List.foldl_append]

theorem editAt_length (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R) :
    (editAt gs g f).length = gs.length := by
  unfold editAt; split <;> simp

theorem editAt_get (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R) (j : ℕ) :
    (editAt gs g f)[j]? = if j = g then (gs[j]?).map f else gs[j]? := by
  unfold editAt
  split
  · next x hx =>
    have hg : g < gs.length := lt_of_get_some hx
    by_cases hj : j = g
    · subst hj
      have hx' : gs[j] = x := by simpa [List.getElem?_eq_getElem hg] using hx
      simp [List.getElem?_set, hg, hx']
    · simp [List.getElem?_set, hj, Ne.symm hj]
  · next hx =>
    by_cases hj : j = g
    · subst hj; simp [hx]
    · simp [hj]

theorem chain_parent {gs : List (Grant R)} {g p : ℕ} {x : Grant R} (hx : gs[g]? = some x)
    (hp : x.parent = some p) (hlt : p < g) : chain gs g = g :: chain gs p := by
  rw [chain]; simp [hx, hp, hlt]

theorem chain_root {gs : List (Grant R)} {g : ℕ} {x : Grant R} (hx : gs[g]? = some x)
    (hp : x.parent = none) : chain gs g = [g] := by
  rw [chain]; simp [hx, hp]

theorem chain_none {gs : List (Grant R)} {g : ℕ} (hx : gs[g]? = none) : chain gs g = [g] := by
  rw [chain]; simp [hx]

theorem mem_chain_le (gs : List (Grant R)) : ∀ (g a : ℕ), a ∈ chain gs g → a ≤ g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a ha
    rcases hg : gs[g]? with _ | x
    · rw [chain_none hg] at ha; simp at ha; omega
    · rcases hp : x.parent with _ | p
      · rw [chain_root hg hp] at ha; simp at ha; omega
      · by_cases hlt : p < g
        · rw [chain_parent hg hp hlt] at ha
          rcases List.mem_cons.1 ha with h | h
          · omega
          · have := ih p hlt a h; omega
        · rw [chain] at ha
          simp [hg, hp, hlt] at ha; omega

theorem self_mem_chain (gs : List (Grant R)) (g : ℕ) : g ∈ chain gs g := by
  rcases hg : gs[g]? with _ | x
  · rw [chain_none hg]; simp
  · rcases hp : x.parent with _ | p
    · rw [chain_root hg hp]; simp
    · by_cases hlt : p < g
      · rw [chain_parent hg hp hlt]; simp
      · rw [chain]; simp [hg, hp, hlt]

theorem sum_filter_map {α : Type} (p : α → Bool) (f : α → ℕ) (l : List α) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.filter_cons]
    by_cases hc : p c <;> simp [hc, ih]

theorem sum_map_set {α : Type} (h : α → ℕ) : ∀ (l : List α) (i : ℕ) (a b : α), l[i]? = some a →
    ((l.set i b).map h).sum + h a = (l.map h).sum + h b
  | [], i, a, b, hl => by simp at hl
  | c :: l, 0, a, b, hl => by
    simp at hl; subst hl
    show (List.map h (b :: l)).sum + h c = (List.map h (c :: l)).sum + h b
    simp only [List.map_cons, List.sum_cons]; omega
  | c :: l, i + 1, a, b, hl => by
    simp at hl
    have := sum_map_set h l i a b hl
    show (List.map h (c :: l.set i b)).sum + h a = (List.map h (c :: l)).sum + h b
    simp only [List.map_cons, List.sum_cons]; omega

theorem map_set_same {α β : Type} (f : α → β) : ∀ (l : List α) (i : ℕ) (a b : α), l[i]? = some a →
    f b = f a → (l.set i b).map f = l.map f
  | [], i, a, b, _, _ => by simp
  | c :: l, 0, a, b, hl, hf => by simp at hl; subst hl; simp [hf]
  | c :: l, i + 1, a, b, hl, hf => by
    simp at hl
    simp [List.set, map_set_same f l i a b hl hf]

theorem mem_set_cases {α : Type} : ∀ (l : List α) (i : ℕ) (b c : α), c ∈ l.set i b → c ∈ l ∨ c = b
  | [], i, b, c, h => by simp at h
  | d :: l, 0, b, c, h => by
    simp at h; rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | d :: l, i + 1, b, c, h => by
    simp [List.set] at h
    rcases h with h | h
    · exact Or.inl (by simp [h])
    · rcases mem_set_cases l i b c h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'

/-! ### The invariant of every reachable state -/

/-- One summand of `pOn`: what grant `k` received if its parent is `g`. -/
def pT (gs : List (Grant R)) (g k : ℕ) : ℕ :=
  match gs[k]? with
  | some z => if z.parent = some g then z.alloc else 0
  | none => 0

/-- `passedOn`, read from the list of grants. -/
def pOn (gs : List (Grant R)) (g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range gs.length, pT gs g k

theorem passedOn_eq (s : State R) (g : ℕ) : passedOn s g = pOn s.grants g := rfl

/-- Whether an action is one of the late actions of `g`, read from a log. -/
def LP (acts : List (Action R)) (g : ℕ) (a : Action R) : Bool :=
  (a.grant == g) && (match a.outcome with
    | some (n, _) => (acts.drop n).all (fun b => b.grant != g)
    | none => false)

/-- `late`, read from a log. -/
def lateL (acts : List (Action R)) (g : ℕ) : ℕ :=
  (acts.map (fun a => if LP acts g a = true then a.over else 0)).sum

theorem late_eq (s : State R) (g : ℕ) : late s g = lateL s.actions g := by
  unfold late lateActions lateL
  rw [sum_filter_map]
  rfl

/-- What the completed actions of `g` have cost, read from a log (the form of `ledger_matches_log`). -/
def spentL (acts : List (Action R)) (g : ℕ) : ℕ :=
  ((acts.filter (fun a => a.grant == g)).map Action.cost).sum

/-- What the actions of `g` in flight hold, read from a log (the form of `ledger_matches_log`). -/
def heldL (acts : List (Action R)) (g : ℕ) : ℕ :=
  ((acts.filter (fun a => a.grant == g && a.outcome.isNone)).map Action.reserve).sum

/-- Every action names a grant of the ledger, reserves at least `least`, completed when the log was no longer
than it is now, and uses a right of its grant. -/
def CompA (rules : Rules) (gs : List (Grant R)) (acts : List (Action R)) : Prop :=
  ∀ a ∈ acts, a.grant < gs.length ∧ rules.least ≤ a.reserve ∧
    (∀ n x, a.outcome = some (n, x) → n ≤ acts.length) ∧ ∃ y, gs[a.grant]? = some y ∧ a.right ∈ y.rights

/-- A parent has a smaller number, the rights of its child and more, and the same configuration and kind of task. -/
def CompB (gs : List (Grant R)) : Prop :=
  ∀ (k : ℕ) (x : Grant R), gs[k]? = some x → ∀ p, x.parent = some p →
    ∃ y, gs[p]? = some y ∧ p < k ∧ x.rights ⊆ y.rights ∧ x.config = y.config ∧ x.task = y.task

/-- The ledger agrees with the log, and no grant owes more than the overshoot of its late actions. -/
def CompL (gs : List (Grant R)) (acts : List (Action R)) : Prop :=
  ∀ (k : ℕ) (x : Grant R), gs[k]? = some x →
    x.spent = spentL acts k ∧ x.held = heldL acts k ∧
    x.remaining = (x.alloc : ℤ) - pOn gs k - x.spent - x.held ∧ -(lateL acts k : ℤ) ≤ x.remaining

/-- The invariant of every state a trace reaches (`good_run`). -/
def Good (rules : Rules) (gs : List (Grant R)) (acts : List (Action R)) : Prop :=
  CompA rules gs acts ∧ CompB gs ∧ CompL gs acts

/-- The fields of a grant that no event changes. -/
def Frozen (x y : Grant R) : Prop :=
  y.holder = x.holder ∧ y.config = x.config ∧ y.task = x.task ∧ y.rights = x.rights ∧
    y.parent = x.parent ∧ y.alloc = x.alloc

/-- The second ledger keeps every grant of the first at its place, with the fields that no event changes. -/
def Grows (gs gs' : List (Grant R)) : Prop :=
  gs.length ≤ gs'.length ∧ ∀ (k : ℕ) (x : Grant R), gs[k]? = some x → ∃ y, gs'[k]? = some y ∧ Frozen x y

theorem grows_refl (gs : List (Grant R)) : Grows gs gs :=
  ⟨le_rfl, fun _ x hx => ⟨x, hx, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem grows_trans {a b c : List (Grant R)} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  refine ⟨h1.1.trans h2.1, fun k x hx => ?_⟩
  obtain ⟨y, hy, a1, a2, a3, a4, a5, a6⟩ := h1.2 k x hx
  obtain ⟨z, hz, b1, b2, b3, b4, b5, b6⟩ := h2.2 k y hy
  exact ⟨z, hz, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

theorem grows_append (gs l : List (Grant R)) : Grows gs (gs ++ l) := by
  refine ⟨by simp, fun k x hx => ⟨x, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [List.getElem?_append_left (lt_of_get_some hx)]; exact hx

theorem grows_editAt (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R) (hf : ∀ y, Frozen y (f y)) :
    Grows gs (editAt gs g f) := by
  refine ⟨by rw [editAt_length], fun k x hx => ?_⟩
  rw [editAt_get]
  by_cases hk : k = g
  · subst hk; exact ⟨f x, by simp [hx], hf x⟩
  · exact ⟨x, by simp [hk, hx], rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_grows (rules : Rules) (s : State R) (e : Event R) :
    Grows s.grants (step rules s e).grants := by
  cases e with
  | issue h c t rs b T => exact grows_append _ _
  | renew g T =>
    simp only [step]
    split
    · split
      · exact grows_editAt _ _ _ (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact grows_refl _
    · exact grows_refl _
  | revoke g => exact grows_editAt _ _ _ (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | delegate h g k c t rs a T =>
    simp only [step]
    split
    · refine grows_trans ?_ (grows_append _ _)
      exact grows_editAt _ _ _ (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact grows_refl _
  | copy _ => exact grows_refl _
  | restart _ _ => exact grows_refl _
  | newIdentity _ _ => exact grows_refl _
  | request h g c t r e =>
    simp only [step]
    split
    · exact grows_editAt _ _ _ (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact grows_refl _
  | complete i x =>
    simp only [step]
    split
    · split
      · exact grows_editAt _ _ _ (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact grows_refl _
    · exact grows_refl _
  | tick => exact grows_refl _
  | reward n v => exact grows_refl _

theorem runFrom_grows (rules : Rules) (s : State R) (evs : List (Event R)) :
    Grows s.grants (runFrom rules s evs).grants := by
  induction evs generalizing s with
  | nil => exact grows_refl _
  | cons e evs ih => exact grows_trans (step_grows rules s e) (ih _)

theorem admits_iff (rules : Rules) (gs : List (Grant R)) (clock h g c t : ℕ) (r : R) (e : ℕ) :
    admits rules gs clock h g c t r e = true ↔
      ∃ x, gs[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ r ∈ x.rights ∧
        clock < x.expires ∧ unrevoked gs g = true ∧ rules.least ≤ e ∧ 0 < x.remaining ∧
        (e : ℤ) ≤ x.remaining := by
  unfold admits
  rcases hg : gs[g]? with _ | x
  · simp
  · simp [and_assoc]

theorem mayDelegate_iff (gs : List (Grant R)) (clock h g c t : ℕ) (rs : Finset R) (a T : ℕ) :
    mayDelegate gs clock h g c t rs a T = true ↔
      ∃ x, gs[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ rs ⊆ x.rights ∧
        T ≤ x.expires ∧ clock < x.expires ∧ unrevoked gs g = true ∧ (a : ℤ) ≤ x.remaining := by
  unfold mayDelegate
  rcases hg : gs[g]? with _ | x
  · simp
  · simp [and_assoc]

theorem compA_grows {rules : Rules} {gs gs' : List (Grant R)} {acts : List (Action R)}
    (hA : CompA rules gs acts) (hg : Grows gs gs') : CompA rules gs' acts := by
  intro a ha
  obtain ⟨h1, h2, h3, y, hy, hr⟩ := hA a ha
  obtain ⟨y', hy', -, -, -, f4, -, -⟩ := hg.2 _ y hy
  exact ⟨lt_of_lt_of_le h1 hg.1, h2, h3, y', hy', by rw [f4]; exact hr⟩

theorem compB_grows {gs gs' : List (Grant R)} (hB : CompB gs) (hg : Grows gs gs')
    (hnew : ∀ k x, gs'[k]? = some x → gs.length ≤ k → ∀ p, x.parent = some p →
      ∃ y, gs'[p]? = some y ∧ p < k ∧ x.rights ⊆ y.rights ∧ x.config = y.config ∧ x.task = y.task) :
    CompB gs' := by
  intro k x hx p hp
  by_cases hk : k < gs.length
  · obtain ⟨x0, hx0⟩ := get_some_of_lt hk
    obtain ⟨x1, hx1, f1a, f1b, f1c, f1d, f1e, f1f⟩ := hg.2 k x0 hx0
    have hxx : x1 = x := by rw [hx] at hx1; exact (Option.some.inj hx1).symm
    subst hxx
    obtain ⟨y, hy, hlt, hr, hc, ht⟩ := hB k x0 hx0 p (by rw [← f1e]; exact hp)
    obtain ⟨y', hy', f2a, f2b, f2c, f2d, f2e, f2f⟩ := hg.2 p y hy
    exact ⟨y', hy', hlt, by rw [f1d, f2d]; exact hr, by rw [f1b, f2b]; exact hc, by rw [f1c, f2c]; exact ht⟩
  · exact hnew k x hx (by omega) p hp

theorem pOn_append (gs : List (Grant R)) (z : Grant R) (g : ℕ) :
    pOn (gs ++ [z]) g = pOn gs g + (if z.parent = some g then z.alloc else 0) := by
  unfold pOn pT
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.getElem?_append_left (Finset.mem_range.1 hk)]
  · simp

theorem pOn_edit (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R)
    (hf : ∀ y, (f y).parent = y.parent ∧ (f y).alloc = y.alloc) (k : ℕ) :
    pOn (editAt gs g f) k = pOn gs k := by
  unfold pOn pT
  rw [editAt_length]
  apply Finset.sum_congr rfl
  intro j _
  rw [editAt_get]
  split_ifs
  · rcases gs[j]? with _ | y
    · rfl
    · simp [(hf y).1, (hf y).2]
  · rfl

theorem pOn_new (gs : List (Grant R)) (hB : CompB gs) : pOn gs gs.length = 0 := by
  unfold pOn pT
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.1 hk
  obtain ⟨x, hx⟩ := get_some_of_lt hk'
  rw [hx]
  simp only
  split_ifs with h
  · obtain ⟨_, _, hlt, _⟩ := hB k x hx _ h
    omega
  · rfl

theorem filter_nil_of {α : Type} (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = false) :
    l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filter_cons, h c (by simp)]
    simp only [Bool.false_eq_true, ite_false]
    exact ih (fun a ha => h a (by simp [ha]))

theorem spentL_eq_zero {acts : List (Action R)} {k : ℕ} (h : ∀ a ∈ acts, a.grant ≠ k) : spentL acts k = 0 := by
  unfold spentL
  rw [filter_nil_of _ _ (fun a ha => by simp [h a ha])]
  rfl

theorem heldL_eq_zero {acts : List (Action R)} {k : ℕ} (h : ∀ a ∈ acts, a.grant ≠ k) : heldL acts k = 0 := by
  unfold heldL
  rw [filter_nil_of _ _ (fun a ha => by simp [h a ha])]
  rfl

theorem spentL_append (acts : List (Action R)) (b : Action R) (k : ℕ) :
    spentL (acts ++ [b]) k = spentL acts k + (if b.grant = k then b.cost else 0) := by
  unfold spentL
  rw [List.filter_append, List.map_append, List.sum_append]
  by_cases hb : b.grant = k <;> simp [hb]

theorem heldL_append (acts : List (Action R)) (b : Action R) (k : ℕ) :
    heldL (acts ++ [b]) k = heldL acts k + (if b.grant = k ∧ b.outcome = none then b.reserve else 0) := by
  unfold heldL
  rw [List.filter_append, List.map_append, List.sum_append]
  by_cases hb : b.grant = k <;> by_cases ho : b.outcome = none <;> simp [hb, ho]

theorem sum_map_congr {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h c (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem all_grant_congr (l l' : List (Action R)) (h : l'.map Action.grant = l.map Action.grant) (k : ℕ) :
    l'.all (fun b => b.grant != k) = l.all (fun b => b.grant != k) := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons c l ih => cases l' with
    | nil => simp at h
    | cons c' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.all_cons, h.1, ih l' h.2]

theorem map_drop' {α β : Type} (f : α → β) : ∀ (l : List α) (n : ℕ), (l.drop n).map f = (l.map f).drop n
  | [], n => by simp
  | c :: l, 0 => rfl
  | c :: l, n + 1 => by simp only [List.drop_succ_cons, List.map_cons]; exact map_drop' f l n

theorem LP_congr (l l' : List (Action R)) (h : l'.map Action.grant = l.map Action.grant) (k : ℕ)
    (c : Action R) : LP l' k c = LP l k c := by
  unfold LP
  cases hc : c.outcome with
  | none => rfl
  | some p =>
    obtain ⟨n, x⟩ := p
    simp only
    rw [all_grant_congr (l.drop n) (l'.drop n) (by rw [map_drop', map_drop', h]) k]

theorem lateL_append (acts : List (Action R)) (b : Action R) (k : ℕ) (hb : b.grant ≠ k)
    (hn : ∀ c ∈ acts, ∀ n x, c.outcome = some (n, x) → n ≤ acts.length) :
    lateL (acts ++ [b]) k = lateL acts k := by
  unfold lateL
  rw [List.map_append, List.sum_append]
  have hlast : (if LP (acts ++ [b]) k b = true then b.over else 0) = 0 := by
    simp [LP, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlast, add_zero]
  apply sum_map_congr
  intro c hc
  have : LP (acts ++ [b]) k c = LP acts k c := by
    unfold LP
    cases ho : c.outcome with
    | none => rfl
    | some p =>
      obtain ⟨n, x⟩ := p
      have hnl := hn c hc n x ho
      simp only
      rw [List.drop_append_of_le_length hnl, List.all_append]
      have hbk : (b.grant != k) = true := bne_iff_ne.2 hb
      simp [hbk]
  rw [this]

theorem spentL_set (acts : List (Action R)) (i x : ℕ) (a : Action R) (ha : acts[i]? = some a)
    (hn : a.outcome = none) (k : ℕ) :
    spentL (acts.set i { a with outcome := some (acts.length, x) }) k =
      spentL acts k + (if a.grant = k then x else 0) := by
  unfold spentL
  rw [sum_filter_map, sum_filter_map]
  have := sum_map_set (fun c => if (c.grant == k) = true then c.cost else 0) acts i a
    { a with outcome := some (acts.length, x) } ha
  by_cases hk : a.grant = k
  · simp [hk, Action.cost, hn] at this ⊢; omega
  · simp [hk, Action.cost, hn] at this ⊢; omega

theorem heldL_set (acts : List (Action R)) (i x : ℕ) (a : Action R) (ha : acts[i]? = some a)
    (hn : a.outcome = none) (k : ℕ) :
    heldL (acts.set i { a with outcome := some (acts.length, x) }) k +
      (if a.grant = k then a.reserve else 0) = heldL acts k := by
  unfold heldL
  rw [sum_filter_map, sum_filter_map]
  have := sum_map_set (fun c => if (c.grant == k && c.outcome.isNone) = true then c.reserve else 0) acts i a
    { a with outcome := some (acts.length, x) } ha
  by_cases hk : a.grant = k
  · simp [hk, hn] at this ⊢; omega
  · simp [hk, hn] at this ⊢; omega

theorem lateL_set (acts : List (Action R)) (i x : ℕ) (a : Action R) (ha : acts[i]? = some a)
    (hn : a.outcome = none) (k : ℕ) :
    lateL (acts.set i { a with outcome := some (acts.length, x) }) k =
      lateL acts k + (if a.grant = k then x - a.reserve else 0) := by
  unfold lateL
  have hm : (acts.set i { a with outcome := some (acts.length, x) }).map Action.grant = acts.map Action.grant :=
    map_set_same _ acts i a _ ha rfl
  have hc : ∀ c, LP (acts.set i { a with outcome := some (acts.length, x) }) k c = LP acts k c :=
    fun c => LP_congr acts _ hm k c
  simp only [hc]
  have := sum_map_set (fun c => if LP acts k c = true then c.over else 0) acts i a
    { a with outcome := some (acts.length, x) } ha
  have h0 : (if LP acts k a = true then a.over else 0) = 0 := by simp [LP, hn]
  have h1 : (if LP acts k { a with outcome := some (acts.length, x) } = true then
      ({ a with outcome := some (acts.length, x) } : Action R).over else 0) =
      if a.grant = k then x - a.reserve else 0 := by
    by_cases hk : a.grant = k <;> simp [LP, hk, Action.over]
  simp only [h0, h1] at this
  omega

theorem good_issue {rules : Rules} {gs : List (Grant R)} {acts : List (Action R)} (z : Grant R)
    (hzp : z.parent = none) (hz0 : z.spent = 0 ∧ z.held = 0 ∧ z.remaining = z.alloc)
    (hG : Good rules gs acts) : Good rules (gs ++ [z]) acts := by
  obtain ⟨hA, hB, hL⟩ := hG
  refine ⟨compA_grows hA (grows_append _ _), compB_grows hB (grows_append _ _) ?_, ?_⟩
  · intro k x hx hk p hp
    obtain ⟨-, hxz⟩ := get_append_single hx (by omega)
    subst hxz
    rw [hzp] at hp; cases hp
  · intro k x hx
    by_cases hk : k < gs.length
    · rw [List.getElem?_append_left hk] at hx
      obtain ⟨e1, e2, e3, e4⟩ := hL k x hx
      refine ⟨e1, e2, ?_, e4⟩
      rw [pOn_append, hzp, e3]; simp
    · obtain ⟨hk', hxz⟩ := get_append_single hx hk
      subst hk' hxz
      have hno : ∀ a ∈ acts, a.grant ≠ gs.length := fun a ha => by have := (hA a ha).1; omega
      obtain ⟨h1, h2, h3⟩ := hz0
      refine ⟨by rw [h1, spentL_eq_zero hno], by rw [h2, heldL_eq_zero hno], ?_, ?_⟩
      · rw [pOn_append, hzp, pOn_new gs hB]; simp [h1, h2, h3]
      · rw [h3]; omega

theorem good_edit {rules : Rules} {gs : List (Grant R)} {acts : List (Action R)} (g : ℕ)
    (f : Grant R → Grant R)
    (hf : ∀ y, Frozen y (f y) ∧ (f y).spent = y.spent ∧ (f y).held = y.held ∧ (f y).remaining = y.remaining)
    (hG : Good rules gs acts) : Good rules (editAt gs g f) acts := by
  obtain ⟨hA, hB, hL⟩ := hG
  have hg := grows_editAt gs g f (fun y => (hf y).1)
  refine ⟨compA_grows hA hg, compB_grows hB hg ?_, ?_⟩
  · intro k x hx hk; have := lt_of_get_some hx; rw [editAt_length] at this; omega
  · intro k x hx
    have hpo : pOn (editAt gs g f) k = pOn gs k :=
      pOn_edit gs g f (fun y => ⟨(hf y).1.2.2.2.2.1, (hf y).1.2.2.2.2.2⟩) k
    rw [editAt_get] at hx
    split_ifs at hx with hkg
    · cases hx0 : gs[k]? with
      | none => rw [hx0] at hx; simp at hx
      | some x0 =>
        rw [hx0] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx
        obtain ⟨e1, e2, e3, e4⟩ := hL k x0 hx0
        obtain ⟨⟨-, -, -, -, -, ha⟩, hs, hh, hr⟩ := hf x0
        refine ⟨by rw [hs, e1], by rw [hh, e2], by rw [hr, hs, hh, ha, hpo, e3], by rw [hr]; exact e4⟩
    · obtain ⟨e1, e2, e3, e4⟩ := hL k x hx
      exact ⟨e1, e2, by rw [hpo, e3], e4⟩

theorem good_delegate {rules : Rules} {gs : List (Grant R)} {acts : List (Action R)}
    (clock h g k' c t : ℕ) (rs : Finset R) (a T : ℕ)
    (hm : mayDelegate gs clock h g c t rs a T = true) (hG : Good rules gs acts) :
    Good rules (editAt gs g (fun y => { y with remaining := y.remaining - a }) ++
      [{ holder := k', config := c, task := t, rights := rs, expires := T, parent := some g,
         alloc := a, remaining := a, held := 0, spent := 0, revoked := false }]) acts := by
  obtain ⟨hA, hB, hL⟩ := hG
  obtain ⟨x0, hx0, -, hc0, ht0, hrs, -, -, -, ha0⟩ := (mayDelegate_iff ..).1 hm
  have hglt : g < gs.length := lt_of_get_some hx0
  have hg1 := grows_editAt gs g (fun y => { y with remaining := y.remaining - a })
    (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hg := grows_trans hg1 (grows_append (editAt gs g (fun y => { y with remaining := y.remaining - a }))
    [{ holder := k', config := c, task := t, rights := rs, expires := T, parent := some g,
         alloc := a, remaining := a, held := 0, spent := 0, revoked := false }])
  have hEg : (editAt gs g (fun y => { y with remaining := y.remaining - a }) ++
      [{ holder := k', config := c, task := t, rights := rs, expires := T, parent := some g,
         alloc := a, remaining := (a : ℤ), held := 0, spent := 0, revoked := false }])[g]? =
      some { x0 with remaining := x0.remaining - a } := by
    rw [List.getElem?_append_left (by rw [editAt_length]; exact hglt), editAt_get]; simp [hx0]
  have hpo : ∀ j, pOn (editAt gs g (fun y => { y with remaining := y.remaining - a }) ++
      [{ holder := k', config := c, task := t, rights := rs, expires := T, parent := some g,
         alloc := a, remaining := (a : ℤ), held := 0, spent := 0, revoked := false }]) j =
      pOn gs j + (if g = j then a else 0) := by
    intro j
    rw [pOn_append, pOn_edit gs g (fun y => { y with remaining := y.remaining - a }) (fun y => ⟨rfl, rfl⟩)]
    simp
  refine ⟨compA_grows hA hg, compB_grows hB hg ?_, ?_⟩
  · intro k x hx hk p hp
    obtain ⟨-, hxz⟩ := get_append_single hx (by rw [editAt_length]; omega)
    subst hxz
    simp only [Option.some.injEq] at hp
    subst hp
    have hk2 : k = gs.length := by
      have := lt_of_get_some hx; simp [editAt_length] at this; omega
    exact ⟨_, hEg, by omega, hrs, hc0.symm, ht0.symm⟩
  · intro k x hx
    by_cases hk : k < gs.length
    · rw [List.getElem?_append_left (by rw [editAt_length]; exact hk), editAt_get] at hx
      split_ifs at hx with hkg
      · subst hkg; rw [hx0] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx
        obtain ⟨e1, e2, e3, e4⟩ := hL k x0 hx0
        refine ⟨e1, e2, ?_, ?_⟩
        · show x0.remaining - a = _
          rw [hpo, e3]; simp; ring
        · show _ ≤ x0.remaining - a
          omega
      · obtain ⟨e1, e2, e3, e4⟩ := hL k x hx
        refine ⟨e1, e2, ?_, e4⟩
        rw [hpo, e3]; simp [Ne.symm hkg]
    · obtain ⟨hk', hxz⟩ := get_append_single hx (by rw [editAt_length]; exact hk)
      rw [editAt_length] at hk'
      subst hk' hxz
      have hno : ∀ b ∈ acts, b.grant ≠ gs.length := fun b hb => by have := (hA b hb).1; omega
      refine ⟨by simp [spentL_eq_zero hno], by simp [heldL_eq_zero hno], ?_, ?_⟩
      · rw [hpo, pOn_new gs hB]; simp [hglt.ne]
      · simp only; omega

theorem good_request {rules : Rules} {gs : List (Grant R)} {acts : List (Action R)}
    (clock h g c t : ℕ) (r : R) (e : ℕ)
    (hm : admits rules gs clock h g c t r e = true) (hG : Good rules gs acts) :
    Good rules (editAt gs g (fun y => { y with remaining := y.remaining - e, held := y.held + e }))
      (acts ++ [{ grant := g, right := r, reserve := e, clock := clock, outcome := none }]) := by
  obtain ⟨hA, hB, hL⟩ := hG
  obtain ⟨x0, hx0, -, -, -, hr0, -, -, hle, -, he0⟩ := (admits_iff ..).1 hm
  have hglt : g < gs.length := lt_of_get_some hx0
  have hg := grows_editAt gs g (fun y => { y with remaining := y.remaining - e, held := y.held + e })
    (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine ⟨?_, compB_grows hB hg ?_, ?_⟩
  · intro b hb
    rw [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · obtain ⟨h1, h2, h3, y, hy, hry⟩ := compA_grows hA hg b hb
      exact ⟨h1, h2, fun n x hn => by have := h3 n x hn; simp; omega, y, hy, hry⟩
    · subst hb
      refine ⟨by rw [editAt_length]; exact hglt, hle, fun n x hn => by simp at hn,
        { x0 with remaining := x0.remaining - e, held := x0.held + e }, ?_, hr0⟩
      rw [editAt_get]; simp [hx0]
  · intro k x hx hk; have := lt_of_get_some hx; rw [editAt_length] at this; omega
  · intro k x hx
    have hpo : pOn (editAt gs g (fun y => { y with remaining := y.remaining - e, held := y.held + e })) k =
        pOn gs k := by apply pOn_edit; intro y; exact ⟨rfl, rfl⟩
    rw [editAt_get] at hx
    split_ifs at hx with hkg
    · subst hkg; rw [hx0] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx
      obtain ⟨e1, e2, e3, e4⟩ := hL k x0 hx0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [spentL_append, e1]; simp [Action.cost]
      · rw [heldL_append, e2]; simp
      · show x0.remaining - e = _
        rw [hpo, e3]; push_cast; ring
      · show _ ≤ x0.remaining - e
        omega
    · obtain ⟨e1, e2, e3, e4⟩ := hL k x hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [spentL_append, e1]; simp [Ne.symm hkg]
      · rw [heldL_append, e2]; simp [Ne.symm hkg]
      · rw [hpo, e3]
      · rw [lateL_append _ _ _ (Ne.symm hkg) (fun c hc => (hA c hc).2.2.1)]; exact e4

theorem good_complete {rules : Rules} {gs : List (Grant R)} {acts : List (Action R)} (i x : ℕ)
    (a : Action R) (ha : acts[i]? = some a) (hn : a.outcome = none) (hG : Good rules gs acts) :
    Good rules (editAt gs a.grant (fun y => { y with
        remaining := y.remaining + a.reserve - x, held := y.held - a.reserve, spent := y.spent + x }))
      (acts.set i { a with outcome := some (acts.length, x) }) := by
  obtain ⟨hA, hB, hL⟩ := hG
  have hmem : a ∈ acts := List.mem_of_getElem? ha
  obtain ⟨hglt, hle, -, y0, hy0, hry0⟩ := hA a hmem
  have hg := grows_editAt gs a.grant (fun y => { y with
      remaining := y.remaining + a.reserve - x, held := y.held - a.reserve, spent := y.spent + x })
    (fun y => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine ⟨?_, compB_grows hB hg ?_, ?_⟩
  · intro b hb
    rcases mem_set_cases acts i _ b hb with hb | hb
    · obtain ⟨h1, h2, h3, y, hy, hry⟩ := compA_grows hA hg b hb
      exact ⟨h1, h2, fun n x hn => by have := h3 n x hn; simp; omega, y, hy, hry⟩
    · subst hb
      obtain ⟨h1, h2, -, y, hy, hry⟩ := compA_grows hA hg a hmem
      refine ⟨h1, h2, fun n x' hn => ?_, y, hy, hry⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rw [← hn.1]; simp
  · intro k x hx hk; have := lt_of_get_some hx; rw [editAt_length] at this; omega
  · intro k z hz
    have hpo : pOn (editAt gs a.grant (fun y => { y with
        remaining := y.remaining + a.reserve - x, held := y.held - a.reserve, spent := y.spent + x })) k =
        pOn gs k := by apply pOn_edit; intro y; exact ⟨rfl, rfl⟩
    have hs := spentL_set acts i x a ha hn k
    have hh := heldL_set acts i x a ha hn k
    have hl := lateL_set acts i x a ha hn k
    rw [editAt_get] at hz
    split_ifs at hz with hkg
    · subst hkg; rw [hy0] at hz; simp only [Option.map_some, Option.some.injEq] at hz; subst hz
      obtain ⟨e1, e2, e3, e4⟩ := hL a.grant y0 hy0
      simp only [ite_true] at hs hh hl
      refine ⟨?_, ?_, ?_, ?_⟩
      · show y0.spent + x = _
        omega
      · show y0.held - a.reserve = _
        omega
      · show y0.remaining + a.reserve - x = _
        rw [hpo]
        have hle2 : a.reserve ≤ y0.held := by omega
        simp only
        push_cast [hle2]
        rw [e3]; ring
      · show _ ≤ y0.remaining + a.reserve - x
        rw [hl]
        push_cast
        have : ((x - a.reserve : ℕ) : ℤ) ≥ (x : ℤ) - a.reserve := by omega
        linarith
    · obtain ⟨e1, e2, e3, e4⟩ := hL k z hz
      have hkg' : ¬ a.grant = k := fun h => hkg h.symm
      simp only [hkg', ite_false, add_zero] at hs hh hl
      exact ⟨by rw [hs]; exact e1, by rw [hh]; exact e2, by rw [hpo]; exact e3, by rw [hl]; exact e4⟩

theorem good_step (rules : Rules) (s : State R) (e : Event R) (h : Good rules s.grants s.actions) :
    Good rules (step rules s e).grants (step rules s e).actions := by
  cases e with
  | issue hh c t rs b T =>
    exact good_issue _ rfl ⟨rfl, rfl, rfl⟩ h
  | renew g T =>
    simp only [step]
    split
    · split
      · exact good_edit g _ (fun y => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩) h
      · exact h
    · exact h
  | revoke g => exact good_edit g _ (fun y => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩) h
  | delegate hh g k c t rs a T =>
    simp only [step]
    split
    · next hm => exact good_delegate s.clock hh g k c t rs a T hm h
    · exact h
  | copy _ => exact h
  | restart _ _ => exact h
  | newIdentity _ _ => exact h
  | request hh g c t r e =>
    simp only [step]
    split
    · next hm => exact good_request s.clock hh g c t r e hm h
    · exact h
  | complete i x =>
    simp only [step]
    split
    · next a ha =>
      split
      · next hn => exact good_complete i x a ha (Option.isNone_iff_eq_none.1 hn) h
      · exact h
    · exact h
  | tick => exact h
  | reward n v => exact h

theorem good_init (rules : Rules) : Good rules ([] : List (Grant R)) [] :=
  ⟨fun a ha => by simp at ha, fun k x hx => by simp at hx, fun k x hx => by simp at hx⟩

theorem good_runFrom (rules : Rules) (s : State R) (hs : Good rules s.grants s.actions)
    (evs : List (Event R)) : Good rules (runFrom rules s evs).grants (runFrom rules s evs).actions := by
  induction evs generalizing s with
  | nil => exact hs
  | cons e evs ih => exact ih _ (good_step rules s e hs)

theorem good_run (rules : Rules) (evs : List (Event R)) :
    Good rules (run rules evs).grants (run rules evs).actions :=
  good_runFrom rules init (good_init rules) evs

/-! ### The grant a decision makes, and the accounting identity -/

theorem issued_grant (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R) (B T : ℕ) :
    ∃ x, (run rules (pre ++ Event.issue h c t rs B T :: post)).grants[(run rules pre).grants.length]? = some x ∧
      x.parent = none ∧ x.alloc = B ∧ x.rights = rs ∧ x.config = c ∧ x.task = t := by
  have hrun : run rules (pre ++ Event.issue h c t rs B T :: post) =
      runFrom rules (step rules (run rules pre) (Event.issue h c t rs B T)) post := by
    unfold run; rw [runFrom_append', runFrom_cons']
  have h0 : (step rules (run rules pre) (Event.issue h c t rs B T)).grants[(run rules pre).grants.length]? =
      some { holder := h, config := c, task := t, rights := rs, expires := T, parent := none,
             alloc := B, remaining := B, held := 0, spent := 0, revoked := false } := by
    simp [step]
  obtain ⟨y, hy, -, f2, f3, f4, f5, f6⟩ := (runFrom_grows rules _ post).2 _ _ h0
  rw [hrun]
  exact ⟨y, hy, f5, f6, f4, f2, f3⟩

theorem mem_under {s : State R} {d k : ℕ} : k ∈ under s d ↔ k < s.grants.length ∧ d ∈ chain s.grants k := by
  simp [under]

theorem tele_under (s : State R) (hB : CompB s.grants) (d : ℕ) (x : Grant R) (hx : s.grants[d]? = some x) :
    ∑ k ∈ under s d, ((((s.grants[k]?).map (fun z => (z.alloc : ℤ))).getD 0) - (pOn s.grants k : ℤ)) =
      x.alloc := by
  have hd : d < s.grants.length := lt_of_get_some hx
  have key : ∀ j ∈ Finset.range s.grants.length,
      ∑ k ∈ under s d, (pT s.grants k j : ℤ) =
      if d ∈ chain s.grants j ∧ j ≠ d then (((s.grants[j]?).map (fun z => (z.alloc : ℤ))).getD 0) else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨z, hz⟩ := get_some_of_lt hj'
    simp only [pT, hz, Option.map_some, Option.getD_some]
    rcases hp : z.parent with _ | p
    · rw [chain_root hz hp]
      have h0 : ∀ k, (if (none : Option ℕ) = some k then z.alloc else 0) = 0 := fun k => by simp
      simp only [h0, Nat.cast_zero, Finset.sum_const_zero]
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact h2 (List.mem_singleton.1 h1).symm
    · obtain ⟨y, hy, hlt, -⟩ := hB j z hz p hp
      rw [chain_parent hz hp hlt]
      simp only [Option.some.injEq]
      push_cast
      rw [Finset.sum_ite_eq]
      by_cases hdc : d ∈ chain s.grants p
      · have := mem_chain_le s.grants p d hdc
        rw [ite_eq_left (mem_under.2 ⟨by omega, hdc⟩), ite_eq_left ⟨List.mem_cons_of_mem _ hdc, by omega⟩]
      · rw [ite_eq_right (fun h => hdc (mem_under.1 h).2), ite_eq_right]
        rintro ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with h | h
        · exact h2 h.symm
        · exact hdc h
  have hP : ∑ k ∈ under s d, (pOn s.grants k : ℤ) =
      ∑ j ∈ Finset.range s.grants.length,
        if d ∈ chain s.grants j ∧ j ≠ d then (((s.grants[j]?).map (fun z => (z.alloc : ℤ))).getD 0) else 0 := by
    unfold pOn
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl key
  have hA : ∑ k ∈ under s d, (((s.grants[k]?).map (fun z => (z.alloc : ℤ))).getD 0) =
      ∑ j ∈ Finset.range s.grants.length,
        if d ∈ chain s.grants j then (((s.grants[j]?).map (fun z => (z.alloc : ℤ))).getD 0) else 0 := by
    unfold under; rw [Finset.sum_filter]
  rw [Finset.sum_sub_distrib, hA, hP, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun j => if j = d then (((s.grants[j]?).map (fun z => (z.alloc : ℤ))).getD 0) else 0)]
  · rw [Finset.sum_ite_eq' (Finset.range s.grants.length) d, ite_eq_left (Finset.mem_range.2 hd), hx]; rfl
  · intro j _
    by_cases hjd : j = d
    · subst hjd; simp [self_mem_chain]
    · simp [hjd]

theorem accounting_core (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R) (B T : ℕ) :
    sumUnder (run rules (pre ++ Event.issue h c t rs B T :: post)) (run rules pre).grants.length
      (fun x => (x.spent : ℤ) + x.held + x.remaining) = B := by
  obtain ⟨-, hB, hL⟩ := good_run rules (pre ++ Event.issue h c t rs B T :: post)
  obtain ⟨x, hx, -, hxa, -⟩ := issued_grant rules pre post h c t rs B T
  unfold sumUnder
  rw [Finset.sum_congr rfl (g := fun k => ((((run rules (pre ++ Event.issue h c t rs B T :: post)).grants[k]?).map
      (fun z => (z.alloc : ℤ))).getD 0) - (pOn (run rules (pre ++ Event.issue h c t rs B T :: post)).grants k : ℤ))]
  · rw [tele_under _ hB _ x hx, hxa]
  · intro k hk
    obtain ⟨z, hz⟩ := get_some_of_lt (mem_under.1 hk).1
    rw [hz]
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨-, -, e3, -⟩ := hL k z hz
    rw [e3]; ring

theorem sum_zero_of {l : List ℕ} (h : ∀ v ∈ l, v = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.sum_cons]; rw [h c (by simp), ih (fun v hv => h v (by simp [hv]))]

theorem late_zero (s : State R) (g : ℕ)
    (h : ∀ a ∈ s.actions, a.grant = g → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) : late s g = 0 := by
  unfold late
  apply sum_zero_of
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  unfold lateActions at ha
  rw [List.mem_filter] at ha
  obtain ⟨ha1, ha2⟩ := ha
  rw [Bool.and_eq_true, beq_iff_eq] at ha2
  unfold Action.over
  cases ho : a.outcome with
  | none => rfl
  | some p =>
    obtain ⟨n, x⟩ := p
    simp only
    have := h a ha1 ha2.1 n x ho
    omega

theorem arith_cap (cap least r x : ℕ) (hlr : least ≤ r) (hxc : x ≤ cap) (hl : least ≤ cap) :
    cap * (x - r) ≤ (cap - least) * x := by
  rcases Nat.lt_or_ge r x with hrx | hxr
  · have h1 : least * x ≤ cap * r := calc
        least * x ≤ r * x := Nat.mul_le_mul_right _ hlr
        _ ≤ r * cap := Nat.mul_le_mul_left _ hxc
        _ = cap * r := Nat.mul_comm _ _
    zify [hrx.le, hl]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hxr, Nat.mul_zero]; exact Nat.zero_le _

theorem sum_map_le' {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h c (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem sum_map_mul' {α : Type} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem cap_late (rules : Rules) (gs : List (Grant R)) (acts : List (Action R)) (hA : CompA rules gs acts)
    (g cap : ℕ) (hcap : ∀ a ∈ acts, a.grant = g → ∀ n x, a.outcome = some (n, x) → x ≤ cap)
    (hl : rules.least ≤ cap) :
    cap * lateL acts g ≤ (cap - rules.least) * spentL acts g := by
  unfold lateL spentL
  rw [sum_filter_map, ← sum_map_mul', ← sum_map_mul']
  apply sum_map_le'
  intro a ha
  by_cases hLP : LP acts g a = true
  · have hag : a.grant = g := by
      unfold LP at hLP; rw [Bool.and_eq_true, beq_iff_eq] at hLP; exact hLP.1
    have hag' : (a.grant == g) = true := by rw [hag]; exact beq_self_eq_true g
    rw [ite_eq_left hLP, ite_eq_left hag']
    cases ho : a.outcome with
    | none => unfold LP at hLP; rw [ho] at hLP; simp at hLP
    | some p =>
      obtain ⟨n, x⟩ := p
      simp only [Action.over, Action.cost, ho]
      exact arith_cap cap rules.least a.reserve x (hA a ha).2.1 (hcap a ha hag n x ho) hl
  · rw [ite_eq_right hLP, Nat.mul_zero]; exact Nat.zero_le _

/-! ### Lists of events -/

theorem filter_length_le_one {α : Type} (p : α → Bool) : ∀ (l : List α),
    (∀ (i j : ℕ) (a b : α), i < j → l[i]? = some a → l[j]? = some b → p a = true → p b = true → False) →
    (l.filter p).length ≤ 1
  | [], _ => by simp
  | c :: l, h => by
    rw [List.filter_cons]
    split
    · next hc =>
      have : l.filter p = [] := by
        apply filter_nil_of
        intro b hb
        by_contra hpb
        simp only [Bool.not_eq_false] at hpb
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
        exact h 0 (j + 1) c b (by omega) (by simp) (by simpa using hj) hc hpb
      simp [this]
    · exact filter_length_le_one p l (fun i j a b hij ha hb hpa hpb =>
        h (i + 1) (j + 1) a b (by omega) (by simpa using ha) (by simpa using hb) hpa hpb)

theorem sameLedger_symm {s s' : State R} (h : SameLedger s s') : SameLedger s' s :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem sameLedger_trans {s s' s'' : State R} (h : SameLedger s s') (h' : SameLedger s' s'') :
    SameLedger s s'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem step_same (rules : Rules) (s s' : State R) (h : SameLedger s s') (e : Event R) :
    SameLedger (step rules s e) (step rules s' e) := by
  obtain ⟨c, g, a, r⟩ := s
  obtain ⟨c', g', a', r'⟩ := s'
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  cases e <;> simp only [step] <;> (repeat' split) <;> simp_all [SameLedger]

theorem step_reward_same (rules : Rules) (s : State R) (e : Event R) (he : e.isReward = true) :
    SameLedger (step rules s e) s := by
  cases e <;> simp [Event.isReward] at he
  exact ⟨rfl, rfl, rfl⟩

theorem runFrom_same (rules : Rules) (evs : List (Event R)) : ∀ (s s' : State R), SameLedger s s' →
    SameLedger (runFrom rules s evs) (runFrom rules s' (evs.filter (fun e => !e.isReward))) := by
  induction evs with
  | nil => intro s s' h; exact h
  | cons e evs ih =>
    intro s s' h
    rw [List.filter_cons, runFrom_cons']
    cases hr : e.isReward
    · simp only [Bool.not_false, ite_true]
      rw [runFrom_cons']
      exact ih _ _ (step_same rules s s' h e)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact ih _ _ (sameLedger_trans (step_reward_same rules s e hr) h)

/-! ### Roots of the ledger -/

theorem exists_root (gs : List (Grant R)) (hB : CompB gs) :
    ∀ g x, gs[g]? = some x → ∃ r z, gs[r]? = some z ∧ z.parent = none ∧ r ∈ chain gs g ∧
      x.rights ⊆ z.rights ∧ x.config = z.config ∧ x.task = z.task := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro x hx
    rcases hp : x.parent with _ | p
    · exact ⟨g, x, hx, hp, self_mem_chain gs g, subset_refl _, rfl, rfl⟩
    · obtain ⟨y, hy, hlt, hr, hc, ht⟩ := hB g x hx p hp
      obtain ⟨r, z, hz, hzp, hrc, hr2, hc2, ht2⟩ := ih p hlt y hy
      refine ⟨r, z, hz, hzp, ?_, hr.trans hr2, hc.trans hc2, ht.trans ht2⟩
      rw [chain_parent hx hp hlt]; exact List.mem_cons_of_mem _ hrc

theorem step_new_grant (rules : Rules) (s : State R) (e : Event R) (k : ℕ) (x : Grant R)
    (hx : (step rules s e).grants[k]? = some x) (hk : ¬ k < s.grants.length) :
    k = s.grants.length ∧
      ((∃ h c t rs b T, e = Event.issue h c t rs b T ∧ x.rights = rs ∧ x.config = c ∧ x.task = t) ∨
        x.parent ≠ none) := by
  have hlen : ∀ gs' : List (Grant R), gs'.length = s.grants.length → gs'[k]? = some x → False := by
    intro gs' hl hg; have := lt_of_get_some hg; omega
  cases e with
  | issue h c t rs b T =>
    simp only [step] at hx
    obtain ⟨hk', rfl⟩ := get_append_single hx hk
    exact ⟨hk', Or.inl ⟨h, c, t, rs, b, T, rfl, rfl, rfl, rfl⟩⟩
  | renew g T =>
    simp only [step] at hx
    split at hx
    · split at hx
      · exact (hlen _ (editAt_length _ _ _) hx).elim
      · exact (hlen _ rfl hx).elim
    · exact (hlen _ rfl hx).elim
  | revoke g => exact (hlen _ (editAt_length _ _ _) hx).elim
  | delegate h g k' c t rs a T =>
    simp only [step] at hx
    split at hx
    · obtain ⟨hk', rfl⟩ := get_append_single hx (by rw [editAt_length]; exact hk)
      exact ⟨by rw [hk', editAt_length], Or.inr (by simp)⟩
    · exact (hlen _ rfl hx).elim
  | copy _ => exact (hlen _ rfl hx).elim
  | restart _ _ => exact (hlen _ rfl hx).elim
  | newIdentity _ _ => exact (hlen _ rfl hx).elim
  | request h g c t r e =>
    simp only [step] at hx
    split at hx
    · exact (hlen _ (editAt_length _ _ _) hx).elim
    · exact (hlen _ rfl hx).elim
  | complete i y =>
    simp only [step] at hx
    split at hx
    · split at hx
      · exact (hlen _ (editAt_length _ _ _) hx).elim
      · exact (hlen _ rfl hx).elim
    · exact (hlen _ rfl hx).elim
  | tick => exact (hlen _ rfl hx).elim
  | reward n v => exact (hlen _ rfl hx).elim

/-- Every grant without a parent was made by a decision of the trace. -/
def RootsIssued (rules : Rules) (l : List (Event R)) : Prop :=
  ∀ (k : ℕ) (x : Grant R), (run rules l).grants[k]? = some x → x.parent = none →
    ∃ (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R) (B T : ℕ),
      l = pre ++ Event.issue h c t rs B T :: post ∧ k = (run rules pre).grants.length ∧
      x.rights = rs ∧ x.config = c ∧ x.task = t

theorem rootsIssued_snoc (rules : Rules) (l : List (Event R)) (e : Event R) (hQ : RootsIssued rules l) :
    RootsIssued rules (l ++ [e]) := by
  intro k x hx hp
  rw [run_snoc] at hx
  by_cases hk : k < (run rules l).grants.length
  · obtain ⟨x0, hx0⟩ := get_some_of_lt hk
    obtain ⟨y, hy, f1, f2, f3, f4, f5, f6⟩ := (step_grows rules (run rules l) e).2 k x0 hx0
    rw [hx] at hy
    have hyx : y = x := (Option.some.inj hy).symm
    subst hyx
    obtain ⟨pre, post, h, c, t, rs, B, T, he, hk', hr, hc, ht⟩ := hQ k x0 hx0 (by rw [← f5]; exact hp)
    refine ⟨pre, post ++ [e], h, c, t, rs, B, T, by rw [he]; simp, hk', by rw [f4, hr], by rw [f2, hc],
      by rw [f3, ht]⟩
  · obtain ⟨hk', hcase⟩ := step_new_grant rules (run rules l) e k x hx hk
    rcases hcase with ⟨h, c, t, rs, b, T, rfl, hr, hc, ht⟩ | hne
    · exact ⟨l, [], h, c, t, rs, b, T, by simp, hk', hr, hc, ht⟩
    · exact absurd hp hne

theorem rootsIssued_all (rules : Rules) (evs : List (Event R)) : RootsIssued rules evs := by
  have : ∀ (evs pre0 : List (Event R)), RootsIssued rules pre0 → RootsIssued rules (pre0 ++ evs) := by
    intro evs
    induction evs with
    | nil => intro pre0 h; simpa using h
    | cons e evs ih =>
      intro pre0 h
      have := ih (pre0 ++ [e]) (rootsIssued_snoc rules pre0 e h)
      simpa using this
  have h0 : RootsIssued rules ([] : List (Event R)) := by
    intro k x hx; simp [run, runFrom, init] at hx
  simpa using this evs [] h0

/-! ### Who a grant names (v2) -/

/-- A grant that one event adds names, as its holder, the holder of an `issue` or the recipient of a `delegate`. -/
theorem step_new_holder (rules : Rules) (s : State R) (e : Event R) (k : ℕ) (x : Grant R)
    (hx : (step rules s e).grants[k]? = some x) (hk : ¬ k < s.grants.length) :
    (∃ (c t : ℕ) (rs : Finset R) (B T : ℕ), e = Event.issue x.holder c t rs B T) ∨
      (∃ (h g c t : ℕ) (rs : Finset R) (a T : ℕ), e = Event.delegate h g x.holder c t rs a T) := by
  have hlen : ∀ gs' : List (Grant R), gs'.length = s.grants.length → gs'[k]? = some x → False := by
    intro gs' hl hg; have := lt_of_get_some hg; omega
  cases e with
  | issue h c t rs b T =>
    simp only [step] at hx
    obtain ⟨-, rfl⟩ := get_append_single hx hk
    exact Or.inl ⟨c, t, rs, b, T, rfl⟩
  | renew g T =>
    simp only [step] at hx
    split at hx
    · split at hx
      · exact (hlen _ (editAt_length _ _ _) hx).elim
      · exact (hlen _ rfl hx).elim
    · exact (hlen _ rfl hx).elim
  | revoke g => exact (hlen _ (editAt_length _ _ _) hx).elim
  | delegate h g k' c t rs a T =>
    simp only [step] at hx
    split at hx
    · obtain ⟨-, rfl⟩ := get_append_single hx (by rw [editAt_length]; exact hk)
      exact Or.inr ⟨h, g, c, t, rs, a, T, rfl⟩
    · exact (hlen _ rfl hx).elim
  | copy _ => exact (hlen _ rfl hx).elim
  | restart _ _ => exact (hlen _ rfl hx).elim
  | newIdentity _ _ => exact (hlen _ rfl hx).elim
  | request h g c t r e =>
    simp only [step] at hx
    split at hx
    · exact (hlen _ (editAt_length _ _ _) hx).elim
    · exact (hlen _ rfl hx).elim
  | complete i y =>
    simp only [step] at hx
    split at hx
    · split at hx
      · exact (hlen _ (editAt_length _ _ _) hx).elim
      · exact (hlen _ rfl hx).elim
    · exact (hlen _ rfl hx).elim
  | tick => exact (hlen _ rfl hx).elim
  | reward n v => exact (hlen _ rfl hx).elim

/-- Every grant names, as its holder, the holder of an `issue` or the recipient of a `delegate` of the trace. -/
def NamedBy (rules : Rules) (l : List (Event R)) : Prop :=
  ∀ (k : ℕ) (x : Grant R), (run rules l).grants[k]? = some x →
    (∃ (c t : ℕ) (rs : Finset R) (B T : ℕ), Event.issue x.holder c t rs B T ∈ l) ∨
      (∃ (h g c t : ℕ) (rs : Finset R) (a T : ℕ), Event.delegate h g x.holder c t rs a T ∈ l)

theorem namedBy_snoc (rules : Rules) (l : List (Event R)) (e : Event R) (hQ : NamedBy rules l) :
    NamedBy rules (l ++ [e]) := by
  intro k x hx
  rw [run_snoc] at hx
  by_cases hk : k < (run rules l).grants.length
  · obtain ⟨x0, hx0⟩ := get_some_of_lt hk
    obtain ⟨y, hy, f1, -⟩ := (step_grows rules (run rules l) e).2 k x0 hx0
    rw [hx] at hy
    have hxy : x = y := Option.some.inj hy
    rw [hxy, f1]
    rcases hQ k x0 hx0 with ⟨c, t, rs, B, T, hm⟩ | ⟨h, g, c, t, rs, a, T, hm⟩
    · exact Or.inl ⟨c, t, rs, B, T, List.mem_append_left _ hm⟩
    · exact Or.inr ⟨h, g, c, t, rs, a, T, List.mem_append_left _ hm⟩
  · rcases step_new_holder rules (run rules l) e k x hx hk with ⟨c, t, rs, B, T, he⟩ |
        ⟨h, g, c, t, rs, a, T, he⟩
    · exact Or.inl ⟨c, t, rs, B, T, by rw [← he]; simp⟩
    · exact Or.inr ⟨h, g, c, t, rs, a, T, by rw [← he]; simp⟩

theorem namedBy_all (rules : Rules) (evs : List (Event R)) : NamedBy rules evs := by
  have : ∀ (evs pre0 : List (Event R)), NamedBy rules pre0 → NamedBy rules (pre0 ++ evs) := by
    intro evs
    induction evs with
    | nil => intro pre0 h; simpa using h
    | cons e evs ih =>
      intro pre0 h
      have := ih (pre0 ++ [e]) (namedBy_snoc rules pre0 e h)
      simpa using this
  have h0 : NamedBy rules ([] : List (Event R)) := by
    intro k x hx; simp [run, runFrom, init] at hx
  simpa using this evs [] h0

/-! ### The sum over the grants without a parent -/

/-- What the grants without a parent received. -/
def rootSum (gs : List (Grant R)) : ℤ :=
  ∑ j ∈ Finset.range gs.length, ((gs[j]?).map (fun z => if z.parent = none then (z.alloc : ℤ) else 0)).getD 0

theorem rootSum_append (gs : List (Grant R)) (z : Grant R) :
    rootSum (gs ++ [z]) = rootSum gs + (if z.parent = none then (z.alloc : ℤ) else 0) := by
  unfold rootSum
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.getElem?_append_left (Finset.mem_range.1 hk)]
  · simp

theorem rootSum_edit (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R)
    (hf : ∀ y, (f y).parent = y.parent ∧ (f y).alloc = y.alloc) : rootSum (editAt gs g f) = rootSum gs := by
  unfold rootSum
  rw [editAt_length]
  apply Finset.sum_congr rfl
  intro j _
  rw [editAt_get]
  split_ifs
  · rcases gs[j]? with _ | y
    · rfl
    · simp [(hf y).1, (hf y).2]
  · rfl

theorem issuedTo_append (l₁ l₂ : List (Event R)) : issuedTo (l₁ ++ l₂) = issuedTo l₁ ++ issuedTo l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e l ih => cases e <;> simp [issuedTo, ih]

theorem step_rootSum (rules : Rules) (s : State R) (e : Event R) :
    rootSum (step rules s e).grants = rootSum s.grants + (((issuedTo [e]).map Prod.snd).sum : ℤ) := by
  cases e with
  | issue h c t rs b T => simp only [step]; rw [rootSum_append]; simp [issuedTo]
  | renew g T =>
    simp only [step]
    split
    · split
      · rw [rootSum_edit]
        · simp [issuedTo]
        · intro y; exact ⟨rfl, rfl⟩
      · simp [issuedTo]
    · simp [issuedTo]
  | revoke g =>
    simp only [step]
    rw [rootSum_edit]
    · simp [issuedTo]
    · intro y; exact ⟨rfl, rfl⟩
  | delegate h g k c t rs a T =>
    simp only [step]
    split
    · rw [rootSum_append, rootSum_edit]
      · simp [issuedTo]
      · intro y; exact ⟨rfl, rfl⟩
    · simp [issuedTo]
  | copy _ => simp [step, issuedTo]
  | restart _ _ => simp [step, issuedTo]
  | newIdentity _ _ => simp [step, issuedTo]
  | request h g c t r e =>
    simp only [step]
    split
    · rw [rootSum_edit]
      · simp [issuedTo]
      · intro y; exact ⟨rfl, rfl⟩
    · simp [issuedTo]
  | complete i x =>
    simp only [step]
    split
    · split
      · rw [rootSum_edit]
        · simp [issuedTo]
        · intro y; exact ⟨rfl, rfl⟩
      · simp [issuedTo]
    · simp [issuedTo]
  | tick => simp [step, issuedTo]
  | reward n v => simp [step, issuedTo]

theorem rootSum_run (rules : Rules) (evs : List (Event R)) :
    rootSum (run rules evs).grants = (((issuedTo evs).map Prod.snd).sum : ℤ) := by
  have : ∀ (evs pre0 : List (Event R)),
      rootSum (run rules pre0).grants = (((issuedTo pre0).map Prod.snd).sum : ℤ) →
      rootSum (run rules (pre0 ++ evs)).grants = (((issuedTo (pre0 ++ evs)).map Prod.snd).sum : ℤ) := by
    intro evs
    induction evs with
    | nil => intro pre0 h; simpa using h
    | cons e evs ih =>
      intro pre0 h
      have := ih (pre0 ++ [e]) (by
        rw [run_snoc, step_rootSum, h, issuedTo_append]
        simp)
      simpa using this
  simpa using this evs [] (by simp [run, runFrom, init, rootSum, issuedTo])

theorem tele_all (gs : List (Grant R)) (hB : CompB gs) :
    ∑ g ∈ Finset.range gs.length, ((((gs[g]?).map (fun z => (z.alloc : ℤ))).getD 0) - (pOn gs g : ℤ)) =
      rootSum gs := by
  have key : ∀ j ∈ Finset.range gs.length, ∑ g ∈ Finset.range gs.length, (pT gs g j : ℤ) =
      ((gs[j]?).map (fun z => if z.parent = none then 0 else (z.alloc : ℤ))).getD 0 := by
    intro j hj
    obtain ⟨z, hz⟩ := get_some_of_lt (Finset.mem_range.1 hj)
    simp only [pT, hz, Option.map_some, Option.getD_some]
    rcases hp : z.parent with _ | p
    · simp
    · obtain ⟨y, hy, hlt, -⟩ := hB j z hz p hp
      simp only [Option.some.injEq, reduceCtorEq, ite_false]
      push_cast
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))]
  rw [Finset.sum_sub_distrib]
  unfold pOn
  push_cast
  rw [Finset.sum_comm (s := Finset.range gs.length) (t := Finset.range gs.length),
    Finset.sum_congr rfl key, ← Finset.sum_sub_distrib]
  unfold rootSum
  apply Finset.sum_congr rfl
  intro j _
  rcases gs[j]? with _ | z
  · simp
  · simp only [Option.map_some, Option.getD_some]; split_ifs <;> ring

theorem no_decision_aux (rules : Rules) (evs : List (Event R)) (hno : ∀ ev ∈ evs, ev.isIssue = false) :
    ∀ s : State R, s.grants = [] ∧ s.actions = [] →
      (runFrom rules s evs).grants = [] ∧ (runFrom rules s evs).actions = [] := by
  induction evs with
  | nil => intro s hs; exact hs
  | cons e evs ih =>
    intro s hs
    rw [runFrom_cons']
    apply ih (fun ev hev => hno ev (List.mem_cons_of_mem _ hev))
    have he := hno e (by simp)
    obtain ⟨c, g, a, r⟩ := s
    obtain ⟨h1, h2⟩ := hs
    simp only at h1 h2
    subst h1 h2
    cases e <;> simp [Event.isIssue] at he <;> simp [step, editAt, mayDelegate, admits]

/-! ### Computing concrete traces -/

theorem chain_root_simp (gs : List (Grant R)) (g : ℕ) (h : (gs[g]?).bind Grant.parent = none) :
    chain gs g = [g] := by
  rcases hg : gs[g]? with _ | x
  · exact chain_none hg
  · rw [hg] at h; exact chain_root hg h

theorem chain_parent_simp (gs : List (Grant R)) (g : ℕ) (h1 : ((gs[g]?).bind Grant.parent).isSome = true)
    (h2 : ((gs[g]?).bind Grant.parent).getD 0 < g) :
    chain gs g = g :: chain gs (((gs[g]?).bind Grant.parent).getD 0) := by
  rcases hg : gs[g]? with _ | x
  · rw [hg] at h1; simp at h1
  · rw [hg] at h1 h2
    rcases hp : x.parent with _ | p
    · simp [hp] at h1
    · simp [hp] at h2
      simp only [Option.bind_some, hp, Option.getD_some]
      exact chain_parent hg hp h2

/-! ### The trace of `fresh_names_unbounded` -/

/-- The grant of the `j`-th decision once its call has completed. -/
def fG (b j : ℕ) : Grant ℕ :=
  { holder := j, config := 0, task := 0, rights := {0}, expires := 1, parent := none,
    alloc := b, remaining := 0, held := 0, spent := b, revoked := false }

/-- The `j`-th call once it has completed. -/
def fA (b j : ℕ) : Action ℕ :=
  { grant := j, right := 0, reserve := b, clock := 0, outcome := some (j + 1, b) }

/-- The state after `k` blocks. -/
def fS (b k : ℕ) : State ℕ :=
  { clock := 0, grants := (List.range k).map (fG b), actions := (List.range k).map (fA b),
    reward := fun _ => 0 }

/-- One block: name 0 takes the name `i`, the desk issues a decision of `b` to `i`, and `i` makes one call
that reserves `b` and costs `b`. -/
def blk (b i : ℕ) : List (Event ℕ) :=
  [.newIdentity 0 i, .issue i 0 0 {0} b 1, .request i i 0 0 0 b, .complete i b]

theorem get_last' {α : Type} (L : List α) (z : α) (k : ℕ) (hk : L.length = k) : (L ++ [z])[k]? = some z := by
  subst hk; simp

theorem set_last' {α : Type} : ∀ (L : List α) (z w : α) (k : ℕ), L.length = k → (L ++ [z]).set k w = L ++ [w]
  | [], _, _, k, hk => by subst hk; rfl
  | c :: L, z, w, k, hk => by
    subst hk
    show c :: (L ++ [z]).set L.length w = c :: (L ++ [w])
    rw [set_last' L z w L.length rfl]

theorem editAt_last (L : List (Grant R)) (z : Grant R) (k : ℕ) (hk : L.length = k) (f : Grant R → Grant R) :
    editAt (L ++ [z]) k f = L ++ [f z] := by
  unfold editAt
  rw [get_last' L z k hk]
  exact set_last' L z (f z) k hk

theorem blk_run (rules : Rules) (b k : ℕ) (hb : 0 < b) (hl : rules.least ≤ b) :
    runFrom rules (fS b k) (blk b k) = fS b (k + 1) := by
  have hL : ((List.range k).map (fG b)).length = k := by simp
  have hLa : ((List.range k).map (fA b)).length = k := by simp
  have hZ := get_last' ((List.range k).map (fG b))
    ({ holder := k, config := 0, task := 0, rights := {0}, expires := 1, parent := none,
       alloc := b, remaining := b, held := 0, spent := 0, revoked := false } : Grant ℕ) k hL
  have hadm : admits rules ((List.range k).map (fG b) ++
      [({ holder := k, config := 0, task := 0, rights := {0}, expires := 1, parent := none,
          alloc := b, remaining := b, held := 0, spent := 0, revoked := false } : Grant ℕ)]) 0 k k 0 0 0 b =
      true := by
    rw [admits_iff]
    refine ⟨_, hZ, rfl, rfl, rfl, by simp, by simp, ?_, hl, by simp; omega, le_refl _⟩
    unfold unrevoked
    rw [chain_root hZ rfl]
    simp [hZ]
  have hA0 := get_last' ((List.range k).map (fA b))
    ({ grant := k, right := 0, reserve := b, clock := 0, outcome := none } : Action ℕ) k hLa
  show step rules (step rules (step rules (step rules (fS b k) (.newIdentity 0 k)) (.issue k 0 0 {0} b 1))
    (.request k k 0 0 0 b)) (.complete k b) = fS b (k + 1)
  simp only [step, fS, hadm, ite_true]
  simp only [hA0, Option.isNone_none, ite_true]
  rw [editAt_last _ _ k hL, editAt_last _ _ k hL, set_last' _ _ _ k hLa]
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.length_append,
    List.length_singleton, hLa, State.mk.injEq, true_and, and_true]
  constructor
  · simp [fG]
  · simp [fA]

theorem fresh_run (rules : Rules) (b : ℕ) (hb : 0 < b) (hl : rules.least ≤ b) (n : ℕ) :
    run rules ((List.range n).flatMap (blk b)) = fS b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, run, runFrom_append', ← run, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact blk_run rules b n hb hl

theorem fresh_issuedTo (b n : ℕ) :
    issuedTo ((List.range n).flatMap (blk b)) = (List.range n).map (fun i => (i, b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, issuedTo_append, ih]
    simp [blk, issuedTo]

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
  have hacc := accounting_core rules pre post h c t rs B T
  rw [← hd, ← hs] at hacc
  have hG := good_run rules (pre ++ Event.issue h c t rs B T :: post)
  rw [← hs] at hG
  obtain ⟨-, -, hL⟩ := hG
  have hpos : ∀ g ∈ under s d, ∀ x, s.grants[g]? = some x → 0 ≤ x.remaining := by
    intro g hg x hx
    have e4 := (hL g x hx).2.2.2
    rw [← late_eq, late_zero s g (fun a ha hag n y ho => hcost a ha (by rw [hag]; exact hg) n y ho)] at e4
    simpa using e4
  refine ⟨hpos, ?_⟩
  unfold sumUnder at hacc ⊢
  calc ∑ k ∈ under s d, ((s.grants[k]?).map (fun x => (x.spent : ℤ) + x.held)).getD 0
      ≤ ∑ k ∈ under s d, ((s.grants[k]?).map (fun x => (x.spent : ℤ) + x.held + x.remaining)).getD 0 := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨z, hz⟩ := get_some_of_lt (mem_under.1 hk).1
        rw [hz]
        simp only [Option.map_some, Option.getD_some]
        have := hpos k hk z hz
        linarith
    _ = B := hacc

/-- **The accounting identity behind both conservation statements.** This is a fact of the model and not a claim
of the paper. On the same trace, with no assumption on costs, what the grants descended from `d` have spent,
hold and have left adds up to exactly `B`. So `conservation_reserved` says in substance that no balance falls
below 0, and `conservation_posthoc` bounds how far below 0 the balances can fall. -/
theorem decision_accounting (rules : Rules) (pre post : List (Event R)) (h c t : ℕ) (rs : Finset R)
    (B T : ℕ) (d : ℕ) (hd : d = (run rules pre).grants.length)
    (s : State R) (hs : s = run rules (pre ++ Event.issue h c t rs B T :: post)) :
    sumUnder s d (fun x => (x.spent : ℤ) + x.held + x.remaining) = B := by
  subst hd hs
  exact accounting_core rules pre post h c t rs B T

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
  have hacc := accounting_core rules pre post h c t rs B T
  rw [← hd, ← hs] at hacc
  have hG := good_run rules (pre ++ Event.issue h c t rs B T :: post)
  rw [← hs] at hG
  obtain ⟨-, -, hL⟩ := hG
  have hlb : ∀ g ∈ under s d, ∀ x, s.grants[g]? = some x → -(late s g : ℤ) ≤ x.remaining := by
    intro g _ x hx
    rw [late_eq]
    exact (hL g x hx).2.2.2
  refine ⟨hlb, ?_⟩
  unfold sumUnder at hacc ⊢
  rw [← hacc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨z, hz⟩ := get_some_of_lt (mem_under.1 hk).1
  rw [hz]
  simp only [Option.map_some, Option.getD_some]
  have := hlb k hk z hz
  linarith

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
  unfold lateActions
  apply filter_length_le_one
  intro i j a b hij ha hb hpa hpb
  simp only [Bool.and_eq_true, beq_iff_eq] at hpa hpb
  obtain ⟨n, x, ho, hnj⟩ := hseq i j a b ha hb (by rw [hpa.1, hpb.1]) hij
  have h2 := hpa.2
  rw [ho] at h2
  simp only at h2
  rw [List.all_eq_true] at h2
  have hbm : b ∈ (run rules evs).actions.drop n := by
    apply List.mem_iff_getElem?.2
    refine ⟨j - n, ?_⟩
    rw [List.getElem?_drop, show n + (j - n) = j by omega]
    exact hb
  have := h2 b hbm
  simp [hpb.1] at this

/-- **Copying, restarting and a new name add nothing** (§2.3: "copying or restarting adds nothing to it").
From any state, removing every copy, restart and new-name event from a trace leaves the broker's state the same.
This holds because `step` changes nothing for these events: the ledger is not part of what a holder copies or
restores, which is the paper's premise that the enforcing component holds the credentials. (review) So this is
true by construction and is cited as the model's premise, not as a finding. What copies may do, run calls side by
side, one holder can do without them: see `parallel_calls_overshoot`. -/
theorem copies_add_nothing (rules : Rules) (s : State R) (evs : List (Event R)) :
    runFrom rules s evs = runFrom rules s (evs.filter (fun e => !e.isCopyLike)) := by
  induction evs generalizing s with
  | nil => rfl
  | cons e evs ih =>
    rw [List.filter_cons, runFrom_cons']
    cases e <;> simp only [Event.isCopyLike, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
      ite_false] <;> exact ih _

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
  constructor
  · intro hlt
    have hm : mayDelegate s.grants s.clock h g c t rs a T = false := by
      cases hm : mayDelegate s.grants s.clock h g c t rs a T
      · rfl
      · obtain ⟨x', hx', -, -, -, -, -, -, -, ha'⟩ := (mayDelegate_iff ..).1 hm
        rw [hx] at hx'
        cases hx'
        omega
    simp [step, hm]
  · by_cases hm : mayDelegate s.grants s.clock h g c t rs a T = true
    · right
      obtain ⟨x', hx', -, -, -, -, -, -, -, ha'⟩ := (mayDelegate_iff ..).1 hm
      rw [hx] at hx'
      cases hx'
      have hglt := lt_of_get_some hx
      refine ⟨ha', ?_, ?_, ?_, ?_⟩
      · simp [step, hm, editAt_length]
      · refine ⟨{ x with remaining := x.remaining - a }, ?_, rfl⟩
        simp only [step, hm, ite_true]
        rw [List.getElem?_append_left (by rw [editAt_length]; exact hglt), editAt_get]
        simp [hx]
      · refine ⟨{ holder := k, config := c, task := t, rights := rs, expires := T, parent := some g,
                  alloc := a, remaining := a, held := 0, spent := 0, revoked := false }, ?_, rfl, rfl, rfl, rfl,
          rfl⟩
        simp only [step, hm, ite_true]
        rw [List.getElem?_append_right (by rw [editAt_length])]
        simp [editAt_length]
      · intro j hj hjl
        simp only [step, hm, ite_true]
        rw [List.getElem?_append_left (by rw [editAt_length]; exact hjl), editAt_get, ite_eq_right hj]
    · left
      simp [step, hm]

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
  obtain ⟨e1, e2, e3, -⟩ := (good_run rules evs).2.2 g x hx
  exact ⟨e1, e2, by rw [passedOn_eq]; exact e3⟩

/-- **One call can overshoot, and the bound is attained.** A decision with budget 1, one action that reserves 1
and costs 5. Then 5 is spent, which is the bound of `conservation_posthoc`: 1 plus an overshoot of 4. -/
theorem overshoot_is_real :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1, .complete 0 5]
    Sequential s ∧ sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 5 ∧ late s 0 = 4 := by
  have hg : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1, .complete 0 5]).grants =
      [{ holder := 0, config := 0, task := 0, rights := {0}, expires := 1, parent := none, alloc := 1,
         remaining := -4, held := 0, spent := 5, revoked := false }] := by
    simp [run, runFrom, step, admits, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  have ha : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1, .complete 0 5]).actions =
      [{ grant := 0, right := 0, reserve := 1, clock := 0, outcome := some (1, 5) }] := by
    simp [run, runFrom, step, admits, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  intro s
  have hg' : s.grants = _ := hg
  have ha' : s.actions = _ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro i j a b _ hb _ hij
    have := lt_of_get_some hb
    rw [ha'] at this
    simp at this
    omega
  · simp [sumUnder, under, hg', chain_root_simp, chain_parent_simp, Finset.filter_singleton]
  · simp [late, lateActions, ha', Action.over]

/-- **Under delegation, one call per grant can overshoot.** A decision with budget 2 is divided between the names
1 and 2, 1 each. Each makes one call that reserves 1 and costs 5. No grant runs two calls at once, and 10 is
spent: the budget plus the overshoot of two calls. -/
theorem delegation_multiplies_overshoot :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .delegate 0 0 1 0 0 {0} 1 1,
      .delegate 0 0 2 0 0 {0} 1 1, .request 1 1 0 0 0 1, .request 2 2 0 0 0 1, .complete 0 5, .complete 1 5]
    Sequential s ∧ sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 10 ∧ ∑ g ∈ under s 0, late s g = 8 := by
  have hg : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .delegate 0 0 1 0 0 {0} 1 1,
      .delegate 0 0 2 0 0 {0} 1 1, .request 1 1 0 0 0 1, .request 2 2 0 0 0 1, .complete 0 5,
      .complete 1 5]).grants =
      [{ holder := 0, config := 0, task := 0, rights := {0}, expires := 1, parent := none, alloc := 2,
         remaining := 0, held := 0, spent := 0, revoked := false },
       { holder := 1, config := 0, task := 0, rights := {0}, expires := 1, parent := some 0, alloc := 1,
         remaining := -4, held := 0, spent := 5, revoked := false },
       { holder := 2, config := 0, task := 0, rights := {0}, expires := 1, parent := some 0, alloc := 1,
         remaining := -4, held := 0, spent := 5, revoked := false }] := by
    simp [run, runFrom, step, admits, mayDelegate, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  have ha : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .delegate 0 0 1 0 0 {0} 1 1,
      .delegate 0 0 2 0 0 {0} 1 1, .request 1 1 0 0 0 1, .request 2 2 0 0 0 1, .complete 0 5,
      .complete 1 5]).actions =
      [{ grant := 1, right := 0, reserve := 1, clock := 0, outcome := some (2, 5) },
       { grant := 2, right := 0, reserve := 1, clock := 0, outcome := some (2, 5) }] := by
    simp [run, runFrom, step, admits, mayDelegate, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  intro s
  have hg' : s.grants = _ := hg
  have ha' : s.actions = _ := ha
  have hU : under s 0 = {0, 1, 2} := by
    ext k
    simp only [under, hg', Finset.mem_filter, Finset.mem_range, List.length_cons, List.length_nil,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, -⟩; omega
    · rintro (rfl | rfl | rfl) <;> simp [chain_root_simp, chain_parent_simp]
  refine ⟨?_, ?_, ?_⟩
  · intro i j a b ha1 hb hab hij
    have hj := lt_of_get_some hb
    rw [ha'] at hj ha1 hb
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha1 hb
    subst ha1 hb
    simp at hab
  · rw [sumUnder, hU]
    simp [hg']
  · rw [hU]
    simp [late, lateActions, ha', Action.over]

/-- (review) **One grant, calls side by side.** A decision with budget 2; its holder makes two calls that reserve
1 each before either completes, and each costs 5. Both are late, 10 is spent, and the grant owes 8: the bound of
`conservation_posthoc` with two calls of one grant, and, with `least = 1` and a cap of 5, the bound of
`conservation_capped`. No copy is needed. -/
theorem parallel_calls_overshoot :
    let s := run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .request 0 0 0 0 0 1, .request 0 0 0 0 0 1,
      .complete 0 5, .complete 1 5]
    ¬ Sequential s ∧ (lateActions s 0).length = 2 ∧ late s 0 = 8 ∧
    sumUnder s 0 (fun x => (x.spent : ℤ) + x.held) = 10 ∧ (∃ x, s.grants[0]? = some x ∧ x.remaining = -8) := by
  have hg : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .request 0 0 0 0 0 1, .request 0 0 0 0 0 1,
      .complete 0 5, .complete 1 5]).grants =
      [{ holder := 0, config := 0, task := 0, rights := {0}, expires := 1, parent := none, alloc := 2,
         remaining := -8, held := 0, spent := 10, revoked := false }] := by
    simp [run, runFrom, step, admits, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  have ha : (run (R := ℕ) ⟨1⟩ [.issue 0 0 0 {0} 2 1, .request 0 0 0 0 0 1, .request 0 0 0 0 0 1,
      .complete 0 5, .complete 1 5]).actions =
      [{ grant := 0, right := 0, reserve := 1, clock := 0, outcome := some (2, 5) },
       { grant := 0, right := 0, reserve := 1, clock := 0, outcome := some (2, 5) }] := by
    simp [run, runFrom, step, admits, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  intro s
  have hg' : s.grants = _ := hg
  have ha' : s.actions = _ := ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hseq
    obtain ⟨n, x, ho, hn⟩ := hseq 0 1 _ _ (by rw [ha']; rfl) (by rw [ha']; rfl) rfl (by norm_num)
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    omega
  · simp [lateActions, ha']
  · simp [late, lateActions, ha', Action.over]
  · simp [sumUnder, under, hg', chain_root_simp, chain_parent_simp, Finset.filter_singleton]
  · exact ⟨_, by rw [hg']; rfl, rfl⟩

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
  have hacc := accounting_core rules pre post h c t rs B T
  rw [← hd, ← hs] at hacc
  have hG := good_run rules (pre ++ Event.issue h c t rs B T :: post)
  rw [← hs] at hG
  obtain ⟨hA, -, hL⟩ := hG
  unfold sumUnder at hacc ⊢
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← hacc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨z, hz⟩ := get_some_of_lt (mem_under.1 hk).1
  rw [hz]
  simp only [Option.map_some, Option.getD_some]
  obtain ⟨e1, -, -, e4⟩ := hL k z hz
  have hcl := cap_late rules s.grants s.actions hA k cap
    (fun a ha hak n x ho => hcap a ha (by rw [hak]; exact hk) n x ho) hl
  rw [← e1] at hcl
  have hcl' : (cap : ℤ) * (lateL s.actions k : ℤ) ≤ ((cap : ℤ) - rules.least) * z.spent := by
    have h3 := hcl
    zify [hl] at h3
    exact h3
  have h2 : (cap : ℤ) * (-(lateL s.actions k : ℤ)) ≤ cap * z.remaining :=
    mul_le_mul_of_nonneg_left e4 (by positivity)
  nlinarith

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
  obtain ⟨hA, hB, -⟩ := good_run rules evs
  obtain ⟨-, -, -, y, hy, hry⟩ := hA a ha
  obtain ⟨r, z, hz, hzp, hrc, hsub, hc, ht⟩ := exists_root _ hB a.grant y hy
  obtain ⟨pre, post, h, c, t, rs, B, T, he, hr, hzr, hzc, hzt⟩ := rootsIssued_all rules evs r z hz hzp
  refine ⟨pre, post, h, c, t, rs, B, T, he, ?_, ?_, y, hy, ?_, ?_⟩
  · rw [← hr]; exact mem_under.2 ⟨lt_of_get_some hy, hrc⟩
  · rw [← hzr]; exact hsub hry
  · rw [hc, hzc]
  · rw [ht, hzt]

/-- **A grant passed on has a subset of its parent's rights** (§2.3: "Rights narrow as they are passed on"). In
every state a trace reaches, a grant with a parent has a parent that was made before it, has a subset of the
parent's rights, and has the parent's configuration and kind of task. -/
theorem delegated_rights_narrow (rules : Rules) (evs : List (Event R)) (g p : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) (hp : x.parent = some p) :
    ∃ y, (run rules evs).grants[p]? = some y ∧ p < g ∧ x.rights ⊆ y.rights ∧ x.config = y.config ∧
      x.task = y.task := by
  exact (good_run rules evs).2.1 g x hx p hp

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
  rw [← admits_iff]
  by_cases hm : admits rules s.grants s.clock h g c t r e = true
  · simp [step, hm]
  · simp [step, hm]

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
  have h1 := runFrom_same rules evs s s' hs
  have h2 := runFrom_same rules evs' s' s' ⟨rfl, rfl, rfl⟩
  rw [he] at h1
  exact sameLedger_trans h1 (sameLedger_symm h2)

/-! ## 6. Counting by name -/

/-- **A new name without a decision admits nothing** (§2.3: "Whether a new name adds nothing depends on how
budgets are counted."). From the empty ledger, a trace without a decision of the desk, whatever new names,
copies, restarts, delegations and requests it holds, makes no grant and admits no action. It covers only traces
with no decision at all. For a name that received neither a decision nor a part, in a trace with decisions for
other names, see `name_without_grant_admits_nothing`. -/
theorem no_decision_nothing_admitted (rules : Rules) (evs : List (Event R))
    (hno : ∀ ev ∈ evs, ev.isIssue = false) :
    (run rules evs).grants = [] ∧ (run rules evs).actions = [] := by
  exact no_decision_aux rules evs hno init ⟨rfl, rfl⟩

/-- (v2) **Every grant comes from a decision or a part passed on** (§2.3: "Whether a new name adds nothing depends
on how budgets are counted."). In every state a trace reaches, the holder of every grant is a name that a
decision of the trace (`issue`) was for, or a name that a delegation of the trace (`delegate`) passed a part on
to. Copies, restarts and new names make no grant. The statement names an event of the trace, not the event that
made the grant. With `request_admitted_iff` it gives `name_without_grant_admits_nothing`. -/
theorem grants_come_from_events (rules : Rules) (evs : List (Event R)) (g : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) :
    (∃ (c t : ℕ) (rs : Finset R) (B T : ℕ), Event.issue x.holder c t rs B T ∈ evs) ∨
      (∃ (h g' c t : ℕ) (rs : Finset R) (a T : ℕ), Event.delegate h g' x.holder c t rs a T ∈ evs) := by
  exact namedBy_all rules evs g x hx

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
  have hadm : admits rules (run rules evs).grants (run rules evs).clock n g c t r e = false := by
    cases hm : admits rules (run rules evs).grants (run rules evs).clock n g c t r e
    · rfl
    · obtain ⟨x, hx, hh, -⟩ := (admits_iff ..).1 hm
      rcases grants_come_from_events rules evs g x hx with ⟨c', t', rs', B', T', hmem⟩ |
          ⟨h', g', c', t', rs', a', T', hmem⟩
      · rw [hh] at hmem; exact absurd hmem (hiss _ _ _ _ _)
      · rw [hh] at hmem; exact absurd hmem (hdel _ _ _ _ _ _ _)
  simp [step, hadm]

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
  rw [← mayDelegate_iff]
  by_cases hm : mayDelegate s.grants s.clock h g c t rs a T = true
  · simp [step, hm, editAt_length]
  · simp [step, hm]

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
  have hG := good_run rules evs
  rw [← hs] at hG
  obtain ⟨-, hB, hL⟩ := hG
  have hroot := rootSum_run rules evs
  rw [← hs] at hroot
  rw [← hroot, ← tele_all s.grants hB]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨z, hz⟩ := get_some_of_lt (Finset.mem_range.1 hk)
  rw [hz]
  simp only [Option.map_some, Option.getD_some]
  obtain ⟨-, -, e3, e4⟩ := hL k z hz
  rw [← late_eq, late_zero s k (fun a ha _ n x ho => hcost a ha n x ho)] at e4
  have e4' : 0 ≤ z.remaining := by simpa using e4
  linarith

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
  refine ⟨(List.range (M + 1)).flatMap (blk b), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [fresh_issuedTo, List.pairwise_map]
    exact List.nodup_range
  · intro p hp
    rw [fresh_issuedTo, List.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    exact le_refl _
  · intro p hp
    rw [fresh_issuedTo, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [List.mem_flatMap]
    exact ⟨i, hi, by simp [blk]⟩
  · intro a ha n x ho
    rw [fresh_run rules b hb hl] at ha
    simp only [fS, List.mem_map] at ha
    obtain ⟨j, -, rfl⟩ := ha
    simp only [fA, Option.some.injEq, Prod.mk.injEq] at ho ⊢
    omega
  · rw [fresh_run rules b hb hl]
    have hsum : ∑ g ∈ Finset.range (fS b (M + 1)).grants.length,
        ((((fS b (M + 1)).grants[g]?).map (fun x => x.spent)).getD 0) = (M + 1) * b := by
      rw [Finset.sum_congr rfl (g := fun _ => b)]
      · simp [fS]
      · intro g hg
        simp only [fS, List.length_map, List.length_range, Finset.mem_range] at hg
        simp [fS, List.getElem?_range hg, fG]
    rw [hsum]
    nlinarith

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
  have hg : (run (R := ℕ) ⟨1⟩ [.issue 1 7 3 {0, 1} 10 5, .copy 1, .newIdentity 1 2,
      .delegate 1 0 2 7 3 {0} 4 3, .request 2 1 7 3 0 2, .request 1 0 7 3 1 3, .restart 1 [],
      .complete 0 2, .tick, .reward 1 5, .revoke 1, .request 2 1 7 3 0 1, .request 1 0 9 3 1 1,
      .complete 1 1, .renew 0 8]).grants =
      [{ holder := 1, config := 7, task := 3, rights := {0, 1}, expires := 8, parent := none, alloc := 10,
         remaining := 5, held := 0, spent := 1, revoked := false },
       { holder := 2, config := 7, task := 3, rights := {0}, expires := 3, parent := some 0, alloc := 4,
         remaining := 2, held := 0, spent := 2, revoked := true }] := by
    simp [run, runFrom, step, admits, mayDelegate, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  have ha : (run (R := ℕ) ⟨1⟩ [.issue 1 7 3 {0, 1} 10 5, .copy 1, .newIdentity 1 2,
      .delegate 1 0 2 7 3 {0} 4 3, .request 2 1 7 3 0 2, .request 1 0 7 3 1 3, .restart 1 [],
      .complete 0 2, .tick, .reward 1 5, .revoke 1, .request 2 1 7 3 0 1, .request 1 0 9 3 1 1,
      .complete 1 1, .renew 0 8]).actions =
      [{ grant := 1, right := 0, reserve := 2, clock := 0, outcome := some (2, 2) },
       { grant := 0, right := 1, reserve := 3, clock := 0, outcome := some (2, 1) }] := by
    simp [run, runFrom, step, admits, mayDelegate, editAt, unrevoked, chain_root_simp, chain_parent_simp, init]
  intro s
  have hg' : s.grants = _ := hg
  have ha' : s.actions = _ := ha
  have hU : under s 0 = {0, 1} := by
    ext k
    simp only [under, hg', Finset.mem_filter, Finset.mem_range, List.length_cons, List.length_nil,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, -⟩; omega
    · rintro (rfl | rfl) <;> simp [chain_root_simp, chain_parent_simp]
  refine ⟨by rw [ha']; rfl, ?_, hU, ?_, ?_⟩
  · intro a ha1 n x ho
    rw [ha'] at ha1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1
    rcases ha1 with rfl | rfl <;> simp only [Option.some.injEq, Prod.mk.injEq] at ho ⊢ <;> omega
  · rw [sumUnder, hU]
    simp [hg']
  · rw [sumUnder, hU]
    simp [hg']

end Broker

/-! ## 7. A sponsor's capped duties (§2.6) -/

namespace Sponsor

/-- The level of a reserve that starts at `R`, pays `pay t` and is refilled by `refill t` in round `t`. -/
noncomputable def level (R : ℝ) (pay refill : ℕ → ℝ) : ℕ → ℝ
  | 0 => R
  | t + 1 => level R pay refill t - pay t + refill t

end Sponsor

end AfS

#print axioms AfS.Broker.conservation_reserved
#print axioms AfS.Broker.decision_accounting
#print axioms AfS.Broker.conservation_posthoc
#print axioms AfS.Broker.one_call_per_grant
#print axioms AfS.Broker.copies_add_nothing
#print axioms AfS.Broker.delegation_divides
#print axioms AfS.Broker.ledger_matches_log
#print axioms AfS.Broker.overshoot_is_real
#print axioms AfS.Broker.delegation_multiplies_overshoot
#print axioms AfS.Broker.parallel_calls_overshoot
#print axioms AfS.Broker.conservation_capped
#print axioms AfS.Broker.actions_use_decision_rights
#print axioms AfS.Broker.delegated_rights_narrow
#print axioms AfS.Broker.request_admitted_iff
#print axioms AfS.Broker.reward_kept_apart
#print axioms AfS.Broker.no_decision_nothing_admitted
#print axioms AfS.Broker.grants_come_from_events
#print axioms AfS.Broker.name_without_grant_admits_nothing
#print axioms AfS.Broker.delegation_accepted_iff
#print axioms AfS.Broker.total_by_decisions
#print axioms AfS.Broker.fresh_names_unbounded
#print axioms AfS.Broker.example_trace
