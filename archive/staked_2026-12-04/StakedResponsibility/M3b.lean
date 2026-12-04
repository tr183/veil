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

/-
Proofs_M3b_v2.lean: the proofs of part B of milestone 3 (sections 3, 4 and 7, and the instances `example_revocation`
and `example_expiry`). The header above, the imports, every definition and structure, and every statement below are
copied word for word from Statements_M3_v2.lean (sha256 26605b65...). The other theorems of that file are proved in
Proofs_M3a_v2.lean and are left out here. Helper definitions and lemmas are marked "(helper)" or named `b_...`.
-/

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


/-! ## Helper lemmas (part B) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem b_chain_none {gs : List (Grant R)} {g : ℕ} (h : gs[g]? = none) : chain gs g = [g] := by
  rw [chain, h]

theorem b_chain_root {gs : List (Grant R)} {g : ℕ} {x : Grant R} (h : gs[g]? = some x)
    (hp : x.parent = none) : chain gs g = [g] := by
  rw [chain, h]; simp [hp]

theorem b_chain_child {gs : List (Grant R)} {g p : ℕ} {x : Grant R} (h : gs[g]? = some x)
    (hp : x.parent = some p) (hlt : p < g) : chain gs g = g :: chain gs p := by
  rw [chain, h]; simp [hp, hlt]

theorem b_chain_bad {gs : List (Grant R)} {g p : ℕ} {x : Grant R} (h : gs[g]? = some x)
    (hp : x.parent = some p) (hlt : ¬ p < g) : chain gs g = [g] := by
  rw [chain, h]; simp [hp, hlt]

theorem b_mem_chain {gs : List (Grant R)} {g j : ℕ} :
    j ∈ chain gs g ↔ j = g ∨ ∃ x p, gs[g]? = some x ∧ x.parent = some p ∧ p < g ∧ j ∈ chain gs p := by
  cases h : gs[g]? with
  | none => rw [b_chain_none h]; simp
  | some x =>
    cases hp : x.parent with
    | none => rw [b_chain_root h hp]; simp [hp]
    | some p =>
      by_cases hlt : p < g
      · rw [b_chain_child h hp hlt]; simp [hp, hlt]
      · rw [b_chain_bad h hp hlt]; simp [hp, hlt]

theorem b_mem_chain_self (gs : List (Grant R)) (g : ℕ) : g ∈ chain gs g :=
  b_mem_chain.2 (Or.inl rfl)

theorem b_mem_chain_le (gs : List (Grant R)) : ∀ g j, j ∈ chain gs g → j ≤ g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro j hj
    rcases b_mem_chain.1 hj with h | ⟨x, p, _, _, hlt, hj'⟩
    · omega
    · have := ih p hlt j hj'; omega

theorem b_chain_ext {gs gs' : List (Grant R)}
    (h : ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∃ x' : Grant R, gs'[j]? = some x' ∧ x'.parent = x.parent) :
    ∀ g, g < gs.length → chain gs' g = chain gs g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    have hx : gs[g]? = some gs[g] := List.getElem?_eq_getElem hg
    obtain ⟨x', hx', hpx⟩ := h g _ hx
    cases hp : gs[g].parent with
    | none => rw [b_chain_root hx hp, b_chain_root hx' (hpx.trans hp)]
    | some p =>
      by_cases hlt : p < g
      · rw [b_chain_child hx hp hlt, b_chain_child hx' (hpx.trans hp) hlt, ih p hlt (by omega)]
      · rw [b_chain_bad hx hp hlt, b_chain_bad hx' (hpx.trans hp) hlt]

theorem b_editAt_length (gs : List (Grant R)) (g : ℕ) (f : Grant R → Grant R) :
    (editAt gs g f).length = gs.length := by
  unfold editAt; split <;> simp

theorem b_editAt_get (gs : List (Grant R)) (g j : ℕ) (f : Grant R → Grant R) :
    (editAt gs g f)[j]? = if j = g then (gs[j]?).map f else gs[j]? := by
  unfold editAt
  split
  · rename_i x hx
    by_cases hj : j = g
    · subst hj
      obtain ⟨hl, hx'⟩ := List.getElem?_eq_some_iff.1 hx
      simp [hl, hx']
    · simp [hj, List.getElem?_set, Ne.symm hj]
  · rename_i hx
    by_cases hj : j = g
    · subst hj; simp [hx]
    · simp [hj]

theorem b_editAt_some {gs : List (Grant R)} {g j : ℕ} {f : Grant R → Grant R} {x' : Grant R}
    (h : (editAt gs g f)[j]? = some x') : ∃ x, gs[j]? = some x ∧ x' = if j = g then f x else x := by
  rw [b_editAt_get] at h
  by_cases hj : j = g
  · simp only [hj, if_true] at h ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨x, hx, rfl⟩
  · simp only [hj, if_false] at h ⊢
    exact ⟨x', h, rfl⟩

theorem b_lt_of_some {α : Type} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) : j < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem b_append_some {α : Type} {l : List α} {z x : α} {j : ℕ} (h : (l ++ [z])[j]? = some x) :
    (j < l.length ∧ l[j]? = some x) ∨ (j = l.length ∧ x = z) := by
  by_cases hj : j < l.length
  · left; rw [List.getElem?_append_left hj] at h; exact ⟨hj, h⟩
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have hl : j - l.length < 1 := by
      have := b_lt_of_some h; simpa using this
    have : j - l.length = 0 := by omega
    rw [this] at h; simp at h; exact ⟨by omega, h.symm⟩

theorem b_runFrom_cons (rules : Rules) (s : State R) (e : Event R) (evs : List (Event R)) :
    runFrom rules s (e :: evs) = runFrom rules (step rules s e) evs := rfl

theorem b_runFrom_append (rules : Rules) (s : State R) (l₁ l₂ : List (Event R)) :
    runFrom rules s (l₁ ++ l₂) = runFrom rules (runFrom rules s l₁) l₂ := by
  simp [runFrom, List.foldl_append]

theorem b_run_append (rules : Rules) (l₁ l₂ : List (Event R)) :
    run rules (l₁ ++ l₂) = runFrom rules (run rules l₁) l₂ := b_runFrom_append rules init l₁ l₂

/-- (helper) The grants of `gs'` extend those of `gs`: none removed, parents kept, a revocation kept, terms not
shortened. -/
def BGExt (gs gs' : List (Grant R)) : Prop :=
  gs.length ≤ gs'.length ∧ ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∃ x' : Grant R, gs'[j]? = some x' ∧
    x'.parent = x.parent ∧ (x.revoked = true → x'.revoked = true) ∧ x.expires ≤ x'.expires

/-- (helper) No term of `gs` is changed in `gs'`. -/
def BGFix (gs gs' : List (Grant R)) : Prop :=
  ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∃ x' : Grant R, gs'[j]? = some x' ∧ x'.expires = x.expires

/-- (helper) The log `l'` extends the log `l`: no action removed, grant, reservation and clock kept, a completed
action unchanged. -/
def BLExt (l l' : List (Action R)) : Prop :=
  l.length ≤ l'.length ∧ ∀ (i : ℕ) (a : Action R), l[i]? = some a → ∃ b : Action R, l'[i]? = some b ∧
    b.grant = a.grant ∧ b.reserve = a.reserve ∧ b.clock = a.clock ∧ (a.outcome.isSome = true → b = a)

theorem b_gext_refl (gs : List (Grant R)) : BGExt gs gs :=
  ⟨le_refl _, fun _ x hx => ⟨x, hx, rfl, id, le_refl _⟩⟩

theorem b_gext_trans {g₁ g₂ g₃ : List (Grant R)} (h₁ : BGExt g₁ g₂) (h₂ : BGExt g₂ g₃) : BGExt g₁ g₃ := by
  refine ⟨h₁.1.trans h₂.1, fun j x hx => ?_⟩
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := h₁.2 j x hx
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := h₂.2 j y hy
  exact ⟨z, hz, hz1.trans hy1, fun h => hz2 (hy2 h), hy3.trans hz3⟩

theorem b_gext_editAt {gs : List (Grant R)} {g : ℕ} {f : Grant R → Grant R}
    (hf : ∀ y, (f y).parent = y.parent ∧ (y.revoked = true → (f y).revoked = true) ∧ y.expires ≤ (f y).expires) :
    BGExt gs (editAt gs g f) := by
  refine ⟨by rw [b_editAt_length], fun j x hx => ?_⟩
  rw [b_editAt_get]
  by_cases hj : j = g
  · subst hj
    exact ⟨f x, by simp [hx], (hf x).1, (hf x).2.1, (hf x).2.2⟩
  · simp only [hj, if_false]
    exact ⟨x, hx, rfl, id, le_refl _⟩

theorem b_gext_append {gs : List (Grant R)} {z : Grant R} : BGExt gs (gs ++ [z]) := by
  refine ⟨by simp, fun j x hx => ⟨x, ?_, rfl, id, le_refl _⟩⟩
  rw [List.getElem?_append_left (b_lt_of_some hx)]; exact hx

theorem b_gfix_refl (gs : List (Grant R)) : BGFix gs gs := fun _ x hx => ⟨x, hx, rfl⟩

theorem b_gfix_trans {g₁ g₂ g₃ : List (Grant R)} (h₁ : BGFix g₁ g₂) (h₂ : BGFix g₂ g₃) : BGFix g₁ g₃ := by
  intro j x hx
  obtain ⟨y, hy, hy1⟩ := h₁ j x hx
  obtain ⟨z, hz, hz1⟩ := h₂ j y hy
  exact ⟨z, hz, hz1.trans hy1⟩

theorem b_gfix_editAt {gs : List (Grant R)} {g : ℕ} {f : Grant R → Grant R}
    (hf : ∀ y, (f y).expires = y.expires) : BGFix gs (editAt gs g f) := by
  intro j x hx
  rw [b_editAt_get]
  by_cases hj : j = g
  · subst hj
    exact ⟨f x, by simp [hx], hf x⟩
  · simp only [hj, if_false]
    exact ⟨x, hx, rfl⟩

theorem b_gfix_append {gs : List (Grant R)} {z : Grant R} : BGFix gs (gs ++ [z]) := by
  intro j x hx
  refine ⟨x, ?_, rfl⟩
  rw [List.getElem?_append_left (b_lt_of_some hx)]; exact hx

theorem b_lext_refl (l : List (Action R)) : BLExt l l :=
  ⟨le_refl _, fun _ a ha => ⟨a, ha, rfl, rfl, rfl, fun _ => rfl⟩⟩

theorem b_lext_trans {l₁ l₂ l₃ : List (Action R)} (h₁ : BLExt l₁ l₂) (h₂ : BLExt l₂ l₃) : BLExt l₁ l₃ := by
  refine ⟨h₁.1.trans h₂.1, fun i a ha => ?_⟩
  obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ := h₁.2 i a ha
  obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ := h₂.2 i b hb
  refine ⟨c, hc, hc1.trans hb1, hc2.trans hb2, hc3.trans hb3, fun h => ?_⟩
  have hba := hb4 h
  subst hba
  exact hc4 h

theorem b_lext_append {l : List (Action R)} {b : Action R} : BLExt l (l ++ [b]) := by
  refine ⟨by simp, fun i a ha => ⟨a, ?_, rfl, rfl, rfl, fun _ => rfl⟩⟩
  rw [List.getElem?_append_left (b_lt_of_some ha)]; exact ha

theorem b_lext_set {l : List (Action R)} {i : ℕ} {a v : Action R} (hi : l[i]? = some a)
    (ha : a.outcome = none) (hv : v.grant = a.grant ∧ v.reserve = a.reserve ∧ v.clock = a.clock) :
    BLExt l (l.set i v) := by
  refine ⟨by simp, fun j c hc => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [hi] at hc
    obtain rfl : a = c := Option.some.inj hc
    have hl := b_lt_of_some hi
    exact ⟨v, by simp [hl], hv.1, hv.2.1, hv.2.2, fun h => by simp [ha] at h⟩
  · exact ⟨c, by simp [Ne.symm hj, hc], rfl, rfl, rfl, fun _ => rfl⟩

theorem b_mayDelegate {gs : List (Grant R)} {clock h g c t : ℕ} {rs : Finset R} {a T : ℕ}
    (hm : mayDelegate gs clock h g c t rs a T = true) :
    ∃ x, gs[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ rs ⊆ x.rights ∧ T ≤ x.expires ∧
      clock < x.expires ∧ unrevoked gs g = true ∧ (a : ℤ) ≤ x.remaining := by
  unfold mayDelegate at hm
  split at hm
  · rename_i x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hm
    exact ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · simp at hm

theorem b_admits {rules : Rules} {gs : List (Grant R)} {clock h g c t : ℕ} {r : R} {e : ℕ}
    (hm : admits rules gs clock h g c t r e = true) :
    ∃ x, gs[g]? = some x ∧ x.holder = h ∧ x.config = c ∧ x.task = t ∧ r ∈ x.rights ∧
      clock < x.expires ∧ unrevoked gs g = true ∧ rules.least ≤ e ∧ 0 < x.remaining ∧
      (e : ℤ) ≤ x.remaining := by
  unfold admits at hm
  split at hm
  · rename_i x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hm
    exact ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · simp at hm

theorem b_step_gext (rules : Rules) (s : State R) (ev : Event R) :
    BGExt s.grants (step rules s ev).grants := by
  cases ev with
  | issue h c t rs b T => exact b_gext_append
  | renew g T =>
    simp only [step]
    split
    · split
      · exact b_gext_editAt (fun y => ⟨rfl, id, le_max_left _ _⟩)
      · exact b_gext_refl _
    · exact b_gext_refl _
  | revoke g => exact b_gext_editAt (fun y => ⟨rfl, fun _ => rfl, le_refl _⟩)
  | delegate h g k c t rs a T =>
    simp only [step]; split
    · refine b_gext_trans (b_gext_editAt ?_) b_gext_append
      intro y; exact ⟨rfl, id, le_refl _⟩
    · exact b_gext_refl _
  | copy _ => exact b_gext_refl _
  | restart _ _ => exact b_gext_refl _
  | newIdentity _ _ => exact b_gext_refl _
  | request h g c t r e =>
    simp only [step]; split
    · exact b_gext_editAt (fun y => ⟨rfl, id, le_refl _⟩)
    · exact b_gext_refl _
  | complete i x =>
    simp only [step]; split
    · split
      · exact b_gext_editAt (fun y => ⟨rfl, id, le_refl _⟩)
      · exact b_gext_refl _
    · exact b_gext_refl _
  | tick => exact b_gext_refl _
  | reward n v => exact b_gext_refl _

theorem b_step_gfix (rules : Rules) (s : State R) (ev : Event R) (hev : ev.isRenew = false) :
    BGFix s.grants (step rules s ev).grants := by
  cases ev with
  | issue h c t rs b T => exact b_gfix_append
  | renew g T => simp [Event.isRenew] at hev
  | revoke g => exact b_gfix_editAt (fun y => rfl)
  | delegate h g k c t rs a T =>
    simp only [step]; split
    · refine b_gfix_trans (b_gfix_editAt ?_) b_gfix_append
      intro y; rfl
    · exact b_gfix_refl _
  | copy _ => exact b_gfix_refl _
  | restart _ _ => exact b_gfix_refl _
  | newIdentity _ _ => exact b_gfix_refl _
  | request h g c t r e =>
    simp only [step]; split
    · exact b_gfix_editAt (fun y => rfl)
    · exact b_gfix_refl _
  | complete i x =>
    simp only [step]; split
    · split
      · exact b_gfix_editAt (fun y => rfl)
      · exact b_gfix_refl _
    · exact b_gfix_refl _
  | tick => exact b_gfix_refl _
  | reward n v => exact b_gfix_refl _

theorem b_step_lext (rules : Rules) (s : State R) (ev : Event R) :
    BLExt s.actions (step rules s ev).actions := by
  cases ev with
  | request h g c t r e =>
    simp only [step]; split
    · exact b_lext_append
    · exact b_lext_refl _
  | complete i x =>
    simp only [step]; split
    · rename_i a ha
      split
      · rename_i hn
        exact b_lext_set ha (Option.isNone_iff_eq_none.1 hn) ⟨rfl, rfl, rfl⟩
      · exact b_lext_refl _
    · exact b_lext_refl _
  | renew g T =>
    simp only [step]
    split
    · split
      · exact b_lext_refl _
      · exact b_lext_refl _
    · exact b_lext_refl _
  | delegate h g k c t rs a T =>
    simp only [step]; split
    · exact b_lext_refl _
    · exact b_lext_refl _
  | issue => exact b_lext_refl _
  | revoke => exact b_lext_refl _
  | copy _ => exact b_lext_refl _
  | restart _ _ => exact b_lext_refl _
  | newIdentity _ _ => exact b_lext_refl _
  | tick => exact b_lext_refl _
  | reward n v => exact b_lext_refl _

theorem b_step_clock (rules : Rules) (s : State R) (ev : Event R) : s.clock ≤ (step rules s ev).clock := by
  cases ev with
  | request h g c t r e =>
    simp only [step]; split <;> exact le_refl _
  | complete i x =>
    simp only [step]; split
    · split <;> exact le_refl _
    · exact le_refl _
  | renew g T =>
    simp only [step]
    split
    · split <;> exact le_refl _
    · exact le_refl _
  | delegate h g k c t rs a T =>
    simp only [step]; split <;> exact le_refl _
  | tick => exact Nat.le_succ _
  | issue => exact le_refl _
  | revoke => exact le_refl _
  | copy _ => exact le_refl _
  | restart _ _ => exact le_refl _
  | newIdentity _ _ => exact le_refl _
  | reward n v => exact le_refl _

theorem b_step_newgrant (rules : Rules) (s : State R) (ev : Event R) (k : ℕ) (z : Grant R)
    (hz : (step rules s ev).grants[k]? = some z) (hk : s.grants.length ≤ k) :
    k = s.grants.length ∧ (z.parent = none ∨ ∃ g x, z.parent = some g ∧ s.grants[g]? = some x ∧
      s.clock < x.expires ∧ unrevoked s.grants g = true ∧ z.expires ≤ x.expires) := by
  have hlen : ∀ (gs : List (Grant R)), gs.length = s.grants.length → gs[k]? = some z → False := by
    intro gs hgs h
    have := b_lt_of_some h
    omega
  cases ev with
  | issue h c t rs b T =>
    rcases b_append_some hz with ⟨hk', _⟩ | ⟨rfl, rfl⟩
    · omega
    · exact ⟨rfl, Or.inl rfl⟩
  | delegate h g k' c t rs a T =>
    simp only [step] at hz
    split at hz
    · rename_i hm
      obtain ⟨x, hx, -, -, -, -, hT, hc, hu, -⟩ := b_mayDelegate hm
      rcases b_append_some hz with ⟨hk', _⟩ | ⟨hk', rfl⟩
      · rw [b_editAt_length] at hk'; omega
      · rw [b_editAt_length] at hk'
        exact ⟨hk', Or.inr ⟨g, x, rfl, hx, hc, hu, hT⟩⟩
    · exact (hlen _ rfl hz).elim
  | renew g T =>
    simp only [step] at hz
    split at hz
    · split at hz
      · exact (hlen _ (b_editAt_length _ _ _) hz).elim
      · exact (hlen _ rfl hz).elim
    · exact (hlen _ rfl hz).elim
  | revoke g => exact (hlen _ (b_editAt_length _ _ _) hz).elim
  | request h g c t r e =>
    simp only [step] at hz
    split at hz
    · exact (hlen _ (b_editAt_length _ _ _) hz).elim
    · exact (hlen _ rfl hz).elim
  | complete i x =>
    simp only [step] at hz
    split at hz
    · split at hz
      · exact (hlen _ (b_editAt_length _ _ _) hz).elim
      · exact (hlen _ rfl hz).elim
    · exact (hlen _ rfl hz).elim
  | copy _ => exact (hlen _ rfl hz).elim
  | restart _ _ => exact (hlen _ rfl hz).elim
  | newIdentity _ _ => exact (hlen _ rfl hz).elim
  | tick => exact (hlen _ rfl hz).elim
  | reward n v => exact (hlen _ rfl hz).elim

theorem b_step_newaction (rules : Rules) (s : State R) (ev : Event R) (i : ℕ) (a : Action R)
    (ha : (step rules s ev).actions[i]? = some a) (hi : s.actions.length ≤ i) :
    i = s.actions.length ∧ a.clock = s.clock ∧ rules.least ≤ a.reserve ∧
      ∃ x, s.grants[a.grant]? = some x ∧ s.clock < x.expires ∧ unrevoked s.grants a.grant = true := by
  have hlen : ∀ (l : List (Action R)), l.length = s.actions.length → l[i]? = some a → False := by
    intro l hl h
    have := b_lt_of_some h
    omega
  cases ev with
  | request h g c t r e =>
    simp only [step] at ha
    split at ha
    · rename_i hm
      obtain ⟨x, hx, -, -, -, -, hc, hu, hl, -, -⟩ := b_admits hm
      rcases b_append_some ha with ⟨hi', _⟩ | ⟨hi', rfl⟩
      · omega
      · exact ⟨hi', rfl, hl, x, hx, hc, hu⟩
    · exact (hlen _ rfl ha).elim
  | complete i' x =>
    simp only [step] at ha
    split at ha
    · split at ha
      · exact (hlen _ (by simp) ha).elim
      · exact (hlen _ rfl ha).elim
    · exact (hlen _ rfl ha).elim
  | delegate h g k' c t rs a' T =>
    simp only [step] at ha
    split at ha
    · exact (hlen _ rfl ha).elim
    · exact (hlen _ rfl ha).elim
  | renew g T =>
    simp only [step] at ha
    split at ha
    · split at ha
      · exact (hlen _ rfl ha).elim
      · exact (hlen _ rfl ha).elim
    · exact (hlen _ rfl ha).elim
  | issue => exact (hlen _ rfl ha).elim
  | revoke g => exact (hlen _ rfl ha).elim
  | copy _ => exact (hlen _ rfl ha).elim
  | restart _ _ => exact (hlen _ rfl ha).elim
  | newIdentity _ _ => exact (hlen _ rfl ha).elim
  | tick => exact (hlen _ rfl ha).elim
  | reward n v => exact (hlen _ rfl ha).elim

/-- (helper) `passedOn`, read from a ledger. -/
def pOn (gs : List (Grant R)) (g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range gs.length,
    match gs[k]? with
    | some z => if z.parent = some g then z.alloc else 0
    | none => 0

theorem b_passedOn (s : State R) (g : ℕ) : passedOn s g = pOn s.grants g := rfl

theorem b_editAt_cases {gs : List (Grant R)} {g j : ℕ} {f : Grant R → Grant R} {x' : Grant R}
    (h : (editAt gs g f)[j]? = some x') :
    ∃ x, gs[j]? = some x ∧ ((j = g ∧ x' = f x) ∨ (j ≠ g ∧ x' = x)) := by
  obtain ⟨x, hx, hx'⟩ := b_editAt_some h
  by_cases hj : j = g
  · rw [if_pos hj] at hx'; exact ⟨x, hx, Or.inl ⟨hj, hx'⟩⟩
  · rw [if_neg hj] at hx'; exact ⟨x, hx, Or.inr ⟨hj, hx'⟩⟩

theorem b_editAt_of_some {gs : List (Grant R)} {g j : ℕ} {f : Grant R → Grant R} {x : Grant R}
    (h : gs[j]? = some x) : (editAt gs g f)[j]? = some (if j = g then f x else x) := by
  rw [b_editAt_get]
  by_cases hj : j = g
  · subst hj; simp [h]
  · simp [hj, h]

theorem b_pOn_editAt {gs : List (Grant R)} {g : ℕ} {f : Grant R → Grant R}
    (hf : ∀ y, (f y).parent = y.parent ∧ (f y).alloc = y.alloc) (j : ℕ) :
    pOn (editAt gs g f) j = pOn gs j := by
  unfold pOn
  rw [b_editAt_length]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [b_editAt_get]
  by_cases hk : k = g
  · rw [if_pos hk]
    cases h : gs[k]? with
    | none => simp
    | some y => simp [(hf y).1, (hf y).2]
  · rw [if_neg hk]

theorem b_pOn_append (gs : List (Grant R)) (z : Grant R) (j : ℕ) :
    pOn (gs ++ [z]) j = pOn gs j + (if z.parent = some j then z.alloc else 0) := by
  unfold pOn
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [List.getElem?_append_left (Finset.mem_range.1 hk)]
  · simp

theorem b_pOn_fresh (gs : List (Grant R))
    (hpo : ∀ (k : ℕ) (x : Grant R), gs[k]? = some x → ∀ p, x.parent = some p → p < k) :
    pOn gs gs.length = 0 := by
  unfold pOn
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  cases h : gs[k]? with
  | none => rfl
  | some x =>
    dsimp only
    rw [if_neg]
    intro hp
    have := hpo k x h _ hp
    omega

theorem b_po_editAt {gs : List (Grant R)} {g : ℕ} {f : Grant R → Grant R}
    (hpo : ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∀ p, x.parent = some p →
      p < j ∧ ∃ y : Grant R, gs[p]? = some y ∧ x.expires ≤ y.expires)
    (hpar : ∀ y, (f y).parent = y.parent) (hexp : ∀ y, y.expires ≤ (f y).expires)
    (hroot : ∀ y, gs[g]? = some y → y.parent = none ∨ (f y).expires = y.expires) :
    ∀ (j : ℕ) (x : Grant R), (editAt gs g f)[j]? = some x → ∀ p, x.parent = some p →
      p < j ∧ ∃ y : Grant R, (editAt gs g f)[p]? = some y ∧ x.expires ≤ y.expires := by
  intro j x' hx' p hp
  obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
  have hpx : x.parent = some p := by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [← hpar]; exact hp
    · exact hp
  obtain ⟨hlt, y, hy, hxy⟩ := hpo j x hx p hpx
  refine ⟨hlt, _, b_editAt_of_some hy, ?_⟩
  have hy' : y.expires ≤ (if p = g then f y else y).expires := by
    split_ifs
    · exact hexp y
    · exact le_refl _
  rcases hc with ⟨hjg, rfl⟩ | ⟨_, rfl⟩
  · subst hjg
    rcases hroot x hx with h0 | h0
    · rw [hpx] at h0; cases h0
    · rw [h0]; exact hxy.trans hy'
  · exact hxy.trans hy'

theorem b_po_append {gs : List (Grant R)} {z : Grant R}
    (hpo : ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∀ p, x.parent = some p →
      p < j ∧ ∃ y : Grant R, gs[p]? = some y ∧ x.expires ≤ y.expires)
    (hz : ∀ p, z.parent = some p → ∃ y : Grant R, gs[p]? = some y ∧ z.expires ≤ y.expires) :
    ∀ (j : ℕ) (x : Grant R), (gs ++ [z])[j]? = some x → ∀ p, x.parent = some p →
      p < j ∧ ∃ y : Grant R, (gs ++ [z])[p]? = some y ∧ x.expires ≤ y.expires := by
  intro j x hx p hp
  rcases b_append_some hx with ⟨hj, hx'⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hlt, y, hy, hxy⟩ := hpo j x hx' p hp
    exact ⟨hlt, y, by rw [List.getElem?_append_left (b_lt_of_some hy)]; exact hy, hxy⟩
  · obtain ⟨y, hy, hzy⟩ := hz p hp
    exact ⟨b_lt_of_some hy, y, by rw [List.getElem?_append_left (b_lt_of_some hy)]; exact hy, hzy⟩

theorem b_sum_append {α : Type} (l : List α) (b : α) (p : α → Bool) (f : α → ℕ) :
    (((l ++ [b]).filter p).map f).sum = ((l.filter p).map f).sum + (if p b then f b else 0) := by
  simp only [List.filter_append, List.map_append, List.sum_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp

theorem b_sum_set {α : Type} (l : List α) (i : ℕ) (a v : α) (hi : l[i]? = some a) (p : α → Bool)
    (f : α → ℕ) :
    (((l.set i v).filter p).map f).sum + (if p a then f a else 0) =
      ((l.filter p).map f).sum + (if p v then f v else 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons c l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [List.set_cons_zero, List.filter_cons]
      split <;> split <;> simp <;> omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := ih i hi
      simp only [List.set_cons_succ, List.filter_cons]
      split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

theorem b_sum_filter_false {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ)
    (h : ∀ b ∈ l, p b = false) : ((l.filter p).map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filter_cons, if_neg (by simp [h c (by simp)])]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- (helper) The invariants of every state that a trace reaches. -/
structure BInv (rules : Rules) (s : State R) : Prop where
  po : ∀ (j : ℕ) (x : Grant R), s.grants[j]? = some x → ∀ p, x.parent = some p →
    p < j ∧ ∃ y : Grant R, s.grants[p]? = some y ∧ x.expires ≤ y.expires
  act : ∀ a ∈ s.actions, a.grant < s.grants.length ∧ rules.least ≤ a.reserve
  spent : ∀ (j : ℕ) (x : Grant R), s.grants[j]? = some x →
    x.spent = ((s.actions.filter (fun a => a.grant == j)).map Action.cost).sum
  held : ∀ (j : ℕ) (x : Grant R), s.grants[j]? = some x →
    x.held = ((s.actions.filter (fun a => a.grant == j && a.outcome.isNone)).map Action.reserve).sum
  bal : ∀ (j : ℕ) (x : Grant R), s.grants[j]? = some x →
    x.remaining + x.held + (pOn s.grants j : ℤ) + x.spent = x.alloc
  cap : ∀ (j : ℕ) (x : Grant R), s.grants[j]? = some x → x.held + pOn s.grants j ≤ x.alloc

theorem b_inv_congr {rules : Rules} {s s' : State R} (hI : BInv rules s) (hg : s'.grants = s.grants)
    (ha : s'.actions = s.actions) : BInv rules s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  constructor <;> simp only [hg, ha] <;> assumption

theorem b_inv_meta {rules : Rules} {s : State R} (hI : BInv rules s) (g : ℕ) (f : Grant R → Grant R)
    (hf : ∀ y, (f y).parent = y.parent ∧ (f y).alloc = y.alloc ∧ (f y).remaining = y.remaining ∧
       (f y).held = y.held ∧ (f y).spent = y.spent ∧ y.expires ≤ (f y).expires)
    (hroot : ∀ y, s.grants[g]? = some y → y.parent = none ∨ (f y).expires = y.expires) :
    BInv rules { s with grants := editAt s.grants g f } := by
  have hpe : ∀ j, pOn (editAt s.grants g f) j = pOn s.grants j :=
    b_pOn_editAt (fun y => ⟨(hf y).1, (hf y).2.1⟩)
  constructor
  · exact b_po_editAt hI.po (fun y => (hf y).1) (fun y => (hf y).2.2.2.2.2) hroot
  · intro b hb
    dsimp only at hb ⊢
    rw [b_editAt_length]; exact hI.act b hb
  · intro j x' hx'
    dsimp only at hx' ⊢
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h', (hf x).2.2.2.2.1]; exact hI.spent j x hx
    · rw [h']; exact hI.spent j x hx
  · intro j x' hx'
    dsimp only at hx' ⊢
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h', (hf x).2.2.2.1]; exact hI.held j x hx
    · rw [h']; exact hI.held j x hx
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h', (hf x).2.2.1, (hf x).2.2.2.1, (hf x).2.2.2.2.1, (hf x).2.1]; exact hI.bal j x hx
    · rw [h']; exact hI.bal j x hx
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h', (hf x).2.2.2.1, (hf x).2.1]; exact hI.cap j x hx
    · rw [h']; exact hI.cap j x hx

theorem b_inv_issue {rules : Rules} {s : State R} (hI : BInv rules s) (z : Grant R)
    (hz : z.parent = none ∧ z.remaining = z.alloc ∧ z.held = 0 ∧ z.spent = 0) :
    BInv rules { s with grants := s.grants ++ [z] } := by
  have hpz : ∀ j, pOn (s.grants ++ [z]) j = pOn s.grants j := by
    intro j; rw [b_pOn_append]; simp [hz.1]
  have hfresh : pOn s.grants s.grants.length = 0 :=
    b_pOn_fresh s.grants (fun k x hx p hp => (hI.po k x hx p hp).1)
  have hnone : ∀ (q : Action R → Bool) (f : Action R → ℕ),
      ((s.actions.filter (fun a => a.grant == s.grants.length && q a)).map f).sum = 0 :=
    fun q f => b_sum_filter_false _ _ _ (fun a ha => by
      have := (hI.act a ha).1; simp; omega)
  have hnone' : ∀ (f : Action R → ℕ),
      ((s.actions.filter (fun a => a.grant == s.grants.length)).map f).sum = 0 :=
    fun f => b_sum_filter_false _ _ _ (fun a ha => by
      have := (hI.act a ha).1; simp; omega)
  constructor
  · exact b_po_append hI.po (fun p hp => by rw [hz.1] at hp; cases hp)
  · intro a ha
    dsimp only at ha ⊢
    have := hI.act a ha
    simp only [List.length_append, List.length_singleton]
    omega
  · intro j x hx
    dsimp only at hx ⊢
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · exact hI.spent j x hx'
    · rw [hj, hnone', h', hz.2.2.2]
  · intro j x hx
    dsimp only at hx ⊢
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · exact hI.held j x hx'
    · rw [hj, hnone, h', hz.2.2.1]
  · intro j x hx
    dsimp only at hx ⊢
    rw [hpz]
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · exact hI.bal j x hx'
    · rw [hj, hfresh, h', hz.2.1, hz.2.2.1, hz.2.2.2]; simp
  · intro j x hx
    dsimp only at hx ⊢
    rw [hpz]
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · exact hI.cap j x hx'
    · rw [hj, hfresh, h', hz.2.2.1]; simp

theorem b_inv_delegate {rules : Rules} {s : State R} (hI : BInv rules s) (g a : ℕ) (x0 : Grant R)
    (hx0 : s.grants[g]? = some x0) (ha : (a : ℤ) ≤ x0.remaining) (z : Grant R)
    (hz : z.parent = some g ∧ z.alloc = a ∧ z.remaining = a ∧ z.held = 0 ∧ z.spent = 0 ∧
      z.expires ≤ x0.expires) :
    BInv rules { s with
      grants := editAt s.grants g (fun y => { y with remaining := y.remaining - a }) ++ [z] } := by
  have hlt : g < s.grants.length := b_lt_of_some hx0
  have hlenE : (editAt s.grants g (fun y => { y with remaining := y.remaining - a })).length =
      s.grants.length := b_editAt_length _ _ _
  have hpe : ∀ j, pOn (editAt s.grants g (fun y => { y with remaining := y.remaining - a })) j =
      pOn s.grants j := b_pOn_editAt (fun y => ⟨rfl, rfl⟩)
  have hpz : ∀ j, pOn (editAt s.grants g (fun y => { y with remaining := y.remaining - a }) ++ [z]) j =
      pOn s.grants j + (if j = g then a else 0) := by
    intro j
    rw [b_pOn_append, hpe, hz.1, hz.2.1]
    by_cases hj : j = g
    · simp [hj]
    · simp [hj, Ne.symm hj]
  have hfresh : pOn s.grants s.grants.length = 0 :=
    b_pOn_fresh s.grants (fun k x hx p hp => (hI.po k x hx p hp).1)
  have hnone : ∀ (q : Action R → Bool) (f : Action R → ℕ),
      ((s.actions.filter (fun a => a.grant == s.grants.length && q a)).map f).sum = 0 :=
    fun q f => b_sum_filter_false _ _ _ (fun a ha => by
      have := (hI.act a ha).1; simp; omega)
  have hnone' : ∀ (f : Action R → ℕ),
      ((s.actions.filter (fun a => a.grant == s.grants.length)).map f).sum = 0 :=
    fun f => b_sum_filter_false _ _ _ (fun a ha => by
      have := (hI.act a ha).1; simp; omega)
  constructor
  · refine b_po_append (b_po_editAt hI.po (fun y => rfl) (fun y => le_refl _) (fun y _ => Or.inr rfl)) ?_
    intro p hp
    rw [hz.1] at hp
    obtain rfl : g = p := Option.some.inj hp
    refine ⟨_, b_editAt_of_some hx0, ?_⟩
    rw [if_pos rfl]; exact hz.2.2.2.2.2
  · intro b hb
    dsimp only at hb ⊢
    have := (hI.act b hb)
    simp only [List.length_append, List.length_singleton, hlenE]
    omega
  · intro j x hx
    dsimp only at hx ⊢
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · obtain ⟨y, hy, hc⟩ := b_editAt_cases hx'
      rcases hc with ⟨_, h''⟩ | ⟨_, h''⟩
      · rw [h'']; exact hI.spent j y hy
      · rw [h'']; exact hI.spent j y hy
    · rw [hlenE] at hj; rw [hj, hnone', h', hz.2.2.2.2.1]
  · intro j x hx
    dsimp only at hx ⊢
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · obtain ⟨y, hy, hc⟩ := b_editAt_cases hx'
      rcases hc with ⟨_, h''⟩ | ⟨_, h''⟩
      · rw [h'']; exact hI.held j y hy
      · rw [h'']; exact hI.held j y hy
    · rw [hlenE] at hj; rw [hj, hnone, h', hz.2.2.2.1]
  · intro j x hx
    dsimp only at hx ⊢
    rw [hpz]
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · obtain ⟨y, hy, hc⟩ := b_editAt_cases hx'
      have hb := hI.bal j y hy
      rcases hc with ⟨hjg, h''⟩ | ⟨hjg, h''⟩
      · rw [h'', if_pos hjg]; dsimp only; push_cast; omega
      · rw [h'', if_neg hjg]; simpa using hb
    · rw [hlenE] at hj
      subst hj
      rw [if_neg (by omega), hfresh, h', hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.1]; simp
  · intro j x hx
    dsimp only at hx ⊢
    rw [hpz]
    rcases b_append_some hx with ⟨_, hx'⟩ | ⟨hj, h'⟩
    · obtain ⟨y, hy, hc⟩ := b_editAt_cases hx'
      have hb := hI.bal j y hy
      have hcap := hI.cap j y hy
      rcases hc with ⟨hjg, h''⟩ | ⟨hjg, h''⟩
      · rw [h'', if_pos hjg]; dsimp only
        have hyx : y = x0 := by rw [hjg, hx0] at hy; exact (Option.some.inj hy).symm
        subst hyx
        omega
      · rw [h'', if_neg hjg]; simpa using hcap
    · rw [hlenE] at hj
      subst hj
      rw [if_neg (by omega), hfresh, h', hz.2.2.2.1]; simp

theorem b_inv_request {rules : Rules} {s : State R} (hI : BInv rules s) (g e : ℕ) (x0 : Grant R)
    (hx0 : s.grants[g]? = some x0) (he : (e : ℤ) ≤ x0.remaining) (hl : rules.least ≤ e) (b : Action R)
    (hb : b.grant = g ∧ b.reserve = e ∧ b.outcome = none) :
    BInv rules { s with
      grants := editAt s.grants g (fun y => { y with remaining := y.remaining - e, held := y.held + e }),
      actions := s.actions ++ [b] } := by
  have hlt : g < s.grants.length := b_lt_of_some hx0
  have hpe : ∀ j, pOn (editAt s.grants g
      (fun y => { y with remaining := y.remaining - e, held := y.held + e })) j = pOn s.grants j :=
    b_pOn_editAt (fun y => ⟨rfl, rfl⟩)
  have hcb : Action.cost b = 0 := by simp [Action.cost, hb.2.2]
  constructor
  · exact b_po_editAt hI.po (fun y => rfl) (fun y => le_refl _) (fun y _ => Or.inr rfl)
  · intro c hc
    dsimp only at hc ⊢
    rw [b_editAt_length]
    rcases List.mem_append.1 hc with hc | hc
    · exact hI.act c hc
    · rw [List.mem_singleton.1 hc, hb.1, hb.2.1]; exact ⟨hlt, hl⟩
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [b_sum_append, hcb]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have := hI.spent j x hx
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h']; simpa using this
    · rw [h']; simpa using this
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [b_sum_append]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have := hI.held j x hx
    rcases hc with ⟨hj, h'⟩ | ⟨hj, h'⟩
    · rw [h', hb.1, hb.2.1, hb.2.2]; subst hj; simp [this]
    · rw [h', hb.1, hb.2.2]; simp [this, Ne.symm hj]
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have := hI.bal j x hx
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h']; dsimp only; push_cast; omega
    · rw [h']; exact this
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have h1 := hI.bal j x hx
    have h2 := hI.cap j x hx
    rcases hc with ⟨hj, h'⟩ | ⟨_, h'⟩
    · rw [h']; dsimp only
      have hxx : x = x0 := by rw [hj, hx0] at hx; exact (Option.some.inj hx).symm
      subst hxx
      omega
    · rw [h']; exact h2

theorem b_inv_complete {rules : Rules} {s : State R} (hI : BInv rules s) (i c : ℕ) (a : Action R)
    (hi : s.actions[i]? = some a) (ha : a.outcome = none) (v : Action R)
    (hv : v.grant = a.grant ∧ v.reserve = a.reserve ∧ v.outcome = some (s.actions.length, c)) :
    BInv rules { s with
      grants := editAt s.grants a.grant (fun y => { y with
        remaining := y.remaining + a.reserve - c, held := y.held - a.reserve, spent := y.spent + c }),
      actions := s.actions.set i v } := by
  have hmem : a ∈ s.actions := List.mem_of_getElem? hi
  have hpe : ∀ j, pOn (editAt s.grants a.grant (fun y => { y with
        remaining := y.remaining + a.reserve - c, held := y.held - a.reserve, spent := y.spent + c })) j =
      pOn s.grants j := b_pOn_editAt (fun y => ⟨rfl, rfl⟩)
  have hca : Action.cost a = 0 := by simp [Action.cost, ha]
  have hcv : Action.cost v = c := by simp [Action.cost, hv.2.2]
  have hS : ∀ j, (((s.actions.set i v).filter (fun b => b.grant == j)).map Action.cost).sum =
      ((s.actions.filter (fun b => b.grant == j)).map Action.cost).sum + (if a.grant = j then c else 0) := by
    intro j
    have := b_sum_set s.actions i a v hi (fun b => b.grant == j) Action.cost
    simp only [hca, hcv, hv.1, ite_self, add_zero, beq_iff_eq] at this
    exact this
  have hH : ∀ j, (((s.actions.set i v).filter (fun b => b.grant == j && b.outcome.isNone)).map
      Action.reserve).sum + (if a.grant = j then a.reserve else 0) =
      ((s.actions.filter (fun b => b.grant == j && b.outcome.isNone)).map Action.reserve).sum := by
    intro j
    have := b_sum_set s.actions i a v hi (fun b => b.grant == j && b.outcome.isNone) Action.reserve
    simpa [ha, hv.2.2] using this
  constructor
  · exact b_po_editAt hI.po (fun y => rfl) (fun y => le_refl _) (fun y _ => Or.inr rfl)
  · intro b hb
    dsimp only at hb ⊢
    rw [b_editAt_length]
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hI.act b hb
    · rw [hv.1, hv.2.1]; exact hI.act a hmem
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hS]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have := hI.spent j x hx
    rcases hc with ⟨hj, h'⟩ | ⟨hj, h'⟩
    · rw [h', if_pos hj.symm]; dsimp only; rw [this]
    · rw [h', if_neg (Ne.symm hj)]; simpa using this
  · intro j x' hx'
    dsimp only at hx' ⊢
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have h1 := hI.held j x hx
    have h2 := hH j
    rcases hc with ⟨hj, h'⟩ | ⟨hj, h'⟩
    · rw [h']; dsimp only; rw [if_pos hj.symm] at h2; omega
    · rw [h']; rw [if_neg (Ne.symm hj)] at h2; omega
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have h0 := hI.bal j x hx
    have h1 := hI.held j x hx
    have h2 := hH j
    rcases hc with ⟨hj, h'⟩ | ⟨hj, h'⟩
    · rw [h']; dsimp only; rw [if_pos hj.symm] at h2
      have : a.reserve ≤ x.held := by omega
      push_cast [this]
      omega
    · rw [h']; exact h0
  · intro j x' hx'
    dsimp only at hx' ⊢
    rw [hpe]
    obtain ⟨x, hx, hc⟩ := b_editAt_cases hx'
    have h0 := hI.cap j x hx
    rcases hc with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h']; dsimp only; omega
    · rw [h']; exact h0

theorem b_inv_step {rules : Rules} {s : State R} (hI : BInv rules s) (ev : Event R) :
    BInv rules (step rules s ev) := by
  cases ev with
  | issue h c t rs b T =>
    simp only [step]
    refine b_inv_issue hI _ ?_
    exact ⟨rfl, rfl, rfl, rfl⟩
  | renew g T =>
    simp only [step]
    split
    · rename_i x hx
      split
      · rename_i hn
        refine b_inv_meta hI g _ ?_ ?_
        · intro y; exact ⟨rfl, rfl, rfl, rfl, rfl, le_max_left _ _⟩
        · intro y hy
          left
          rw [hx] at hy
          obtain rfl := Option.some.inj hy
          exact Option.isNone_iff_eq_none.1 hn
      · exact hI
    · exact hI
  | revoke g =>
    simp only [step]
    refine b_inv_meta hI g _ ?_ ?_
    · intro y; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    · intro y _; right; rfl
  | delegate h g k c t rs a T =>
    simp only [step]; split
    · rename_i hm
      obtain ⟨x0, hx0, -, -, -, -, hT, -, -, ha⟩ := b_mayDelegate hm
      refine b_inv_delegate hI g a x0 hx0 ha _ ?_
      exact ⟨rfl, rfl, rfl, rfl, rfl, hT⟩
    · exact hI
  | request h g c t r e =>
    simp only [step]; split
    · rename_i hm
      obtain ⟨x0, hx0, -, -, -, -, -, -, hl, -, he⟩ := b_admits hm
      refine b_inv_request hI g e x0 hx0 he hl _ ?_
      exact ⟨rfl, rfl, rfl⟩
    · exact hI
  | complete i c =>
    simp only [step]; split
    · rename_i a ha
      split
      · rename_i hn
        refine b_inv_complete hI i c a ha (Option.isNone_iff_eq_none.1 hn) _ ?_
        exact ⟨rfl, rfl, rfl⟩
      · exact hI
    · exact hI
  | copy _ => exact hI
  | restart _ _ => exact hI
  | newIdentity _ _ => exact hI
  | tick => exact b_inv_congr hI rfl rfl
  | reward n v => exact b_inv_congr hI rfl rfl

theorem b_inv_init (rules : Rules) : BInv rules (init : State R) := by
  constructor <;> simp [init]

theorem b_inv_runFrom {rules : Rules} {s : State R} (hI : BInv rules s) (evs : List (Event R)) :
    BInv rules (runFrom rules s evs) := by
  induction evs generalizing s with
  | nil => exact hI
  | cons e evs ih => rw [b_runFrom_cons]; exact ih (b_inv_step hI e)

theorem b_inv_run (rules : Rules) (evs : List (Event R)) : BInv rules (run rules evs) :=
  b_inv_runFrom (b_inv_init rules) evs

theorem b_runFrom_rel (rules : Rules) (s : State R) (evs : List (Event R)) :
    BGExt s.grants (runFrom rules s evs).grants ∧ BLExt s.actions (runFrom rules s evs).actions ∧
      s.clock ≤ (runFrom rules s evs).clock := by
  induction evs generalizing s with
  | nil => exact ⟨b_gext_refl _, b_lext_refl _, le_refl _⟩
  | cons e evs ih =>
    rw [b_runFrom_cons]
    obtain ⟨h1, h2, h3⟩ := ih (step rules s e)
    exact ⟨b_gext_trans (b_step_gext rules s e) h1, b_lext_trans (b_step_lext rules s e) h2,
      (b_step_clock rules s e).trans h3⟩

theorem b_runFrom_gfix (rules : Rules) (s : State R) (evs : List (Event R))
    (h : ∀ ev ∈ evs, ev.isRenew = false) : BGFix s.grants (runFrom rules s evs).grants := by
  induction evs generalizing s with
  | nil => exact b_gfix_refl _
  | cons e evs ih =>
    rw [b_runFrom_cons]
    exact b_gfix_trans (b_step_gfix rules s e (h e (by simp)))
      (ih _ (fun ev hev => h ev (by simp [hev])))

theorem b_mem_under {s : State R} {d k : ℕ} :
    k ∈ under s d ↔ k < s.grants.length ∧ d ∈ chain s.grants k := by
  simp [under]

theorem b_chain_gext {gs gs' : List (Grant R)} (h : BGExt gs gs') {k : ℕ} (hk : k < gs.length) :
    chain gs' k = chain gs k :=
  b_chain_ext (fun j x hx => let ⟨x', h1, h2, _⟩ := h.2 j x hx; ⟨x', h1, h2⟩) k hk

theorem b_under_mono {s s' : State R} (h : BGExt s.grants s'.grants) {d k : ℕ} (hk : k ∈ under s d) :
    k ∈ under s' d := by
  rw [b_mem_under] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h.1, by rw [b_chain_gext h hk.1]; exact hk.2⟩

theorem b_under_back {s s' : State R} (h : BGExt s.grants s'.grants) {d k : ℕ} (hk : k ∈ under s' d)
    (hlt : k < s.grants.length) : k ∈ under s d := by
  rw [b_mem_under] at hk ⊢
  exact ⟨hlt, by rw [← b_chain_gext h hlt]; exact hk.2⟩

theorem b_chain_expires {gs : List (Grant R)}
    (hpo : ∀ (j : ℕ) (x : Grant R), gs[j]? = some x → ∀ p, x.parent = some p →
      p < j ∧ ∃ y : Grant R, gs[p]? = some y ∧ x.expires ≤ y.expires) :
    ∀ g d (y : Grant R), d ∈ chain gs g → gs[g]? = some y →
      ∃ z : Grant R, gs[d]? = some z ∧ y.expires ≤ z.expires := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro d y hd hy
    rcases b_mem_chain.1 hd with h | ⟨x, p, hx, hp, hlt, hd'⟩
    · subst h; exact ⟨y, hy, le_refl _⟩
    · rw [hy] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨_, w, hw, hyw⟩ := hpo g y hy p hp
      obtain ⟨z, hz, hwz⟩ := ih p hlt d w hd' hw
      exact ⟨z, hz, hyw.trans hwz⟩

theorem b_unrevoked_false {gs : List (Grant R)} {k d : ℕ} {y : Grant R} (hd : d ∈ chain gs k)
    (hy : gs[d]? = some y) (hr : y.revoked = true) : unrevoked gs k = false := by
  unfold unrevoked
  by_contra hc
  simp only [Bool.not_eq_false, List.all_eq_true] at hc
  have := hc d hd
  simp [hy, hr] at this

theorem b_unrevoked_root {gs : List (Grant R)} {g : ℕ} {y : Grant R} (hy : gs[g]? = some y)
    (hp : y.parent = none) : unrevoked gs g = !y.revoked := by
  unfold unrevoked
  rw [b_chain_root hy hp]
  simp [hy]

theorem b_frozen_step {rules : Rules} {d L n : ℕ} {s : State R} (ev : Event R) (hI : BInv rules s)
    (hblock : ∀ k ∈ under s d, ∀ y : Grant R, s.grants[k]? = some y →
      y.expires ≤ s.clock ∨ unrevoked s.grants k = false)
    (hd : d < s.grants.length)
    (h1 : ∀ k ∈ under s d, k < L)
    (h2 : ∀ i (a : Action R), s.actions[i]? = some a → n ≤ i → a.grant ∉ under s d) :
    (∀ k ∈ under (step rules s ev) d, k < L) ∧
    (∀ i (a : Action R), (step rules s ev).actions[i]? = some a → n ≤ i →
      a.grant ∉ under (step rules s ev) d) := by
  have hg := b_step_gext rules s ev
  have hl := b_step_lext rules s ev
  constructor
  · intro k hk
    by_cases hks : k < s.grants.length
    · exact h1 k (b_under_back hg hk hks)
    · exfalso
      have hk' := b_mem_under.1 hk
      have hz : (step rules s ev).grants[k]? = some (step rules s ev).grants[k] :=
        List.getElem?_eq_getElem hk'.1
      obtain ⟨hkeq, hpar⟩ := b_step_newgrant rules s ev k _ hz (by omega)
      rcases hpar with hpn | ⟨g, x, hpg, hx, hcl, hu, -⟩
      · rw [b_chain_root hz hpn] at hk'
        have := List.mem_singleton.1 hk'.2
        omega
      · have hglt : g < s.grants.length := b_lt_of_some hx
        rw [b_chain_child hz hpg (by omega)] at hk'
        rcases List.mem_cons.1 hk'.2 with h | h
        · omega
        · rw [b_chain_gext hg hglt] at h
          have hgu : g ∈ under s d := b_mem_under.2 ⟨hglt, h⟩
          rcases hblock g hgu x hx with h' | h'
          · omega
          · rw [hu] at h'; cases h'
  · intro i a ha hi hau
    by_cases his : i < s.actions.length
    · have ha0 : s.actions[i]? = some s.actions[i] := List.getElem?_eq_getElem his
      obtain ⟨b, hb, hbg, -, -, -⟩ := hl.2 i _ ha0
      rw [ha] at hb
      obtain rfl := Option.some.inj hb
      have hlt := (hI.act _ (List.mem_of_getElem? ha0)).1
      rw [hbg] at hau
      exact h2 i _ ha0 hi (b_under_back hg hau hlt)
    · obtain ⟨-, -, -, x, hx, hcl, hu⟩ := b_step_newaction rules s ev i a ha (by omega)
      have hglt : a.grant < s.grants.length := b_lt_of_some hx
      rcases hblock a.grant (b_under_back hg hau hglt) x hx with h' | h'
      · omega
      · rw [hu] at h'; cases h'

theorem b_frozen {rules : Rules} (d L n : ℕ) (Q : State R → Prop)
    (hB : ∀ st : State R, BInv rules st → Q st → ∀ k ∈ under st d, ∀ y : Grant R,
      st.grants[k]? = some y → y.expires ≤ st.clock ∨ unrevoked st.grants k = false)
    (post : List (Event R))
    (hQ : ∀ (st : State R) ev, ev ∈ post → BInv rules st → Q st → Q (step rules st ev)) :
    ∀ st : State R, BInv rules st → Q st → d < st.grants.length →
      (∀ k ∈ under st d, k < L) →
      (∀ i (a : Action R), st.actions[i]? = some a → n ≤ i → a.grant ∉ under st d) →
      (∀ k ∈ under (runFrom rules st post) d, k < L) ∧
      (∀ i (a : Action R), (runFrom rules st post).actions[i]? = some a → n ≤ i →
        a.grant ∉ under (runFrom rules st post) d) := by
  induction post with
  | nil => intro st _ _ _ h1 h2; exact ⟨h1, h2⟩
  | cons e post ih =>
    intro st hI hQs hd h1 h2
    rw [b_runFrom_cons]
    obtain ⟨h1', h2'⟩ := b_frozen_step e hI (hB st hI hQs) hd h1 h2
    exact ih (fun st' ev hev => hQ st' ev (List.mem_cons_of_mem _ hev)) (step rules st e)
      (b_inv_step hI e) (hQ st e (by simp) hI hQs)
      (lt_of_lt_of_le hd (b_step_gext rules st e).1) h1' h2'

theorem b_clock_step {rules : Rules} {d X n : ℕ} {s : State R} (ev : Event R) (hI : BInv rules s)
    (hX : ∃ z : Grant R, s.grants[d]? = some z ∧ z.expires = X)
    (hP : ∀ i (a : Action R), s.actions[i]? = some a → n ≤ i → a.grant ∈ under s d → a.clock < X) :
    ∀ i (a : Action R), (step rules s ev).actions[i]? = some a → n ≤ i →
      a.grant ∈ under (step rules s ev) d → a.clock < X := by
  have hg := b_step_gext rules s ev
  have hl := b_step_lext rules s ev
  intro i a ha hi hau
  by_cases his : i < s.actions.length
  · have ha0 : s.actions[i]? = some s.actions[i] := List.getElem?_eq_getElem his
    obtain ⟨b, hb, hbg, -, hbc, -⟩ := hl.2 i _ ha0
    rw [ha] at hb
    obtain rfl := Option.some.inj hb
    have hlt := (hI.act _ (List.mem_of_getElem? ha0)).1
    rw [hbg] at hau
    rw [hbc]
    exact hP i _ ha0 hi (b_under_back hg hau hlt)
  · obtain ⟨-, hac, -, x, hx, hcl, -⟩ := b_step_newaction rules s ev i a ha (by omega)
    have hglt : a.grant < s.grants.length := b_lt_of_some hx
    have hau' := b_mem_under.1 (b_under_back hg hau hglt)
    obtain ⟨z, hz, hxz⟩ := b_chain_expires hI.po a.grant d x hau'.2 hx
    obtain ⟨z', hz', hz'X⟩ := hX
    rw [hz] at hz'
    obtain rfl := Option.some.inj hz'
    rw [hac]; omega

theorem b_renew_free {rules : Rules} (d X n : ℕ) (post : List (Event R))
    (hpost : ∀ ev ∈ post, ev.isRenew = false) :
    ∀ st : State R, BInv rules st → (∃ z : Grant R, st.grants[d]? = some z ∧ z.expires = X) →
      (∀ i (a : Action R), st.actions[i]? = some a → n ≤ i → a.grant ∈ under st d → a.clock < X) →
      ∀ i (a : Action R), (runFrom rules st post).actions[i]? = some a → n ≤ i →
        a.grant ∈ under (runFrom rules st post) d → a.clock < X := by
  induction post with
  | nil => intro st _ _ hP; exact hP
  | cons e post ih =>
    intro st hI hX hP
    rw [b_runFrom_cons]
    refine ih (fun ev hev => hpost ev (List.mem_cons_of_mem _ hev)) (step rules st e)
      (b_inv_step hI e) ?_ (b_clock_step e hI hX hP)
    obtain ⟨z, hz, hzX⟩ := hX
    obtain ⟨z', hz', hz'e⟩ := b_step_gfix rules st e (hpost e (by simp)) d z hz
    exact ⟨z', hz', hz'e.trans hzX⟩

theorem b_sum_filter_range {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum =
      ∑ i ∈ Finset.range l.length, ((l[i]?).map (fun a => if p a then f a else 0)).getD 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [← ih]
    by_cases hp : p c
    · simp [hp]; omega
    · simp [hp]

theorem b_cost_settled {s₁ s : State R} {d : ℕ}
    (hg : BGExt s₁.grants s.grants) (hl : BLExt s₁.actions s.actions)
    (h1 : ∀ k ∈ under s d, k < s₁.grants.length)
    (h2 : ∀ i (a : Action R), s.actions[i]? = some a → s₁.actions.length ≤ i → a.grant ∉ under s d) :
    costUnder s d = costUnder s₁ d + inflightCost s₁ s d := by
  have hU : under s d = under s₁ d := by
    ext k; constructor
    · intro hk; exact b_under_back hg hk (h1 k hk)
    · intro hk; exact b_under_mono hg hk
  unfold costUnder inflightCost
  rw [b_sum_filter_range, b_sum_filter_range, hU]
  rw [← Finset.sum_range_add_sum_Ico _ hl.1]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < s₁.actions.length := Finset.mem_range.1 hi
    have ha0 : s₁.actions[i]? = some s₁.actions[i] := List.getElem?_eq_getElem hi'
    obtain ⟨b, hb, hbg, -, -, hbo⟩ := hl.2 i _ ha0
    rw [ha0, hb]
    simp only [Option.map_some, Option.getD_some]
    rw [hbg]
    by_cases hU' : s₁.actions[i].grant ∈ under s₁ d
    · cases ho : s₁.actions[i].outcome with
      | none => simp [hU', ho, Action.cost]
      | some p =>
        have := hbo (by simp [ho])
        subst this
        simp [hU', ho]
    · simp [hU']
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    cases hsa : s.actions[i]? with
    | none => rfl
    | some a =>
      have := h2 i a hsa hi1
      rw [hU] at this
      simp [this]

theorem b_sum_by_grant (l : List (Action R)) (U : Finset ℕ) (q : Action R → Bool) (f : Action R → ℕ) :
    ((l.filter (fun a => q a && decide (a.grant ∈ U))).map f).sum =
      ∑ k ∈ U, ((l.filter (fun a => a.grant == k && q a)).map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e1 : (((c :: l).filter (fun a => q a && decide (a.grant ∈ U))).map f).sum =
        (if q c && decide (c.grant ∈ U) then f c else 0) +
          ((l.filter (fun a => q a && decide (a.grant ∈ U))).map f).sum := by
      rw [List.filter_cons]; split <;> simp_all
    have e2 : ∀ k, (((c :: l).filter (fun a => a.grant == k && q a)).map f).sum =
        (if c.grant == k && q c then f c else 0) +
          ((l.filter (fun a => a.grant == k && q a)).map f).sum := by
      intro k; rw [List.filter_cons]; split <;> simp_all
    rw [e1, ih, Finset.sum_congr rfl (fun k _ => e2 k), Finset.sum_add_distrib]
    congr 1
    by_cases hq : q c
    · simp [hq, Finset.sum_ite_eq]
    · simp [hq]

theorem b_sumUnder_spent {rules : Rules} {s : State R} (hI : BInv rules s) (d : ℕ) :
    sumUnder s d (fun y => (y.spent : ℤ)) = (costUnder s d : ℤ) := by
  unfold sumUnder costUnder
  have := b_sum_by_grant s.actions (under s d) (fun _ => true) Action.cost
  simp only [Bool.true_and, Bool.and_true] at this
  rw [this, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := (b_mem_under.1 hk).1
  have hgk : s.grants[k]? = some s.grants[k] := List.getElem?_eq_getElem hk'
  simp only [hgk, Option.map_some, Option.getD_some]
  rw [hI.spent k _ hgk]

theorem b_inflightReserve_eq {rules : Rules} {s : State R} (hI : BInv rules s) (g : ℕ) :
    inflightReserve s g = ∑ k ∈ under s g, ((s.grants[k]?).map Grant.held).getD 0 := by
  unfold inflightReserve
  rw [b_sum_by_grant s.actions (under s g) (fun a => a.outcome.isNone) Action.reserve]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := (b_mem_under.1 hk).1
  have hgk : s.grants[k]? = some s.grants[k] := List.getElem?_eq_getElem hk'
  simp only [hgk, Option.map_some, Option.getD_some]
  rw [hI.held k _ hgk]

theorem b_pOn_under {rules : Rules} {s : State R} (hI : BInv rules s) (g : ℕ) :
    ∑ k ∈ under s g, pOn s.grants k =
      ∑ k ∈ (under s g).erase g, ((s.grants[k]?).map Grant.alloc).getD 0 := by
  unfold pOn
  rw [Finset.sum_comm]
  have hsub : (under s g).erase g ⊆ Finset.range s.grants.length := by
    intro k hk; exact Finset.mem_range.2 (b_mem_under.1 (Finset.mem_of_mem_erase hk)).1
  have key : ∀ j ∈ Finset.range s.grants.length,
      (∑ k ∈ under s g, (match s.grants[j]? with
        | some z => if z.parent = some k then z.alloc else 0
        | none => 0)) =
        if j ∈ (under s g).erase g then ((s.grants[j]?).map Grant.alloc).getD 0 else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hgj : s.grants[j]? = some s.grants[j] := List.getElem?_eq_getElem hj'
    rw [hgj]
    simp only [Option.map_some, Option.getD_some]
    cases hp : s.grants[j].parent with
    | none =>
      simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
      rw [if_neg]
      intro hm
      have hm' := Finset.mem_erase.1 hm
      have := (b_mem_under.1 hm'.2).2
      rw [b_chain_root hgj hp] at this
      exact hm'.1 (List.mem_singleton.1 this).symm
    | some p =>
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq]
      have hpj := (hI.po j _ hgj p hp).1
      have hch := b_chain_child hgj hp hpj
      have hiff : p ∈ under s g ↔ j ∈ (under s g).erase g := by
        rw [Finset.mem_erase, b_mem_under, b_mem_under, hch]
        constructor
        · intro ⟨_, hgp⟩
          have := b_mem_chain_le _ _ _ hgp
          exact ⟨by omega, hj', List.mem_cons_of_mem _ hgp⟩
        · intro ⟨hne, _, hgj'⟩
          rcases List.mem_cons.1 hgj' with h | h
          · exact absurd h.symm hne
          · exact ⟨by omega, h⟩
      simp only [hiff]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]

theorem b_held_under_le {rules : Rules} {s : State R} (hI : BInv rules s) (g : ℕ) (y : Grant R)
    (hy : s.grants[g]? = some y) :
    ∑ k ∈ under s g, ((s.grants[k]?).map Grant.held).getD 0 ≤ y.alloc := by
  have hg : g ∈ under s g := b_mem_under.2 ⟨b_lt_of_some hy, b_mem_chain_self _ _⟩
  have hcap : ∀ k ∈ under s g, ((s.grants[k]?).map Grant.held).getD 0 + pOn s.grants k ≤
      ((s.grants[k]?).map Grant.alloc).getD 0 := by
    intro k hk
    have hk' := (b_mem_under.1 hk).1
    have hgk : s.grants[k]? = some s.grants[k] := List.getElem?_eq_getElem hk'
    simp only [hgk, Option.map_some, Option.getD_some]
    exact hI.cap k _ hgk
  have h1 := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib, b_pOn_under hI g,
    ← Finset.add_sum_erase _ (fun k => ((s.grants[k]?).map Grant.alloc).getD 0) hg] at h1
  simp only [hy, Option.map_some, Option.getD_some] at h1
  omega

theorem b_inflightCost_le {s₁ s : State R} {g : ℕ} (hg : BGExt s₁.grants s.grants)
    (hl : BLExt s₁.actions s.actions) (F : ℕ → ℕ)
    (hF : ∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ F a.reserve) :
    inflightCost s₁ s g ≤
      ((s₁.actions.filter (fun a => a.outcome.isNone && decide (a.grant ∈ under s₁ g))).map
        (fun a => F a.reserve)).sum := by
  unfold inflightCost
  rw [b_sum_filter_range]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' : i < s₁.actions.length := Finset.mem_range.1 hi
  have ha0 : s₁.actions[i]? = some s₁.actions[i] := List.getElem?_eq_getElem hi'
  obtain ⟨b, hb, hbg, hbr, -, -⟩ := hl.2 i _ ha0
  rw [ha0, hb]
  simp only [Option.map_some, Option.getD_some]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hbm : b ∈ s.actions := List.mem_of_getElem? hb
    have hbu : b.grant ∈ under s g := by rw [hbg]; exact b_under_mono hg h.2
    unfold Action.cost
    cases ho : b.outcome with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨n, x⟩ := p
      have := hF b hbm hbu n x ho
      rw [hbr] at this
      exact this
  · exact le_refl _

theorem b_sum_const {α : Type} (l : List α) (c : ℕ) : (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem b_inflightCost_le_reserve {s₁ s : State R} {g : ℕ} (hg : BGExt s₁.grants s.grants)
    (hl : BLExt s₁.actions s.actions)
    (hF : ∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) :
    inflightCost s₁ s g ≤ inflightReserve s₁ g :=
  b_inflightCost_le hg hl id hF

theorem b_inflightCost_le_cap {s₁ s : State R} {g : ℕ} (hg : BGExt s₁.grants s.grants)
    (hl : BLExt s₁.actions s.actions) (cap : ℕ)
    (hF : ∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ cap) :
    inflightCost s₁ s g ≤ cap * inflightCount s₁ g := by
  have := b_inflightCost_le hg hl (fun _ => cap) hF
  rw [b_sum_const] at this
  exact this

theorem b_count_le (l : List (Action R)) (c : ℕ) (h : ∀ a ∈ l, c ≤ a.reserve) :
    c * l.length ≤ (l.map Action.reserve).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.mul_succ]
    omega

theorem b_under_single {s : State R} (h : s.grants.length = 1) : under s 0 = {0} := by
  ext k
  rw [b_mem_under, h, Finset.mem_singleton]
  constructor
  · intro hk; omega
  · rintro rfl; exact ⟨by omega, b_mem_chain_self _ _⟩

theorem b_sumUnder_single {s : State R} (h : s.grants.length = 1) (f : Grant R → ℤ) :
    sumUnder s 0 f = ((s.grants[0]?).map f).getD 0 := by
  unfold sumUnder; rw [b_under_single h, Finset.sum_singleton]

theorem b_step_complete {rules : Rules} {s : State R} {i c : ℕ} {a : Action R}
    (hi : s.actions[i]? = some a) (ha : a.outcome = none) :
    step rules s (.complete i c) = { s with
      grants := editAt s.grants a.grant (fun y => { y with
        remaining := y.remaining + a.reserve - c, held := y.held - a.reserve, spent := y.spent + c }),
      actions := s.actions.set i { a with outcome := some (s.actions.length, c) } } := by
  simp [step, hi, ha]

theorem b_step_request {rules : Rules} {s : State R} {h g c t : ℕ} {r : R} {e : ℕ}
    (hm : admits rules s.grants s.clock h g c t r e = true) :
    step rules s (.request h g c t r e) = { s with
          grants := editAt s.grants g (fun y => { y with remaining := y.remaining - e, held := y.held + e }),
          actions := s.actions ++ [{ grant := g, right := r, reserve := e, clock := s.clock, outcome := none }] } := by
  simp only [step, hm, if_true]

theorem b_revocation_core (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) :
    BInv rules (run rules (pre ++ [Event.revoke g])) ∧
    BInv rules (run rules (pre ++ Event.revoke g :: post)) ∧
    BGExt (run rules (pre ++ [Event.revoke g])).grants (run rules (pre ++ Event.revoke g :: post)).grants ∧
    BLExt (run rules (pre ++ [Event.revoke g])).actions (run rules (pre ++ Event.revoke g :: post)).actions ∧
    (∀ k ∈ under (run rules (pre ++ Event.revoke g :: post)) g,
      k < (run rules (pre ++ [Event.revoke g])).grants.length) ∧
    (∀ i (a : Action R), (run rules (pre ++ Event.revoke g :: post)).actions[i]? = some a →
      (run rules (pre ++ [Event.revoke g])).actions.length ≤ i →
      a.grant ∉ under (run rules (pre ++ Event.revoke g :: post)) g) := by
  have hsplit : pre ++ Event.revoke g :: post = (pre ++ [Event.revoke g]) ++ post := by simp
  rw [hsplit, b_run_append rules (pre ++ [Event.revoke g]) post]
  have hI₁ : BInv rules (run rules (pre ++ [Event.revoke g])) := b_inv_run rules _
  have hrev : ∃ y : Grant R, (run rules (pre ++ [Event.revoke g])).grants[g]? = some y ∧
      y.revoked = true := by
    rw [b_run_append]
    show ∃ y : Grant R,
      (editAt (run rules pre).grants g (fun y => { y with revoked := true }))[g]? = some y ∧ y.revoked = true
    exact ⟨_, b_editAt_of_some (List.getElem?_eq_getElem hg), by simp⟩
  have hd : g < (run rules (pre ++ [Event.revoke g])).grants.length := by
    obtain ⟨y, hy, -⟩ := hrev; exact b_lt_of_some hy
  have hQ : ∀ (st : State R) ev, ev ∈ post → BInv rules st →
      (∃ y : Grant R, st.grants[g]? = some y ∧ y.revoked = true) →
      (∃ y : Grant R, (step rules st ev).grants[g]? = some y ∧ y.revoked = true) := by
    intro st ev _ _ hq
    obtain ⟨y, hy, hr⟩ := hq
    obtain ⟨y', hy', -, hr', -⟩ := (b_step_gext rules st ev).2 g y hy
    exact ⟨y', hy', hr' hr⟩
  have hB : ∀ st : State R, BInv rules st → (∃ y : Grant R, st.grants[g]? = some y ∧ y.revoked = true) →
      ∀ k ∈ under st g, ∀ y : Grant R, st.grants[k]? = some y →
        y.expires ≤ st.clock ∨ unrevoked st.grants k = false := by
    intro st _ hq k hk _ _
    obtain ⟨y, hy, hr⟩ := hq
    exact Or.inr (b_unrevoked_false (b_mem_under.1 hk).2 hy hr)
  obtain ⟨hF1, hF2⟩ := b_frozen g (run rules (pre ++ [Event.revoke g])).grants.length
    (run rules (pre ++ [Event.revoke g])).actions.length _ hB post hQ _ hI₁ hrev hd
    (fun k hk => (b_mem_under.1 hk).1) (fun i a ha hi _ => absurd hi (not_le.2 (b_lt_of_some ha)))
  obtain ⟨hgx, hlx, -⟩ := b_runFrom_rel rules (run rules (pre ++ [Event.revoke g])) post
  exact ⟨hI₁, b_inv_runFrom hI₁ post, hgx, hlx, hF1, hF2⟩

theorem b_complete_after {rules : Rules} (l : List (Event R)) (M : ℕ)
    (hlen : (run rules l).grants.length = 1)
    (ha : ((run rules l).actions[0]?).map (fun a => (a.grant, a.outcome.isNone)) = some (0, true))
    (hy : ((run rules l).grants[0]?).map (fun y => y.spent) = some 0) :
    (M : ℤ) < sumUnder (run rules (l ++ [Event.complete 0 (M + 1)])) 0 (fun x => (x.spent : ℤ)) -
      sumUnder (run rules l) 0 (fun x => (x.spent : ℤ)) := by
  obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.1 ha
  simp only [Prod.mk.injEq] at ha2
  obtain ⟨hag, han⟩ := ha2
  obtain ⟨y, hy1, hy2⟩ := Option.map_eq_some_iff.1 hy
  have hstep : run rules (l ++ [Event.complete 0 (M + 1)]) =
      step rules (run rules l) (Event.complete 0 (M + 1)) := by
    rw [b_run_append]; rfl
  rw [hstep, b_step_complete ha1 (Option.isNone_iff_eq_none.1 han), b_sumUnder_single hlen,
    b_sumUnder_single, hag, b_editAt_get]
  · simp [hy1, hy2]
  · simp [b_editAt_length, hlen]

theorem b_complete_after' {rules : Rules} (l : List (Event R)) (a : Event R) (M : ℕ)
    (hlen : (run rules (l ++ [a])).grants.length = 1)
    (ha : ((run rules (l ++ [a])).actions[0]?).map (fun a => (a.grant, a.outcome.isNone)) = some (0, true))
    (hy : ((run rules (l ++ [a])).grants[0]?).map (fun y => y.spent) = some 0) :
    (M : ℤ) < sumUnder (run rules (l ++ [a, Event.complete 0 (M + 1)])) 0 (fun x => (x.spent : ℤ)) -
      sumUnder (run rules (l ++ [a])) 0 (fun x => (x.spent : ℤ)) := by
  have := b_complete_after (l ++ [a]) M hlen ha hy
  rwa [List.append_assoc, List.singleton_append] at this

/-- (helper) The trace of `revocation_needs_reservation` after its decision and `k` requests. -/
def BPhaseA (k : ℕ) (st : State ℕ) : Prop :=
  st.clock = 0 ∧ st.grants.length = 1 ∧
    st.actions = List.replicate k { grant := 0, right := 0, reserve := 0, clock := 0, outcome := none } ∧
    ∃ y : Grant ℕ, st.grants[0]? = some y ∧ y.holder = 0 ∧ y.config = 0 ∧ y.task = 0 ∧
      (0 : ℕ) ∈ y.rights ∧ 0 < y.expires ∧ y.parent = none ∧ y.alloc = 1 ∧ y.remaining = 1 ∧
      y.spent = 0 ∧ y.revoked = false

/-- (helper) The same trace after the revocation and `j` completions. -/
def BPhaseC (M j : ℕ) (st : State ℕ) : Prop :=
  st.grants.length = 1 ∧ st.actions.length = M + 1 ∧
    (∀ i (a : Action ℕ), st.actions[i]? = some a → a.grant = 0 ∧ a.reserve = 0 ∧
      (a.outcome = none ↔ j ≤ i) ∧ ∀ n x, a.outcome = some (n, x) → x ≤ 1) ∧
    ∃ y : Grant ℕ, st.grants[0]? = some y ∧ y.spent = j

theorem b_phaseA_init : BPhaseA 0 (run (R := ℕ) ⟨0⟩ [Event.issue 0 0 0 {0} 1 1]) :=
  ⟨rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, by decide, rfl, rfl⟩

theorem b_phaseA_step {k : ℕ} {st : State ℕ} (h : BPhaseA k st) :
    BPhaseA (k + 1) (step ⟨0⟩ st (Event.request 0 0 0 0 0 0)) := by
  obtain ⟨hc, hl, ha, y, hy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hm : admits ⟨0⟩ st.grants st.clock 0 0 0 0 0 0 = true := by
    unfold admits
    rw [hy]
    simp [h1, h2, h3, h4, h5, hc, h8, b_unrevoked_root hy h6, h10]
  rw [b_step_request hm]
  refine ⟨hc, by simp [b_editAt_length, hl], ?_, ?_⟩
  · simp [ha, hc, List.replicate_succ']
  · refine ⟨_, b_editAt_of_some hy, ?_⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem b_phaseA_run : ∀ (k j : ℕ) (st : State ℕ), BPhaseA j st →
    BPhaseA (j + k) (runFrom ⟨0⟩ st (List.replicate k (Event.request 0 0 0 0 0 0))) := by
  intro k
  induction k with
  | zero => intro j st h; exact h
  | succ k ih =>
    intro j st h
    rw [List.replicate_succ, b_runFrom_cons]
    have := ih (j + 1) _ (b_phaseA_step h)
    rwa [show j + 1 + k = j + (k + 1) by omega] at this

theorem b_phaseB {M : ℕ} {st : State ℕ} (h : BPhaseA (M + 1) st) :
    BPhaseC M 0 (step ⟨0⟩ st (Event.revoke 0)) ∧
    (∃ y : Grant ℕ, (step ⟨0⟩ st (Event.revoke 0)).grants[0]? = some y ∧ y.parent = none ∧
      y.alloc = 1) ∧
    (∀ a ∈ (step ⟨0⟩ st (Event.revoke 0)).actions, a.reserve = 0) := by
  obtain ⟨_, hl, ha, y, hy, _, _, _, _, _, h6, h7, _, h9, _⟩ := h
  have hmem : ∀ a ∈ st.actions,
      a = { grant := 0, right := 0, reserve := 0, clock := 0, outcome := none } := by
    intro a hm; rw [ha] at hm; exact List.eq_of_mem_replicate hm
  refine ⟨⟨by simp [step, b_editAt_length, hl], by simp [step, ha], ?_, ?_⟩, ?_, ?_⟩
  · intro i a hi
    have := hmem a (List.mem_of_getElem? hi)
    subst this
    simp
  · refine ⟨_, b_editAt_of_some hy, ?_⟩
    simp [h9]
  · refine ⟨_, b_editAt_of_some hy, ?_⟩
    simp [h6, h7]
  · intro a hm
    rw [hmem a hm]

theorem b_phaseC_step {M j : ℕ} {st : State ℕ} (hj : j < M + 1) (h : BPhaseC M j st) :
    BPhaseC M (j + 1) (step ⟨0⟩ st (Event.complete j 1)) := by
  obtain ⟨hl, hal, ha, y, hy, hys⟩ := h
  have hj' : j < st.actions.length := by omega
  have haj : st.actions[j]? = some st.actions[j] := List.getElem?_eq_getElem hj'
  obtain ⟨hg0, hr0, ho0, -⟩ := ha j _ haj
  have hon : st.actions[j].outcome = none := ho0.2 (le_refl j)
  rw [b_step_complete haj hon]
  refine ⟨by simp [b_editAt_length, hl], by simp [hal], ?_, ?_⟩
  · intro i a hi
    dsimp only at hi
    by_cases hij : i = j
    · subst hij
      simp [hj'] at hi
      subst hi
      refine ⟨hg0, hr0, ?_, ?_⟩
      · simp
      · intro n x hx
        simp at hx
        omega
    · simp [List.getElem?_set, Ne.symm hij] at hi
      obtain ⟨h1, h2, h3, h4⟩ := ha i a hi
      refine ⟨h1, h2, ?_, h4⟩
      rw [h3]; omega
  · refine ⟨_, b_editAt_of_some hy, ?_⟩
    rw [hg0]; simp [hys]

theorem b_phaseC_run (M : ℕ) : ∀ (k j : ℕ) (st : State ℕ), j + k ≤ M + 1 → BPhaseC M j st →
    BPhaseC M (j + k) (runFrom ⟨0⟩ st ((List.range' j k).map (fun i => Event.complete i 1))) := by
  intro k
  induction k with
  | zero => intro j st _ h; exact h
  | succ k ih =>
    intro j st hjk h
    rw [List.range'_succ, List.map_cons, b_runFrom_cons]
    have := ih (j + 1) _ (by omega) (b_phaseC_step (by omega) h)
    rwa [show j + 1 + k = j + (k + 1) by omega] at this


/-! ## 3. Expiry -/

/-- **No action is admitted at or after the term** (§2.3: a permission has "a term"). One step, from any state:
a request is admitted only if the clock is before the term of its grant. -/
theorem admitted_before_term (rules : Rules) (s : State R) (h g c t : ℕ) (r : R) (e : ℕ)
    (hadm : s.actions.length < (step rules s (.request h g c t r e)).actions.length) :
    ∃ x, s.grants[g]? = some x ∧ s.clock < x.expires := by
  simp only [step] at hadm
  split at hadm
  · rename_i hm
    obtain ⟨x, hx, -, -, -, -, hc, -⟩ := b_admits hm
    exact ⟨x, hx, hc⟩
  · exact absurd hadm (lt_irrefl _)

/-- **Delegation cannot extend a term.** In every state a trace reaches, a grant with a parent ends no later than
its parent. -/
theorem delegation_keeps_term (rules : Rules) (evs : List (Event R)) (g p : ℕ) (x : Grant R)
    (hx : (run rules evs).grants[g]? = some x) (hp : x.parent = some p) :
    ∃ y, (run rules evs).grants[p]? = some y ∧ x.expires ≤ y.expires := by
  obtain ⟨-, y, hy, hxy⟩ := (b_inv_run rules evs).po g x hx p hp
  exact ⟨y, hy, hxy⟩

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
  subst hs
  rw [b_run_append]
  have hI₀ := b_inv_run rules pre
  have hI := b_inv_runFrom hI₀ post
  obtain ⟨x', hx', hxe⟩ := b_runFrom_gfix rules (run rules pre) post hpost d x hx
  constructor
  · intro g hg y hy
    obtain ⟨z, hz, hyz⟩ := b_chain_expires hI.po g d y (b_mem_under.1 hg).2 hy
    rw [hx'] at hz
    obtain rfl := Option.some.inj hz
    rw [← hxe]; exact hyz
  · exact b_renew_free d x.expires (run rules pre).actions.length post hpost (run rules pre) hI₀
      ⟨x, hx, rfl⟩ (fun i a ha hi _ => absurd hi (not_le.2 (b_lt_of_some ha)))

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
  subst h₁ hs
  rw [b_run_append]
  have hI₁ := b_inv_run rules pre
  have hd : d < (run rules pre).grants.length := b_lt_of_some hx
  have hQ : ∀ (st : State R) ev, ev ∈ post → BInv rules st →
      (∃ z : Grant R, st.grants[d]? = some z ∧ z.expires = x.expires ∧ x.expires ≤ st.clock) →
      (∃ z : Grant R, (step rules st ev).grants[d]? = some z ∧ z.expires = x.expires ∧
        x.expires ≤ (step rules st ev).clock) := by
    intro st ev hev _ hq
    obtain ⟨z, hz, hze, hzc⟩ := hq
    obtain ⟨z', hz', hz'e⟩ := b_step_gfix rules st ev (hpost ev hev) d z hz
    exact ⟨z', hz', hz'e.trans hze, hzc.trans (b_step_clock rules st ev)⟩
  have hB : ∀ st : State R, BInv rules st →
      (∃ z : Grant R, st.grants[d]? = some z ∧ z.expires = x.expires ∧ x.expires ≤ st.clock) →
      ∀ k ∈ under st d, ∀ y : Grant R, st.grants[k]? = some y →
        y.expires ≤ st.clock ∨ unrevoked st.grants k = false := by
    intro st hI hq k hk y hy
    obtain ⟨z, hz, hze, hzc⟩ := hq
    obtain ⟨z', hz', hyz⟩ := b_chain_expires hI.po k d y (b_mem_under.1 hk).2 hy
    rw [hz] at hz'
    obtain rfl := Option.some.inj hz'
    left; omega
  obtain ⟨hF1, hF2⟩ := b_frozen d (run rules pre).grants.length (run rules pre).actions.length _ hB post hQ
    (run rules pre) hI₁ ⟨x, hx, rfl, hT⟩ hd (fun k hk => (b_mem_under.1 hk).1)
    (fun i a ha hi _ => absurd hi (not_le.2 (b_lt_of_some ha)))
  obtain ⟨hg, hl, -⟩ := b_runFrom_rel rules (run rules pre) post
  exact ⟨hF1, hF2, b_cost_settled hg hl hF1 hF2⟩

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
  have hc := (expiry_stops_work rules pre post d x hx hT hpost s₁ s h₁ hs).2.2
  subst h₁ hs
  have hI₁ := b_inv_run rules pre
  have hI := b_inv_run rules (pre ++ post)
  rw [b_sumUnder_spent hI, b_sumUnder_spent hI₁, hc]
  rw [b_run_append] at hcost ⊢
  obtain ⟨hg, hl, -⟩ := b_runFrom_rel rules (run rules pre) post
  have h' := b_inflightCost_le_reserve hg hl hcost
  push_cast
  omega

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
  dsimp only
  decide +kernel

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
  subst h₁ hs
  obtain ⟨-, -, -, -, hF1, hF2⟩ := b_revocation_core rules pre post g hg
  exact ⟨hF1, hF2⟩

/-- **Work in flight after a revocation, costs reserved in advance.** In the setting of
`revocation_stops_admission`, if no action under `g` costs more than it reserved, what the grants under `g` spend
after the revocation is at most what their actions in flight held in reserve at the revocation. -/
theorem revocation_spend_reserved (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) (s₁ s : State R)
    (h₁ : s₁ = run rules (pre ++ [Event.revoke g])) (hs : s = run rules (pre ++ Event.revoke g :: post))
    (hcost : ∀ a ∈ s.actions, a.grant ∈ under s g → ∀ n x, a.outcome = some (n, x) → x ≤ a.reserve) :
    sumUnder s g (fun x => (x.spent : ℤ)) - sumUnder s₁ g (fun x => (x.spent : ℤ)) ≤ inflightReserve s₁ g := by
  subst h₁ hs
  obtain ⟨hI₁, hI, hgx, hlx, hF1, hF2⟩ := b_revocation_core rules pre post g hg
  rw [b_sumUnder_spent hI, b_sumUnder_spent hI₁, b_cost_settled hgx hlx hF1 hF2]
  have h' := b_inflightCost_le_reserve hgx hlx hcost
  push_cast
  omega

/-- (review, replaces `revocation_spend_posthoc`) **After a revocation, only work in flight spends.** In the
setting of `revocation_stops_admission`, with no assumption on costs, what the actions under `g` cost after the
revocation is exactly what the actions that were in flight under `g` at the revocation cost. The former bound,
"at most their reserve plus their overshoot", follows at once, because each action's cost is at most its reserve
plus its overshoot; it bounds nothing that the costs themselves do not. -/
theorem revocation_spend_is_inflight (rules : Rules) (pre post : List (Event R)) (g : ℕ)
    (hg : g < (run rules pre).grants.length) (s₁ s : State R)
    (h₁ : s₁ = run rules (pre ++ [Event.revoke g])) (hs : s = run rules (pre ++ Event.revoke g :: post)) :
    costUnder s g = costUnder s₁ g + inflightCost s₁ s g := by
  subst h₁ hs
  obtain ⟨-, -, hgx, hlx, hF1, hF2⟩ := b_revocation_core rules pre post g hg
  exact b_cost_settled hgx hlx hF1 hF2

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
  subst h₁ hs
  have hI₁ := b_inv_run rules pre
  obtain ⟨hgx, hlx, -⟩ := b_runFrom_rel rules (run rules pre) post
  rw [← b_run_append] at hgx hlx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b_inflightReserve_eq hI₁]; exact b_held_under_le hI₁ g y hy
  · unfold inflightCount inflightReserve
    apply b_count_le
    intro a ha
    exact (hI₁.act a (List.mem_of_mem_filter ha)).2
  · intro hc; exact b_inflightCost_le_reserve hgx hlx hc
  · intro cap hc; exact b_inflightCost_le_cap hgx hlx cap hc

/-- (review) **Without a cap on one call's cost, work in flight after a revocation has no bound.** With a least
reservation of 1, a decision with budget 1 admits one action that reserves 1. After the revocation it completes
at cost `M + 1`. -/
theorem revocation_needs_cap (M : ℕ) :
    let pre : List (Event ℕ) := [.issue 0 0 0 {0} 1 1, .request 0 0 0 0 0 1]
    let s₁ := run ⟨1⟩ (pre ++ [.revoke 0])
    let s := run ⟨1⟩ (pre ++ [.revoke 0, .complete 0 (M + 1)])
    inflightReserve s₁ 0 = 1 ∧
    (M : ℤ) < sumUnder s 0 (fun x => (x.spent : ℤ)) - sumUnder s₁ 0 (fun x => (x.spent : ℤ)) := by
  refine ⟨by decide +kernel, b_complete_after' _ _ M ?_ ?_ ?_⟩ <;> decide +kernel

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
  have hpre : run (R := ℕ) ⟨0⟩ (Event.issue 0 0 0 {0} 1 1 :: List.replicate (M + 1) (Event.request 0 0 0 0 0 0)) =
      runFrom ⟨0⟩ (run ⟨0⟩ [Event.issue 0 0 0 {0} 1 1]) (List.replicate (M + 1) (Event.request 0 0 0 0 0 0)) :=
    b_run_append _ [Event.issue 0 0 0 {0} 1 1] _
  have hA := b_phaseA_run (M + 1) 0 _ b_phaseA_init
  rw [Nat.zero_add, ← hpre] at hA
  obtain ⟨hC0, hroot, hres⟩ := b_phaseB hA
  have hs₁ : run (R := ℕ) ⟨0⟩ ((Event.issue 0 0 0 {0} 1 1 :: List.replicate (M + 1) (Event.request 0 0 0 0 0 0)) ++
      [Event.revoke 0]) = step ⟨0⟩ (run ⟨0⟩ (Event.issue 0 0 0 {0} 1 1 ::
        List.replicate (M + 1) (Event.request 0 0 0 0 0 0))) (Event.revoke 0) := by
    rw [b_run_append]; rfl
  have hs : run (R := ℕ) ⟨0⟩ ((Event.issue 0 0 0 {0} 1 1 :: List.replicate (M + 1) (Event.request 0 0 0 0 0 0)) ++
      Event.revoke 0 :: (List.range (M + 1)).map (fun i => Event.complete i 1)) =
      runFrom ⟨0⟩ (step ⟨0⟩ (run ⟨0⟩ (Event.issue 0 0 0 {0} 1 1 ::
        List.replicate (M + 1) (Event.request 0 0 0 0 0 0))) (Event.revoke 0))
        ((List.range' 0 (M + 1)).map (fun i => Event.complete i 1)) := by
    rw [← hs₁, ← b_run_append, List.range_eq_range']
    simp
  have hC := b_phaseC_run M (M + 1) 0 _ (by omega) hC0
  rw [Nat.zero_add] at hC
  refine ⟨Event.issue 0 0 0 {0} 1 1 :: List.replicate (M + 1) (Event.request 0 0 0 0 0 0),
    (List.range (M + 1)).map (fun i => Event.complete i 1), _, _, rfl, rfl, ?_⟩
  rw [hs, hs₁]
  obtain ⟨hlC, -, haC, yC, hyC, hsC⟩ := hC
  obtain ⟨hl0, -, -, y0, hy0, hs0⟩ := hC0
  refine ⟨hroot, ?_, ?_, ?_⟩
  · unfold inflightReserve
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    exact hres a (List.mem_of_mem_filter ha)
  · intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨h1, h2, -, h4⟩ := haC i a hi
    exact ⟨h1, h2, h4⟩
  · rw [b_sumUnder_single hlC, b_sumUnder_single hl0, hyC, hy0]
    simp [hsC, hs0]

/-! ## Instances: the hypotheses can hold together -/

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
  dsimp only
  decide +kernel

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
  dsimp only
  decide +kernel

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
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs with h
  · exact capped i ω h
  · exact hL i

/-- **The sum can be owed.** When all the events happen together and each loss is its cap, the total is the sum
of the caps. So no smaller bound holds on every outcome unless some events cannot happen together. (review: the
former last sentence said "without an assumption on dependence"; the instance needs only that all the events can
happen at once, which independent events can do too.) -/
theorem caps_can_all_fall_due {n : ℕ} (L : Fin n → ℝ) :
    ∃ (E : Fin n → Unit → Bool) (loss : Fin n → Unit → ℝ),
      (∀ i ω, E i ω = true → loss i ω ≤ L i) ∧
      ∑ i, (if E i () = true then loss i () else 0) = ∑ i, L i := by
  refine ⟨fun _ _ => true, fun i _ => L i, fun i ω _ => le_refl _, ?_⟩
  simp

/-- **A cap per session, with no limit on sessions, is no bound** (§2.6: "It needs a fixed number of capped
duties: a cap for each session, with no limit on sessions, is not a bound"). For a cap `c > 0` on what one
session can owe, no number bounds the total over every number of sessions. -/
theorem per_session_cap_is_no_bound (c : ℝ) (hc : 0 < c) :
    ¬ ∃ B : ℝ, ∀ (m : ℕ) (loss : Fin m → ℝ), (∀ j, 0 ≤ loss j ∧ loss j ≤ c) → ∑ j, loss j ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (B / c)
  have h := hB m (fun _ => c) (fun _ => ⟨hc.le, le_refl _⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h1 : B / c * c = B := div_mul_cancel₀ B hc.ne'
  have h2 : B / c * c < m * c := mul_lt_mul_of_pos_right hm hc
  linarith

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
  rintro ⟨B, hB⟩
  have hlev : ∀ t, level R (fun _ => R) (fun _ => R) t = R := by
    intro t
    induction t with
    | zero => simp [level]
    | succ t ih => simp [level, ih]
  obtain ⟨T, hT⟩ := exists_nat_gt (B / R)
  have h := hB (fun _ => R) (fun _ => R)
    (fun t => ⟨hR.le, le_of_eq (hlev t).symm, hR.le, le_of_eq (hlev (t + 1))⟩) T
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have h1 : B / R * R = B := div_mul_cancel₀ B hR.ne'
  have h2 : B / R * R < T * R := mul_lt_mul_of_pos_right hT hR
  linarith

end Sponsor

end AfS
#print axioms AfS.Broker.admitted_before_term
#print axioms AfS.Broker.delegation_keeps_term
#print axioms AfS.Broker.only_renewal_extends
#print axioms AfS.Broker.expiry_stops_work
#print axioms AfS.Broker.expiry_spend_reserved
#print axioms AfS.Broker.example_expiry_in_flight
#print axioms AfS.Broker.revocation_stops_admission
#print axioms AfS.Broker.revocation_spend_reserved
#print axioms AfS.Broker.revocation_spend_is_inflight
#print axioms AfS.Broker.inflight_bounds
#print axioms AfS.Broker.revocation_needs_cap
#print axioms AfS.Broker.revocation_needs_reservation
#print axioms AfS.Broker.example_revocation
#print axioms AfS.Broker.example_expiry
#print axioms AfS.Sponsor.total_owed_le_sum_caps
#print axioms AfS.Sponsor.caps_can_all_fall_due
#print axioms AfS.Sponsor.per_session_cap_is_no_bound
#print axioms AfS.Sponsor.refilled_reserve_is_no_bound
