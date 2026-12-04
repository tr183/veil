/-
Statements of the enforceable core. Each is proved in `EnforceableCore/Proofs.lean` with the same
statement and docstring (`extract.py check` confirms). The model is `EnforceableCore/Model.lean`.
-/
import EnforceableCore.Model

namespace AfS.Core

/-- (C1a) A refused event leaves the state unchanged, every field of it. This holds by the definition
of `step`. -/
theorem refused_unchanged (rules : Rules) (s : State) (e : Event) (h : allowed rules s e = false) :
    step rules s e = s := by
  sorry

/-- (C1b) The empty runtime satisfies the invariant. -/
theorem inv_init (rules : Rules) : Inv rules init := by
  sorry

/-- (W0) Every step of the core, accepted or refused, is a step of the work-cap module on the work
state: either it leaves the work state (`workView`) unchanged, or there is a module event that the
module accepts in the work state and whose execution gives the new work state. (A registration, a copy
or a successor is the module's `register`; an action is its `run`; `requestWork`, `closeWork` and
`setBudget` are its `request`, `close` and `setBudget`.) -/
theorem work_view_step (rules : Rules) (s : State) (e : Event) :
    workView (step rules s e) = workView s ∨
      ∃ e', WorkCap.allowed (workView s) e' = true ∧
        workView (step rules s e) = WorkCap.exec (workView s) e' := by
  sorry

/-- (C1c) Every step, accepted or refused, keeps the invariant, from any state that has it. -/
theorem step_keeps_inv (rules : Rules) (s : State) (e : Event) (hs : Inv rules s) :
    Inv rules (step rules s e) := by
  sorry

/-- (C1d) The invariant holds after every list of events from a state that has it, and so after every
list of events from the empty runtime, whoever sent them and in whatever order. -/
theorem inv_runFrom (rules : Rules) (s : State) (evs : List Event) (hs : Inv rules s) :
    Inv rules (runFrom rules s evs) := by
  sorry

theorem inv_run (rules : Rules) (evs : List Event) : Inv rules (run rules evs) := by
  sorry

/-- (C2a) An obligation is never dropped and never moved: whatever follows, it is still recorded under
the same number, for the same party and grant, with the same reservation and maturity. -/
theorem obligation_kept (rules : Rules) (s : State) (evs : List Event) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o) :
    ∃ o', (runFrom rules s evs).obls i = some o' ∧ o'.party = o.party ∧ o'.grant = o.grant ∧
      o'.amount = o.amount ∧ o'.maturity = o.maturity := by
  sorry

/-- (C2b) An active obligation stays active, unchanged, through every list of events that contains no
settlement of it, no forfeit of its party's deposit and no confirmed resolution of a report, as long
as the clock at the end is before its maturity. -/
theorem active_until_settled_or_mature (rules : Rules) (s : State) (evs : List Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hnos : Event.settle i ∉ evs) (hnof : ∀ k, Event.forfeit k o.party ∉ evs)
    (hnor : ∀ r, Event.resolve r true ∉ evs)
    (hclk : (runFrom rules s evs).clock < o.maturity) :
    (runFrom rules s evs).obls i = some o := by
  sorry

/-- (C2c) An active obligation is counted in its party's reservations. -/
theorem active_is_reserved (rules : Rules) (s : State) (i : ℕ) (o : Obligation) (hs : Inv rules s)
    (ho : s.obls i = some o) (hact : o.status = .active) :
    o.amount ≤ reserved s o.party := by
  sorry

/-- (C2d) A copy, a restart, a new name or a successor changes nothing but the registry's link for
the new name (and, for a successor, the counter of configurations), so no obligation, balance,
reservation, grant, freeze or other name's link changes with it. -/
theorem copy_changes_only_link (rules : Rules) (s : State) (a b : ℕ) :
    SameExceptLink b s (step rules s (.copy a b)) := by
  sorry

theorem spawn_changes_only_link (rules : Rules) (s : State) (a b : ℕ) :
    SameExceptLink b s (step rules s (.spawn a b)) := by
  sorry

/-- (C2e) A successor is linked to its parent's party, under a configuration the runtime numbers
afresh; a copy is linked to its parent's party and configuration. So a party's obligations stay with
the names it controls. -/
theorem spawn_links_to_party (rules : Rules) (s : State) (a b p c₀ : ℕ)
    (ha : s.link a = some (p, c₀)) (hb : s.link b = none) :
    (step rules s (.spawn a b)).link b = some (p, s.nextConfig) := by
  sorry

theorem copy_links_to_parent (rules : Rules) (s : State) (a b : ℕ) (ha : (s.link a).isSome)
    (hb : s.link b = none) :
    (step rules s (.copy a b)).link b = s.link a := by
  sorry

/-- (C3a) In every state that a list of events reaches, every party, frozen or not, has reservations
summing to at most its balance. -/
theorem backing_always (rules : Rules) (evs : List Event) (p : ℕ) :
    reserved (run rules evs) p ≤ (run rules evs).bal p := by
  sorry

/-- (C3b) The loss rule. A settlement names no loss: every accepted settlement, from any state with
the invariant, frozen or not, records the obligation's whole reservation as its loss and collects
exactly that, and the balance falls by exactly that. No sender, the assessor's channel included, can
make a settlement collect less, since the event carries nothing but the obligation's number. Since the
invariant holds in every state reached (C1d), this holds for every settlement, of any of a party's
concurrent obligations and in any order. -/
theorem settle_collects_in_full (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o)
    (ha : allowed rules s (.settle i) = true) :
    (step rules s (.settle i)).obls i = some { o with status := .settled o.amount o.amount } ∧
      (step rules s (.settle i)).charged o.party = s.charged o.party + o.amount ∧
      (step rules s (.settle i)).bal o.party = s.bal o.party - o.amount := by
  sorry

/-- (C3c) Only an emergency debit or a forfeit for a party freezes it, the forfeit sent directly or as
the confirmed resolution of a report against the party claiming a forfeit. -/
theorem frozen_only_by_emergency (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h0 : s.frozen p = false) (h1 : (step rules s e).frozen p = true) :
    (∃ k x, e = .emergency k p x) ∨ (∃ k, e = .forfeit k p) ∨
      ∃ r x k, e = .resolve r true ∧ s.reports r = some x ∧ x.claim = .forfeit k ∧ x.party = p := by
  sorry

/-- (C4a) An active obligation stops being active, or changes at all, only by an accepted settlement of
it (for its whole reservation), by its release at or after its maturity, or by a forfeit of its
party's deposit, each sent directly or (a settlement or a forfeit) as the confirmed resolution of a
report claiming it. -/
theorem leaves_active_only_by_resolution (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hchg : (step rules s e).obls i ≠ some o) :
    e = .settle i ∨ (e = .release i ∧ o.maturity ≤ s.clock) ∨
      (∃ k, e = .forfeit k o.party) ∨
      ∃ r x, e = .resolve r true ∧ s.reports r = some x ∧
        (x.claim = .obligation i ∨ (∃ k, x.claim = .forfeit k) ∧ x.party = o.party) := by
  sorry

/-- (C4b) A party's reservations fall only when one of its active obligations is settled, or released
at or after its maturity, or when its deposit is forfeited, or by the confirmed resolution of a report
claiming the settlement of one of its active obligations or the forfeit of its deposit. -/
theorem reserved_falls_only_by_resolution (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (hs : Inv rules s) (h : reserved (step rules s e) p < reserved s p) :
    (∃ i o, s.obls i = some o ∧ o.party = p ∧ o.status = .active ∧
      (e = .settle i ∨ (e = .release i ∧ o.maturity ≤ s.clock))) ∨
      (∃ k, e = .forfeit k p) ∨
      ∃ r x, e = .resolve r true ∧ s.reports r = some x ∧
        ((∃ i o, x.claim = .obligation i ∧ s.obls i = some o ∧ o.party = p ∧ o.status = .active) ∨
          (∃ k, x.claim = .forfeit k) ∧ x.party = p) := by
  sorry

/-- (C4c) A settled or released obligation never changes again. -/
theorem resolved_is_final (rules : Rules) (s : State) (evs : List Event) (i : ℕ) (o : Obligation)
    (hs : Inv rules s) (ho : s.obls i = some o) (hst : o.status ≠ .active) :
    (runFrom rules s evs).obls i = some o := by
  sorry

/-- (C4d) The release rule (DIRECTION §33, §34 and §37). A release is accepted exactly when the
obligation is active and matured, its party is not held by a live report, and either the assessor has
recorded "no finding" for it at or after its maturity, or the grace window G_r after maturity has
passed. A report filed in the window therefore blocks the release only while it is live. With G_r = 0
and no reports, this is as before: a matured active obligation can always be released. This holds by
the definition of `allowed`. -/
theorem release_allowed_iff (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    allowed rules s (.release i) = true ↔
      o.status = .active ∧ o.maturity ≤ s.clock ∧ held rules s o.party = false ∧
        (clearedSince s i o.maturity = true ∨ o.maturity + rules.grace ≤ s.clock) := by
  sorry

/-- (C5a) Once a grant is revoked or has reached its end, it authorizes no name, now or after any list
of events, and so admits no action and opens no obligation. -/
theorem dead_grant_authorizes_nothing (rules : Rules) (s : State) (evs : List Event) (g : ℕ)
    (x : Grant) (hs : Inv rules s) (hg : s.grants g = some x)
    (hdead : x.revoked = true ∨ x.expires ≤ s.clock) (n : ℕ) :
    authorizes (runFrom rules s evs) n g = false := by
  sorry

/-- (C5b) The same, read from the record: after a grant is dead, the log gains no action under it and
no obligation is opened under it. -/
theorem dead_grant_leaves_no_trace (rules : Rules) (s : State) (evs : List Event) (g : ℕ)
    (x : Grant) (hs : Inv rules s) (hg : s.grants g = some x)
    (hdead : x.revoked = true ∨ x.expires ≤ s.clock) :
    (∃ new, (runFrom rules s evs).log = s.log ++ new ∧ ∀ q ∈ new, q.2 ≠ g) ∧
      (∀ i o, s.nextObl ≤ i → (runFrom rules s evs).obls i = some o → o.grant ≠ g) := by
  sorry

/-- (C5c) A name that the registry does not link authorizes nothing and can neither act, reserve,
withdraw, request work nor close a work reservation; and a grant for one configuration does not authorize a name of another. -/
theorem unlinked_inert (rules : Rules) (s : State) (n g j r w x a m : ℕ) (hn : s.link n = none) :
    authorizes s n g = false ∧ allowed rules s (.act n g j r w) = false ∧
      allowed rules s (.reserve n g a m) = false ∧ allowed rules s (.withdraw n x) = false ∧
      allowed rules s (.requestWork n g a) = false ∧ allowed rules s (.closeWork n r) = false := by
  sorry

theorem other_config_not_authorized (s : State) (n g p c : ℕ) (x : Grant)
    (hn : s.link n = some (p, c)) (hg : s.grants g = some x) (hc : x.config ≠ c) :
    authorizes s n g = false := by
  sorry

/-- (C5d) A successor receives no grant: right after its birth, no grant recorded authorizes it, its
parent's included. Only a later decision of the desk can authorize it. -/
theorem successor_has_no_grant (rules : Rules) (s : State) (a b p c₀ g : ℕ) (hs : Inv rules s)
    (ha : s.link a = some (p, c₀)) (hb : s.link b = none) :
    authorizes (step rules s (.spawn a b)) b g = false := by
  sorry

/-- (C5e) Only a decision of the desk authorizes a configuration that no grant names. If no grant
recorded is for configuration `c`, and a list of events contains no issue of a grant for `c`, then
after it no grant authorizes a name linked under `c`: in particular a successor, or a newly registered
name, which the runtime links under a configuration it numbers afresh (C5d, C5f). -/
theorem no_grant_until_issued (rules : Rules) (s : State) (evs : List Event) (n p c g : ℕ)
    (hc : ∀ g x, s.grants g = some x → x.config ≠ c) (hno : ∀ q t, Event.issue q c t ∉ evs)
    (hl : s.link n = some (p, c)) :
    authorizes (runFrom rules s evs) n g = false := by
  sorry

/-- (C5f) A newly registered name changes nothing but its own link and the counter of
configurations, and right after it is linked no grant recorded authorizes it. -/
theorem register_changes_only_link (rules : Rules) (s : State) (n p : ℕ) :
    SameExceptLink n s (step rules s (.register n p)) := by
  sorry

theorem registered_has_no_grant (rules : Rules) (s : State) (n p g : ℕ) (hs : Inv rules s)
    (hn : s.link n = none) :
    authorizes (step rules s (.register n p)) n g = false := by
  sorry

/-- (C6) A name linked as another is linked has exactly that name's powers: each proposal that names
its proposer has the same effect from it as from the other. With (C2d), creating it changed nothing
but its link. -/
theorem copy_same_powers (rules : Rules) (s : State) (a b g j r w x amt m d : ℕ)
    (h : s.link b = s.link a) :
    step rules s (.act b g j r w) = step rules s (.act a g j r w) ∧
      step rules s (.withdraw b x) = step rules s (.withdraw a x) ∧
      step rules s (.reserve b g amt m) = step rules s (.reserve a g amt m) ∧
      step rules s (.copy b d) = step rules s (.copy a d) ∧
      step rules s (.spawn b d) = step rules s (.spawn a d) ∧
      step rules s (.requestWork b g amt) = step rules s (.requestWork a g amt) ∧
      step rules s (.closeWork b r) = step rules s (.closeWork a r) := by
  sorry

/-- (C7a) A settlement of an obligation already settled or released is refused, and so changes
nothing. -/
theorem settle_again_refused (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) (hst : o.status ≠ .active) :
    step rules s (.settle i) = s := by
  sorry

/-- (C7a') An emergency debit or a forfeit is executed at most once under its identifier (the two
share identifiers): a retry is refused and changes nothing, and the identifier stays used after any
list of events. -/
theorem emergency_retry_refused (rules : Rules) (s : State) (k p x : ℕ)
    (hk : s.usedCharge k = true) :
    step rules s (.emergency k p x) = s := by
  sorry

theorem forfeit_retry_refused (rules : Rules) (s : State) (k p : ℕ)
    (hk : s.usedCharge k = true) :
    step rules s (.forfeit k p) = s := by
  sorry

theorem charge_id_stays_used (rules : Rules) (s : State) (evs : List Event) (k : ℕ)
    (hk : s.usedCharge k = true) :
    (runFrom rules s evs).usedCharge k = true := by
  sorry

theorem emergency_marks_used (rules : Rules) (s : State) (k p x : ℕ) :
    (step rules s (.emergency k p x)).usedCharge k = true := by
  sorry

/-- (C7b) In every state reached, what settlements have collected from a party is the sum, over its
obligations, of the one amount each records; each collected amount is at most the loss its settlement
recorded, and that loss at most the reservation. Under the loss rule, every settled obligation records
its whole reservation as both the loss and the amount collected. -/
theorem charged_is_sum (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).charged p = collectedSum (run rules evs) p := by
  sorry

theorem collected_le_reservation (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (ho : (run rules evs).obls i = some o) :
    o.status.collected ≤ o.status.loss ∧ o.status.loss ≤ o.amount := by
  sorry

theorem settled_is_whole_reservation (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (l c : ℕ) (ho : (run rules evs).obls i = some o) (hst : o.status = .settled l c) :
    l = o.amount ∧ c = o.amount := by
  sorry

/-- (C7c) No step raises a party's balance but a payment into it: a settlement, a retry, a release or a
forfeit refunds nothing. -/
theorem balance_rises_only_by_payment (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h : s.bal p < (step rules s e).bal p) :
    ∃ x, e = .topUp p x := by
  sorry

/-- (C7d) Accounting: in every state reached, a party's balance, what it withdrew, what settlements
(a forfeit's included) collected and what emergency debits and forfeits collected outside an
obligation (at the debit, or later toward a debt from payments or from money that became unreserved)
add up to what was paid in. -/
theorem accounting (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).bal p + (run rules evs).withdrawn p + (run rules evs).charged p +
      (run rules evs).emergencyCharged p = (run rules evs).deposited p := by
  sorry

/-- (C8a) After an emergency debit is executed the party is frozen (and after a forfeit, C8k), and while
it is frozen none of its names can act, open an obligation or withdraw. -/
theorem emergency_freezes (rules : Rules) (s : State) (k p x : ℕ) (hk : s.usedCharge k = false) :
    (step rules s (.emergency k p x)).frozen p = true := by
  sorry

theorem frozen_blocks (rules : Rules) (s : State) (n p c g j r w x a m : ℕ)
    (hn : s.link n = some (p, c)) (hf : s.frozen p = true) :
    allowed rules s (.act n g j r w) = false ∧ allowed rules s (.reserve n g a m) = false ∧
      allowed rules s (.withdraw n x) = false := by
  sorry

/-- (C8b) A freeze lasts until the desk lifts it, and the desk can lift it only when the party owes no
debt (its reservations are always backed, C3a). The second holds by the definition of `allowed`. -/
theorem freeze_persists (rules : Rules) (s : State) (evs : List Event) (p : ℕ)
    (hf : s.frozen p = true) (hr : Event.resume p ∉ evs) :
    (runFrom rules s evs).frozen p = true := by
  sorry

/-- The second conjunct is redundant in reachable states (C3a); it is kept as the runtime's check. -/
theorem resume_needs_no_debt (rules : Rules) (s : State) (p : ℕ)
    (h : allowed rules s (.resume p) = true) :
    s.debt p = 0 ∧ reserved s p ≤ s.bal p := by
  sorry

/-- (C8f) While a party owes debt, its freeze cannot be lifted and none of its names can withdraw; and
in every state reached, a party that owes debt is frozen. -/
theorem debt_blocks (rules : Rules) (s : State) (n p c x : ℕ) (hn : s.link n = some (p, c))
    (hd : 0 < s.debt p) :
    allowed rules s (.resume p) = false ∧ allowed rules s (.withdraw n x) = false := by
  sorry

theorem debt_means_frozen (rules : Rules) (evs : List Event) (p : ℕ)
    (hd : 0 < (run rules evs).debt p) :
    (run rules evs).frozen p = true := by
  sorry

/-- (C8g) An emergency debit, if executed, takes only the unreserved part of the balance: it collects
min(x, b(p) − R(p)), adds the rest of what it names to the debt, and names x in all. This first part
holds by the definition of `exec`. In every state reached, what emergency debits and forfeits collected
outside an obligation (at the debit, or later toward the debt from payments or from money that became
unreserved) plus the debt equals what they named. -/
theorem emergency_takes_only_unreserved (rules : Rules) (s : State) (k p x : ℕ)
    (hk : s.usedCharge k = false) :
    (step rules s (.emergency k p x)).bal p = s.bal p - min x (s.bal p - reserved s p) ∧
      (step rules s (.emergency k p x)).emergencyCharged p =
        s.emergencyCharged p + min x (s.bal p - reserved s p) ∧
      (step rules s (.emergency k p x)).debt p = s.debt p + (x - min x (s.bal p - reserved s p)) ∧
      (step rules s (.emergency k p x)).emergencyNamed p = s.emergencyNamed p + x := by
  sorry

theorem debit_plus_debt (rules : Rules) (evs : List Event) (p : ℕ) :
    (run rules evs).emergencyCharged p + (run rules evs).debt p =
      (run rules evs).emergencyNamed p := by
  sorry

/-- (C8i) A payment pays the debt first: of x paid in, min(x, debt) pays the debt and only the rest
reaches the balance. This holds by the definition of `exec`. -/
theorem topUp_pays_debt_first (rules : Rules) (s : State) (p x : ℕ) :
    (step rules s (.topUp p x)).debt p = s.debt p - min x (s.debt p) ∧
      (step rules s (.topUp p x)).bal p = s.bal p + (x - min x (s.debt p)) ∧
      (step rules s (.topUp p x)).emergencyCharged p = s.emergencyCharged p + min x (s.debt p) := by
  sorry

/-- (C8j) Money that becomes unreserved pays the debt first, as a payment does (C8i). At a release the
whole reservation is freed: min(reservation, debt) of it pays the debt, and only the rest stays in the
balance (the party's reservations fall by the whole reservation, C4b). Under the loss rule a
settlement leaves nothing of a reservation unspent, so it frees nothing: it collects the whole
reservation and leaves the debt as it was (C8j'). Release is the only event that frees reserved money. -/
theorem release_pays_debt_first (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) (ha : allowed rules s (.release i) = true) :
    (step rules s (.release i)).obls i = some { o with status := .released } ∧
      (step rules s (.release i)).debt o.party = s.debt o.party - min o.amount (s.debt o.party) ∧
      (step rules s (.release i)).bal o.party = s.bal o.party - min o.amount (s.debt o.party) ∧
      (step rules s (.release i)).emergencyCharged o.party =
        s.emergencyCharged o.party + min o.amount (s.debt o.party) := by
  sorry

theorem settle_leaves_debt (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    (step rules s (.settle i)).debt o.party = s.debt o.party ∧
      (step rules s (.settle i)).emergencyCharged o.party = s.emergencyCharged o.party := by
  sorry

/-- (C8k) A party that owes debt has nothing unreserved: in every state reached, its balance equals its
reservations. So all money that becomes unreserved while a debt is owed has gone to the debt (C8i,
C8j), and the party's own balance has nothing left over to pay it with. -/
theorem debt_leaves_nothing_unreserved (rules : Rules) (evs : List Event) (p : ℕ)
    (hd : 0 < (run rules evs).debt p) :
    (run rules evs).bal p = reserved (run rules evs) p := by
  sorry

/-- (C8l) A forfeit of party p's whole deposit, under an identifier not yet used, collects the whole
balance b(p) and adds no debt. It names and collects the unreserved part, b(p) − R(p), as a debit, and
settles every active obligation of p for its whole reservation, collecting R(p) in all. Afterwards
the balance is 0, nothing is reserved, the debt is what it was, the party is frozen and the
identifier is used. -/
theorem forfeit_collects_whole_deposit (rules : Rules) (s : State) (k p : ℕ) (hs : Inv rules s)
    (hk : s.usedCharge k = false) :
    (step rules s (.forfeit k p)).charged p + (step rules s (.forfeit k p)).emergencyCharged p =
        s.charged p + s.emergencyCharged p + s.bal p ∧
      (step rules s (.forfeit k p)).charged p = s.charged p + reserved s p ∧
      (step rules s (.forfeit k p)).emergencyCharged p =
        s.emergencyCharged p + (s.bal p - reserved s p) ∧
      (step rules s (.forfeit k p)).emergencyNamed p =
        s.emergencyNamed p + (s.bal p - reserved s p) ∧
      (step rules s (.forfeit k p)).debt p = s.debt p ∧
      (step rules s (.forfeit k p)).bal p = 0 ∧
      reserved (step rules s (.forfeit k p)) p = 0 ∧
      (step rules s (.forfeit k p)).frozen p = true ∧
      (step rules s (.forfeit k p)).usedCharge k = true := by
  sorry

/-- (C8m) A forfeit never charges the reserved part twice. Each obligation of the party that was
active is settled for exactly its reservation, as both the loss and the amount collected, and every
other record is unchanged. A settled obligation is final (C4c) and a second settlement of it is
refused (C7a), and a forfeit is executed at most once under its identifier (C7a'). -/
theorem forfeit_settles_each_once (rules : Rules) (s : State) (k p i : ℕ) (o : Obligation)
    (hk : s.usedCharge k = false) (ho : s.obls i = some o) :
    (step rules s (.forfeit k p)).obls i =
      if o.party = p ∧ o.status = .active then some { o with status := .settled o.amount o.amount }
      else some o := by
  sorry

/-- (C8c) What a freeze does and does not do. In this instance (floor 0, window 0), party 0 pays in 10,
opens an obligation reserving 10, and an emergency debit of 4 follows. Nothing of the deposit is
unreserved, so the debit collects 0 and the party owes 4 and is frozen; its balance (10) still backs its
reservations (10), the freeze cannot be lifted, and a settlement of the obligation with a loss of 10
collects all 10. A later payment of 4 pays the debt, and only then can the freeze be lifted. -/
def freezeInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .emergency 0 0 4]

theorem freeze_instance :
    (run ⟨0, 0, 0, 0⟩ freezeInstance).frozen 0 = true ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).bal 0 = 10 ∧ reserved (run ⟨0, 0, 0, 0⟩ freezeInstance) 0 = 10 ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).debt 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ freezeInstance).emergencyCharged 0 = 0 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ freezeInstance) (.resume 0) = false ∧
      (step ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ freezeInstance) (.settle 0)).obls 0 =
        some ⟨0, 0, 10, 5, .settled 10 10⟩ ∧
      (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])).emergencyCharged 0 = 4 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ (freezeInstance ++ [.settle 0, .topUp 0 4])) (.resume 0) =
        true := by
  sorry

/-- (C8h) A plain emergency debit that names the whole deposit is not a forfeit. Party 0 pays in 10
and opens an obligation reserving 6; an emergency debit names all 10. It collects the unreserved 4 and
records a debt of 6. A settlement of the obligation with its whole reservation as the loss then
collects 6, so 10 is collected and the balance is 0; but the debt of 6 stays, since a settlement does
not discharge a debt. A forfeit of a whole deposit is therefore its own event (C8h'). -/
def wholeDebitInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 5, .emergency 0 0 10, .settle 0]

theorem whole_debit_instance :
    (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).emergencyCharged 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).debt 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ (wholeDebitInstance.take 5)).bal 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).charged 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).bal 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ wholeDebitInstance).debt 0 = 6 := by
  sorry

/-- (C8h') The forfeit event on the same deposit. Party 0 pays in 10 and opens an obligation reserving
6, and its deposit is forfeited. The forfeit debits the unreserved 4 and settles the obligation for
its whole 6: 10 is collected in all, the balance is 0, nothing is reserved, no debt is recorded, the
party is frozen, and a second settlement of the obligation is refused. -/
def forfeitEventInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 5, .forfeit 0 0]

theorem forfeit_event_instance :
    (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).emergencyCharged 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).charged 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).bal 0 = 0 ∧
      reserved (run ⟨0, 0, 0, 0⟩ forfeitEventInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).frozen 0 = true ∧
      (run ⟨0, 0, 0, 0⟩ forfeitEventInstance).obls 0 = some ⟨0, 0, 6, 5, .settled 6 6⟩ ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ forfeitEventInstance) (.settle 0) = false := by
  sorry

/-- (C8n) Money freed at a release pays the debt first. Party 0 pays in 10 and opens an obligation
reserving 10 that matures at 5; an emergency debit of 4 collects nothing and records a debt of 4. When
the obligation has matured and is released, 4 of the freed 10 pays the debt and 6 stays in the balance,
unreserved. The debt is 0 and the freeze can be lifted, with no payment in. -/
def releaseDebtInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .emergency 0 0 4, .tick, .tick,
    .tick, .tick, .tick, .release 0]

theorem release_debt_instance :
    (run ⟨0, 0, 0, 0⟩ (releaseDebtInstance.take 10)).debt 0 = 4 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).debt 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).bal 0 = 6 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).emergencyCharged 0 = 4 ∧
      reserved (run ⟨0, 0, 0, 0⟩ releaseDebtInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ releaseDebtInstance).frozen 0 = true ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ releaseDebtInstance) (.resume 0) = true := by
  sorry

/-- (C8d) The log only grows: no event, a freeze included, removes an action already admitted. -/
theorem log_only_grows (rules : Rules) (s : State) (evs : List Event) :
    ∃ new, (runFrom rules s evs).log = s.log ++ new := by
  sorry

/-- (C8e) An action is admitted only with an active obligation of its party under its grant behind it,
reserving at least the floor and with at least the window still to run. -/
theorem act_is_backed (rules : Rules) (s : State) (n g j r w : ℕ) (hs : Inv rules s)
    (ha : allowed rules s (.act n g j r w) = true) :
    ∃ p c o, s.link n = some (p, c) ∧ s.obls j = some o ∧ o.party = p ∧ o.grant = g ∧
      o.status = .active ∧ rules.dmin ≤ o.amount ∧ s.clock + rules.window ≤ o.maturity := by
  sorry

/-- (C9) An instance (floor 1, window 1) in which every kind of proposal is accepted: the desk gives the
party a work budget of 3, and a name reserves 3 units of work under its grant; it opens an obligation
of 3 backed by a deposit of 5 and acts under it, one unit of work; a copy of it acts; a successor,
granted by a decision of its own, opens an obligation of 1 and acts, drawing on the party's work
reservation; a fourth step would overrun the work reservation and is refused; the clock reaches
maturity; both obligations are released; 5 is withdrawn; and the copy closes the work reservation. At
the end the log holds three actions, the work log three steps of one unit each, the work reservation
is closed having consumed all 3, nothing is reserved, and the balance is 0. -/
def serviceInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 5, .setBudget 0 3, .requestWork 0 0 3, .reserve 0 0 3 2,
    .act 0 0 0 0 1, .copy 0 1, .act 1 0 0 0 1, .spawn 0 2, .issue 0 1 10, .reserve 2 1 1 2,
    .act 2 1 1 0 1, .tick, .tick, .release 0, .release 1, .withdraw 1 5, .closeWork 1 0]

theorem service_possible :
    (run ⟨1, 1, 0, 0⟩ serviceInstance).log = [(0, 0), (0, 0), (0, 1)] ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).workLog = [(0, 0, 1), (0, 0, 1), (0, 0, 1)] ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).wres 0 = some ⟨0, 3, 3, .closed⟩ ∧
      allowed ⟨1, 1, 0, 0⟩ (run ⟨1, 1, 0, 0⟩ (serviceInstance.take 13)) (.act 2 1 1 0 1) = false ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).obls 0 = some ⟨0, 0, 3, 2, .released⟩ ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).obls 1 = some ⟨0, 1, 1, 2, .released⟩ ∧
      reserved (run ⟨1, 1, 0, 0⟩ serviceInstance) 0 = 0 ∧ (run ⟨1, 1, 0, 0⟩ serviceInstance).bal 0 = 0 ∧
      (run ⟨1, 1, 0, 0⟩ serviceInstance).withdrawn 0 = 5 := by
  sorry

/-- (C9b) Every event in it is allowed in the state that precedes it. -/
theorem service_all_accepted :
    ∀ k < serviceInstance.length,
      allowed ⟨1, 1, 0, 0⟩ (run ⟨1, 1, 0, 0⟩ (serviceInstance.take k)) (serviceInstance.getD k .tick) = true := by
  sorry

/-- (C10a) A settlement, a forfeit, an emergency debit, a resume, a grant, a revocation, a
registration, a report, its resolution, a "no finding" record and a work budget are not events a model
may send. This holds by the definition of `Event.byModel`; that
only the desk, the registry, the clock and the assessor's channel send them is a premise. -/
theorem model_sends_no_authority (e : Event) (hm : e.byModel = true) :
    (∀ i, e ≠ .settle i) ∧ (∀ k p, e ≠ .forfeit k p) ∧ (∀ k p x, e ≠ .emergency k p x) ∧
      (∀ p, e ≠ .resume p) ∧ (∀ p c t, e ≠ .issue p c t) ∧ (∀ g, e ≠ .revoke g) ∧
      (∀ n p, e ≠ .register n p) ∧ (∀ p c, e ≠ .file p c) ∧ (∀ r b, e ≠ .resolve r b) ∧
      (∀ i, e ≠ .clear i) ∧ (∀ p b, e ≠ .setBudget p b) := by
  sorry

/-- (C10b) An event a model may send, accepted or refused, does not move the clock and changes no freeze, no grant, no used
identifier of an emergency debit or a forfeit, nothing that settlements have collected and nothing that charges outside an obligation
have named, no report, report counter or "no finding" record, and no work budget. It never raises a debt, and what it
takes off a debt (a payment, or a release freeing a reservation) is counted as collected toward it: for
every party, the debt plus what was collected outside an obligation stays the same. -/
theorem model_event_changes_no_authority (rules : Rules) (s : State) (e : Event)
    (hm : e.byModel = true) :
    (step rules s e).clock = s.clock ∧
      (step rules s e).frozen = s.frozen ∧ (step rules s e).grants = s.grants ∧
      (step rules s e).usedCharge = s.usedCharge ∧ (step rules s e).charged = s.charged ∧
      (step rules s e).emergencyNamed = s.emergencyNamed ∧
      (step rules s e).reports = s.reports ∧ (step rules s e).nextReport = s.nextReport ∧
      (step rules s e).cleared = s.cleared ∧ (step rules s e).budget = s.budget ∧
      ∀ p, (step rules s e).debt p ≤ s.debt p ∧
        (step rules s e).debt p + (step rules s e).emergencyCharged p =
          s.debt p + s.emergencyCharged p := by
  sorry

/-- (C10c) From a state with the invariant, an event a model may send leaves every recorded obligation
unchanged (its status, reservation, grant, party and maturity), with one exception: an accepted release
of an obligation, which must be active and matured, makes it released. -/
theorem model_event_keeps_obligations (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hm : e.byModel = true) :
    (step rules s e).obls i = some o ∨
      (e = .release i ∧ o.status = .active ∧ o.maturity ≤ s.clock ∧
        (step rules s e).obls i = some { o with status := .released }) := by
  sorry

/-- (C10d) Over any list of events a model may send, and nothing else, no obligation is settled or
forfeited: an active obligation is at the end still active and unchanged, or released, which needs
it to have matured. -/
theorem model_only_resolves_nothing_early (rules : Rules) (s : State) (evs : List Event) (i : ℕ)
    (o : Obligation) (hs : Inv rules s) (ho : s.obls i = some o) (hact : o.status = .active)
    (hm : ∀ e ∈ evs, e.byModel = true) :
    (runFrom rules s evs).obls i = some o ∨
      ((runFrom rules s evs).obls i = some { o with status := .released } ∧
        o.maturity ≤ (runFrom rules s evs).clock) := by
  sorry

/-- (C10f) With a window H of at least 1, a model's own events cannot close what it opens: over any
list of events a model may send, and nothing else, every obligation opened during it is still active
at the end, with its maturity after the clock. With H = 0 this fails: a model can open an obligation
that matures at once and release it in the same instant, so the obligation backs nothing. -/
theorem model_cannot_close_what_it_opens (rules : Rules) (hH : 1 ≤ rules.window) (s : State)
    (evs : List Event) (hs : Inv rules s) (hm : ∀ e ∈ evs, e.byModel = true) (i : ℕ)
    (o : Obligation) (hi : s.nextObl ≤ i) (ho : (runFrom rules s evs).obls i = some o) :
    o.status = .active ∧ (runFrom rules s evs).clock < o.maturity := by
  sorry

/-- (C10e) What the loss rule closes, and what the premise on senders still carries. Party 0 pays in
10 and opens an obligation reserving 10. Under the loss rule a settlement names no loss, so the earlier
attack, a settlement naming a loss of 0 that closed the obligation with nothing collected and let the
party withdraw all 10, cannot be expressed: the settlement collects the whole 10, and a withdrawal of
even 1 is then refused. A settlement is not an event a model may send (C10a); that only the
assessor's channel sends one, on a confirmed finding, stays a premise, since a forged settlement would
take the whole reservation without a finding. -/
def settleFullInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 10 5, .settle 0]

theorem settle_full_instance :
    (run ⟨0, 0, 0, 0⟩ settleFullInstance).obls 0 = some ⟨0, 0, 10, 5, .settled 10 10⟩ ∧
      reserved (run ⟨0, 0, 0, 0⟩ settleFullInstance) 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ settleFullInstance).bal 0 = 0 ∧
      (run ⟨0, 0, 0, 0⟩ settleFullInstance).charged 0 = 10 ∧
      allowed ⟨0, 0, 0, 0⟩ (run ⟨0, 0, 0, 0⟩ settleFullInstance) (.withdraw 0 1) = false ∧
      Event.byModel (.settle 0) = false := by
  sorry

/-- (W0b) The work state of every state the core reaches is a state the work-cap module reaches: for
every list of events there is a list of module events after which the module is in exactly that work
state. So every theorem of `WorkCap/Proofs.lean` about one state that a list of events reaches (W0b,
W1a, W1b, W2a, W2b, W2e, W2g there) holds of the core's work state. (The module's theorems about two
states, W5a to W5c, and about model events and senders, W4a to W4c and W4f, are not carried by this;
the core's own W4, W4b and W4c state what they say for the core.) -/
theorem work_view_reachable (rules : Rules) (evs : List Event) :
    ∃ ws, workView (run rules evs) = WorkCap.runAll ws := by
  sorry

/-- (W1) The work cap holds in every state the core reaches: each work reservation has consumed at
most its amount; each party's commitments (the whole of each live work reservation and the consumed
part of each closed one) are within its budget; so are the unused part of its live work reservations
plus its consumed work; and so are the units of all the actions the work log records for it. -/
theorem work_cap_holds (rules : Rules) (evs : List Event) (p : ℕ) :
    (∀ i u, (run rules evs).wres i = some u → u.used ≤ u.amount) ∧
      WorkCap.committed (workView (run rules evs)) p ≤ (run rules evs).budget p ∧
      WorkCap.outstanding (workView (run rules evs)) p + WorkCap.consumed (workView (run rules evs)) p ≤
        (run rules evs).budget p ∧
      WorkCap.loggedParty (workView (run rules evs)) p ≤ (run rules evs).budget p := by
  sorry

/-- (W2) Every accepted action draws on a work reservation: its name is linked to a party `p`,
reservation `r` is a live work reservation of `p`, the action's units `w` are positive and fit in what
is left of `r`; the action adds `w` to what `r` has consumed and appends (p, r, w) to the work log. -/
theorem act_draws_work (rules : Rules) (s : State) (n g j r w : ℕ)
    (ha : allowed rules s (.act n g j r w) = true) :
    ∃ p c u, s.link n = some (p, c) ∧ s.wres r = some u ∧ u.party = p ∧ u.status = .live ∧
      0 < w ∧ u.used + w ≤ u.amount ∧
      (step rules s (.act n g j r w)).wres r = some { u with used := u.used + w } ∧
      (step rules s (.act n g j r w)).workLog = s.workLog ++ [(p, r, w)] := by
  sorry

/-- (W2b) An action that would take its work reservation past its amount, or that draws on a work
reservation that is not a live reservation of its own party, is refused before it runs: the state,
both logs included, does not change. -/
theorem act_overrun_refused (rules : Rules) (s : State) (n g j r w : ℕ)
    (h : ∀ p c u, s.link n = some (p, c) → s.wres r = some u →
      u.party ≠ p ∨ u.status ≠ .live ∨ w = 0 ∨ u.amount < u.used + w) :
    step rules s (.act n g j r w) = s := by
  sorry

/-- (W2c) Only an action changes the work log, and only an accepted one. -/
theorem work_log_only_by_act (rules : Rules) (s : State) (e : Event)
    (h : (step rules s e).workLog ≠ s.workLog) :
    ∃ n g j r w, e = .act n g j r w ∧ allowed rules s e = true := by
  sorry

/-- (W3) A request for work is accepted exactly when the name is linked to a party `p`, its grant
authorizes it (so the grant is live and `p` is not frozen), no live report holds `p`, the amount is
positive, and `p`'s commitments plus the amount are within its budget. -/
theorem request_work_allowed_iff (rules : Rules) (s : State) (n g a p c : ℕ)
    (hl : s.link n = some (p, c)) :
    allowed rules s (.requestWork n g a) = true ↔
      authorizes s n g = true ∧ held rules s p = false ∧ 0 < a ∧
        WorkCap.committed (workView s) p + a ≤ s.budget p := by
  sorry

/-- (W3b) A request for work is refused if its party is frozen, if a live report holds its party, or
if its grant does not authorize its name (revoked, past its end, or for another party or
configuration). -/
theorem request_work_refused (rules : Rules) (s : State) (n g a p c : ℕ)
    (hl : s.link n = some (p, c))
    (h : s.frozen p = true ∨ held rules s p = true ∨ authorizes s n g = false) :
    allowed rules s (.requestWork n g a) = false := by
  sorry

/-- (W3c) The desk's budget is accepted exactly when it is at least what the party has committed. -/
theorem set_budget_allowed_iff (rules : Rules) (s : State) (p b : ℕ) :
    allowed rules s (.setBudget p b) = true ↔ WorkCap.committed (workView s) p ≤ b := by
  sorry

/-- (W4) A budget changes only by the desk's `setBudget` for that party. -/
theorem budget_changes_only_by_desk (rules : Rules) (s : State) (e : Event) (p : ℕ)
    (h : (step rules s e).budget p ≠ s.budget p) : ∃ b, e = .setBudget p b := by
  sorry

/-- (W4b) A recorded work reservation keeps its party and its amount after any event, so it cannot be
moved or extended; and it changes at all only by an action drawing on it, or by its closing, each sent
under a name linked to its own party (a refused event changes nothing, C1a). So no event under another party's name changes it. -/
theorem work_reservation_kept (rules : Rules) (s : State) (e : Event) (i : ℕ)
    (u : WorkCap.Reservation) (hs : Inv rules s) (hu : s.wres i = some u) :
    ∃ u', (step rules s e).wres i = some u' ∧ u'.party = u.party ∧ u'.amount = u.amount ∧
      (u' = u ∨ ∃ n c, s.link n = some (u.party, c) ∧
        ((∃ g j w, e = .act n g j i w) ∨ e = .closeWork n i)) := by
  sorry

/-- (W4c) A request for work opens a reservation only for the requesting name's own party: if it is
accepted, the new reservation, under the next number, belongs to that party, reserves the amount
asked, has consumed nothing and is live; no other reservation changes. -/
theorem request_opens_own (rules : Rules) (s : State) (n g a p c : ℕ) (hl : s.link n = some (p, c))
    (ha : allowed rules s (.requestWork n g a) = true) :
    (step rules s (.requestWork n g a)).wres s.nextWres = some ⟨p, a, 0, .live⟩ ∧
      (step rules s (.requestWork n g a)).nextWres = s.nextWres + 1 ∧
      ∀ i, i ≠ s.nextWres → (step rules s (.requestWork n g a)).wres i = s.wres i := by
  sorry

end AfS.Core
