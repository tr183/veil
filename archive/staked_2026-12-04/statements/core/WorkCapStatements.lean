/-
Statements of the hard-capped work reservation. Each is proved in `WorkCap/Proofs.lean` with the
same statement and docstring (`extract.py check` confirms). The model is `WorkCap/Model.lean`.
-/
import WorkCap.Model

namespace AfS.WorkCap

/-- (W0) A refused event changes nothing. -/
theorem refused_unchanged (s : State) (e : Event) (h : allowed s e = false) : step s e = s := by
  sorry

/-- (W0b) The invariant holds in every state that any sequence of events reaches. -/
theorem inv_runAll (evs : List Event) : Inv (runAll evs) := by
  sorry

/-- (W1a) For every sequence of events, what steps consumed under each reservation never exceeds
the reservation's amount. -/
theorem used_le_amount (evs : List Event) (i : ℕ) (o : Reservation)
    (h : (runAll evs).res i = some o) : o.used ≤ o.amount := by
  sorry

/-- (W1b) For every sequence of events, a reservation's consumption is exactly the sum of the units
of the steps the log records as executed under it. -/
theorem used_is_logged (evs : List Event) (i : ℕ) (o : Reservation)
    (h : (runAll evs).res i = some o) : o.used = logged (runAll evs) i := by
  sorry

/-- (W1c) A step that would take its reservation past its amount is refused before it runs: the
state, the log included, does not change. -/
theorem overrun_refused (s : State) (n r w : ℕ) (o : Reservation) (ho : s.res r = some o)
    (hw : o.amount < o.used + w) : step s (.run n r w) = s := by
  sorry

/-- (W1d) A step of 0 units and a request of 0 units are refused. -/
theorem zero_refused (s : State) (n r : ℕ) :
    step s (.run n r 0) = s ∧ step s (.request n 0) = s := by
  sorry

/-- (W2a) For every sequence of events and every party, what it has committed (the whole of each
live reservation and the consumed part of each closed one) is within its budget. -/
theorem committed_le_budget (evs : List Event) (p : ℕ) :
    committed (runAll evs) p ≤ (runAll evs).budget p := by
  sorry

/-- (W2b) For every sequence of events and every party, the unused part of its live reservations
plus the work its steps consumed is within its budget. -/
theorem within_budget (evs : List Event) (p : ℕ) :
    outstanding (runAll evs) p + consumed (runAll evs) p ≤ (runAll evs).budget p := by
  sorry

/-- (W2g) In every state any sequence reaches, what a party has committed is exactly the unused part
of its live reservations plus the work its steps consumed. -/
theorem committed_split (evs : List Event) (p : ℕ) :
    outstanding (runAll evs) p + consumed (runAll evs) p = committed (runAll evs) p := by
  sorry

/-- (W2e) For every sequence of events and every party, the units of all the steps the log records
as executed by that party are within its budget. -/
theorem executed_within_budget (evs : List Event) (p : ℕ) :
    loggedParty (runAll evs) p ≤ (runAll evs).budget p := by
  sorry

/-- (W2f) The desk is refused a budget below what the party has committed. -/
theorem budget_below_committed_refused (s : State) (p b : ℕ) (hb : b < committed s p) :
    step s (.setBudget p b) = s := by
  sorry

/-- (W2c) A request is refused if the whole amount would take its party's commitments past its
budget. -/
theorem request_over_budget_refused (s : State) (n p a : ℕ) (hl : s.link n = some p)
    (ha : s.budget p < committed s p + a) : step s (.request n a) = s := by
  sorry

/-- (W2d) Closing a live reservation, in any state any sequence reaches, returns its unused part:
the party's commitments fall by exactly the amount less what was consumed, and its consumption is
unchanged. -/
theorem close_returns_unused (evs : List Event) (n r : ℕ) (o : Reservation)
    (ho : (runAll evs).res r = some o) (ha : allowed (runAll evs) (.close n r) = true) :
    committed (step (runAll evs) (.close n r)) o.party + (o.amount - o.used) =
        committed (runAll evs) o.party ∧
      consumed (step (runAll evs) (.close n r)) o.party = consumed (runAll evs) o.party := by
  sorry

/-- (W3a) No step executes without a live reservation of its own party with room for it: if an
event changes the log, it is a step `run n r w` whose name is linked to a party `p`, reservation `r`
is live and `p`'s, the step's units are positive and fit in what is left of it, and exactly (p, r, w) is appended. -/
theorem step_needs_own_live_reservation (s : State) (e : Event) (h : (step s e).log ≠ s.log) :
    ∃ n r w p o, e = .run n r w ∧ s.link n = some p ∧ s.res r = some o ∧ o.party = p ∧
      o.status = .live ∧ 0 < w ∧ o.used + w ≤ o.amount ∧ (step s e).log = s.log ++ [(p, r, w)] := by
  sorry

/-- (W3b) The same along every sequence: if the k-th event changes the log, then in the state
before it, it was a step of positive units under a live reservation of its own name's party, with
room for it. -/
theorem every_step_backed (evs : List Event) (k : ℕ) (hk : k < evs.length)
    (h : (runAll (evs.take (k + 1))).log ≠ (runAll (evs.take k)).log) :
    ∃ n r w p o, evs[k] = .run n r w ∧ (runAll (evs.take k)).link n = some p ∧
      (runAll (evs.take k)).res r = some o ∧ o.party = p ∧ o.status = .live ∧ 0 < w ∧
      o.used + w ≤ o.amount := by
  sorry

/-- (W3c) A step drawn from another party's reservation is refused. -/
theorem foreign_draw_refused (s : State) (n r w p : ℕ) (o : Reservation) (hl : s.link n = some p)
    (ho : s.res r = some o) (hp : o.party ≠ p) : step s (.run n r w) = s := by
  sorry

/-- (W4a) An event a model may send, accepted or refused, changes no budget and no link. -/
theorem model_keeps_budget_and_links (s : State) (e : Event) (hm : e.byModel = true) :
    (step s e).budget = s.budget ∧ (step s e).link = s.link := by
  sorry

/-- (W4b) An event a model may send, in any state any sequence reaches, leaves every reservation
of every other party exactly as it was: a reservation whose party is not the party the sender's name
is linked to is unchanged. -/
theorem model_keeps_others (evs : List Event) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (ho : (runAll evs).res i = some o)
    (hother : ∀ n, e.sender = some n → (runAll evs).link n ≠ some o.party) :
    (step (runAll evs) e).res i = some o := by
  sorry

/-- (W4f) An event a model may send, in any state any sequence reaches, leaves every other party's
position as it was: for a party that the sender's name is not linked to, its commitments, the unused
part of its live reservations and its consumption are unchanged. -/
theorem model_keeps_others_totals (evs : List Event) (e : Event) (hm : e.byModel = true) (q : ℕ)
    (hother : ∀ n, e.sender = some n → (runAll evs).link n ≠ some q) :
    committed (step (runAll evs) e) q = committed (runAll evs) q ∧
      outstanding (step (runAll evs) e) q = outstanding (runAll evs) q ∧
      consumed (step (runAll evs) e) q = consumed (runAll evs) q := by
  sorry

/-- (W4c) A reservation that an event a model may send creates belongs to the party the sender's
name is linked to. -/
theorem model_opens_only_own (s : State) (e : Event) (hm : e.byModel = true) (i : ℕ)
    (o : Reservation) (hn : s.res i = none) (ho : (step s e).res i = some o) :
    ∃ n, e.sender = some n ∧ s.link n = some o.party := by
  sorry

/-- (W4d) No event, from any sender, changes the party or the amount of a recorded reservation (in
any state any sequence reaches): a reservation cannot be extended or moved. -/
theorem amount_fixed (evs : List Event) (e : Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) :
    ∃ o', (step (runAll evs) e).res i = some o' ∧ o'.party = o.party ∧ o'.amount = o.amount := by
  sorry

/-- (W4e) A budget changes only by the desk's event setting it. -/
theorem budget_changes_only_by_desk (s : State) (e : Event) (p : ℕ)
    (h : (step s e).budget p ≠ s.budget p) : ∃ b, e = .setBudget p b := by
  sorry

/-- (W5a) Consumption is monotone: along every sequence, each recorded reservation stays recorded
with at least the consumption it had. -/
theorem used_monotone (evs evs' : List Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) :
    ∃ o', (runAll (evs ++ evs')).res i = some o' ∧ o.used ≤ o'.used := by
  sorry

/-- (W5b) Each party's total consumption never falls along any sequence. -/
theorem consumed_monotone (evs evs' : List Event) (p : ℕ) :
    consumed (runAll evs) p ≤ consumed (runAll (evs ++ evs')) p := by
  sorry

/-- (W5c) A closed reservation stays closed, and exactly as it was, whatever events follow. -/
theorem closed_stays_closed (evs evs' : List Event) (i : ℕ) (o : Reservation)
    (ho : (runAll evs).res i = some o) (hc : o.status = .closed) :
    (runAll (evs ++ evs')).res i = some o := by
  sorry

/-- (W6) An instance with two parties. The registry links name 10 to party 0 and name 11 to party 1;
the desk gives them budgets 10 and 5. Party 0 reserves 6 (reservation 0) and party 1 reserves 5
(reservation 1); party 1's further request of 1 is refused (over budget). Party 0 runs a step of 4;
its step of 3 is refused (4 + 3 > 6, an overrun); name 11 is refused a step from, and the close of,
party 0's reservation. Party 1 runs a step of 5. Party 0 closes reservation 0, returning 2, after which
a step from it is refused, and its new request of 6 is accepted (4 + 6 = 10). The desk is refused a
budget of 9 for party 0, below its commitments, and a request from name 12, which the registry never
linked, is refused. -/
def instanceEvents : List Event :=
  [.register 10 0, .register 11 1, .setBudget 0 10, .setBudget 1 5, .request 10 6, .request 11 5,
    .request 11 1, .run 10 0 4, .run 10 0 3, .run 11 0 1, .run 11 1 5, .close 11 0, .close 10 0,
    .run 10 0 1, .request 10 6, .setBudget 0 9, .request 12 1]

/-- (W6a) Which events of the instance are accepted, in order. -/
theorem instance_accepted :
    (List.range instanceEvents.length).map
        (fun k => allowed (runAll (instanceEvents.take k)) (instanceEvents.getD k (.register 0 0))) =
      [true, true, true, true, true, true, false, true, false, false, true, false, true, false, true,
        false, false] := by
  sorry

/-- (W6b) The end state of the instance: two executed steps in the log; reservation 0 closed with 4
of 6 consumed, reservation 1 live and used up, reservation 2 live and untouched; party 0 has 6
outstanding and 4 consumed against a budget of 10, party 1 nothing outstanding and 5 consumed against
5. -/
theorem instance_end :
    (runAll instanceEvents).log = [(0, 0, 4), (1, 1, 5)] ∧
      (runAll instanceEvents).res 0 = some ⟨0, 6, 4, .closed⟩ ∧
      (runAll instanceEvents).res 1 = some ⟨1, 5, 5, .live⟩ ∧
      (runAll instanceEvents).res 2 = some ⟨0, 6, 0, .live⟩ ∧
      (runAll instanceEvents).nextRes = 3 ∧
      outstanding (runAll instanceEvents) 0 = 6 ∧ consumed (runAll instanceEvents) 0 = 4 ∧
      (runAll instanceEvents).budget 0 = 10 ∧
      outstanding (runAll instanceEvents) 1 = 0 ∧ consumed (runAll instanceEvents) 1 = 5 ∧
      (runAll instanceEvents).budget 1 = 5 := by
  sorry

end AfS.WorkCap
