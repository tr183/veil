/-
Statements of the hold (DIRECTION §33: a pending report holds its party's withdrawals, new obligations
and releases; §34 call 1: a release needs a grace window after maturity, or a "no finding" record).
Each is proved in `EnforceableCore/Hold.lean` with the same statement and docstring. The rule is in
`EnforceableCore/Model.lean`; the names used here are defined in `EnforceableCore/HoldDefs.lean`.
-/
import EnforceableCore.HoldDefs

namespace AfS.Core

/-! ## The facts about reports that every reachable state has -/

/-- (H0d) Every reachable state has the facts about reports of `HoldInv`, and every step keeps them
from a state that has them and the invariant. -/
theorem holdInv_step (rules : Rules) (s : State) (e : Event) (hs : Inv rules s) (hh : HoldInv s) :
    HoldInv (step rules s e) := by
  sorry

theorem holdInv_run (rules : Rules) (evs : List Event) : HoldInv (run rules evs) := by
  sorry

/-! ## The rule -/

/-- (H0a) Filing a report records it, open, under the next number, with the present clock as its
filing time, and holds its party at once. -/
theorem file_holds (rules : Rules) (s : State) (p : ℕ) (c : Claim)
    (ha : allowed rules s (.file p c) = true) :
    (step rules s (.file p c)).reports s.nextReport = some ⟨p, c, s.clock, .open⟩ ∧
      held rules (step rules s (.file p c)) p = true := by
  sorry

/-- (H0b) While its party is held, a withdrawal by any name of the party, opening an obligation, and
the release of any obligation of the party are refused. -/
theorem held_blocks (rules : Rules) (s : State) (p n c g x a m i : ℕ) (o : Obligation)
    (hp : held rules s p = true) (hn : s.link n = some (p, c)) (ho : s.obls i = some o)
    (hop : o.party = p) :
    allowed rules s (.withdraw n x) = false ∧ allowed rules s (.reserve n g a m) = false ∧
      allowed rules s (.release i) = false := by
  sorry

/-- (H0c) The hold does not touch actions under existing obligations and existing work reservations:
whether an action is accepted, and what it does to the log, the work reservations and the work log, do
not depend on the reports. (A held party cannot reserve more work: W3.) -/
theorem act_ignores_reports (rules : Rules) (s : State) (n g i r w : ℕ) (rs : ℕ → Option Report)
    (nr : ℕ) :
    allowed rules { s with reports := rs, nextReport := nr } (.act n g i r w) =
        allowed rules s (.act n g i r w) ∧
      (exec { s with reports := rs, nextReport := nr } (.act n g i r w)).log =
        (exec s (.act n g i r w)).log ∧
      (exec { s with reports := rs, nextReport := nr } (.act n g i r w)).wres =
        (exec s (.act n g i r w)).wres ∧
      (exec { s with reports := rs, nextReport := nr } (.act n g i r w)).workLog =
        (exec s (.act n g i r w)).workLog := by
  sorry

/-! ## What a resolution collects -/

/-- (H1a) A confirmed resolution, if accepted, collects exactly the value of its claim (`claimValue`):
for a claim on an obligation, the whole reservation, recorded as both the loss and the amount
collected; for a claim of a forfeit, the party's whole balance. It adds no debt and marks the report
confirmed. It is accepted exactly when the report is live and, for a claim on an obligation, that
obligation is still active. -/
theorem resolve_collects (rules : Rules) (s : State) (r : ℕ) (x : Report) (hs : Inv rules s)
    (hh : HoldInv s) (hx : s.reports r = some x) (ha : allowed rules s (.resolve r true) = true) :
    (step rules s (.resolve r true)).charged x.party +
        (step rules s (.resolve r true)).emergencyCharged x.party =
      s.charged x.party + s.emergencyCharged x.party + claimValue s x ∧
      (step rules s (.resolve r true)).debt x.party = s.debt x.party ∧
      (step rules s (.resolve r true)).reports r = some { x with status := .confirmed } ∧
      ∀ i o, x.claim = .obligation i → s.obls i = some o →
        (step rules s (.resolve r true)).obls i = some { o with status := .settled o.amount o.amount } := by
  sorry

theorem resolve_allowed_iff (rules : Rules) (s : State) (r : ℕ) (x : Report)
    (hx : s.reports r = some x) :
    allowed rules s (.resolve r true) = true ↔
      x.status = .open ∧ s.clock ≤ x.filed + rules.reportWindow ∧
        ∀ i, x.claim = .obligation i → ∃ o, s.obls i = some o ∧ o.status = .active := by
  sorry

/-- (H1) Race-freedom. Let report r, against party p, be open, with its confirmation accepted now (for
instance right after it is filed). Let any events follow, from any senders, model events and other
parties' events included, provided that (i) none of them charges p (`NoChargeAgainst`: no settlement of
an obligation of p, no emergency debit or forfeit against p, no confirmed resolution of a report against
p, r's own included), (ii) none resolves r, dismissal included, (iii) the report has not lapsed at the end,
and (iv) for a claim of a forfeit only, no payment into p's deposit. Then the confirmation is still
accepted at the end, the report and the value of its claim are unchanged, and resolving it at the end
collects exactly what resolving it now collects, in the same accounts (settlements, and outside an
obligation). -/
theorem race_free (rules : Rules) (s : State) (evs : List Event) (r : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (ha : allowed rules s (.resolve r true) = true)
    (hnc : NoChargeAgainst rules x.party s evs)
    (hnr : ∀ b, Event.resolve r b ∉ evs)
    (hlive : (runFrom rules s evs).clock ≤ x.filed + rules.reportWindow)
    (hnp : (∃ k, x.claim = .forfeit k) → ∀ y, Event.topUp x.party y ∉ evs) :
    allowed rules (runFrom rules s evs) (.resolve r true) = true ∧
      (runFrom rules s evs).reports r = some x ∧
      claimValue (runFrom rules s evs) x = claimValue s x ∧
      ∃ dc de, dc + de = claimValue s x ∧
        (step rules s (.resolve r true)).charged x.party = s.charged x.party + dc ∧
        (step rules s (.resolve r true)).emergencyCharged x.party = s.emergencyCharged x.party + de ∧
        (step rules (runFrom rules s evs) (.resolve r true)).charged x.party =
          (runFrom rules s evs).charged x.party + dc ∧
        (step rules (runFrom rules s evs) (.resolve r true)).emergencyCharged x.party =
          (runFrom rules s evs).emergencyCharged x.party + de := by
  sorry

/-- (H1b) What can change the value of a live report's claim, one event at a time: only a charge
against its party or a payment into its party's deposit (a necessary condition; H1c shows that for a
claim on an obligation most such charges do not change it). -/
theorem claim_value_step (rules : Rules) (s : State) (e : Event) (r : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (hl : liveAgainst rules s x.party r = true)
    (hc : chargeTarget s e ≠ some x.party) (hp : ∀ y, e ≠ .topUp x.party y) :
    claimValue (step rules s e) x = claimValue s x := by
  sorry

/-- (H1c) For a claim on an obligation, the list is shorter. While the report is live, its value
changes only by a settlement of that obligation, a forfeit of its party's deposit, or a confirmed
resolution of a report whose claim is that obligation or a forfeit of the same party. Emergency
debits against the party, settlements of its other obligations and payments in do not change it. -/
theorem obligation_claim_step (rules : Rules) (s : State) (e : Event) (r i : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x) (hi : x.claim = .obligation i)
    (hl : liveAgainst rules s x.party r = true)
    (hchg : claimValue (step rules s e) x ≠ claimValue s x) :
    e = .settle i ∨ (∃ k, e = .forfeit k x.party) ∨
      ∃ r' x', e = .resolve r' true ∧ s.reports r' = some x' ∧
        (x'.claim = .obligation i ∨ (∃ k, x'.claim = .forfeit k) ∧ x'.party = x.party) := by
  sorry

/-- (H1d) For a claim of a forfeit, a payment into the party's deposit raises the claim's value by
what reaches the balance, after the debt is paid. -/
theorem forfeit_claim_topUp (rules : Rules) (s : State) (x : Report) (k y : ℕ)
    (hk : x.claim = .forfeit k) :
    claimValue (step rules s (.topUp x.party y)) x =
      claimValue s x + (y - min y (s.debt x.party)) := by
  sorry

/-! ## What the hold covers -/

/-- (H2) Hold coverage. While party p is held, an event that lowers p's balance or p's reservations
is a charge against p by an authorized channel (a settlement of an obligation of p, an emergency debit
or forfeit against p, or a confirmed resolution of a report against p), and not an event a model may
send. -/
theorem hold_coverage (rules : Rules) (s : State) (e : Event) (p : ℕ) (hs : Inv rules s)
    (hh : HoldInv s) (hp : held rules s p = true)
    (hfall : (step rules s e).bal p < s.bal p ∨ reserved (step rules s e) p < reserved s p) :
    chargeTarget s e = some p ∧ e.byModel = false := by
  sorry

/-- (H2b) Over any list of events, from any senders and the clock included, in which no event charges
party p (`NoChargeAgainst`) and no event resolves an open report r against p, which has not lapsed at
the end, p's balance and reservations do not fall, and p is held throughout and at the end. -/
theorem hold_coverage_run (rules : Rules) (s : State) (evs : List Event) (r : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x) (hop : x.status = .open)
    (hnc : NoChargeAgainst rules x.party s evs) (hnr : ∀ b, Event.resolve r b ∉ evs)
    (hlive : (runFrom rules s evs).clock ≤ x.filed + rules.reportWindow) :
    s.bal x.party ≤ (runFrom rules s evs).bal x.party ∧
      reserved s x.party ≤ reserved (runFrom rules s evs) x.party ∧
      held rules (runFrom rules s evs) x.party = true := by
  sorry

/-! ## The hold ends -/

/-- (H3a) A party is held exactly when some report against it is open and its clock has not passed
its filing time plus D_r. -/
theorem held_iff (rules : Rules) (s : State) (p : ℕ) :
    held rules s p = true ↔
      ∃ r x, r < s.nextReport ∧ s.reports r = some x ∧ x.party = p ∧ x.status = .open ∧
        s.clock ≤ x.filed + rules.reportWindow := by
  sorry

/-- (H3b) A lapsed report can never be resolved: once the clock has passed its filing time plus D_r,
its resolution, confirmed or dismissed, is refused after every list of events, and changes nothing. -/
theorem lapsed_cannot_resolve (rules : Rules) (s : State) (evs : List Event) (r : ℕ) (x : Report)
    (b : Bool) (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (hlap : x.filed + rules.reportWindow < s.clock) :
    allowed rules (runFrom rules s evs) (.resolve r b) = false ∧
      step rules (runFrom rules s evs) (.resolve r b) = runFrom rules s evs := by
  sorry

/-- (H3c) The hold ends. If no new report against p is filed, then after any list of events with at
least D_r + 1 ticks of the clock, p is not held: every report against p has been resolved or has
lapsed. (A tick is always accepted.) -/
theorem hold_ends (rules : Rules) (s : State) (evs : List Event) (p : ℕ) (hs : Inv rules s)
    (hh : HoldInv s) (hnf : ∀ c, Event.file p c ∉ evs)
    (hticks : rules.reportWindow + 1 ≤ evs.count .tick) :
    held rules (runFrom rules s evs) p = false := by
  sorry

/-! ## Release after assessment (§34) -/

/-- (H4a) In every reachable state, a released obligation either has the assessor's "no finding"
record, made at or after its maturity, or the clock is at least its maturity plus the grace window
G_r. (At the release itself its party was not held, by (C4d).) -/
theorem released_only_after_grace (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (ho : (run rules evs).obls i = some o) (hrel : o.status = .released) :
    clearedSince (run rules evs) i o.maturity = true ∨
      o.maturity + rules.grace ≤ (run rules evs).clock := by
  sorry

/-- (H4b) A release cannot beat a report filed within G_r of maturity. In every reachable state whose
clock is before an obligation's maturity plus G_r, the obligation has not been released unless the
assessor recorded "no finding" for it at or after its maturity; so a report filed now (which records
the present clock, H0a) finds it active or already settled (by a settlement or forfeit), never
released. -/
theorem report_in_grace_finds_reservation (rules : Rules) (evs : List Event) (i : ℕ)
    (o : Obligation) (ho : (run rules evs).obls i = some o)
    (hclk : (run rules evs).clock < o.maturity + rules.grace)
    (hcl : clearedSince (run rules evs) i o.maturity = false) :
    o.status ≠ .released := by
  sorry

/-- (H4c) A report against an obligation's party blocks the obligation's release while it is live
(open, and the clock at most its filing time plus D_r), whenever it was filed (in the grace window
[m, m + G_r) or not) and whatever "no finding" record exists. It blocks only while live: once it is
dismissed, confirmed or lapsed, it no longer counts (C4d, H4d). -/
theorem grace_report_blocks_release (rules : Rules) (s : State) (i r : ℕ) (o : Obligation)
    (x : Report) (hh : HoldInv s) (ho : s.obls i = some o) (hx : s.reports r = some x)
    (hp : x.party = o.party) (hop : x.status = .open)
    (hlive : s.clock ≤ x.filed + rules.reportWindow) :
    allowed rules s (.release i) = false := by
  sorry

/-- (H4d) A silent assessor delays a release by at most G_r + D_r + 1 after maturity. If no report
against an obligation's party has been filed at or after its maturity plus G_r, then once the clock
reaches maturity + G_r + D_r + 1 every report against the party has lapsed, and the active obligation
can be released, whatever became of those reports and with no "no finding" record. (Reports filed
later, against any obligation of the party or as a forfeit, hold it again for D_r each; that the
assessor's channel does not refile without a new finding is a premise.) -/
theorem release_after_silence (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) (hact : o.status = .active)
    (hclk : o.maturity + rules.grace + rules.reportWindow + 1 ≤ s.clock)
    (hnf : ∀ r x, s.reports r = some x → x.party = o.party → x.filed < o.maturity + rules.grace) :
    allowed rules s (.release i) = true := by
  sorry

/-- (H4e) A "no finding" record counts only at or after maturity. Before the obligation's maturity
the record is refused and changes nothing; a second record is refused too; an accepted record carries
the present clock, which is at least the maturity. -/
theorem clear_only_after_maturity (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    (s.clock < o.maturity → step rules s (.clear i) = s) ∧
      ((s.cleared i).isSome = true → step rules s (.clear i) = s) ∧
      (allowed rules s (.clear i) = true →
        (step rules s (.clear i)).cleared i = some s.clock ∧ o.maturity ≤ s.clock) := by
  sorry

/-! The release rule in full is (C4d) `release_allowed_iff`, restated in `Proofs.lean`; that a model
sends no report, resolution or "no finding" record, and changes none, is (C10a) and (C10b), extended
there. -/

/-! ## Instances -/

/-- (H6a) The hold at work (floor 0, window 0, D_r = 5, G_r = 0). Party 0 pays in 10 and opens an
obligation reserving 6 that matures at 5; a withdrawal of 4 is then allowed. The assessor's channel
files a report claiming the obligation; the same withdrawal is now refused. The report is confirmed:
it collects the whole 6, the obligation is settled for 6, the balance is 4, and the withdrawal of 4 is
allowed again. -/
def holdInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 5, .file 0 (.obligation 0)]

theorem hold_instance :
    allowed ⟨0, 0, 5, 0⟩ (run ⟨0, 0, 5, 0⟩ (holdInstance.take 4)) (.withdraw 0 4) = true ∧
      held ⟨0, 0, 5, 0⟩ (run ⟨0, 0, 5, 0⟩ holdInstance) 0 = true ∧
      allowed ⟨0, 0, 5, 0⟩ (run ⟨0, 0, 5, 0⟩ holdInstance) (.withdraw 0 4) = false ∧
      allowed ⟨0, 0, 5, 0⟩ (run ⟨0, 0, 5, 0⟩ holdInstance) (.resolve 0 true) = true ∧
      (run ⟨0, 0, 5, 0⟩ (holdInstance ++ [.resolve 0 true])).charged 0 = 6 ∧
      (run ⟨0, 0, 5, 0⟩ (holdInstance ++ [.resolve 0 true])).obls 0 =
        some ⟨0, 0, 6, 5, .settled 6 6⟩ ∧
      (run ⟨0, 0, 5, 0⟩ (holdInstance ++ [.resolve 0 true])).bal 0 = 4 ∧
      allowed ⟨0, 0, 5, 0⟩ (run ⟨0, 0, 5, 0⟩ (holdInstance ++ [.resolve 0 true])) (.withdraw 0 4) =
        true := by
  sorry

/-- (H6b) A report lapses and the hold lifts (D_r = 2). Party 0 pays in 10; a report claiming a forfeit
of its deposit is filed at clock 0, and a withdrawal is refused. Three ticks later the clock is 3, past
0 + 2: the party is no longer held, the withdrawal of 10 is allowed, and the report can no longer be
resolved, confirmed or dismissed. -/
def lapseInstance : List Event :=
  [.register 0 0, .topUp 0 10, .file 0 (.forfeit 7), .tick, .tick, .tick]

theorem lapse_instance :
    allowed ⟨0, 0, 2, 0⟩ (run ⟨0, 0, 2, 0⟩ (lapseInstance.take 3)) (.withdraw 0 10) = false ∧
      (run ⟨0, 0, 2, 0⟩ lapseInstance).clock = 3 ∧
      held ⟨0, 0, 2, 0⟩ (run ⟨0, 0, 2, 0⟩ lapseInstance) 0 = false ∧
      allowed ⟨0, 0, 2, 0⟩ (run ⟨0, 0, 2, 0⟩ lapseInstance) (.withdraw 0 10) = true ∧
      allowed ⟨0, 0, 2, 0⟩ (run ⟨0, 0, 2, 0⟩ lapseInstance) (.resolve 0 true) = false ∧
      allowed ⟨0, 0, 2, 0⟩ (run ⟨0, 0, 2, 0⟩ lapseInstance) (.resolve 0 false) = false := by
  sorry

/-- (H6c) The grace window (D_r = 1, G_r = 2). Party 0 pays in 10 and opens an obligation reserving 6
that matures at 1. At clock 0 a "no finding" record is refused (before maturity). At clock 1 the
release is refused, since the grace window runs to 3; with no report, two more ticks make it allowed.
A report filed at clock 2, within the window, and left open blocks the release at clock 3 while it is
live, and no longer at clock 4, once it has lapsed. The same report dismissed at clock 2 no longer
blocks it at clock 3. A "no finding" record made at clock 1 allows the release at once. -/
def graceInstance : List Event :=
  [.register 0 0, .issue 0 0 10, .topUp 0 10, .reserve 0 0 6 1, .tick]

theorem grace_instance :
    allowed ⟨0, 0, 1, 2⟩ (run ⟨0, 0, 1, 2⟩ (graceInstance.take 4)) (.clear 0) = false ∧
      allowed ⟨0, 0, 1, 2⟩ (run ⟨0, 0, 1, 2⟩ graceInstance) (.release 0) = false ∧
      allowed ⟨0, 0, 1, 2⟩ (run ⟨0, 0, 1, 2⟩ (graceInstance ++ [.tick, .tick])) (.release 0) = true ∧
      allowed ⟨0, 0, 1, 2⟩
        (run ⟨0, 0, 1, 2⟩ (graceInstance ++ [.tick, .file 0 (.obligation 0), .tick])) (.release 0) =
        false ∧
      allowed ⟨0, 0, 1, 2⟩
        (run ⟨0, 0, 1, 2⟩ (graceInstance ++ [.tick, .file 0 (.obligation 0), .tick, .tick]))
        (.release 0) = true ∧
      allowed ⟨0, 0, 1, 2⟩
        (run ⟨0, 0, 1, 2⟩ (graceInstance ++ [.tick, .file 0 (.obligation 0), .resolve 0 false, .tick]))
        (.release 0) = true ∧
      allowed ⟨0, 0, 1, 2⟩ (run ⟨0, 0, 1, 2⟩ (graceInstance ++ [.clear 0])) (.release 0) = true := by
  sorry

end AfS.Core
