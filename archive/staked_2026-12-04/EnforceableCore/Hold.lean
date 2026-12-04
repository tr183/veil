/-
Proofs of the hold (DIRECTION §33 and §34). Every theorem of `HoldStatements.lean` is proved here
with the same statement and docstring; the lemmas marked "helper" are not claims of the papers.
Allowed axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.
-/
import EnforceableCore.Proofs
import EnforceableCore.HoldDefs

namespace AfS.Core

open Finset

/-! ## Helpers -/

/-- helper -/
theorem claim_cases (x : Report) : (∃ j, x.claim = .obligation j) ∨ ∃ k, x.claim = .forfeit k := by
  cases x.claim with
  | obligation j => exact Or.inl ⟨j, rfl⟩
  | forfeit k => exact Or.inr ⟨k, rfl⟩

/-- helper -/
theorem step_eq_exec {rules : Rules} {s : State} {e : Event} (ha : allowed rules s e = true) :
    step rules s e = exec s e := by
  simp [step, ha]

/-- helper -/
theorem held_iff' (rules : Rules) (s : State) (p : ℕ) :
    held rules s p = true ↔
      ∃ r x, r < s.nextReport ∧ s.reports r = some x ∧ x.party = p ∧ x.status = .open ∧
        s.clock ≤ x.filed + rules.reportWindow := by
  constructor
  · intro h
    simp only [held, List.any_eq_true, List.mem_range] at h
    obtain ⟨r, hr, hl⟩ := h
    unfold liveAgainst at hl
    rcases hx : s.reports r with _ | x
    · simp [hx] at hl
    · simp only [hx, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact ⟨r, x, hr, hx, hl.1.1, hl.1.2, hl.2⟩
  · rintro ⟨r, x, hr, hx, hp, ho, hc⟩
    simp only [held, List.any_eq_true, List.mem_range]
    exact ⟨r, hr, by simp [liveAgainst, hx, hp, ho, hc]⟩

/-- helper -/
theorem step_clock (rules : Rules) (s : State) (e : Event) :
    (step rules s e).clock = s.clock + (if e = .tick then 1 else 0) := by
  by_cases ht : e = .tick
  · subst ht; simp [step, allowed, exec]
  · rw [if_neg ht, add_zero]
    unfold step
    split
    · cases e <;> simp only [exec] <;> (repeat' split) <;> first | rfl | exact absurd rfl ht
    · rfl

/-- helper -/
theorem runFrom_clock (rules : Rules) (s : State) (evs : List Event) :
    (runFrom rules s evs).clock = s.clock + evs.count .tick := by
  induction evs generalizing s with
  | nil => rfl
  | cons e evs ih =>
    rw [runFrom_cons, ih, step_clock, List.count_cons]
    by_cases h : e = .tick <;> simp [h] <;> omega

/-- helper: how a step changes the record of a report. -/
theorem step_reports (rules : Rules) (s : State) (e : Event) (r : ℕ) :
    (step rules s e).reports r = s.reports r ∨
      (∃ p c, e = .file p c ∧ allowed rules s e = true ∧ r = s.nextReport ∧
        (step rules s e).reports r = some ⟨p, c, s.clock, .open⟩) ∨
      (∃ b x, e = .resolve r b ∧ allowed rules s e = true ∧ s.reports r = some x ∧
        (step rules s e).reports r =
          some { x with status := if b then .confirmed else .dismissed }) := by
  unfold step
  split
  · next ha =>
    cases e with
    | file p c =>
      by_cases hr : r = s.nextReport
      · subst hr; right; left; exact ⟨p, c, rfl, ha, rfl, by simp [exec]⟩
      · left; simp [exec, Function.update_of_ne hr]
    | resolve r' b =>
      by_cases hr : r' = r
      · subst hr
        rcases hx : s.reports r' with _ | x
        · simp [allowed, hx] at ha
        · right; right
          refine ⟨b, x, rfl, ha, rfl, ?_⟩
          cases b with
          | false => simp [exec, hx]
          | true =>
            rcases hc : x.claim with j | k
            · rcases ho : s.obls j with _ | o
              · simp [allowed, hx, hc, ho] at ha
              · simp [exec, hx, hc, ho]
            · simp [exec, hx, hc]
      · left
        simp only [exec]
        repeat' split
        all_goals simp [Function.update_of_ne (Ne.symm hr)]
    | _ => left; simp only [exec] <;> (repeat' split) <;> rfl
  · left; rfl

/-- helper -/
theorem step_nextReport (rules : Rules) (s : State) (e : Event) :
    (step rules s e).nextReport = s.nextReport ∨
      (∃ p c, e = .file p c ∧ (step rules s e).nextReport = s.nextReport + 1) := by
  unfold step
  split
  · cases e with
    | file p c => right; exact ⟨p, c, rfl, rfl⟩
    | _ => left; simp only [exec] <;> (repeat' split) <;> rfl
  · left; rfl

/-- helper -/
theorem step_nextReport_mono (rules : Rules) (s : State) (e : Event) :
    s.nextReport ≤ (step rules s e).nextReport := by
  rcases step_nextReport rules s e with h | ⟨-, -, -, h⟩ <;> omega

/-- helper: a recorded report stays recorded, with the same party, filing time and claim. -/
theorem step_report_kept (rules : Rules) (s : State) (e : Event) (r : ℕ) (x : Report)
    (hh : HoldInv s) (hx : s.reports r = some x) :
    ∃ x', (step rules s e).reports r = some x' ∧ x'.party = x.party ∧ x'.filed = x.filed ∧
      x'.claim = x.claim := by
  rcases step_reports rules s e r with h | ⟨p, c, -, -, hr, -⟩ | ⟨b, x0, -, -, hx0, h⟩
  · exact ⟨x, h.trans hx, rfl, rfl, rfl⟩
  · rw [hh.1 r (le_of_eq hr.symm)] at hx; exact absurd hx (by simp)
  · rw [hx] at hx0; obtain rfl := Option.some.inj hx0
    exact ⟨_, h, rfl, rfl, rfl⟩

/-- helper: where a report recorded after a step comes from. -/
theorem step_report_origin (rules : Rules) (s : State) (e : Event) (r : ℕ) (x' : Report)
    (hx' : (step rules s e).reports r = some x') :
    (∃ x, s.reports r = some x ∧ x.party = x'.party ∧ x.filed = x'.filed ∧ x.claim = x'.claim) ∨
      (e = .file x'.party x'.claim ∧ allowed rules s e = true ∧ x'.filed = s.clock) := by
  rcases step_reports rules s e r with h | ⟨p, c, he, ha, -, h⟩ | ⟨b, x0, -, -, hx0, h⟩
  · left; rw [h] at hx'; exact ⟨x', hx', rfl, rfl, rfl⟩
  · right; rw [h] at hx'; obtain rfl := Option.some.inj hx'; exact ⟨he, ha, rfl⟩
  · left; rw [h] at hx'; obtain rfl := Option.some.inj hx'; exact ⟨x0, hx0, rfl, rfl, rfl⟩

/-- helper -/
theorem step_cleared (rules : Rules) (s : State) (e : Event) (i : ℕ) :
    (step rules s e).cleared i = s.cleared i ∨
      (e = .clear i ∧ allowed rules s e = true ∧ (step rules s e).cleared i = some s.clock) := by
  unfold step
  split
  · next ha =>
    cases e with
    | clear j =>
      by_cases hj : j = i
      · subst hj; right; exact ⟨rfl, ha, by simp [exec]⟩
      · left; simp [exec, Function.update_of_ne (Ne.symm hj)]
    | _ => left; simp only [exec] <;> (repeat' split) <;> rfl
  · left; rfl

/-- helper: a "no finding" record, once made, is never changed. -/
theorem step_cleared_some (rules : Rules) (s : State) (e : Event) (i t : ℕ)
    (h : s.cleared i = some t) : (step rules s e).cleared i = some t := by
  rcases step_cleared rules s e i with h' | ⟨he, ha, -⟩
  · rw [h', h]
  · subst he
    rcases ho : s.obls i with _ | o
    · simp [allowed, ho] at ha
    · simp [allowed, ho, h] at ha

/-- helper -/
theorem clearedSince_step (rules : Rules) (s : State) (e : Event) (i m : ℕ)
    (h : clearedSince s i m = true) : clearedSince (step rules s e) i m = true := by
  unfold clearedSince at h ⊢
  rcases hc : s.cleared i with _ | t
  · rw [hc] at h; cases h
  · rw [hc] at h; rw [step_cleared_some rules s e i t hc]; exact h

/-- helper -/
theorem holdInv_init : HoldInv init := by
  refine ⟨fun _ _ => rfl, fun r x h => ?_, fun r x i h => ?_, fun r x k h => ?_⟩ <;>
    (change (none : Option Report) = some _ at h; cases h)


/-! ## The facts about reports that every reachable state has -/

/-- (H0d) Every reachable state has the facts about reports of `HoldInv`, and every step keeps them
from a state that has them and the invariant. -/
theorem holdInv_step (rules : Rules) (s : State) (e : Event) (hs : Inv rules s) (hh : HoldInv s) :
    HoldInv (step rules s e) := by
  obtain ⟨k1, k2, k3, k4⟩ := hh
  refine ⟨fun r hr => ?_, fun r x' hx' => ?_, fun r x' i hx' hc => ?_, fun r x' k hx' hc => ?_⟩
  · rcases step_reports rules s e r with h | ⟨p, c, he, ha, hr', -⟩ | ⟨b, x, -, -, hx, -⟩
    · rw [h]; exact k1 r (le_trans (step_nextReport_mono rules s e) hr)
    · subst he
      have : (step rules s (.file p c)).nextReport = s.nextReport + 1 := by simp [step, ha, exec]
      omega
    · rw [k1 r (le_trans (step_nextReport_mono rules s e) hr)] at hx; exact absurd hx (by simp)
  · rcases step_report_origin rules s e r x' hx' with ⟨x, hx, -, hf, -⟩ | ⟨-, -, hf⟩
    · rw [← hf]; exact le_trans (k2 r x hx) (step_clock_mono rules s e)
    · rw [hf]; exact step_clock_mono rules s e
  · rcases step_report_origin rules s e r x' hx' with ⟨x, hx, hp, -, hcl⟩ | ⟨he, ha, -⟩
    · obtain ⟨o, ho, hop⟩ := k3 r x i hx (hcl.trans hc)
      obtain ⟨o', ho', hp', -⟩ := obligation_kept rules s [e] i o hs ho
      exact ⟨o', ho', by rw [hp', hop, hp]⟩
    · subst he
      have ha0 := ha
      rw [hc] at ha
      rcases ho : s.obls i with _ | o
      · simp [allowed, ho] at ha
      · simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
        refine ⟨o, ?_, ha.1⟩
        rw [step_eq_exec ha0]
        exact ho
  · rcases step_report_origin rules s e r x' hx' with ⟨x, hx, -, -, hcl⟩ | ⟨he, ha, -⟩
    · exact charge_id_stays_used rules s [e] k (k4 r x k hx (hcl.trans hc))
    · subst he
      rw [step_eq_exec ha, hc]
      simp [exec]

theorem holdInv_run (rules : Rules) (evs : List Event) : HoldInv (run rules evs) := by
  have key : ∀ (evs : List Event) (s : State), Inv rules s → HoldInv s →
      HoldInv (runFrom rules s evs) := by
    intro evs
    induction evs with
    | nil => intro s _ hh; exact hh
    | cons e evs ih =>
      intro s hs hh
      exact ih _ (step_keeps_inv rules s e hs) (holdInv_step rules s e hs hh)
  exact key evs init (inv_init rules) holdInv_init


/-- helper -/
theorem holdInv_runFrom (rules : Rules) (s : State) (evs : List Event) (hs : Inv rules s)
    (hh : HoldInv s) : HoldInv (runFrom rules s evs) := by
  induction evs generalizing s with
  | nil => exact hh
  | cons e evs ih => exact ih _ (step_keeps_inv rules s e hs) (holdInv_step rules s e hs hh)

/-- helper: a live report holds its party. -/
theorem live_held (rules : Rules) (s : State) (r : ℕ) (x : Report) (hh : HoldInv s)
    (hx : s.reports r = some x) (hop : x.status = .open)
    (hc : s.clock ≤ x.filed + rules.reportWindow) : held rules s x.party = true := by
  have hr : r < s.nextReport := by
    by_contra h
    rw [hh.1 r (by omega)] at hx
    exact absurd hx (by simp)
  exact (held_iff' rules s x.party).2 ⟨r, x, hr, hx, rfl, hop, hc⟩

/-- helper: what a forfeit executes does not depend on whether its identifier was used. -/
theorem exec_forfeit_eq (rules : Rules) (s : State) (k p : ℕ) :
    exec s (.forfeit k p) =
      step rules { s with usedCharge := Function.update s.usedCharge k false } (.forfeit k p) := by
  simp only [step, allowed, Function.update_self, Bool.not_false, ite_true, exec,
    Function.update_idem]
  rfl

/-- helper: under a hold, an event that charges another party (or none) neither lowers the held
party's balance nor changes its reservations. -/
theorem held_step (rules : Rules) (s : State) (e : Event) (p : ℕ) (hs : Inv rules s)
    (hh : HoldInv s) (hp : held rules s p = true) (hc : chargeTarget s e ≠ some p) :
    s.bal p ≤ (step rules s e).bal p ∧ reserved (step rules s e) p = reserved s p := by
  unfold step
  split
  · next ha =>
    cases e with
    | topUp q y =>
      refine ⟨?_, rfl⟩
      show s.bal p ≤ Function.update s.bal q _ p
      rw [Function.update_apply]
      split_ifs with h
      · subst h; omega
      · exact le_rfl
    | withdraw n y =>
      rcases hl : s.link n with _ | ⟨q, c⟩
      · simp [allowed, hl] at ha
      · by_cases hq : q = p
        · subst hq; simp [allowed, hl, hp] at ha
        · simp only [exec, hl]
          refine ⟨?_, rfl⟩
          show s.bal p ≤ Function.update s.bal q _ p
          rw [Function.update_of_ne (Ne.symm hq)]
    | reserve n g a m =>
      rcases hl : s.link n with _ | ⟨q, c⟩
      · simp [allowed, hl] at ha
      · by_cases hq : q = p
        · subst hq; simp [allowed, hl, hp] at ha
        · simp only [exec, hl]
          refine ⟨le_rfl, ?_⟩
          show ∑ i ∈ range (s.nextObl + 1), resAt (Function.update s.obls s.nextObl _) p i =
            reserved s p
          rw [resSum_push _ _ _ _ (hs.1 _ le_rfl)]
          simp [hq]
          rfl
    | release j =>
      rcases ho : s.obls j with _ | o
      · simp [allowed, ho] at ha
      · by_cases hq : o.party = p
        · simp [allowed, ho, hq, hp] at ha
        · simp only [exec, ho]
          have key := resSum_set s.obls s.nextObl j p o { o with status := .released }
            (lt_of_some hs ho) ho (by simp)
          have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hq h.1
          simp only [hne, ite_false, add_zero] at key
          constructor
          · show s.bal p ≤ Function.update s.bal o.party _ p
            rw [Function.update_of_ne (Ne.symm hq)]
          · exact key
    | settle j =>
      rcases ho : s.obls j with _ | o
      · simp [allowed, ho] at ha
      · have hq : o.party ≠ p := fun h => hc (by simp [chargeTarget, ho, h])
        simp only [exec, ho]
        have key := resSum_set s.obls s.nextObl j p o
          { o with status := .settled o.amount (min o.amount (s.bal o.party)) }
          (lt_of_some hs ho) ho (by simp)
        have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hq h.1
        simp only [hne, ite_false, add_zero] at key
        constructor
        · show s.bal p ≤ Function.update s.bal o.party _ p
          rw [Function.update_of_ne (Ne.symm hq)]
        · exact key
    | emergency k q y =>
      have hq : q ≠ p := fun h => hc (by simp [chargeTarget, h])
      refine ⟨?_, rfl⟩
      show s.bal p ≤ Function.update s.bal q _ p
      rw [Function.update_of_ne (Ne.symm hq)]
    | forfeit k q =>
      have hq : q ≠ p := fun h => hc (by simp [chargeTarget, h])
      constructor
      · show s.bal p ≤ Function.update s.bal q _ p
        rw [Function.update_of_ne (Ne.symm hq)]
      · show ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls q) p i = reserved s p
        rw [forfeit_reserved, if_neg (fun h => hq h.symm)]
        rfl
    | resolve r b =>
      rcases hx : s.reports r with _ | x
      · simp [allowed, hx] at ha
      · cases b with
        | false =>
          simp only [exec, hx, Bool.false_eq_true, ↓reduceIte]
          exact ⟨le_rfl, rfl⟩
        | true =>
          have hq : x.party ≠ p := fun h => hc (by simp [chargeTarget, hx, h])
          rcases hcl : x.claim with j | k
          · obtain ⟨o, ho, hop⟩ := hh.2.2.1 r x j hx hcl
            have hq' : o.party ≠ p := hop ▸ hq
            simp only [exec, hx, hcl, ho, ite_true]
            have key := resSum_set s.obls s.nextObl j p o
              { o with status := .settled o.amount (min o.amount (s.bal o.party)) }
              (lt_of_some hs ho) ho (by simp)
            have hne : ¬ (o.party = p ∧ o.status = .active) := fun h => hq' h.1
            simp only [hne, ite_false, add_zero] at key
            constructor
            · show s.bal p ≤ Function.update s.bal o.party _ p
              rw [Function.update_of_ne (Ne.symm hq')]
            · exact key
          · simp only [exec, hx, hcl, ite_true]
            constructor
            · show s.bal p ≤ Function.update s.bal x.party _ p
              rw [Function.update_of_ne (Ne.symm hq)]
            · show ∑ i ∈ range s.nextObl, resAt (forfeitObls s.obls x.party) p i = reserved s p
              rw [forfeit_reserved, if_neg (fun h => hq h.symm)]
              rfl
    | _ => simp only [exec] <;> (repeat' split) <;> exact ⟨le_rfl, rfl⟩
  · exact ⟨le_rfl, rfl⟩

/-- helper: under a hold, an event that does not charge the held party leaves each of its
obligations unchanged. -/
theorem held_step_obl (rules : Rules) (s : State) (e : Event) (p j : ℕ) (o : Obligation)
    (hs : Inv rules s) (hh : HoldInv s) (hp : held rules s p = true) (hc : chargeTarget s e ≠ some p)
    (ho : s.obls j = some o) (hop : o.party = p) : (step rules s e).obls j = some o := by
  rcases step_obls rules s e j o hs ho with h | ⟨he, -, -⟩ | ⟨he, ha, -⟩ | ⟨k, he, -⟩ |
    ⟨r, x, he, hx, -, hcl, -⟩ | ⟨r, x, k, he, hx, -, -, hxp, -⟩
  · exact h
  · subst he; exact absurd (by simp [chargeTarget, ho, hop]) hc
  · subst he; simp [allowed, ho, hop, hp] at ha
  · subst he; exact absurd (by simp [chargeTarget, hop]) hc
  · subst he
    obtain ⟨o', ho', hp'⟩ := hh.2.2.1 r x j hx hcl
    rw [ho] at ho'; obtain rfl := Option.some.inj ho'
    exact absurd (by simp [chargeTarget, hx, ← hp', hop]) hc
  · subst he
    exact absurd (by simp [chargeTarget, hx, hxp, hop]) hc

/-- helper: one step of the race. -/
theorem race_step (rules : Rules) (s : State) (e : Event) (r : ℕ) (x : Report) (hs : Inv rules s)
    (hh : HoldInv s) (hx : s.reports r = some x) (hop : x.status = .open)
    (hlive : (step rules s e).clock ≤ x.filed + rules.reportWindow)
    (hc : chargeTarget s e ≠ some x.party) (hnr : ∀ b, e ≠ .resolve r b) :
    (step rules s e).reports r = some x ∧ s.bal x.party ≤ (step rules s e).bal x.party ∧
      reserved (step rules s e) x.party = reserved s x.party ∧
      (∀ j, x.claim = .obligation j → (step rules s e).obls j = s.obls j) ∧
      ((∀ y, e ≠ .topUp x.party y) → (step rules s e).bal x.party = s.bal x.party) := by
  have hp := live_held rules s r x hh hx hop (le_trans (step_clock_mono rules s e) hlive)
  obtain ⟨hb, hr⟩ := held_step rules s e x.party hs hh hp hc
  refine ⟨?_, hb, hr, fun j hj => ?_, fun hnt => ?_⟩
  · rcases step_reports rules s e r with h | ⟨-, -, -, -, hr', -⟩ | ⟨b, -, he, -⟩
    · rw [h, hx]
    · rw [hh.1 r (le_of_eq hr'.symm)] at hx; exact absurd hx (by simp)
    · exact absurd he (hnr b)
  · obtain ⟨o, ho, hop'⟩ := hh.2.2.1 r x j hx hj
    rw [held_step_obl rules s e x.party j o hs hh hp hc ho hop', ho]
  · by_contra hne
    have hlt : s.bal x.party < (step rules s e).bal x.party := lt_of_le_of_ne hb (Ne.symm hne)
    obtain ⟨y, hy⟩ := balance_rises_only_by_payment rules s e x.party hlt
    exact hnt y hy

/-- helper: the race over a list of events. -/
theorem race_run (rules : Rules) (r : ℕ) (x : Report) (hop : x.status = .open) :
    ∀ (evs : List Event) (s : State), Inv rules s → HoldInv s → s.reports r = some x →
      NoChargeAgainst rules x.party s evs → (∀ b, Event.resolve r b ∉ evs) →
      (runFrom rules s evs).clock ≤ x.filed + rules.reportWindow →
      (runFrom rules s evs).reports r = some x ∧ s.bal x.party ≤ (runFrom rules s evs).bal x.party ∧
        reserved (runFrom rules s evs) x.party = reserved s x.party ∧
        (∀ j, x.claim = .obligation j → (runFrom rules s evs).obls j = s.obls j) ∧
        ((∀ y, Event.topUp x.party y ∉ evs) → (runFrom rules s evs).bal x.party = s.bal x.party) := by
  intro evs
  induction evs with
  | nil => intro s _ _ hx _ _ _; exact ⟨hx, le_rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons e evs ih =>
    intro s hs hh hx hnc hnr hlive
    obtain ⟨hc1, hc2⟩ := hnc
    rw [runFrom_cons] at hlive ⊢
    have hl1 : (step rules s e).clock ≤ x.filed + rules.reportWindow :=
      le_trans (runFrom_clock_mono rules _ evs) hlive
    obtain ⟨a1, a2, a3, a4, a5⟩ := race_step rules s e r x hs hh hx hop hl1 hc1
      (fun b h => hnr b (h ▸ List.mem_cons_self))
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih (step rules s e) (step_keeps_inv rules s e hs)
      (holdInv_step rules s e hs hh) a1 hc2 (fun b h => hnr b (List.mem_cons_of_mem _ h)) hlive
    refine ⟨b1, le_trans a2 b2, b3.trans a3, fun j hj => (b4 j hj).trans (a4 j hj), fun hnt => ?_⟩
    rw [b5 (fun y h => hnt y (List.mem_cons_of_mem _ h)),
      a5 (fun y h => hnt y (h ▸ List.mem_cons_self))]

/-- helper: what a confirmed resolution collects, in each account. -/
theorem resolve_gain (rules : Rules) (s : State) (r : ℕ) (x : Report) (hs : Inv rules s)
    (hh : HoldInv s) (hx : s.reports r = some x) (ha : allowed rules s (.resolve r true) = true) :
    (∀ j o, x.claim = .obligation j → s.obls j = some o →
      o.status = .active ∧ o.party = x.party ∧
      (step rules s (.resolve r true)).charged x.party = s.charged x.party + o.amount ∧
      (step rules s (.resolve r true)).emergencyCharged x.party = s.emergencyCharged x.party ∧
      (step rules s (.resolve r true)).debt x.party = s.debt x.party ∧
      (step rules s (.resolve r true)).obls j = some { o with status := .settled o.amount o.amount }) ∧
    (∀ k, x.claim = .forfeit k →
      (step rules s (.resolve r true)).charged x.party = s.charged x.party + reserved s x.party ∧
      (step rules s (.resolve r true)).emergencyCharged x.party =
        s.emergencyCharged x.party + (s.bal x.party - reserved s x.party) ∧
      (step rules s (.resolve r true)).debt x.party = s.debt x.party) ∧
    (step rules s (.resolve r true)).reports r = some { x with status := .confirmed } := by
  rw [step_eq_exec ha]
  refine ⟨fun j o hj ho => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨o', ho', hop⟩ := hh.2.2.1 r x j hx hj
    rw [ho] at ho'; obtain rfl := Option.some.inj ho'
    have hact : o.status = .active := by
      simp [allowed, hx, hj, ho] at ha; exact ha.2
    have hsa : allowed rules s (.settle j) = true := by simp [allowed, ho, hact]
    obtain ⟨c1, c2, -⟩ := settle_collects_in_full rules s j o hs ho hsa
    obtain ⟨d1, d2⟩ := settle_leaves_debt rules s j o ho
    rw [step_eq_exec hsa] at c1 c2 d1 d2
    have heq : exec s (.resolve r true) =
        { (exec s (.settle j))
          with reports := Function.update s.reports r (some { x with status := .confirmed }) } := by
      simp only [exec, hx, hj, ho, ↓reduceIte]
    rw [heq]
    rw [hop] at c2 d1 d2
    exact ⟨hact, hop, c2, d2, d1, c1⟩
  · have heq : exec s (.resolve r true) =
        { (exec s (.forfeit k x.party))
          with reports := Function.update s.reports r (some { x with status := .confirmed }) } := by
      simp only [exec, hx, hk, ↓reduceIte]
    rw [heq, exec_forfeit_eq rules s k x.party]
    obtain ⟨-, f2, f3, -, f5, -⟩ := forfeit_collects_whole_deposit rules
      { s with usedCharge := Function.update s.usedCharge k false } k x.party hs
      (by simp)
    exact ⟨f2, f3, f5⟩
  · rcases claim_cases x with ⟨j, hc⟩ | ⟨k, hc⟩
    · obtain ⟨o, ho, -⟩ := hh.2.2.1 r x j hx hc
      simp [exec, hx, hc, ho]
    · simp [exec, hx, hc]

/-- helper: a lapsed report's record does not change. -/
theorem lapsed_kept (rules : Rules) (s : State) (evs : List Event) (r : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (hlap : x.filed + rules.reportWindow < s.clock) :
    (runFrom rules s evs).reports r = some x ∧ x.filed + rules.reportWindow < (runFrom rules s evs).clock := by
  induction evs generalizing s with
  | nil => exact ⟨hx, hlap⟩
  | cons e evs ih =>
    rw [runFrom_cons]
    apply ih _ (step_keeps_inv rules s e hs) (holdInv_step rules s e hs hh) ?_
      (lt_of_lt_of_le hlap (step_clock_mono rules s e))
    rcases step_reports rules s e r with h | ⟨-, -, -, -, hr', -⟩ | ⟨b, x0, he, ha, hx0, -⟩
    · rw [h, hx]
    · rw [hh.1 r (le_of_eq hr'.symm)] at hx; exact absurd hx (by simp)
    · subst he
      have : ¬ s.clock ≤ x.filed + rules.reportWindow := by omega
      simp [allowed, hx, liveAgainst, this] at ha

/-- helper: where a report recorded after a list of events comes from. -/
theorem run_report_origin (rules : Rules) :
    ∀ (evs : List Event) (s : State) (r : ℕ) (x' : Report),
      (runFrom rules s evs).reports r = some x' →
      (∃ x, s.reports r = some x ∧ x.party = x'.party ∧ x.filed = x'.filed) ∨
        ∃ c, Event.file x'.party c ∈ evs := by
  intro evs
  induction evs with
  | nil => intro s r x' h; exact Or.inl ⟨x', h, rfl, rfl⟩
  | cons e evs ih =>
    intro s r x' h
    rw [runFrom_cons] at h
    rcases ih _ r x' h with ⟨x1, hx1, e1, e2⟩ | ⟨c, hc⟩
    · rcases step_report_origin rules s e r x1 hx1 with ⟨x, hx, f1, f2, -⟩ | ⟨he, -, -⟩
      · exact Or.inl ⟨x, hx, f1.trans e1, f2.trans e2⟩
      · right
        refine ⟨x1.claim, ?_⟩
        rw [← e1, ← he]
        exact List.mem_cons_self
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc⟩

/-- helper: the grace invariant is kept by every step. -/
theorem grace_step (rules : Rules) (s : State) (e : Event) (hs : Inv rules s)
    (hG : ∀ i o, s.obls i = some o → o.status = .released →
      clearedSince s i o.maturity = true ∨ o.maturity + rules.grace ≤ s.clock) :
    ∀ i o, (step rules s e).obls i = some o → o.status = .released →
      clearedSince (step rules s e) i o.maturity = true ∨
        o.maturity + rules.grace ≤ (step rules s e).clock := by
  intro i o ho hrel
  rcases h0 : s.obls i with _ | o0
  · have := (step_obls_new_reserve rules s e i o h0 ho).1
    rw [this] at hrel; cases hrel
  · rcases step_obls rules s e i o0 hs h0 with h | ⟨-, -, h⟩ | ⟨he, ha, h⟩ | ⟨-, -, -, -, h⟩ |
      ⟨-, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, h⟩
    · rw [h] at ho; obtain rfl := Option.some.inj ho
      rcases hG i _ h0 hrel with hcl | hm
      · exact Or.inl (clearedSince_step rules s e i _ hcl)
      · exact Or.inr (le_trans hm (step_clock_mono rules s e))
    · rw [h] at ho; obtain rfl := Option.some.inj ho; cases hrel
    · subst he
      rw [h] at ho; obtain rfl := Option.some.inj ho
      obtain ⟨-, -, -, hcond⟩ := (release_allowed_iff rules s i o0 h0).1 ha
      have e1 : (step rules s (.release i)).cleared = s.cleared := by
        rw [step_eq_exec ha]; simp only [exec, h0]
      have e4 : (step rules s (.release i)).clock = s.clock := by
        rw [step_eq_exec ha]; simp only [exec, h0]
      rcases hcond with hcl | hm
      · left; unfold clearedSince at hcl ⊢; rw [e1]; exact hcl
      · right; rw [e4]; exact hm
    · rw [h] at ho; obtain rfl := Option.some.inj ho; cases hrel
    · rw [h] at ho; obtain rfl := Option.some.inj ho; cases hrel
    · rw [h] at ho; obtain rfl := Option.some.inj ho; cases hrel

/-- helper -/
theorem grace_runFrom (rules : Rules) :
    ∀ (evs : List Event) (s : State), Inv rules s →
      (∀ i o, s.obls i = some o → o.status = .released →
        clearedSince s i o.maturity = true ∨ o.maturity + rules.grace ≤ s.clock) →
      ∀ i o, (runFrom rules s evs).obls i = some o → o.status = .released →
        clearedSince (runFrom rules s evs) i o.maturity = true ∨
          o.maturity + rules.grace ≤ (runFrom rules s evs).clock := by
  intro evs
  induction evs with
  | nil => intro s _ hG; exact hG
  | cons e evs ih =>
    intro s hs hG
    exact ih _ (step_keeps_inv rules s e hs) (grace_step rules s e hs hG)


/-! ## The rule -/

/-- (H0a) Filing a report records it, open, under the next number, with the present clock as its
filing time, and holds its party at once. -/
theorem file_holds (rules : Rules) (s : State) (p : ℕ) (c : Claim)
    (ha : allowed rules s (.file p c) = true) :
    (step rules s (.file p c)).reports s.nextReport = some ⟨p, c, s.clock, .open⟩ ∧
      held rules (step rules s (.file p c)) p = true := by
  rw [step_eq_exec ha]
  refine ⟨by simp [exec], ?_⟩
  exact (held_iff' rules _ p).2 ⟨s.nextReport, ⟨p, c, s.clock, .open⟩, by simp [exec], by simp [exec],
    rfl, rfl, by simp [exec]⟩

/-- (H0b) While its party is held, a withdrawal by any name of the party, opening an obligation, and
the release of any obligation of the party are refused. -/
theorem held_blocks (rules : Rules) (s : State) (p n c g x a m i : ℕ) (o : Obligation)
    (hp : held rules s p = true) (hn : s.link n = some (p, c)) (ho : s.obls i = some o)
    (hop : o.party = p) :
    allowed rules s (.withdraw n x) = false ∧ allowed rules s (.reserve n g a m) = false ∧
      allowed rules s (.release i) = false := by
  exact ⟨by simp [allowed, hn, hp], by simp [allowed, hn, hp], by simp [allowed, ho, hop, hp]⟩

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
  refine ⟨rfl, ?_⟩
  cases hl : s.link n with
  | none => simp [exec, hl]
  | some v => simp [exec, hl]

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
  obtain ⟨g1, g2, g3⟩ := resolve_gain rules s r x hs hh hx ha
  rcases claim_cases x with ⟨j, hc⟩ | ⟨k, hc⟩
  · obtain ⟨o, ho, -⟩ := hh.2.2.1 r x j hx hc
    obtain ⟨hact, -, c1, c2, c3, c4⟩ := g1 j o hc ho
    have hv : claimValue s x = o.amount := by simp [claimValue, hc, ho, hact]
    refine ⟨by rw [c1, c2, hv]; omega, c3, g3, fun i o' hi ho' => ?_⟩
    rw [hc] at hi
    obtain rfl := Claim.obligation.inj hi
    rw [ho] at ho'
    obtain rfl := Option.some.inj ho'
    exact c4
  · obtain ⟨c1, c2, c3⟩ := g2 k hc
    have hv : claimValue s x = s.bal x.party := by simp [claimValue, hc]
    have hb := hs.2.2.2.2.1 x.party
    refine ⟨by rw [c1, c2, hv]; omega, c3, g3, fun i o hi _ => ?_⟩
    rw [hc] at hi
    cases hi

theorem resolve_allowed_iff (rules : Rules) (s : State) (r : ℕ) (x : Report)
    (hx : s.reports r = some x) :
    allowed rules s (.resolve r true) = true ↔
      x.status = .open ∧ s.clock ≤ x.filed + rules.reportWindow ∧
        ∀ i, x.claim = .obligation i → ∃ o, s.obls i = some o ∧ o.status = .active := by
  rcases hc : x.claim with j | k
  · rcases ho : s.obls j with _ | o
    · simp [allowed, liveAgainst, hx, hc, ho]
    · simp [allowed, liveAgainst, hx, hc, ho, and_assoc]
  · simp [allowed, liveAgainst, hx, hc, and_assoc]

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
  have hop : x.status = .open := ((resolve_allowed_iff rules s r x hx).1 ha).1
  obtain ⟨b1, -, b3, b4, b5⟩ := race_run rules r x hop evs s hs hh hx hnc hnr hlive
  have hs' := inv_runFrom rules s evs hs
  have hh' := holdInv_runFrom rules s evs hs hh
  have ha' : allowed rules (runFrom rules s evs) (.resolve r true) = true := by
    rw [resolve_allowed_iff rules _ r x b1]
    obtain ⟨-, -, h3⟩ := (resolve_allowed_iff rules s r x hx).1 ha
    exact ⟨hop, hlive, fun i hi => by rw [b4 i hi]; exact h3 i hi⟩
  obtain ⟨g1, g2, -⟩ := resolve_gain rules s r x hs hh hx ha
  obtain ⟨g1', g2', -⟩ := resolve_gain rules _ r x hs' hh' b1 ha'
  refine ⟨ha', b1, ?_, ?_⟩
  · rcases claim_cases x with ⟨j, hc⟩ | ⟨k, hc⟩
    · simp only [claimValue, hc, b4 j hc]
    · simp only [claimValue, hc, b5 (hnp ⟨k, hc⟩)]
  · rcases claim_cases x with ⟨j, hc⟩ | ⟨k, hc⟩
    · obtain ⟨o, ho, -⟩ := hh.2.2.1 r x j hx hc
      have ho' : (runFrom rules s evs).obls j = some o := (b4 j hc).trans ho
      obtain ⟨hact, -, c1, c2, -⟩ := g1 j o hc ho
      obtain ⟨-, -, c1', c2', -⟩ := g1' j o hc ho'
      exact ⟨o.amount, 0, by simp [claimValue, hc, ho, hact], c1, by rw [c2]; rfl, c1',
        by rw [c2']; rfl⟩
    · have hbal := b5 (hnp ⟨k, hc⟩)
      obtain ⟨c1, c2, -⟩ := g2 k hc
      obtain ⟨c1', c2', -⟩ := g2' k hc
      refine ⟨reserved s x.party, s.bal x.party - reserved s x.party, ?_, c1, c2, ?_, ?_⟩
      · have := hs.2.2.2.2.1 x.party
        simp only [claimValue, hc]
        omega
      · rw [c1', b3]
      · rw [c2', hbal, b3]

/-- (H1b) What can change the value of a live report's claim, one event at a time: only a charge
against its party or a payment into its party's deposit (a necessary condition; H1c shows that for a
claim on an obligation most such charges do not change it). -/
theorem claim_value_step (rules : Rules) (s : State) (e : Event) (r : ℕ) (x : Report)
    (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (hl : liveAgainst rules s x.party r = true)
    (hc : chargeTarget s e ≠ some x.party) (hp : ∀ y, e ≠ .topUp x.party y) :
    claimValue (step rules s e) x = claimValue s x := by
  have hl' := hl
  simp only [liveAgainst, hx, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hl'
  have hheld := live_held rules s r x hh hx hl'.1 hl'.2
  rcases claim_cases x with ⟨j, hcl⟩ | ⟨k, hcl⟩
  · obtain ⟨o, ho, hop⟩ := hh.2.2.1 r x j hx hcl
    simp only [claimValue, hcl, held_step_obl rules s e x.party j o hs hh hheld hc ho hop, ho]
  · simp only [claimValue, hcl]
    obtain ⟨hb, -⟩ := held_step rules s e x.party hs hh hheld hc
    by_contra hne
    obtain ⟨y, hy⟩ := balance_rises_only_by_payment rules s e x.party (lt_of_le_of_ne hb (Ne.symm hne))
    exact hp y hy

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
  have hl' := hl
  simp only [liveAgainst, hx, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hl'
  have hheld := live_held rules s r x hh hx hl'.1 hl'.2
  obtain ⟨o, ho, hop⟩ := hh.2.2.1 r x i hx hi
  rcases step_obls rules s e i o hs ho with h | ⟨he, -, -⟩ | ⟨he, ha, -⟩ | ⟨k, he, -, -, -⟩ |
    ⟨r', x', he, hx', -, hc', -⟩ | ⟨r', x', k, he, hx', -, hc', hxp, -⟩
  · exfalso; apply hchg; simp only [claimValue, hi, h, ho]
  · exact Or.inl he
  · subst he; simp [allowed, ho, hop, hheld] at ha
  · exact Or.inr (Or.inl ⟨k, hop ▸ he⟩)
  · exact Or.inr (Or.inr ⟨r', x', he, hx', Or.inl hc'⟩)
  · exact Or.inr (Or.inr ⟨r', x', he, hx', Or.inr ⟨⟨k, hc'⟩, hxp.trans hop⟩⟩)

/-- (H1d) For a claim of a forfeit, a payment into the party's deposit raises the claim's value by
what reaches the balance, after the debt is paid. -/
theorem forfeit_claim_topUp (rules : Rules) (s : State) (x : Report) (k y : ℕ)
    (hk : x.claim = .forfeit k) :
    claimValue (step rules s (.topUp x.party y)) x =
      claimValue s x + (y - min y (s.debt x.party)) := by
  simp [claimValue, hk, step, allowed, exec]

/-! ## What the hold covers -/

/-- (H2) Hold coverage. While party p is held, an event that lowers p's balance or p's reservations
is a charge against p by an authorized channel (a settlement of an obligation of p, an emergency debit
or forfeit against p, or a confirmed resolution of a report against p), and not an event a model may
send. -/
theorem hold_coverage (rules : Rules) (s : State) (e : Event) (p : ℕ) (hs : Inv rules s)
    (hh : HoldInv s) (hp : held rules s p = true)
    (hfall : (step rules s e).bal p < s.bal p ∨ reserved (step rules s e) p < reserved s p) :
    chargeTarget s e = some p ∧ e.byModel = false := by
  by_cases hc : chargeTarget s e = some p
  · refine ⟨hc, ?_⟩
    cases e <;> first | rfl | simp [chargeTarget] at hc
  · exfalso
    obtain ⟨h1, h2⟩ := held_step rules s e p hs hh hp hc
    rcases hfall with h | h <;> omega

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
  obtain ⟨b1, b2, b3, -, -⟩ := race_run rules r x hop evs s hs hh hx hnc hnr hlive
  exact ⟨b2, le_of_eq b3.symm, live_held rules _ r x (holdInv_runFrom rules s evs hs hh) b1 hop hlive⟩

/-! ## The hold ends -/

/-- (H3a) A party is held exactly when some report against it is open and its clock has not passed
its filing time plus D_r. -/
theorem held_iff (rules : Rules) (s : State) (p : ℕ) :
    held rules s p = true ↔
      ∃ r x, r < s.nextReport ∧ s.reports r = some x ∧ x.party = p ∧ x.status = .open ∧
        s.clock ≤ x.filed + rules.reportWindow := by
  exact held_iff' rules s p

/-- (H3b) A lapsed report can never be resolved: once the clock has passed its filing time plus D_r,
its resolution, confirmed or dismissed, is refused after every list of events, and changes nothing. -/
theorem lapsed_cannot_resolve (rules : Rules) (s : State) (evs : List Event) (r : ℕ) (x : Report)
    (b : Bool) (hs : Inv rules s) (hh : HoldInv s) (hx : s.reports r = some x)
    (hlap : x.filed + rules.reportWindow < s.clock) :
    allowed rules (runFrom rules s evs) (.resolve r b) = false ∧
      step rules (runFrom rules s evs) (.resolve r b) = runFrom rules s evs := by
  obtain ⟨h1, h2⟩ := lapsed_kept rules s evs r x hs hh hx hlap
  have ha : allowed rules (runFrom rules s evs) (.resolve r b) = false := by
    have : ¬ (runFrom rules s evs).clock ≤ x.filed + rules.reportWindow := by omega
    simp [allowed, h1, liveAgainst, this]
  exact ⟨ha, refused_unchanged rules _ _ ha⟩

/-- (H3c) The hold ends. If no new report against p is filed, then after any list of events with at
least D_r + 1 ticks of the clock, p is not held: every report against p has been resolved or has
lapsed. (A tick is always accepted.) -/
theorem hold_ends (rules : Rules) (s : State) (evs : List Event) (p : ℕ) (hs : Inv rules s)
    (hh : HoldInv s) (hnf : ∀ c, Event.file p c ∉ evs)
    (hticks : rules.reportWindow + 1 ≤ evs.count .tick) :
    held rules (runFrom rules s evs) p = false := by
  rw [Bool.eq_false_iff]
  intro hheld
  obtain ⟨r, x', -, hx', hp, -, hc⟩ := (held_iff' rules _ p).1 hheld
  have hclk := runFrom_clock rules s evs
  rcases run_report_origin rules evs s r x' hx' with ⟨x, hx, -, e2⟩ | ⟨c, hc'⟩
  · have := hh.2.1 r x hx
    omega
  · exact hnf c (hp ▸ hc')

/-! ## Release after assessment (§34) -/

/-- (H4a) In every reachable state, a released obligation either has the assessor's "no finding"
record, made at or after its maturity, or the clock is at least its maturity plus the grace window
G_r. (At the release itself its party was not held, by (C4d).) -/
theorem released_only_after_grace (rules : Rules) (evs : List Event) (i : ℕ) (o : Obligation)
    (ho : (run rules evs).obls i = some o) (hrel : o.status = .released) :
    clearedSince (run rules evs) i o.maturity = true ∨
      o.maturity + rules.grace ≤ (run rules evs).clock := by
  exact grace_runFrom rules evs init (inv_init rules)
    (fun i o h => by change (none : Option Obligation) = some _ at h; cases h) i o ho hrel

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
  intro hrel
  rcases released_only_after_grace rules evs i o ho hrel with h | h
  · rw [hcl] at h; cases h
  · omega

/-- (H4c) A report against an obligation's party blocks the obligation's release while it is live
(open, and the clock at most its filing time plus D_r), whenever it was filed (in the grace window
[m, m + G_r) or not) and whatever "no finding" record exists. It blocks only while live: once it is
dismissed, confirmed or lapsed, it no longer counts (C4d, H4d). -/
theorem grace_report_blocks_release (rules : Rules) (s : State) (i r : ℕ) (o : Obligation)
    (x : Report) (hh : HoldInv s) (ho : s.obls i = some o) (hx : s.reports r = some x)
    (hp : x.party = o.party) (hop : x.status = .open)
    (hlive : s.clock ≤ x.filed + rules.reportWindow) :
    allowed rules s (.release i) = false := by
  have hheld := live_held rules s r x hh hx hop hlive
  rw [hp] at hheld
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨-, -, hn, -⟩ := (release_allowed_iff rules s i o ho).1 ha
  rw [hheld] at hn; cases hn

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
  rw [release_allowed_iff rules s i o ho]
  refine ⟨hact, by omega, ?_, Or.inr (by omega)⟩
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨r, x, -, hx, hp, -, hc⟩ := (held_iff' rules s _).1 h
  have := hnf r x hx hp
  omega

/-- (H4e) A "no finding" record counts only at or after maturity. Before the obligation's maturity
the record is refused and changes nothing; a second record is refused too; an accepted record carries
the present clock, which is at least the maturity. -/
theorem clear_only_after_maturity (rules : Rules) (s : State) (i : ℕ) (o : Obligation)
    (ho : s.obls i = some o) :
    (s.clock < o.maturity → step rules s (.clear i) = s) ∧
      ((s.cleared i).isSome = true → step rules s (.clear i) = s) ∧
      (allowed rules s (.clear i) = true →
        (step rules s (.clear i)).cleared i = some s.clock ∧ o.maturity ≤ s.clock) := by
  refine ⟨fun hlt => ?_, fun hc => ?_, ?_⟩
  · have : ¬ o.maturity ≤ s.clock := by omega
    simp [step, allowed, ho, this]
  · have : (s.cleared i).isNone = false := by
      cases h : s.cleared i <;> simp_all
    simp [step, allowed, ho, this]
  · intro ha
    have hm : o.maturity ≤ s.clock := by
      simp only [allowed, ho, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.1.2
    refine ⟨?_, hm⟩
    rw [step_eq_exec ha]
    simp [exec]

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
  decide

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
  decide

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
  decide


end AfS.Core
