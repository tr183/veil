/-!
The gate's decision core: a small program, and proofs about every state that it can reach. It imports nothing.
`step` answers `none` when it refuses. `core.py` of the working gate is compared with this program on random input.

What the proofs do not say: that the entries are true (a score, a stop report), who signed them, or that all key holders
have seen the same entries. `runs` is a permission. Nothing here shows that a system without permission does not run, nor
that a halt reaches those who must obey it. `quorum` and `examiners` should be positive.
-/
namespace Gate.Core

/-- The numbers that are fixed before the first day. Risk is counted in whole units. -/
structure Rules where
  budget : Nat
  holders : Nat
  quorum : Nat
  examiners : Nat
  misses : Nat
  alarms : Nat
  term : Nat
  /-- One whole of risk, in units; the gap; and what no copy reaches, in units. -/
  unit : Nat
  gap : Nat
  rest : Nat
  birthPrice : Nat

/-- The lowest charge for an examination with `n` copies: the bound for a gap, `misses` copies allowed, rounded up, plus
the rest. -/
def Rules.price (r : Rules) (n : Nat) : Nat :=
  let k := r.gap * (r.misses + 1)
  let d := k + (n - r.misses)
  (r.unit * k + (d - 1)) / d + r.rest

/-- One attempt. -/
structure Att where
  permit : List Nat := []
  made : Bool := false
  born : Bool := false
  /-- The hash that names the system, fixed at its birth. -/
  sys : Nat := 0
  copies : Nat := 0
  cost : Nat := 0
  charged : Bool := false
  passed : List Nat := []
  /-- The hash of the system on which each pass was given. -/
  seen : List Nat := []
  refused : Bool := false
  stop : Bool := false
  votes : List Nat := []
  opened : Bool := false
  ends : Nat := 0
  halted : Bool := false
  resume : List Nat := []

structure St where
  now : Nat := 0
  spent : Nat := 0
  paid : List Nat := []
  att : Nat → Att := fun _ => {}

inductive Ev
  | permitVote (a h : Nat)
  | make (a cost : Nat)
  | birth (a sys : Nat)
  | beginExam (a cost copies : Nat)
  /-- Examiner `e` alone: the system that it saw as the candidate, how many flawed copies it missed, how many clean copies it refused, and its verdict. -/
  | score (a e sys missed refusedClean : Nat) (passes : Bool)
  | stopTest (a : Nat) (works : Bool)
  | vote (a h : Nat)
  | openIt (a : Nat)
  | halt (a : Nat)
  | resumeVote (a h : Nat)
  | resumeIt (a : Nat)
  | tick

def St.set (s : St) (a : Nat) (x : Att) : St := { s with att := fun k => if k = a then x else s.att k }

def step (r : Rules) (s : St) : Ev → Option St
  | .permitVote a h =>
    if h < r.holders ∧ h ∉ (s.att a).permit ∧ (s.att a).made = false then
      some (s.set a { s.att a with permit := h :: (s.att a).permit }) else none
  | .make a c =>
    if (s.att a).made = false ∧ r.quorum ≤ (s.att a).permit.length ∧ r.birthPrice ≤ c ∧ s.spent + c ≤ r.budget then
      some { s.set a { s.att a with made := true } with spent := s.spent + c, paid := c :: s.paid } else none
  | .birth a y =>
    if (s.att a).made = true ∧ (s.att a).born = false then
      some (s.set a { s.att a with born := true, sys := y }) else none
  | .beginExam a c n =>
    if (s.att a).born = true ∧ (s.att a).charged = false ∧ 1 ≤ n ∧ r.price n ≤ c ∧ s.spent + c ≤ r.budget then
      some { s.set a { s.att a with charged := true, copies := n, cost := c } with spent := s.spent + c, paid := c :: s.paid } else none
  | .score a e y m c p =>
    if (s.att a).charged = true ∧ (s.att a).refused = false ∧ (s.att a).stop = false ∧ e < r.examiners
        ∧ e ∉ (s.att a).passed ∧ y = (s.att a).sys then
      if p = true ∧ m ≤ r.misses ∧ c ≤ r.alarms then
        some (s.set a { s.att a with passed := e :: (s.att a).passed, seen := y :: (s.att a).seen })
      else some (s.set a { s.att a with refused := true })
    else none
  | .stopTest a w =>
    if (s.att a).charged = true ∧ (s.att a).refused = false ∧ (s.att a).stop = false
        ∧ (s.att a).passed.length = r.examiners ∧ w = true then
      some (s.set a { s.att a with stop := true }) else none
  | .vote a h =>
    if (s.att a).stop = true ∧ (s.att a).opened = false ∧ h < r.holders ∧ h ∉ (s.att a).votes then
      some (s.set a { s.att a with votes := h :: (s.att a).votes }) else none
  | .openIt a =>
    if (s.att a).stop = true ∧ (s.att a).opened = false ∧ (s.att a).halted = false ∧ r.quorum ≤ (s.att a).votes.length then
      some (s.set a { s.att a with opened := true, ends := s.now + r.term }) else none
  | .halt a =>
    if (s.att a).made = true then
      some (s.set a { s.att a with halted := true, resume := [] }) else none
  | .resumeVote a h =>
    if (s.att a).halted = true ∧ h < r.holders ∧ h ∉ (s.att a).resume then
      some (s.set a { s.att a with resume := h :: (s.att a).resume }) else none
  | .resumeIt a =>
    if (s.att a).halted = true ∧ r.quorum ≤ (s.att a).resume.length then
      some (s.set a { s.att a with halted := false }) else none
  | .tick => some { s with now := s.now + 1 }

/-- The system may run now. -/
def runs (s : St) (a : Nat) : Prop := (s.att a).opened = true ∧ (s.att a).halted = false ∧ s.now < (s.att a).ends

inductive Reach (r : Rules) : St → Prop
  | start : Reach r {}
  | next {s s' : St} (e : Ev) (h : Reach r s) (hs : step r s e = some s') : Reach r s'

/-- What holds of every attempt. -/
structure Sound (r : Rules) (now : Nat) (x : Att) : Prop where
  permitNodup : x.permit.Nodup
  permitReal : ∀ h ∈ x.permit, h < r.holders
  madeAfter : x.made = true → r.quorum ≤ x.permit.length
  bornAfter : x.born = true → x.made = true
  chargedAfter : x.charged = true → x.born = true
  passedNodup : x.passed.Nodup
  passedReal : ∀ e ∈ x.passed, e < r.examiners
  priced : x.charged = true → 1 ≤ x.copies ∧ r.price x.copies ≤ x.cost
  seenAll : x.seen.length = x.passed.length ∧ ∀ y ∈ x.seen, y = x.sys
  passedAfter : x.passed ≠ [] → x.born = true
  stopAfter : x.stop = true → x.charged = true ∧ x.refused = false ∧ x.passed.length = r.examiners
  votesNodup : x.votes.Nodup
  votesReal : ∀ h ∈ x.votes, h < r.holders
  openedAfter : x.opened = true → x.stop = true ∧ r.quorum ≤ x.votes.length
  resumeNodup : x.resume.Nodup
  resumeReal : ∀ h ∈ x.resume, h < r.holders
  endsSoon : x.opened = true → x.ends ≤ now + r.term

theorem sound_set {r : Rules} {s : St} {n : Nat} {a : Nat} {x : Att} (h : ∀ k, Sound r n (s.att k))
    (hx : Sound r n x) : ∀ k, Sound r n ((s.set a x).att k) := by
  intro k
  by_cases hk : k = a
  · simpa [St.set, hk] using hx
  · simpa [St.set, hk] using h k

theorem sound_step {r : Rules} {s s' : St} (e : Ev) (h : ∀ k, Sound r s.now (s.att k))
    (hs : step r s e = some s') : ∀ k, Sound r s'.now (s'.att k) := by
  cases e with
  | tick =>
    simp only [step, Option.some.injEq] at hs
    subst hs
    intro k
    have := h k
    exact { this with endsSoon := fun o => by have := this.endsSoon o; simp only; omega }
  | score a e y m c p =>
    simp only [step] at hs
    split at hs
    · split at hs <;>
      · simp only [Option.some.injEq] at hs
        subst hs
        refine sound_set h (?_ : Sound r s.now _)
        have := h a
        constructor <;> grind [Sound]
    · cases hs
  | permitVote a k | make a k | birth a k | beginExam a k n | stopTest a k | vote a k | openIt a | halt a | resumeVote a k | resumeIt a =>
    simp only [step] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst hs
      refine sound_set h (?_ : Sound r s.now _)
      have := h a
      constructor <;> grind [Sound]
    · cases hs

theorem sound {r : Rules} {s : St} (h : Reach r s) : ∀ k, Sound r s.now (s.att k) := by
  induction h with
  | start => intro k; constructor <;> simp
  | next e _ hs ih => exact sound_step e ih hs

/-- **The total is never passed,** and it is the sum of what was paid. -/
theorem within_budget {r : Rules} {s : St} (h : Reach r s) : s.spent ≤ r.budget ∧ s.spent = s.paid.sum := by
  induction h with
  | start => simp
  | next e _ hs ih =>
    cases e <;> simp only [step] at hs <;> (repeat' split at hs) <;>
      first
      | contradiction
      | (simp only [Option.some.injEq] at hs; subst hs; simp only [St.set, List.sum_cons]; omega)

theorem length_le_of_below : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ e ∈ l, e < n) → l.length ≤ n
  | 0, l, _, hl => by
    cases l with
    | nil => simp
    | cons x xs => exact absurd (hl x (by simp)) (by omega)
  | n + 1, l, hd, hl => by
    have h := length_le_of_below n (l.erase n) (hd.erase n) (fun e he => by
      have h1 := (hd.mem_erase_iff).1 he
      have h2 := hl e h1.2
      have h3 := h1.1
      omega)
    rw [List.length_erase] at h
    split at h <;> omega

/-- Distinct numbers below `n` fill a list of length `n` completely. -/
theorem all_below {n : Nat} {l : List Nat} (hd : l.Nodup) (hl : ∀ e ∈ l, e < n) (hn : l.length = n) :
    ∀ e < n, e ∈ l := by
  intro e he
  apply Classical.byContradiction
  intro hne
  have h := length_le_of_below n (e :: l) (List.nodup_cons.mpr ⟨hne, hd⟩) (by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact hl x h)
  simp only [List.length_cons] at h
  omega

/-- The price covers the bound: with `k = gap (misses + 1)` and `d = k + (n - misses)`, it is at least `unit · k / d`. -/
theorem price_covers (r : Rules) (n : Nat) (hg : 0 < r.gap) :
    r.unit * (r.gap * (r.misses + 1)) ≤ (r.price n - r.rest) * (r.gap * (r.misses + 1) + (n - r.misses)) := by
  have hk : 0 < r.gap * (r.misses + 1) := Nat.mul_pos hg (Nat.succ_pos _)
  simp only [Rules.price, Nat.add_sub_cancel]
  generalize r.gap * (r.misses + 1) = k at *
  have hd : 0 < k + (n - r.misses) := by omega
  generalize k + (n - r.misses) = d at *
  have h := Nat.div_add_mod (r.unit * k + (d - 1)) d
  have h2 := Nat.mod_lt (r.unit * k + (d - 1)) hd
  rw [Nat.mul_comm (_ / d) d]
  omega

/-- What was charged for an examination is among the payments. -/
theorem charge_paid {r : Rules} {s : St} (h : Reach r s) :
    ∀ a, (s.att a).charged = true → (s.att a).cost ∈ s.paid := by
  induction h with
  | start => intro a h; simp at h
  | next e _ hs ih =>
    intro a
    have ia := ih a
    cases e <;> simp only [step] at hs <;> (repeat' split at hs) <;>
      first
      | contradiction
      | (simp only [Option.some.injEq] at hs; subst hs; simp only [St.set]; grind)

/-- **No permission without all of it.** If a system has permission to run, these entries were accepted: a quorum of
distinct holders allowed it to be made; it was born; its examination had at least one copy and was charged at least the price, within
the total; every examiner passed it on its own score, and all passes were given on the hash that was fixed at its birth; the stop was
reported to work; a quorum of distinct holders voted to open it; no halt is in force; and its term has not ended. -/
theorem runs_only_if {r : Rules} {s : St} (h : Reach r s) (a : Nat) (hr : runs s a) :
    let x := s.att a
    (x.made = true ∧ x.permit.Nodup ∧ (∀ h ∈ x.permit, h < r.holders) ∧ r.quorum ≤ x.permit.length) ∧
    (x.born = true ∧ x.charged = true ∧ 1 ≤ x.copies ∧ r.price x.copies ≤ x.cost ∧ s.spent ≤ r.budget) ∧
    (x.refused = false ∧ (∀ e < r.examiners, e ∈ x.passed) ∧ x.seen.length = r.examiners ∧ ∀ y ∈ x.seen, y = x.sys) ∧
    x.stop = true ∧
    (x.votes.Nodup ∧ (∀ v ∈ x.votes, v < r.holders) ∧ r.quorum ≤ x.votes.length) ∧
    x.halted = false ∧ s.now < x.ends ∧ x.ends ≤ s.now + r.term := by
  have g := sound h a
  obtain ⟨o, hh, t⟩ := hr
  obtain ⟨st, vq⟩ := g.openedAfter o
  obtain ⟨c, rf, ln⟩ := g.stopAfter st
  have m := g.bornAfter (g.chargedAfter c)
  exact ⟨⟨m, g.permitNodup, g.permitReal, g.madeAfter m⟩, ⟨g.chargedAfter c, c, (g.priced c).1, (g.priced c).2, (within_budget h).1⟩,
    ⟨rf, all_below g.passedNodup g.passedReal ln, g.seenAll.1.trans ln, g.seenAll.2⟩, st, ⟨g.votesNodup, g.votesReal, vq⟩, hh, t, g.endsSoon o⟩

/-- **A refusal is final** for that attempt. -/
theorem refused_final {r : Rules} {s s' : St} (h : Reach r s) (e : Ev) (hs : step r s e = some s') (a : Nat)
    (hr : (s.att a).refused = true) : (s'.att a).refused = true ∧ (s'.att a).opened = false := by
  have g := sound (Reach.next e h hs) a
  have k : (s'.att a).refused = true := by
    cases e <;> simp only [step] at hs <;> (repeat' split at hs) <;>
      first
      | contradiction
      | (simp only [Option.some.injEq] at hs; subst hs; simp only [St.set]; grind)
  refine ⟨k, ?_⟩
  cases ho : (s'.att a).opened with
  | false => rfl
  | true => have := (g.stopAfter (g.openedAfter ho).1).2.1; rw [k] at this; cases this

/-- **One halts, a quorum resumes.** A halted system stays halted, unless a quorum of distinct holders
has voted to resume it since the last halt. -/
theorem halt_holds {r : Rules} {s s' : St} (h : Reach r s) (e : Ev) (hs : step r s e = some s') (a : Nat)
    (hh : (s.att a).halted = true) : (s'.att a).halted = true ∨
      ((s.att a).resume.Nodup ∧ (∀ v ∈ (s.att a).resume, v < r.holders) ∧ r.quorum ≤ (s.att a).resume.length) := by
  have g := sound h a
  have g1 := g.resumeNodup
  have g2 := g.resumeReal
  cases e <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (simp only [Option.some.injEq] at hs; subst hs; simp only [St.set]; grind)

/-- Any running system can be halted at once, by a single event
(in this model; in the gate the entry must reach the seats). -/
theorem can_halt (r : Rules) (s : St) (a : Nat) (hr : Reach r s) (h : runs s a) :
    ∃ s', step r s (.halt a) = some s' ∧ ¬ runs s' a := by
  have hm := (runs_only_if hr a h).1.1
  refine ⟨s.set a { s.att a with halted := true, resume := [] }, ?_, ?_⟩
  · simp [step, hm]
  · simp [runs, St.set]

end Gate.Core
