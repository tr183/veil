/-
veil: release 45, Section 1.1 of the paper's version 4, In brief, in Lean. PROOFS, 9 December 2026.
The statements are those of statements/InBrief_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Three claims of Section 1.1 that no earlier release states in the form Section 1.1 gives them. Part A (item 1): one
allowance is needed. A bound on the chance of any harm that holds whatever the harms' dependence is at least the sum
of their certified chances, up to one (`sum_needed`), and charges that sum past the allowance can be realized
(`sum_exceeds`); an allowance restarted every round, or earned back at each catch, covers every round while the chance
of a harm tends to one (`restart_earn_back`). Part B (items 4 and 5): the admission kernel `Veil.Kernel` with decisions.
An admission names a decision and passes only under one registered for its party, unrevoked, and within its term;
`Veil.Kernel.step` then checks it, and an append-only record gains it. A kernel admission that names no decision is
refused. Issuing, renewing, and revoking move no allowance, and a revocation is final. Part C (item 5): the chip's
lapse. A chip whose count runs at least at a rate `r` of real time lets no use through after `t₀ + T/r` on its own
count, or, going by fresh signed time with one honest answer, after `E + 2R + c(1/r - 1) ≤ E + 2R + I(1/r - 1)`, a bound
approached as closely as one likes for a suitable time of sending the nonce, while at a given nonce time `t₀` every
use comes before `t₀ + I/r` (`signed_time_lapse_at`); with more than `f` answers, at most `f` of them from faulty
servers, one is honest (Section 12).
-/
import Veil.Ledger
import Veil.Rest
import Veil.Kernel

open scoped BigOperators

namespace Veil.InBrief

open Veil

noncomputable section

/-! ## Part A. One allowance (item 1) -/

/-- **A bound that holds whatever the dependence is at least the sum (item 1).** Let `r k ∈ [0, 1]` be certified
chances of harm for the first `n` charged actions (in one round or in many, of one party or of several). Let `B` bound
the chance of some harm under every finite law whose harms meet the certificates, `Pr(harm k) ≤ r k`, whatever the
harms' dependence. Then `B ≥ min(1, Σ_{k<n} r k)`: when nothing is certified about how the harms depend on each other,
no bound below the sum of the certified chances, up to one, is valid. -/
theorem sum_needed (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (n : ℕ) (B : ℝ)
    (hB : ∀ (X : Type) [Fintype X] (P : X → ℝ) (f : ℕ → X → Bool), (∀ x, 0 ≤ P x) → ∑ x, P x = 1 →
      (∀ k < n, Rest.massOf P (fun x => f k x = true) ≤ r k) →
      Rest.massOf P (fun x => ∃ k < n, f k x = true) ≤ B) :
    min 1 (∑ k ∈ Finset.range n, r k) ≤ B := by
  obtain ⟨X, hX, P, f, hP0, hP1, hmass, -, hcov⟩ := Rest.fail_sum_attained_aux r hr n
  rw [← hcov]
  exact hB X P f hP0 hP1 (fun k hk => (hmass k hk).le)

/-- **Charges beyond the allowance can be realized (item 1).** If the certified chances of the first `n` harms sum to
more than `L < 1`, some finite law gives the `k`-th harm exactly chance `r k`, meeting every certificate, and gives a
harm chance above `L`. Allotments whose total passes the allowance, by restarting it or by earning it back, therefore
admit a law under which the allowance is exceeded. -/
theorem sum_exceeds (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (n : ℕ) (L : ℝ) (hL : L < 1)
    (hsum : L < ∑ k ∈ Finset.range n, r k) :
    ∃ (X : Type) (_ : Fintype X) (P : X → ℝ) (f : ℕ → X → Bool), (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      (∀ k < n, Rest.massOf P (fun x => f k x = true) = r k) ∧
      L < Rest.massOf P (fun x => ∃ k < n, f k x = true) := by
  obtain ⟨X, hX, P, f, hP0, hP1, hmass, -, hcov⟩ := Rest.fail_sum_attained_aux r hr n
  refine ⟨X, hX, P, f, hP0, hP1, hmass, ?_⟩
  rw [hcov]
  exact lt_min hL hsum

/-- The law of the restart example: in every round, whatever came before, a harm (`true`) with chance `a`. -/
def everyRoundLaw (a : ℝ) : List Bool → Bool → ℝ := fun _ x => cond x a (1 - a)

/-- The process in which every round harms with chance `a`, whatever came before. -/
def everyRound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Process Bool where
  law := everyRoundLaw a
  nonneg := fun _ x => by
    cases x
    · show 0 ≤ 1 - a
      linarith
    · show 0 ≤ a
      exact ha0
  total := fun _ => by
    rw [Fintype.sum_bool]
    show a + (1 - a) = 1
    ring

/-- The allowance of a rule that earns back: from `L`, each round debits its allotment `a`, and a round whose attempt
was caught (outcome `false`, no harm) credits it back. -/
def earnBack (L a : ℝ) : List Bool → ℝ
  | [] => L
  | x :: h => earnBack L a h - a + cond x 0 a

/-- (helper) In the restart example every round's chance of a harm is `a`. -/
theorem everyRound_harmNext (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : List Bool) :
    harmNext (everyRound a ha0 ha1) (fun _ x => x) h = a := by
  simp only [harmNext, Fintype.sum_bool]
  show a * 1 + (1 - a) * 0 = a
  ring

/-- (helper) In the restart example the chance of a harm within `T` rounds is `1 - (1 - a)^T`, from every history. -/
theorem everyRound_harmWithin (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ (T : ℕ) (h : List Bool), harmWithin (everyRound a ha0 ha1) (fun _ x => x) T h = 1 - (1 - a) ^ T := by
  intro T
  induction T with
  | zero => intro h; simp [harmWithin]
  | succ T ih =>
    intro h
    simp only [harmWithin, Fintype.sum_bool]
    show a * 1 + (1 - a) * harmWithin (everyRound a ha0 ha1) (fun _ x => x) T (false :: h) = 1 - (1 - a) ^ (T + 1)
    rw [ih]
    ring

/-- (helper) Along a history without a harm, the rule that earns back keeps its allowance at `L`. -/
theorem earnBack_caught (L a : ℝ) : ∀ h : List Bool, (∀ x ∈ h, x = false) → earnBack L a h = L := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons x h ih =>
    intro hx
    have hx0 : x = false := hx x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ h, y = false := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    subst hx0
    show earnBack L a h - a + a = L
    rw [ih hrest]
    ring

/-- (helper) The ledger's allowance after the rounds of `h`, each allotted `a`: `L - |h| a`. -/
theorem remaining_const (L a : ℝ) : ∀ h : List Bool, remaining L (fun _ => a) h = L - h.length * a := by
  intro h
  induction h with
  | nil => simp [remaining]
  | cons x h ih =>
    simp only [remaining, ih, List.length_cons, Nat.cast_succ]
    ring

/-- **Restarting the allowance, or earning it back (item 1).** Let every round harm with chance `a`, `0 < a < 1`,
whatever came before, and let every attempt that does not harm be caught. Then:
(1) every round is covered by an allotment of `a` (`harmNext = a`), so an allowance restarted at `a` in every round
covers every round;
(2) a rule that starts at `L ≥ a` and earns each caught round's allotment back has `L ≥ a` left on every path without a
harm, so it admits the next round on every such path, forever;
(3) the chance of a harm within `T` rounds is `1 - (1 - a)^T`;
(4) from two rounds on it is above `a`, the allowance the restart keeps;
(5) it tends to `1`;
(6) the ledger with allowance `L` has `L - |h| a` left after the rounds of `h`, so it covers at most `L / a` of them. -/
theorem restart_earn_back (a L : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (haL : a ≤ L) :
    (∀ h, harmNext (everyRound a ha0.le ha1.le) (fun _ x => x) h = a) ∧
    (∀ h : List Bool, (∀ x ∈ h, x = false) → a ≤ earnBack L a h) ∧
    (∀ T, harmWithin (everyRound a ha0.le ha1.le) (fun _ x => x) T [] = 1 - (1 - a) ^ T) ∧
    (∀ T, 2 ≤ T → a < harmWithin (everyRound a ha0.le ha1.le) (fun _ x => x) T []) ∧
    Filter.Tendsto (fun T => harmWithin (everyRound a ha0.le ha1.le) (fun _ x => x) T []) Filter.atTop
      (nhds 1) ∧
    (∀ h : List Bool, remaining L (fun _ => a) h = L - h.length * a) := by
  refine ⟨everyRound_harmNext a ha0.le ha1.le, fun h hh => by rw [earnBack_caught L a h hh]; exact haL,
    fun T => everyRound_harmWithin a ha0.le ha1.le T [], ?_, ?_, remaining_const L a⟩
  · intro T hT
    rw [everyRound_harmWithin]
    have h0 : 0 ≤ 1 - a := by linarith
    have h1 : 1 - a ≤ 1 := by linarith
    have hp : (1 - a) ^ T ≤ (1 - a) ^ 2 := pow_le_pow_of_le_one h0 h1 hT
    nlinarith
  · have hf : (fun T => harmWithin (everyRound a ha0.le ha1.le) (fun _ x => x) T []) =
        fun T : ℕ => 1 - (1 - a) ^ T := funext fun T => everyRound_harmWithin a ha0.le ha1.le T []
    rw [hf]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - a)
      (by linarith : 1 - a < 1)).const_sub (1 : ℝ)
    simpa using ht

end

/-! ## Part B. Decisions at the kernel (items 4 and 5) -/

variable {n : ℕ}

/-- A decision in the registry: the party it admits, the end of its term on the kernel's clock, and whether it has
been revoked. -/
structure Decision (n : ℕ) where
  party : Fin n
  expiry : ℕ
  revoked : Bool

/-- The kernel's state with decisions: the kernel's own state (`Veil.Kernel.State`), the clock, the registry of
decisions by identifier, and the record of admissions, oldest first, each as `(time, decision, party, exposure)`. -/
structure DState (n : ℕ) where
  k : Kernel.State n
  now : ℕ
  reg : ℕ → Option (Decision n)
  log : List (ℕ × ℕ × Fin n × ℕ)

/-- The events: those of the kernel, whose own admission is never accepted here; the clock's tick; issuing, renewing,
and revoking a decision; and an admission, which names a decision. -/
inductive DEvent (n : ℕ) where
  | kernel (e : Kernel.Event n)
  | tick
  | issue (d : ℕ) (p : Fin n) (term : ℕ)
  | renew (d : ℕ) (term : ℕ)
  | revoke (d : ℕ)
  | admit (d : ℕ) (x : ℕ)

/-- Whether a kernel event is an admission. -/
def kernelAdmit : Kernel.Event n → Bool
  | .admit _ _ => true
  | _ => false

/-- Whether an event is an admission under a decision. -/
def isAdmit : DEvent n → Bool
  | .admit _ _ => true
  | _ => false

/-- One step; `none` is a refusal. An admission passes only under a decision registered for a party, unrevoked, and
within its term; `Veil.Kernel.step` then checks it, and the record gains it. A kernel admission that names no
decision is refused. Issuing needs a fresh identifier; renewing needs a decision unrevoked and within its term, and
sets its end `term` rounds from now; revoking marks it. Ticks, issues, renewals, and revocations leave the kernel's
state, and so the ledger, as they were. -/
def dstep (P : Kernel.Params n) (s : DState n) : DEvent n → Option (DState n)
  | .kernel e => if kernelAdmit e = true then none else (Kernel.step P s.k e).map fun k' => { s with k := k' }
  | .tick => some { s with now := s.now + 1 }
  | .issue d p term =>
      if s.reg d = none then some { s with reg := Function.update s.reg d (some ⟨p, s.now + term, false⟩) }
      else none
  | .renew d term =>
      match s.reg d with
      | some δ =>
          if δ.revoked = false ∧ s.now < δ.expiry then
            some { s with reg := Function.update s.reg d (some { δ with expiry := s.now + term }) }
          else none
      | none => none
  | .revoke d =>
      match s.reg d with
      | some δ => some { s with reg := Function.update s.reg d (some { δ with revoked := true }) }
      | none => none
  | .admit d x =>
      match s.reg d with
      | some δ =>
          if δ.revoked = false ∧ s.now < δ.expiry then
            (Kernel.step P s.k (.admit δ.party x)).map fun k' =>
              { s with k := k', log := s.log ++ [(s.now, d, δ.party, x)] }
          else none
      | none => none

/-- A trace is accepted when every event in it is; the run stops at the first refusal. -/
def drun (P : Kernel.Params n) : DState n → List (DEvent n) → Option (DState n)
  | s, [] => some s
  | s, e :: es =>
    match dstep P s e with
    | none => none
    | some s' => drun P s' es

/-- The number of admissions in a list of events. -/
def admitCount : List (DEvent n) → ℕ
  | [] => 0
  | e :: es => (if isAdmit e = true then 1 else 0) + admitCount es

/-- **Nothing runs without a decision (item 4, step).** A kernel admission that names no decision is refused. -/
theorem kernel_admit_refused (P : Kernel.Params n) (s : DState n) (p : Fin n) (x : ℕ) :
    dstep P s (.kernel (.admit p x)) = none := by
  simp [dstep, kernelAdmit]

/-- **An admission needs a valid decision (item 4, step).** If an admission under decision `d` is accepted, `d` is
registered, unrevoked, and within its term at that moment; the kernel's own step admits the exposure to the
decision's party; and the record gains exactly that admission. -/
theorem dstep_admit_valid (P : Kernel.Params n) (s s' : DState n) (d x : ℕ) (h : dstep P s (.admit d x) = some s') :
    ∃ δ, s.reg d = some δ ∧ δ.revoked = false ∧ s.now < δ.expiry ∧
      Kernel.step P s.k (.admit δ.party x) = some s'.k ∧ s'.log = s.log ++ [(s.now, d, δ.party, x)] := by
  cases hd : s.reg d with
  | none => simp [dstep, hd] at h
  | some δ =>
    simp only [dstep, hd] at h
    split_ifs at h with hv
    · cases hk : Kernel.step P s.k (.admit δ.party x) with
      | none => rw [hk] at h; simp at h
      | some k' =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨δ, rfl, hv.1, hv.2, hk, rfl⟩

/-- (helper) An accepted step other than an admission leaves the record as it was, and an admission adds one entry. -/
theorem dstep_log (P : Kernel.Params n) (s s' : DState n) (e : DEvent n) (h : dstep P s e = some s') :
    ∃ new : List (ℕ × ℕ × Fin n × ℕ), s'.log = s.log ++ new ∧ new.length = (if isAdmit e = true then 1 else 0) := by
  cases e with
  | kernel e =>
    simp only [dstep] at h
    by_cases ha : kernelAdmit e = true
    · rw [ite_eq_left ha] at h; exact absurd h (by simp)
    · rw [ite_eq_right ha] at h
      cases hk : Kernel.step P s.k e with
      | none => rw [hk] at h; exact absurd h (by simp)
      | some k' =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨[], by simp, by simp [isAdmit]⟩
  | tick =>
    simp only [dstep, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, by simp [isAdmit]⟩
  | issue d p term =>
    simp only [dstep] at h
    by_cases h0 : s.reg d = none
    · rw [ite_eq_left h0] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, by simp [isAdmit]⟩
    · rw [ite_eq_right h0] at h; exact absurd h (by simp)
  | renew d term =>
    cases hd : s.reg d with
    | none => simp [dstep, hd] at h
    | some δ =>
      simp only [dstep, hd] at h
      by_cases hv : δ.revoked = false ∧ s.now < δ.expiry
      · rw [ite_eq_left hv] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨[], by simp, by simp [isAdmit]⟩
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)
  | revoke d =>
    cases hd : s.reg d with
    | none => simp [dstep, hd] at h
    | some δ =>
      simp only [dstep, hd, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, by simp [isAdmit]⟩
  | admit d x =>
    obtain ⟨δ, -, -, -, -, hlog⟩ := dstep_admit_valid P s s' d x h
    exact ⟨[(s.now, d, δ.party, x)], hlog, by simp [isAdmit]⟩

/-- **Decisions move no allowance (item 5, step).** A tick, an issue, a renewal, or a revocation leaves the kernel's
state as it was: a renewal adds no budget. -/
theorem decision_events_keep_kernel (P : Kernel.Params n) (s s' : DState n) (e : DEvent n)
    (he : isAdmit e = false) (hk : ∀ e', e ≠ .kernel e') (h : dstep P s e = some s') : s'.k = s.k := by
  cases e with
  | kernel e => exact absurd rfl (hk e)
  | tick =>
    simp only [dstep, Option.some.injEq] at h
    subst h; rfl
  | issue d p term =>
    simp only [dstep] at h
    by_cases h0 : s.reg d = none
    · rw [ite_eq_left h0] at h
      simp only [Option.some.injEq] at h
      subst h; rfl
    · rw [ite_eq_right h0] at h; exact absurd h (by simp)
  | renew d term =>
    cases hd : s.reg d with
    | none => simp [dstep, hd] at h
    | some δ =>
      simp only [dstep, hd] at h
      by_cases hv : δ.revoked = false ∧ s.now < δ.expiry
      · rw [ite_eq_left hv] at h
        simp only [Option.some.injEq] at h
        subst h; rfl
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)
  | revoke d =>
    cases hd : s.reg d with
    | none => simp [dstep, hd] at h
    | some δ =>
      simp only [dstep, hd, Option.some.injEq] at h
      subst h; rfl
  | admit d x => simp [isAdmit] at he

/-- (helper) Every accepted step either keeps the kernel's state or moves it by an accepted `Veil.Kernel.step`. -/
theorem dstep_kernel (P : Kernel.Params n) (s s' : DState n) (e : DEvent n) (h : dstep P s e = some s') :
    s'.k = s.k ∨ ∃ e' : Kernel.Event n, Kernel.step P s.k e' = some s'.k := by
  cases e with
  | kernel e =>
    simp only [dstep] at h
    by_cases ha : kernelAdmit e = true
    · rw [ite_eq_left ha] at h; exact absurd h (by simp)
    · rw [ite_eq_right ha] at h
      cases hk : Kernel.step P s.k e with
      | none => rw [hk] at h; exact absurd h (by simp)
      | some k' =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨e, hk⟩
  | admit d x =>
    obtain ⟨δ, -, -, -, hk, -⟩ := dstep_admit_valid P s s' d x h
    exact Or.inr ⟨_, hk⟩
  | tick => exact Or.inl (decision_events_keep_kernel P s s' _ rfl (fun _ h => by cases h) h)
  | issue d p term => exact Or.inl (decision_events_keep_kernel P s s' _ rfl (fun _ h => by cases h) h)
  | renew d term => exact Or.inl (decision_events_keep_kernel P s s' _ rfl (fun _ h => by cases h) h)
  | revoke d => exact Or.inl (decision_events_keep_kernel P s s' _ rfl (fun _ h => by cases h) h)

/-- **The ledger with decisions (items 4 and 5).** Along every accepted trace the allowance is conserved between what
remains and what has been allotted, and what remains never rises: issuing, renewing, and revoking decisions credit
nothing. From a fresh ledger with allowance `L₀`, at most `L₀` is allotted in all. -/
theorem drun_conserves (P : Kernel.Params n) : ∀ (es : List (DEvent n)) (s s' : DState n), drun P s es = some s' →
    s'.k.remaining + s'.k.spent = s.k.remaining + s.k.spent ∧ s'.k.remaining ≤ s.k.remaining := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [drun, Option.some.injEq] at h; subst h; exact ⟨rfl, le_rfl⟩
  | cons e es ih =>
    intro s s' h
    simp only [drun] at h
    cases hs : dstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨h3, h4⟩ := ih s1 s' h
      rcases dstep_kernel P s s1 e hs with hk | ⟨e', hk⟩
      · rw [hk] at h3 h4; exact ⟨h3, h4⟩
      · obtain ⟨h1, h2⟩ := Kernel.step_conserves P s.k s1.k e' hk
        exact ⟨by omega, by omega⟩

/-- **Spend (items 4 and 5).** From a fresh ledger, every accepted trace with decisions allots at most the allowance. -/
theorem drun_spent_le (P : Kernel.Params n) (es : List (DEvent n)) (s s' : DState n) (h0 : s.k.spent = 0)
    (h : drun P s es = some s') : s'.k.spent ≤ s.k.remaining := by
  have := (drun_conserves P es s s' h).1
  omega

/-- **The cap within the allotment (item 4).** Every accepted trace with decisions keeps the kernel's invariant: each
party within its demand and the round's cap, and the cap's cost within the allotment. -/
theorem drun_inv (P : Kernel.Params n) : ∀ (es : List (DEvent n)) (s s' : DState n), Kernel.Inv P s.k →
    drun P s es = some s' → Kernel.Inv P s'.k := by
  intro es
  induction es with
  | nil => intro s s' hI h; simp only [drun, Option.some.injEq] at h; subst h; exact hI
  | cons e es ih =>
    intro s s' hI h
    simp only [drun] at h
    cases hs : dstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      refine ih s1 s' ?_ h
      rcases dstep_kernel P s s1 e hs with hk | ⟨e', hk⟩
      · rw [hk]; exact hI
      · exact Kernel.step_inv P s.k s1.k e' hI hk

/-- **The record (item 4).** Along every accepted trace the record is only appended to, by one entry for each
admission and by nothing else. -/
theorem drun_log (P : Kernel.Params n) : ∀ (es : List (DEvent n)) (s s' : DState n), drun P s es = some s' →
    ∃ new : List (ℕ × ℕ × Fin n × ℕ), s'.log = s.log ++ new ∧ new.length = admitCount es := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [drun, Option.some.injEq] at h; subst h; exact ⟨[], by simp, rfl⟩
  | cons e es ih =>
    intro s s' h
    simp only [drun] at h
    cases hs : dstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨n1, h1, hl1⟩ := dstep_log P s s1 e hs
      obtain ⟨n2, h2, hl2⟩ := ih s1 s' h
      refine ⟨n1 ++ n2, by rw [h2, h1, List.append_assoc], ?_⟩
      rw [List.length_append, hl1, hl2]
      rfl

/-- **Every admission in an accepted trace names a valid decision (item 4).** If a trace `es₁ ++ admit d x :: es₂` is
accepted, then at the state that `es₁` reaches, `d` is registered, unrevoked, and within its term. -/
theorem drun_admit_valid (P : Kernel.Params n) (d x : ℕ) (es₂ : List (DEvent n)) :
    ∀ (es₁ : List (DEvent n)) (s s' : DState n), drun P s (es₁ ++ DEvent.admit d x :: es₂) = some s' →
      ∃ s₁ δ, drun P s es₁ = some s₁ ∧ s₁.reg d = some δ ∧ δ.revoked = false ∧ s₁.now < δ.expiry := by
  intro es₁
  induction es₁ with
  | nil =>
    intro s s' h
    simp only [List.nil_append, drun] at h
    cases hs : dstep P s (.admit d x) with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      obtain ⟨δ, hd, hr, hn, -, -⟩ := dstep_admit_valid P s s1 d x hs
      exact ⟨s, δ, rfl, hd, hr, hn⟩
  | cons e es ih =>
    intro s s' h
    simp only [List.cons_append, drun] at h
    cases hs : dstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨s₁, δ, h1, hd, hr, hn⟩ := ih s1 s' h
      refine ⟨s₁, δ, ?_, hd, hr, hn⟩
      simp only [drun, hs]
      exact h1

/-- **A revoked or lapsed decision admits nothing (item 5, step).** Under a decision that has been revoked, or whose
term has ended, an admission is refused, and a revoked decision cannot be renewed. -/
theorem revoked_or_lapsed_refused (P : Kernel.Params n) (s : DState n) (d x term : ℕ) (δ : Decision n)
    (hd : s.reg d = some δ) :
    (δ.revoked = true → dstep P s (.admit d x) = none ∧ dstep P s (.renew d term) = none) ∧
    (δ.expiry ≤ s.now → dstep P s (.admit d x) = none ∧ dstep P s (.renew d term) = none) := by
  constructor
  · intro hr
    constructor <;> simp [dstep, hd, hr]
  · intro he
    have : ¬ s.now < δ.expiry := not_lt.mpr he
    constructor <;> simp [dstep, hd, this]

/-- (helper) An accepted step keeps a revoked decision exactly as it is. -/
theorem dstep_revoked_stays (P : Kernel.Params n) (s s' : DState n) (e : DEvent n) (d : ℕ) (δ : Decision n)
    (hd : s.reg d = some δ) (hδ : δ.revoked = true) (h : dstep P s e = some s') : s'.reg d = some δ := by
  cases e with
  | kernel e =>
    simp only [dstep] at h
    by_cases ha : kernelAdmit e = true
    · rw [ite_eq_left ha] at h; exact absurd h (by simp)
    · rw [ite_eq_right ha] at h
      cases hk : Kernel.step P s.k e with
      | none => rw [hk] at h; exact absurd h (by simp)
      | some k' =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h; exact hd
  | tick =>
    simp only [dstep, Option.some.injEq] at h
    subst h; exact hd
  | issue d' p term =>
    simp only [dstep] at h
    by_cases h0 : s.reg d' = none
    · rw [ite_eq_left h0] at h
      simp only [Option.some.injEq] at h
      subst h
      have hne : d ≠ d' := by
        rintro rfl
        rw [hd] at h0
        simp at h0
      simp only
      rw [Function.update_of_ne hne]
      exact hd
    · rw [ite_eq_right h0] at h; exact absurd h (by simp)
  | renew d' term =>
    cases hd' : s.reg d' with
    | none => simp [dstep, hd'] at h
    | some δ' =>
      simp only [dstep, hd'] at h
      by_cases hv : δ'.revoked = false ∧ s.now < δ'.expiry
      · rw [ite_eq_left hv] at h
        simp only [Option.some.injEq] at h
        subst h
        have hne : d ≠ d' := by
          rintro rfl
          rw [hd] at hd'
          cases hd'
          rw [hδ] at hv
          simp at hv
        simp only
        rw [Function.update_of_ne hne]
        exact hd
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)
  | revoke d' =>
    cases hd' : s.reg d' with
    | none => simp [dstep, hd'] at h
    | some δ' =>
      simp only [dstep, hd', Option.some.injEq] at h
      subst h
      by_cases hdd : d = d'
      · subst hdd
        rw [hd] at hd'
        cases hd'
        simp only [Function.update_self]
        cases δ
        simp_all
      · simp only
        rw [Function.update_of_ne hdd]
        exact hd
  | admit d' x =>
    cases hd' : s.reg d' with
    | none => simp [dstep, hd'] at h
    | some δ' =>
      simp only [dstep, hd'] at h
      by_cases hv : δ'.revoked = false ∧ s.now < δ'.expiry
      · rw [ite_eq_left hv] at h
        cases hk : Kernel.step P s.k (.admit δ'.party x) with
        | none => rw [hk] at h; exact absurd h (by simp)
        | some k' =>
          rw [hk] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h; exact hd
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)

/-- **A revocation is final (item 5).** Along every accepted trace, a revoked decision stays registered as it was,
its term's end included: no later event renews or changes it. With `revoked_or_lapsed_refused`, it admits nothing
for the rest of the trace, and the end of its term is the last moment at which a holder that cannot hear the
registry may still act on it. -/
theorem revoked_final (P : Kernel.Params n) (d : ℕ) (δ : Decision n) (hδ : δ.revoked = true) :
    ∀ (es : List (DEvent n)) (s s' : DState n), s.reg d = some δ → drun P s es = some s' → s'.reg d = some δ := by
  intro es
  induction es with
  | nil => intro s s' hd h; simp only [drun, Option.some.injEq] at h; subst h; exact hd
  | cons e es ih =>
    intro s s' hd h
    simp only [drun] at h
    cases hs : dstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      exact ih s1 s' (dstep_revoked_stays P s s1 e d δ hd hδ hs) h

/-! ### Seeded traces: the kernel's example (`Veil.Kernel.P0`, allowance 100) with decisions -/

/-- The kernel's fresh ledger of `Veil.Kernel.s0`, at time `0`, with no decision and an empty record. -/
def ds0 : DState 3 := ⟨Kernel.s0, 0, fun _ => none, []⟩

/-- An admission that names no decision is refused, after a sound round. -/
theorem seeded_no_decision :
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .kernel (.admit 0 1)]).isNone = true := by
  decide

/-- Under decision `7`, for party `0` with a term of two rounds, an admission of `3` is accepted and recorded; `40`
remains of the allowance. -/
theorem seeded_with_decision :
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .issue 7 0 2, .admit 7 3]).map
      (fun s => (s.k.remaining, s.log.length)) = some (40, 1) := by
  decide

/-- After two ticks, the term of two rounds has ended: the admission is refused. -/
theorem seeded_after_term :
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .issue 7 0 2, .tick, .tick, .admit 7 1]).isNone =
      true := by
  decide

/-- A revoked decision admits nothing, and cannot be renewed. -/
theorem seeded_revoked :
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .issue 7 0 5, .revoke 7, .admit 7 1]).isNone = true ∧
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .issue 7 0 5, .revoke 7, .renew 7 5]).isNone = true := by
  decide

/-- A renewal before the term ends carries the decision past its first end, and the ledger still has `40`: the
renewal allotted nothing. -/
theorem seeded_renewal :
    (drun Kernel.P0 ds0 [.kernel (.newRound 60 4 Kernel.D1), .issue 7 0 2, .tick, .renew 7 5, .tick, .tick,
      .admit 7 1]).map (fun s => (s.k.remaining, s.log.length)) = some (40, 1) := by
  decide

/-! ## Part C. The chip's lapse (item 5) -/

/-- **A chip's own count (item 5).** A decision reaches a chip at real time `t₀` with `T` of its term left, read on the
chip's count `C`. The chip lets a use through at real time `t ≥ t₀` only while `C t < C t₀ + T`. If the count runs at
least at a rate `r > 0` of real time from `t₀`, `C t - C t₀ ≥ r (t - t₀)`, so that its holder cannot set it back, slow it
below `r`, or stop it, every use it lets through comes before `t₀ + T / r`; at `r = 1`, before the term's end, `t₀ + T`. -/
theorem own_count_lapse (C : ℝ → ℝ) (t₀ T r : ℝ) (hr : 0 < r)
    (hrate : ∀ t, t₀ ≤ t → r * (t - t₀) ≤ C t - C t₀) (t : ℝ) (ht : t₀ ≤ t) (huse : C t < C t₀ + T) :
    t < t₀ + T / r := by
  have h1 := hrate t ht
  have h2 : t - t₀ < T / r := by
    rw [lt_div_iff₀ hr, mul_comm]
    linarith
  linarith

/-- **Fresh signed time (item 5; Section 12).** The chip sent a nonce at real time `t₀` and holds a set `A` of answers,
the `j`-th with midpoint `M j` and radius `ρ j ≤ R`, and goes by their latest lower end: `M j - ρ j ≤ L` for every
`j ∈ A`. One answer `h ∈ A` is honest: signed at a real time `σ` after the nonce, `t₀ ≤ σ`, and within its interval,
`σ ≤ M h + ρ h`. The chip's count `c` from `t₀` runs at least at a rate `r` of real time, `0 < r ≤ 1`, and the chip lets
a use through at real time `t ≥ t₀` only while `L + c t < E`, with `E` the end of the term, and `c t < I`, the
interval. Then every use it lets through comes before `E + 2R + c t (1/r - 1)`, and `c t (1/r - 1) ≤ I (1/r - 1)`. -/
theorem signed_time_lapse {ι : Type*} (A : Finset ι) (M ρ : ι → ℝ) (R L t₀ σ E I r : ℝ) (c : ℝ → ℝ)
    (hρ : ∀ j ∈ A, ρ j ≤ R) (hL : ∀ j ∈ A, M j - ρ j ≤ L) (h : ι) (hh : h ∈ A) (hσ0 : t₀ ≤ σ)
    (hσ1 : σ ≤ M h + ρ h) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : ∀ t, t₀ ≤ t → r * (t - t₀) ≤ c t)
    (t : ℝ) (ht : t₀ ≤ t) (huse : L + c t < E ∧ c t < I) :
    t < E + 2 * R + c t * (1 / r - 1) ∧ c t * (1 / r - 1) ≤ I * (1 / r - 1) := by
  obtain ⟨hu1, hu2⟩ := huse
  have hLh := hL h hh
  have hρh := hρ h hh
  have hct := hc t ht
  have hdiv : t - t₀ ≤ c t / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact hct
  have hsplit : c t / r = c t + c t * (1 / r - 1) := by
    rw [mul_sub, mul_one, mul_one_div]
    ring
  have hinv : 1 ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hsplit] at hdiv
    linarith
  · exact mul_le_mul_of_nonneg_right hu2.le (by linarith)

/-- **No smaller bound (item 5).** For every `η > 0` there are a nonce sent at `t₀`, an answer signed at the nonce
with `σ = M + R` (so honest), a count at exactly the rate `r`, and a use the chip lets through later than
`E + 2R + c (1/r - 1) - η`: the bound of `signed_time_lapse` is approached and holds for no smaller margin. -/
theorem signed_time_lapse_sharp (R E I r η : ℝ) (hI : 0 < I) (hr0 : 0 < r) (hη : 0 < η) :
    ∃ t₀ σ M L t : ℝ, t₀ ≤ σ ∧ σ ≤ M + R ∧ L = M - R ∧ t₀ ≤ t ∧
      L + r * (t - t₀) < E ∧ r * (t - t₀) < I ∧ E + 2 * R + r * (t - t₀) * (1 / r - 1) - η < t := by
  have hm : 0 < min η (I / 2) := lt_min hη (by linarith)
  have hm1 := min_le_left η (I / 2)
  have hm2 := min_le_right η (I / 2)
  obtain ⟨δ, hδ0, hδη, hδI⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ δ < I / 2 :=
    ⟨min η (I / 2) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = I / 2 - δ := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / r := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact div_pos hx0 hr0
  have hry : r * y = x := by
    rw [hy, mul_div_assoc', mul_comm, mul_div_assoc, div_self hr0.ne', mul_one]
  have hxy : x * (1 / r) = y := by rw [hy, mul_one_div]
  have hdt : E + 2 * R - I / 2 + y - (E + 2 * R - I / 2) = y := by ring
  refine ⟨E + 2 * R - I / 2, E + 2 * R - I / 2, E + 2 * R - I / 2 - R, E + 2 * R - I / 2 - 2 * R,
    E + 2 * R - I / 2 + y, le_rfl, by linarith, by ring, by linarith, ?_, ?_, ?_⟩
  · rw [hdt, hry]
    linarith
  · rw [hdt, hry]
    linarith
  · rw [hdt, hry, mul_sub, mul_one, hxy]
    linarith

/-- **At a given nonce time (Proposition 12.20, after part 3).** With the count `c` from `t₀` running at least at a rate
`r > 0` of real time, a use at real time `t ≥ t₀` with `c t < I` comes before `t₀ + I/r`; and a use later than
`E + 2R + c t (1/r − 1) − η` needs a nonce sent after `E + 2R − I − η`. -/
theorem signed_time_lapse_at (t₀ E R I r η : ℝ) (c : ℝ → ℝ) (hr0 : 0 < r)
    (hc : ∀ t, t₀ ≤ t → r * (t - t₀) ≤ c t) (t : ℝ) (ht : t₀ ≤ t) (hI : c t < I)
    (hlate : E + 2 * R + c t * (1 / r - 1) - η < t) :
    t < t₀ + I / r ∧ E + 2 * R - I - η < t₀ := by
  have hct := hc t ht
  have h1 : t - t₀ < I / r := by
    rw [lt_div_iff₀ hr0, mul_comm]
    linarith
  have hdiv : t - t₀ ≤ c t / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact hct
  have hsplit : c t / r = c t + c t * (1 / r - 1) := by
    rw [mul_sub, mul_one, mul_one_div]
    ring
  refine ⟨by linarith, ?_⟩
  rw [hsplit] at hdiv
  linarith

/-- **More than `f` answers (item 5; Section 12).** If the chip holds more than `f` answers, the set `A`, and at most
`f` of the servers that sent them are faulty, the set `F`, one answer comes from a server outside `F`. -/
theorem honest_answer {ι : Type*} (A F : Finset ι) (f : ℕ) (hA : f < A.card) (hF : F.card ≤ f) :
    ∃ h ∈ A, h ∉ F := by
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hF hA)
  exact ⟨e, he, hne⟩

/-- **Fresh signed time from independent servers (item 5; Section 12).** The chip sent a nonce at real time `t₀` and
holds more than `f` answers, the set `A`, the `j`-th with midpoint `M j` and radius `ρ j ≤ R`, and goes by their latest
lower end: `M j - ρ j ≤ L` for every `j ∈ A`. At most `f` of them, the set `F`, come from faulty servers; every other
answer was signed at a real time `σ j` after the nonce and within its interval. If the chip's count `c` from `t₀` runs
at least at a rate `r` of real time, `0 < r ≤ 1`, every use the chip lets through at a real time `t ≥ t₀` while
`L + c t < E` and `c t < I` comes before `E + 2R + I (1/r - 1)`; at `r = 1`, before `E + 2R`. -/
theorem signed_time_lapse_servers {ι : Type*} (A F : Finset ι) (f : ℕ) (hA : f < A.card) (hF : F.card ≤ f)
    (M ρ σ : ι → ℝ) (R L t₀ E I r : ℝ) (c : ℝ → ℝ) (hρ : ∀ j ∈ A, ρ j ≤ R) (hL : ∀ j ∈ A, M j - ρ j ≤ L)
    (hhon : ∀ j ∈ A, j ∉ F → t₀ ≤ σ j ∧ σ j ≤ M j + ρ j) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hc : ∀ t, t₀ ≤ t → r * (t - t₀) ≤ c t) (t : ℝ) (ht : t₀ ≤ t) (huse : L + c t < E ∧ c t < I) :
    t < E + 2 * R + I * (1 / r - 1) := by
  obtain ⟨h, hh, hnF⟩ := honest_answer A F f hA hF
  obtain ⟨hσ0, hσ1⟩ := hhon h hh hnF
  obtain ⟨h1, h2⟩ := signed_time_lapse A M ρ R L t₀ (σ h) E I r c hρ hL h hh hσ0 hσ1 hr0 hr1 hc t ht huse
  linarith

end Veil.InBrief
