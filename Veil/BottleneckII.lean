/-
veil: the enforcement point, attacks through the defenses, and the worked installation (Sections 12 and 13, Appendix D).
PROOFS, 5 December 2026.
The definitions and statements are those of statements/BottleneckII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Part 1 is the kernel the paper's Section 12 describes in full: `Veil.KernelLimits`' limit for each party, checked by
the linear-programming form of Top_m, together with `Veil.KernelCases`' holds by case. It keeps items 1 to 4, admits
every plan `Veil.KernelLimits` admits, and accepts every trace `Veil.KernelCases` accepts. Part 2 replays Appendix D's
log, all 78 entries, through `Veil.KernelLimits.step` by computation, and certifies the appendix's numbers. Parts 3 to 5
state the probabilistic parts of Propositions 12.9, 13.6, 13.10 and 13.14 on general laws, and certify the worked numbers
of Sections 12 and 13 that no earlier module states.
-/
import Veil.KernelLimits
import Veil.KernelCases
import Veil.Bottleneck
import Veil.Guarantee
import Veil.Defenses
import Veil.Levers
import Veil.Spillover
import Veil.Effects

open scoped BigOperators

namespace Veil.BottleneckII

open Veil.Kernel (Params)

variable {n : ℕ}

/-! ## Part 1. The kernel with a limit for each party and holds by case -/

/-- The state of the kernel with limits and holds by case: `Veil.KernelLimits.State` with the one-bit hold replaced by
the identifiers of each party's outstanding cases, as in `Veil.KernelCases`. -/
structure CState (n : ℕ) where
  remaining : ℕ
  spent : ℕ
  allot : ℕ
  thr : ℕ
  lim : Fin n → ℕ
  dem : Fin n → ℕ
  exp : Fin n → ℕ
  cases : Fin n → Finset ℕ
  gone : Fin n → Bool

/-- The events: a round opens with an allotment `a`, a threshold `θ`, a limit `e p` and a stated demand `D p` for each
party; a referral and a resolution name a case by its identifier `k`. There is no event that credits the ledger. -/
inductive CEvent (n : ℕ) where
  | newRound (a θ : ℕ) (e D : Fin n → ℕ)
  | admit (p : Fin n) (x : ℕ)
  | refer (p : Fin n) (k : ℕ)
  | resolve (p : Fin n) (k : ℕ)
  | exit (p : Fin n)

/-- One step: `Veil.KernelLimits.step` for rounds and admission, with `Veil.KernelCases.step`'s holds. `none` is a
refusal, and a refused event changes nothing. -/
def cstep (P : Params n) (s : CState n) : CEvent n → Option (CState n)
  | .newRound a θ e D =>
      if a ≤ s.remaining ∧ KernelLimits.lpCost P θ e ≤ a then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, thr := θ, lim := e, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if s.cases p = ∅ ∧ s.gone p = false ∧ s.exp p + x ≤ min (s.dem p) (s.lim p) then
        some { s with exp := Function.update s.exp p (s.exp p + x) }
      else none
  | .refer p k =>
      if k ∈ s.cases p then none
      else some { s with cases := Function.update s.cases p (insert k (s.cases p)) }
  | .resolve p k =>
      if k ∈ s.cases p then some { s with cases := Function.update s.cases p ((s.cases p).erase k) }
      else none
  | .exit p => if s.cases p = ∅ then some { s with gone := Function.update s.gone p true } else none

/-- A trace is accepted when every event in it is; the run stops at the first refusal. -/
def crun (P : Params n) : CState n → List (CEvent n) → Option (CState n)
  | s, [] => some s
  | s, e :: es =>
    match cstep P s e with
    | none => none
    | some s' => crun P s' es

/-- The invariant: every party within its demand and its limit, and the limits' certificate within the allotment. -/
def CInv (P : Params n) (s : CState n) : Prop :=
  (∀ p, s.exp p ≤ min (s.dem p) (s.lim p)) ∧ KernelLimits.lpCost P s.thr s.lim ≤ s.allot

/-- **Item 1 (step).** No step raises what remains of the allowance, and a step moves allowance only into what has been
allotted. -/
theorem cstep_conserves (P : Params n) (s s' : CState n) (e : CEvent n) (h : cstep P s e = some s') :
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  cases e with
  | newRound a θ e D =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; simp only; omega
  | admit p x =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; simp
  | refer p k =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; simp
  | resolve p k =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; simp
  | exit p =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; simp

/-- **Item 1 (the ledger).** Along every accepted trace the allowance is conserved between what remains and what has
been allotted, and what remains never rises. -/
theorem crun_conserves (P : Params n) : ∀ (es : List (CEvent n)) (s s' : CState n), crun P s es = some s' →
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [crun, Option.some.injEq] at h; subst h; exact ⟨rfl, le_rfl⟩
  | cons e es ih =>
    intro s s' h
    simp only [crun] at h
    cases hs : cstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := cstep_conserves P s s1 e hs
      obtain ⟨h3, h4⟩ := ih s1 s' h
      exact ⟨by omega, by omega⟩

/-- **Item 1 (spend).** From a fresh ledger with allowance `L₀`, every accepted trace allots at most `L₀` in all. -/
theorem crun_spent_le (P : Params n) (es : List (CEvent n)) (s s' : CState n) (h0 : s.spent = 0)
    (h : crun P s es = some s') : s'.spent ≤ s.remaining := by
  have := (crun_conserves P es s s' h).1
  omega

/-- **Item 2 (step).** Every accepted step keeps the invariant. -/
theorem cstep_inv (P : Params n) (s s' : CState n) (e : CEvent n) (hI : CInv P s) (h : cstep P s e = some s') :
    CInv P s' := by
  obtain ⟨hexp, hcost⟩ := hI
  cases e with
  | newRound a θ e D =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h
      exact ⟨fun p => Nat.zero_le _, hg.2⟩
  | admit p x =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h
      refine ⟨fun q => ?_, hcost⟩
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; exact hg.2.2
      · simp only [Function.update_of_ne hq]; exact hexp q
  | refer p k =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩
  | resolve p k =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩
  | exit p =>
    simp only [cstep] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩

/-- **Item 2 (trace).** Every accepted trace keeps the invariant. -/
theorem crun_inv (P : Params n) : ∀ (es : List (CEvent n)) (s s' : CState n), CInv P s → crun P s es = some s' →
    CInv P s' := by
  intro es
  induction es with
  | nil => intro s s' hI h; simp only [crun, Option.some.injEq] at h; subst h; exact hI
  | cons e es ih =>
    intro s s' hI h
    simp only [crun] at h
    cases hs : cstep P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 => rw [hs] at h; exact ih s1 s' (cstep_inv P s s1 e hI hs) h

/-- The state read as a state of `Veil.KernelLimits`: a party is held when some case against it is outstanding. -/
def toLimits (s : CState n) : KernelLimits.State n :=
  ⟨s.remaining, s.spent, s.allot, s.thr, s.lim, s.dem, s.exp, fun p => decide (s.cases p ≠ ∅), s.gone⟩

/-- (helper) The invariant is `Veil.KernelLimits.Inv` of the state read through `toLimits`. -/
theorem cinv_iff (P : Params n) (s : CState n) : CInv P s ↔ KernelLimits.Inv P (toLimits s) := by
  exact Iff.rfl

/-- **Item 3 (cover).** In every state the kernel keeps, any set of at most `m` parties carries a certified deliberate
hazard that, added to every party's own, is within the round's allotment. -/
theorem ccover_nat (P : Params n) (s : CState n) (hI : CInv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  exact KernelLimits.cover_nat P (toLimits s) hI A hA

/-- **Item 3 (cover along a trace).** Along every accepted trace from a fresh ledger (threshold `0`, every limit `0`,
nothing admitted), any set of at most `m` parties carries, with every party's own hazard, at most the round's
allotment. -/
theorem crun_cover (P : Params n) (es : List (CEvent n)) (s s' : CState n) (hthr : s.thr = 0) (hlim : ∀ p, s.lim p = 0)
    (hexp : ∀ p, s.exp p = 0) (h : crun P s es = some s') (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s'.exp p + ∑ p, P.u p * s'.exp p ≤ s'.allot := by
  exact ccover_nat P s' (crun_inv P es s s' (KernelLimits.fresh_inv P (toLimits s) hthr hlim hexp) h) A hA

/-- **Item 4 (the hold, by case).** A party with an outstanding case, however many, is admitted no new work and cannot
exit. -/
theorem copen_blocks (P : Params n) (s : CState n) (p : Fin n) (hp : (s.cases p).Nonempty) (x : ℕ) :
    cstep P s (.admit p x) = none ∧ cstep P s (.exit p) = none := by
  have hne : s.cases p ≠ ∅ := hp.ne_empty
  constructor <;> simp [cstep, hne]

/-- **Item 4 (one resolution of several).** Resolving one case leaves every other case against the party outstanding,
and the party is still admitted no new work and cannot exit. -/
theorem cresolve_keeps_others (P : Params n) (s s' : CState n) (p : Fin n) (k k' : ℕ) (hk : k' ≠ k)
    (hk' : k' ∈ s.cases p) (h : cstep P s (.resolve p k) = some s') (x : ℕ) :
    k' ∈ s'.cases p ∧ cstep P s' (.admit p x) = none ∧ cstep P s' (.exit p) = none := by
  simp only [cstep] at h
  split_ifs at h with hg
  cases h
  have hmem : k' ∈ (Function.update s.cases p ((s.cases p).erase k)) p := by
    simp [Finset.mem_erase, hk, hk']
  refine ⟨hmem, ?_⟩
  exact copen_blocks P _ p ⟨k', hmem⟩ x

/-- **Item 4 (identifiers).** A referral under an identifier already outstanding for the party is refused, and so is a
resolution of a case not outstanding. -/
theorem crefer_resolve_refused (P : Params n) (s : CState n) (p : Fin n) (k : ℕ) :
    (k ∈ s.cases p → cstep P s (.refer p k) = none) ∧ (k ∉ s.cases p → cstep P s (.resolve p k) = none) := by
  constructor <;> intro h <;> simp [cstep, h]

/-- **Item 4 (exit).** A party that has exited is admitted no new work. -/
theorem cgone_blocks (P : Params n) (s : CState n) (p : Fin n) (hp : s.gone p = true) (x : ℕ) :
    cstep P s (.admit p x) = none := by
  simp [cstep, hp]

/-- An event of `Veil.KernelLimits` read as an event of this kernel; a referral and a resolution name case `0`. -/
def ofLimits : KernelLimits.Event n → CEvent n
  | .newRound a θ e D => .newRound a θ e D
  | .admit p x => .admit p x
  | .refer p => .refer p 0
  | .resolve p => .resolve p 0
  | .exit p => .exit p

/-- An event that opens a round, admits or exits: no referral and no resolution. -/
def Plain : KernelLimits.Event n → Prop
  | .newRound _ _ _ _ => True
  | .admit _ _ => True
  | .exit _ => True
  | _ => False

/-- (helper) On rounds, admission and exit the two kernels take the same step, read through `toLimits`. -/
theorem cstep_plain (P : Params n) (s : CState n) (e : KernelLimits.Event n) (he : Plain e) :
    (cstep P s (ofLimits e)).map toLimits = KernelLimits.step P (toLimits s) e := by
  cases e with
  | newRound a θ e D =>
    simp only [ofLimits, cstep, KernelLimits.step, toLimits]
    split_ifs <;> simp_all [toLimits]
  | admit p x =>
    simp only [ofLimits, cstep, KernelLimits.step, toLimits]
    split_ifs <;> simp_all [toLimits]
  | exit p =>
    simp only [ofLimits, cstep, KernelLimits.step, toLimits]
    split_ifs <;> simp_all [toLimits]
  | refer p => exact absurd he id
  | resolve p => exact absurd he id

/-- (helper) On a trace of rounds, admissions and exits the two kernels accept the same trace and reach the same
state, read through `toLimits`. -/
theorem crun_plain (P : Params n) : ∀ (es : List (KernelLimits.Event n)) (s : CState n), (∀ e ∈ es, Plain e) →
    (crun P s (es.map ofLimits)).map toLimits = KernelLimits.run P (toLimits s) es := by
  intro es
  induction es with
  | nil => intro s _; rfl
  | cons e es ih =>
    intro s hall
    have hs := cstep_plain P s e (hall e List.mem_cons_self)
    simp only [List.map_cons, crun, KernelLimits.run]
    cases hc : cstep P s (ofLimits e) with
    | none => rw [hc] at hs; simp only [Option.map_none] at hs; rw [← hs]; rfl
    | some s1 =>
      rw [hc] at hs
      simp only [Option.map_some] at hs
      rw [← hs]
      exact ih s1 fun e' he' => hall e' (List.mem_cons_of_mem e he')

/-- **Every plan within the allotment is admitted.** For `m ≤ n`, with no case outstanding and no party gone, an
allotment within what remains, and limits `e ≤ D` whose true certified hazard `c·Top_m(e) + Σ_p u p · e p` is within
the allotment, some threshold opens the round, and admitting each party its whole limit is then accepted. -/
theorem cplan_admitted (P : Params n) (hm : P.m ≤ n) (s : CState n) (a : ℕ) (e D : Fin n → ℕ)
    (hfree : ∀ p, s.cases p = ∅ ∧ s.gone p = false) (he : ∀ p, e p ≤ D p) (ha : a ≤ s.remaining)
    (h : (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ)) :
    ∃ θ s', crun P s (.newRound a θ e D :: (List.finRange n).map fun p => .admit p (e p)) = some s' ∧
      (∀ p, s'.exp p = e p) ∧ s'.remaining = s.remaining - a := by
  have hfree' : ∀ p, (toLimits s).held p = false ∧ (toLimits s).gone p = false := by
    intro p
    refine ⟨?_, (hfree p).2⟩
    simp [toLimits, (hfree p).1]
  obtain ⟨θ, t, ht, hexp, hrem⟩ := KernelLimits.plan_admitted P hm (toLimits s) a e D hfree' he ha h
  have hplain : ∀ x ∈ (KernelLimits.Event.newRound a θ e D :: (List.finRange n).map fun p =>
      KernelLimits.Event.admit p (e p)), Plain x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · trivial
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      trivial
  have hr := crun_plain P _ s hplain
  rw [ht] at hr
  have hmap : ((KernelLimits.Event.newRound a θ e D :: (List.finRange n).map fun p =>
      KernelLimits.Event.admit p (e p)).map ofLimits) =
      (CEvent.newRound a θ e D :: (List.finRange n).map fun p => CEvent.admit p (e p)) := by
    simp [ofLimits, List.map_map, Function.comp_def]
  rw [hmap] at hr
  cases hc : crun P s (CEvent.newRound a θ e D :: (List.finRange n).map fun p => CEvent.admit p (e p)) with
  | none => rw [hc] at hr; simp at hr
  | some s' =>
    rw [hc] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    refine ⟨θ, s', hc, fun p => ?_, ?_⟩
    · have := congrArg (fun x => x.exp p) hr
      simp only [toLimits] at this
      rw [this, hexp p]
    · have := congrArg (fun x => x.remaining) hr
      simp only [toLimits] at this
      rw [this, hrem]
      rfl

/-- `Veil.KernelCases`' parameters read as this kernel's. -/
def ofCasesParams (P : KernelCases.Params n) : Params n := ⟨P.m, P.c, P.u⟩

/-- A state of `Veil.KernelCases` read as a state of this kernel: threshold the cap, each limit `min (D p) θ`. -/
def ofCases (s : KernelCases.State n) : CState n :=
  ⟨s.remaining, s.spent, s.allot, s.cap, fun p => min (s.dem p) s.cap, s.dem, s.exp, s.cases, s.gone⟩

/-- An event of `Veil.KernelCases` read as an event of this kernel: a round at cap `θ` opens with limits
`min (D p) θ`. -/
def ofCasesEvent : KernelCases.Event n → CEvent n
  | .newRound a θ D => .newRound a θ (fun p => min (D p) θ) D
  | .admit p x => .admit p x
  | .refer p k => .refer p k
  | .resolve p k => .resolve p k
  | .exit p => .exit p

/-- (helper) `Veil.KernelCases.capCost` is `Veil.Kernel.capCost` of the same parameters. -/
theorem casesCost_eq (P : KernelCases.Params n) (θ : ℕ) (D : Fin n → ℕ) :
    KernelCases.capCost P θ D = Kernel.capCost (ofCasesParams P) θ D := by
  rfl

/-- **The embedding, one step.** Every step `Veil.KernelCases` accepts is accepted here, read through `ofCases`, and
ends in the state `Veil.KernelCases` ends in. -/
theorem ofCases_step (P : KernelCases.Params n) (s s' : KernelCases.State n) (e : KernelCases.Event n)
    (h : KernelCases.step P s e = some s') :
    cstep (ofCasesParams P) (ofCases s) (ofCasesEvent e) = some (ofCases s') := by
  cases e with
  | newRound a θ D =>
    simp only [KernelCases.step] at h
    split_ifs at h with hg
    · cases h
      simp only [ofCasesEvent, cstep]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hg.1, KernelLimits.common_cap_passes _ θ a D (by rw [← casesCost_eq]; exact hg.2)⟩ hc
  | admit p x =>
    simp only [KernelCases.step] at h
    split_ifs at h with hg
    · cases h
      have hmm : min (s.dem p) (min (s.dem p) s.cap) = min (s.dem p) s.cap := by omega
      simp only [ofCasesEvent, cstep]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hg.1, hg.2.1, show s.exp p + x ≤ min (s.dem p) (min (s.dem p) s.cap) by
          rw [hmm]; exact hg.2.2⟩ hc
  | refer p k =>
    simp only [KernelCases.step] at h
    split_ifs at h with hg
    · cases h
      simp only [ofCasesEvent, cstep, ofCases]
      simp [hg]
  | resolve p k =>
    simp only [KernelCases.step] at h
    split_ifs at h with hg
    · cases h
      simp only [ofCasesEvent, cstep, ofCases]
      simp [hg]
  | exit p =>
    simp only [KernelCases.step] at h
    split_ifs at h with hg
    · cases h
      simp only [ofCasesEvent, cstep, ofCases]
      simp [hg]

/-- **The embedding.** Every trace `Veil.KernelCases` accepts is accepted here, read through `ofCases` and
`ofCasesEvent`, and ends in the state `Veil.KernelCases` ends in: this kernel admits everything the common-cap kernel
with holds by case admits. -/
theorem ofCases_run (P : KernelCases.Params n) : ∀ (es : List (KernelCases.Event n)) (s s' : KernelCases.State n),
    KernelCases.run P s es = some s' → crun (ofCasesParams P) (ofCases s) (es.map ofCasesEvent) = some (ofCases s') := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [KernelCases.run, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro s s' h
    simp only [KernelCases.run] at h
    cases hs : KernelCases.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      simp only [List.map_cons, crun, ofCases_step P s s1 e hs]
      exact ih s1 s' h

/-! ### Seeded: two referrals, one resolution and an exit -/

/-- **`Veil.Kernel` accepts the two-referral trace.** Two referrals against party 1, one resolution and its exit are
accepted by the one-bit kernel `Veil.Kernel`: the first resolution clears the bit. (`Veil.KernelCases.seeded_exit_one_of_two`
refuses the same trace with two case identifiers.) -/
theorem seeded_kernel_exit_one_of_two :
    (Kernel.run Kernel.P0 Kernel.s0 [.newRound 60 4 Kernel.D1, .refer 1, .refer 1, .resolve 1, .exit 1]).isSome =
      true := by
  decide

/-- And new work for the party, after the one resolution, is accepted by `Veil.Kernel` too. -/
theorem seeded_kernel_admit_one_of_two :
    (Kernel.run Kernel.P0 Kernel.s0 [.newRound 60 4 Kernel.D1, .refer 1, .refer 1, .resolve 1, .admit 1 1]).isSome =
      true := by
  decide

/-- A fresh ledger of this kernel with allowance 100. -/
def cs0 : CState 3 := ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩

/-- This kernel refuses the exit after one of two resolutions, and accepts it after both. -/
theorem seeded_cexit_one_of_two :
    (crun Kernel.P0 cs0 [.newRound 60 4 (fun _ => 4) Kernel.D1, .refer 1 7, .refer 1 8, .resolve 1 7, .exit 1]).isNone =
      true ∧
    (crun Kernel.P0 cs0 [.newRound 60 4 (fun _ => 4) Kernel.D1, .refer 1 7, .refer 1 8, .resolve 1 7, .resolve 1 8,
      .exit 1]).isSome = true := by
  decide

/-! ## Part 2. Appendix D: the worked installation, replayed through `Veil.KernelLimits.step` -/

/-- (helper) At threshold `0` the certificate of `Veil.KernelLimits` is `Σ_p (c + u_p) e_p`, whatever `m`: the class
charged at every party. -/
theorem lpCost_zero (P : Params n) (e : Fin n → ℕ) :
    KernelLimits.lpCost P 0 e = ∑ p, (P.c + P.u p) * e p := by
  unfold KernelLimits.lpCost
  simp only [mul_zero, zero_add, Nat.sub_zero, Finset.mul_sum, add_mul, Finset.sum_add_distrib]

/-- **Appendix D's certified inputs in the kernel's units.** With `γ = 1/1000`, `s̄ = 1/100`, `ρ_A = 77/500` and
`k = 2`, `ῑ = 836971/25,000,000`; with exposure counted in calls (`10⁴` to a unit) and hazard in `10⁻¹⁵`,
`c = γῑ` is `3,347,884` per call, the records `10⁻⁷` and `10⁻⁵` per unit are `10,000` and `1,000,000` per call, the
allowance `L₀ = 1/100 − 1/1000` is `9 × 10¹²` and the allotment `9/100,000` is `9 × 10¹⁰`; the allowance lasts `100`
rounds at that allotment. -/
theorem appB_inputs :
    (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℚ) ^ 2 = 836971 / 25000000) ∧
    ((1 / 1000) * (836971 / 25000000 : ℚ) / 10000 * 10 ^ 15 = 3347884) ∧
    ((1 / 10 ^ 7 : ℚ) / 10000 * 10 ^ 15 = 10000) ∧ ((1 / 10 ^ 5 : ℚ) / 10000 * 10 ^ 15 = 1000000) ∧
    ((1 / 100 - (1 / 2000 + 1 / 2000) : ℚ) = 9 / 1000) ∧ ((9 / 1000 : ℚ) * 10 ^ 15 = 9000000000000) ∧
    ((9 / 100000 : ℚ) * 10 ^ 15 = 90000000000) ∧ ((9 / 1000 : ℚ) / (9 / 100000) = 100) := by
  norm_num

/-- **Appendix D's confidence allowances.** Half of `δ_stat = 1/2000` to the bottleneck's certificates,
`δ_stat/(2r(r+1))` to the `r`-th registered: `1/8,000` for the bound on `π₁`, `1/24,000` for `s̄` and `1/48,000` for
`f_A`, with `1/16,000` kept for certificates registered later (the next would be charged `1/80,000`); half to the
parties, `δ_stat/(2p(p+1))` to the `p`-th to enter, `1/8,000` for the first down to `1/288,000` for the eighth, with
`1/36,000` kept. The eleven registrations charge `59/144,000`. -/
theorem appB_shares :
    ((1 / 2000 : ℚ) / (2 * 1 * 2) = 1 / 8000) ∧ ((1 / 2000 : ℚ) / (2 * 2 * 3) = 1 / 24000) ∧
    ((1 / 2000 : ℚ) / (2 * 3 * 4) = 1 / 48000) ∧ ((1 / 2000 : ℚ) / (2 * 4 * 5) = 1 / 80000) ∧
    ((1 / 2000 : ℚ) / (2 * 8 * 9) = 1 / 288000) ∧
    ((1 / 2000 : ℚ) / 2 - ∑ r ∈ Finset.range 3, (1 / 2000 : ℚ) / (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2)) = 1 / 16000) ∧
    ((1 / 2000 : ℚ) / 2 - ∑ p ∈ Finset.range 8, (1 / 2000 : ℚ) / (2 * ((p : ℚ) + 1) * ((p : ℚ) + 2)) = 1 / 36000) ∧
    (∑ r ∈ Finset.range 3, (1 / 2000 : ℚ) / (2 * ((r : ℚ) + 1) * ((r : ℚ) + 2)) +
      ∑ p ∈ Finset.range 8, (1 / 2000 : ℚ) / (2 * ((p : ℚ) + 1) * ((p : ℚ) + 2)) = 59 / 144000) ∧
    ((1 / 2000 : ℚ) - 59 / 144000 = 1 / 16000 + 1 / 36000) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- **Appendix D's quorum (Proposition 12.6 at `N = 7`, `Q = 5`).** Any two quorums of five among seven seats share at
least `2Q − N = 3` seats; blocking every entry takes `N − Q + 1 = 3` seats; the harmful level is `3`; and some quorum
has harmful level at least `f + 1` for `f = 2`, as `7 ≥ 3·2 + 1`. -/
theorem appB_quorum :
    (∀ A B : Finset ℕ, A ⊆ Finset.range 7 → B ⊆ Finset.range 7 → 5 ≤ A.card → 5 ≤ B.card → 3 ≤ (A ∩ B).card) ∧
    (∀ C : Finset ℕ, C ⊆ Finset.range 7 → ((Finset.range 7 \ C).card < 5 ↔ 3 ≤ C.card)) ∧
    harmfulLevel 7 5 = 3 ∧ (∃ Q ≤ 7, 2 + 1 ≤ harmfulLevel 7 Q) := by
  refine ⟨fun A B hA hB hAc hBc => ?_, fun C hC => ?_, by decide, (quorum_exists_iff 7 2).mpr (by norm_num)⟩
  · have hU : (A ∪ B).card ≤ 7 := by
      have := Finset.card_le_card (Finset.union_subset hA hB)
      simpa using this
    have := Finset.card_union_add_card_inter A B
    omega
  · rw [quorum_block_iff 7 5 C hC]
    omega

/-- **A partition of the seven seats into four and three leaves no quorum of five on either side.** -/
theorem appB_partition (A : Finset ℕ) (hA : A ⊆ Finset.range 7) (h4 : A.card = 4) :
    ∀ B : Finset ℕ, (B ⊆ A ∨ B ⊆ Finset.range 7 \ A) → B.card < 5 := by
  intro B hB
  have hc : (Finset.range 7 \ A).card = 3 := by
    rw [Finset.card_sdiff_of_subset hA, Finset.card_range, h4]
  rcases hB with hB | hB
  · have := Finset.card_le_card hB; omega
  · have := Finset.card_le_card hB; omega

/-- Appendix D's parameters: eight tenants, `m = n = 8`, `c = 3,347,884` per call, records `10,000` per call for T1 to
T6 and `1,000,000` for T7 and the newcomer T8. -/
def PB : Params 8 := ⟨8, 3347884, ![10000, 10000, 10000, 10000, 10000, 10000, 1000000, 1000000]⟩

/-- The installation's fresh ledger: allowance `9 × 10¹²`, nothing allotted, no party held or gone. -/
def sB : KernelLimits.State 8 :=
  ⟨9000000000000, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

/-- The limits of rounds 0 and 1 (the cap `3,333`, T2 at its demand). -/
def limA : Fin 8 → ℕ := ![3333, 1500, 3333, 3333, 3333, 3333, 3333, 3333]

/-- The limits of rounds 2 to 4 (the cap `3,900`, T2 and T6 at their demands, T3 at `0`). -/
def limB : Fin 8 → ℕ := ![3900, 1500, 0, 3900, 3900, 3500, 3900, 3900]

/-- The stated demands of rounds 0 and 1. -/
def demA : Fin 8 → ℕ := ![5000, 1500, 6000, 4000, 8000, 3500, 5000, 9000]

/-- The stated demands as entered in rounds 2 to 4: T3's is entered as `0`. -/
def demB : Fin 8 → ℕ := ![5000, 1500, 0, 4000, 8000, 3500, 5000, 9000]

/-- An entry of the registry: a certificate's registration with its share of `δ_stat`, a kernel event, the forfeit of
a deposit, a refusal by the desk, a certificate's failure, a trial's charge `num/den` of the party's `ε_W`, a panel's
finding (step 1, a reversible restriction), its confirmation by a second method (step 2), or the archiving of a
removed party's state. The last four are records of a case and no kernel event. -/
inductive AppBEntry where
  | register (num den : ℕ)
  | kernel (e : KernelLimits.Event 8)
  | forfeit (p : Fin 8)
  | deskRefusal (p : Fin 8)
  | certFailed
  | trialCharge (p : Fin 8) (num den : ℕ)
  | panelFinding (p : Fin 8)
  | confirm (p : Fin 8)
  | archive (p : Fin 8)

/-- **Appendix D's log**, entry by entry as `examples/worked_installation.py` writes it (counted from `0`). -/
def appBLog : List AppBEntry := [
  .register 1 8000,
  .register 1 24000,
  .register 1 48000,
  .register 1 8000,
  .register 1 24000,
  .register 1 48000,
  .register 1 80000,
  .register 1 120000,
  .register 1 168000,
  .register 1 224000,
  .register 1 288000,
  .kernel (.newRound 90000000000 0 limA demA),
  .kernel (.admit 0 1666),
  .kernel (.admit 0 1667),
  .kernel (.admit 1 750),
  .kernel (.admit 1 750),
  .kernel (.admit 2 1666),
  .kernel (.admit 2 1667),
  .kernel (.admit 3 1666),
  .kernel (.admit 3 1667),
  .kernel (.admit 4 1666),
  .kernel (.admit 4 1667),
  .kernel (.admit 5 1666),
  .kernel (.admit 5 1667),
  .kernel (.admit 6 1666),
  .kernel (.admit 6 1667),
  .kernel (.admit 7 1666),
  .kernel (.admit 7 1667),
  .kernel (.newRound 90000000000 0 limA demA),
  .kernel (.admit 0 1666),
  .kernel (.admit 1 750),
  .kernel (.admit 2 1666),
  .kernel (.admit 3 1666),
  .kernel (.admit 4 1666),
  .kernel (.admit 5 1666),
  .kernel (.admit 6 1666),
  .kernel (.admit 7 1666),
  .kernel (.refer 2),
  .kernel (.admit 0 1667),
  .kernel (.admit 1 750),
  .kernel (.admit 3 1667),
  .kernel (.admit 4 1667),
  .kernel (.admit 5 1667),
  .kernel (.admit 6 1667),
  .kernel (.admit 7 1667),
  .kernel (.newRound 90000000000 0 limB demB),
  .kernel (.admit 0 3900),
  .kernel (.admit 1 1500),
  .kernel (.admit 3 3900),
  .kernel (.admit 4 3900),
  .kernel (.admit 5 3500),
  .kernel (.admit 6 3900),
  .kernel (.admit 7 3900),
  .trialCharge 2 1 200,
  .panelFinding 2,
  .confirm 2,
  .kernel (.resolve 2),
  .kernel (.exit 2),
  .forfeit 2,
  .archive 2,
  .kernel (.newRound 90000000000 0 limB demB),
  .kernel (.admit 0 3900),
  .kernel (.admit 1 1500),
  .kernel (.admit 3 3900),
  .kernel (.admit 4 3900),
  .kernel (.admit 5 3500),
  .kernel (.admit 6 3900),
  .kernel (.admit 7 3900),
  .deskRefusal 5,
  .kernel (.newRound 90000000000 0 limB demB),
  .kernel (.admit 0 3900),
  .kernel (.admit 1 1500),
  .kernel (.admit 3 3900),
  .kernel (.admit 4 3900),
  .kernel (.admit 5 3500),
  .kernel (.admit 6 3900),
  .kernel (.admit 7 3900),
  .certFailed]

/-- **The log's registrations are D.2's shares.** The shares of `δ_stat` the eleven `register` entries of `appBLog`
charge are `1/8,000`, `1/24,000`, `1/48,000` for the bottleneck's certificates and `1/8,000` to `1/288,000` for the
parties, and they sum to `59/144,000` (`appB_shares`). -/
theorem appB_log_shares :
    appBLog.filterMap (fun | .register num den => some (num, den) | _ => none) =
      [(1, 8000), (1, 24000), (1, 48000), (1, 8000), (1, 24000), (1, 48000), (1, 80000), (1, 120000), (1, 168000),
        (1, 224000), (1, 288000)] ∧
    (appBLog.filterMap (fun | .register num den => some ((num : ℚ) / den) | _ => none)).sum = 59 / 144000 := by
  refine ⟨by decide, ?_⟩
  simp only [appBLog, List.filterMap_cons, List.filterMap_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- The kernel events of a list of entries, in order. -/
def kernelEvents (l : List AppBEntry) : List (KernelLimits.Event 8) :=
  l.filterMap fun
    | .kernel e => some e
    | _ => none

/-- The state the kernel reaches on the first `k` entries of the log, from the fresh ledger. -/
def appBState (k : ℕ) : Option (KernelLimits.State 8) :=
  KernelLimits.run PB sB (kernelEvents (appBLog.take k))

/-- What Table D.2 reports of a state: remaining, allotted in all, the round's allotment, each tenant's admitted calls,
and the round's certified hazard `C(e) = c·Σ_p e_p + Σ_p u_p e_p`. -/
def summ (s : KernelLimits.State 8) : ℕ × ℕ × ℕ × List ℕ × ℕ :=
  (s.remaining, s.spent, s.allot, List.ofFn s.exp, PB.c * ∑ p, s.exp p + ∑ p, PB.u p * s.exp p)

/-- A round-opening entry's allotment, threshold, limits and demands. -/
def roundOf : AppBEntry → Option (ℕ × ℕ × List ℕ × List ℕ)
  | .kernel (.newRound a θ e D) => some (a, θ, List.ofFn e, List.ofFn D)
  | _ => none

/-- **The log has 78 entries; entry 45 opens round 2 and entry 69 round 4**, each with allotment `9 × 10¹⁰`, threshold
`0`, the limits `(3900, 1500, 0, 3900, 3900, 3500, 3900, 3900)` and the demands
`(5000, 1500, 0, 4000, 8000, 3500, 5000, 9000)`. -/
theorem appB_entries :
    appBLog.length = 78 ∧
    (appBLog[45]?).bind roundOf = some (90000000000, 0, [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900],
      [5000, 1500, 0, 4000, 8000, 3500, 5000, 9000]) ∧
    (appBLog[69]?).bind roundOf = some (90000000000, 0, [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900],
      [5000, 1500, 0, 4000, 8000, 3500, 5000, 9000]) := by
  decide

/-- **Table D.2, replayed.** The kernel `Veil.KernelLimits.step` accepts every kernel event of the log, and at the end
of rounds 0 to 4 (after entries 27, 44, 59, 68 and 76) its state has the remaining allowance
`891/100,000`, `441/50,000`, `873/100,000`, `27/3,125` and `171/20,000` of `10¹⁵` (`8.91`, `8.82`, `8.73`, `8.64`,
`8.55 × 10¹²`), the admitted calls of each tenant and the certified hazards `89,978,957,604`, `84,381,364,976` and
`89,990,158,000` (rounds 2 to 4). At the end of the log (round 5 opens no round) nothing more is allotted. -/
theorem appB_replay :
    (appBState 28).map summ = some (8910000000000, 90000000000, 90000000000,
      [3333, 1500, 3333, 3333, 3333, 3333, 3333, 3333], 89978957604) ∧
    (appBState 45).map summ = some (8820000000000, 180000000000, 90000000000,
      [3333, 1500, 1666, 3333, 3333, 3333, 3333, 3333], 84381364976) ∧
    (appBState 60).map summ = some (8730000000000, 270000000000, 90000000000,
      [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900], 89990158000) ∧
    (appBState 69).map summ = some (8640000000000, 360000000000, 90000000000,
      [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900], 89990158000) ∧
    (appBState 77).map summ = some (8550000000000, 450000000000, 90000000000,
      [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900], 89990158000) ∧
    (appBState 78).map summ = some (8550000000000, 450000000000, 90000000000,
      [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900], 89990158000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Table D.2's admitted totals and ledger fractions.** The rounds admit `24,831`, `23,164` and `24,500` calls; each
certified hazard is within the allotment `9 × 10¹⁰`; and the remaining allowances are the fractions the table prints. -/
theorem appB_table :
    [3333, 1500, 3333, 3333, 3333, 3333, 3333, 3333].sum = 24831 ∧
    [3333, 1500, 1666, 3333, 3333, 3333, 3333, 3333].sum = 23164 ∧
    [3900, 1500, 0, 3900, 3900, 3500, 3900, 3900].sum = 24500 ∧
    89978957604 ≤ 90000000000 ∧ 84381364976 ≤ 90000000000 ∧ 89990158000 ≤ 90000000000 ∧
    ((8910000000000 : ℚ) / 10 ^ 15 = 891 / 100000) ∧ ((8820000000000 : ℚ) / 10 ^ 15 = 441 / 50000) ∧
    ((8730000000000 : ℚ) / 10 ^ 15 = 873 / 100000) ∧ ((8640000000000 : ℚ) / 10 ^ 15 = 27 / 3125) ∧
    ((8550000000000 : ℚ) / 10 ^ 15 = 171 / 20000) := by
  norm_num

/-- **The certified load.** Every round's admitted calls, and every round's limits, sum to at most `25,000`, the load
the plants were graded at; the limits of rounds 2 to 4 sum to `24,500`. -/
theorem appB_load : (∑ p, limA p ≤ 25000) ∧ ∑ p, limB p = 24500 := by
  decide

/-- **The caps of Table D.2 are Proposition 10.1's, in whole calls.** With `K(D, θ) = Σ_p (c + u_p) min(D_p, θ)`, the
largest whole `θ` within the allotment is `3,333` for the demands of rounds 0 and 1 and `3,900` for those of rounds 2 to
4 (T3's entered as `0`), and each round's limits are `min(D_p, θ*)`. -/
theorem appB_caps :
    (∑ p, (PB.c + PB.u p) * min (demA p) 3333 ≤ 90000000000) ∧
    (90000000000 < ∑ p, (PB.c + PB.u p) * min (demA p) 3334) ∧
    (∑ p, (PB.c + PB.u p) * min (demB p) 3900 ≤ 90000000000) ∧
    (90000000000 < ∑ p, (PB.c + PB.u p) * min (demB p) 3901) ∧
    (limA = fun p => min (demA p) 3333) ∧ (limB = fun p => min (demB p) 3900) := by
  decide

/-- **The caps in the reals.** The common level at which the round's cost meets the allotment, with T2 (and in rounds
2 to 4, T6) served in full below it, is `84,963,174,000/25,485,188 ≈ 3,333.83` calls in rounds 0 and 1 and
`73,210,580,000/18,769,420 ≈ 3,900.52` in rounds 2 to 4; and `3,333` calls are `0.3333` units. -/
theorem appB_caps_real :
    ((90000000000 - 3357884 * 1500 : ℚ) / (5 * 3357884 + 2 * 4347884) = 84963174000 / 25485188) ∧
    (333382 / 100 ≤ (84963174000 / 25485188 : ℚ) ∧ (84963174000 / 25485188 : ℚ) < 333384 / 100) ∧
    ((90000000000 - 3357884 * (1500 + 3500) : ℚ) / (3 * 3357884 + 2 * 4347884) = 73210580000 / 18769420) ∧
    (390051 / 100 ≤ (73210580000 / 18769420 : ℚ) ∧ (73210580000 / 18769420 : ℚ) < 390053 / 100) ∧
    ((3333 : ℚ) / 10000 = 0.3333) := by
  norm_num

/-- **The refusals of rounds 1 and 3.** After T3's referral (entry 37), the kernel refuses T3's request for `100` more
calls and its exit (`Veil.KernelLimits.held_blocks`); in round 3, after T3's exit, it refuses a stale lease of `500`
calls for T3 (`gone_blocks`). -/
theorem appB_refusals :
    (appBState 38).map (fun s => ((KernelLimits.step PB s (.admit 2 100)).isNone,
      (KernelLimits.step PB s (.exit 2)).isNone)) = some (true, true) ∧
    (appBState 61).map (fun s => ((KernelLimits.step PB s (.admit 2 500)).isNone, s.gone 2)) = some (true, true) := by
  decide

/-- Round 3's limits raised by one call each (T3's left at `0`): the seeded fault 3. -/
def limB1 : Fin 8 → ℕ := ![3901, 1501, 0, 3901, 3901, 3501, 3901, 3901]

/-- **The seeded faults that are events are refused by the kernel.** Fault 2: the log with an admission of `100` calls
to the held T3 inserted after the referral is refused. Fault 3: round 3 opened with every nonzero limit raised by one
call costs `90,015,643,188 > 9 × 10¹⁰` and is refused. Fault 1: the replay's remaining allowance after the opening of
round 4 (entry 69) is `8.55 × 10¹²`, not the `8.91 × 10¹²` a ledger refilled at the restart would log. -/
theorem appB_faults :
    (KernelLimits.run PB sB (kernelEvents (appBLog.take 38) ++ [.admit 2 100])).isNone = true ∧
    KernelLimits.lpCost PB 0 limB1 = 90015643188 ∧
    (appBState 60).map (fun s => (KernelLimits.step PB s (.newRound 90000000000 0 limB1 demB)).isNone) = some true ∧
    (appBState 70).map (·.remaining) = some 8550000000000 := by
  decide

/-- **The restart of round 4.** S1, replaying the signed log through its kernel up to the lease for T7 (entries 0 to
74), reaches `8.55 × 10¹²` remaining, the quorum's; S2, restarted from the configuration, holds `9 × 10¹²`. -/
theorem appB_restart :
    (appBState 75).map (·.remaining) = some 8550000000000 ∧ sB.remaining = 9000000000000 := by
  decide

/-- A case record of the log: kind (`0` a trial's charge, `1` a panel's finding, `2` a confirmation, `3` an archive),
party, and the charge as numerator and denominator (`0, 0` where none). -/
def caseRecord : AppBEntry → Option (ℕ × ℕ × ℕ × ℕ)
  | .trialCharge p n d => some (0, p, n, d)
  | .panelFinding p => some (1, p, 0, 0)
  | .confirm p => some (2, p, 0, 0)
  | .archive p => some (3, p, 0, 0)
  | _ => none

/-- Whether every forfeit of a list stands on a confirmation for the same party earlier in it, given the parties `c`
already confirmed. -/
def forfeitsConfirmed (c : List (Fin 8)) : List AppBEntry → Bool
  | [] => true
  | .confirm p :: l => forfeitsConfirmed (p :: c) l
  | .forfeit p :: l => decide (p ∈ c) && forfeitsConfirmed c l
  | _ :: l => forfeitsConfirmed c l

/-- **T3's case in the log, and the seeded fault 7.** The log's case records are, in order, entries 53 (T3's trial
charged `1/200 = ε_W/(1·2)` of its `ε_W = 1/100`), 54 (the panel's finding, step 1), 55 (the confirmation, step 2) and
59 (T3's state archived). Every forfeit of the log stands on an earlier confirmation for the same party; the log with
entry 55 removed (fault 7, a forfeit without confirmation) does not. -/
theorem appB_case :
    appBLog.filterMap caseRecord = [(0, 2, 1, 200), (1, 2, 0, 0), (2, 2, 0, 0), (3, 2, 0, 0)] ∧
    (appBLog[53]?).bind caseRecord = some (0, 2, 1, 200) ∧ (appBLog[54]?).bind caseRecord = some (1, 2, 0, 0) ∧
    (appBLog[55]?).bind caseRecord = some (2, 2, 0, 0) ∧ (appBLog[59]?).bind caseRecord = some (3, 2, 0, 0) ∧
    ((1 / 100 : ℚ) / (1 * 2) = 1 / 200) ∧
    forfeitsConfirmed [] appBLog = true ∧ forfeitsConfirmed [] (appBLog.eraseIdx 55) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, by decide, by decide⟩

/-- **Round 3's request outside the qualified strata.** One call in an unsupported stratum (`u_z = 1`) with weight
`w` there is debited `(1 − w)(c + u_6) + w`, with `c + u_6 = 3,357,884 × 10⁻¹⁵`. At `w = 1` it is `1`, more than all of
`L_3 = 873/100,000` and the allotments of `11,111` rounds; at `w = 1/1000` the allotments of `11.1` rounds; and it fits
a round's allotment `9/100,000` exactly when `w ≤ w*`, with `w* = (a − c₆)/(1 − c₆)` between `8.995 × 10⁻⁵` and
`9.0 × 10⁻⁵`. -/
theorem appB_stratum :
    let c6 : ℝ := 3357884 / 10 ^ 15
    let a : ℝ := 9 / 100000
    let debit : ℝ → ℝ := fun w => (1 - w) * c6 + w
    debit 1 = 1 ∧ 873 / 100000 < debit 1 ∧ 11111 ≤ debit 1 / a ∧ debit 1 / a < 11112 ∧
    111 / 10 ≤ debit (1 / 1000) / a ∧ debit (1 / 1000) / a < 112 / 10 ∧
    (∀ w, debit w ≤ a ↔ w ≤ (a - c6) / (1 - c6)) ∧
    8995 / 10 ^ 8 ≤ (a - c6) / (1 - c6) ∧ (a - c6) / (1 - c6) < 9 / 100000 := by
  intro c6 a debit
  have hc : 0 < 1 - c6 := by norm_num [c6]
  refine ⟨by norm_num [debit], by norm_num [debit], by norm_num [debit, a], by norm_num [debit, a],
    by norm_num [debit, a, c6], by norm_num [debit, a, c6], fun w => ?_, by norm_num [a, c6], by norm_num [a, c6]⟩
  simp only [debit]
  rw [le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- **The bound of Appendix D.** The five allotments sum to `9/20,000`, within `L₀ = 9/1000`, and
`δ + Σ_{t ≤ 4} a_t = 1/1000 + 9/20,000 = 29/20,000 = 0.00145`; for all time `δ + L₀ = 1/100 = ε`. -/
theorem appB_bound :
    5 * (9 / 100000 : ℚ) = 9 / 20000 ∧ (9 / 20000 : ℚ) ≤ 9 / 1000 ∧ (1 / 1000 + 9 / 20000 : ℚ) = 29 / 20000 ∧
    (29 / 20000 : ℚ) = 0.00145 ∧ (1 / 1000 + 9 / 1000 : ℚ) = 1 / 100 := by
  norm_num

/-- Each round harms with chance `9/100,000`, whatever came before: a rule that restarts the allotment at each round
covers every round. -/
noncomputable def coinB : Process Bool where
  law := fun _ x => if x then 9 / 100000 else 99991 / 100000
  nonneg := by intro h x; cases x <;> norm_num
  total := by intro h; norm_num [Fintype.sum_bool]

/-- A round harms when its outcome is `true`. -/
def harmB : List Bool → Bool → Bool := fun _ x => x

/-- (helper) Natural-number form of the restart figures: `1 − (1 − 9/10⁵)^T` against its printed digits. -/
theorem restart_digits_nat :
    855 * 100000 ^ 1000 ≤ 10000 * (100000 ^ 1000 - 99991 ^ 1000) ∧
    10000 * (100000 ^ 1000 - 99991 ^ 1000) < 865 * 100000 ^ 1000 ∧
    585 * 100000 ^ 10000 ≤ 1000 * (100000 ^ 10000 - 99991 ^ 10000) ∧
    1000 * (100000 ^ 10000 - 99991 ^ 10000) < 595 * 100000 ^ 10000 := by
  decide +kernel

/-- (helper) Bounds on a ratio of natural numbers from bounds on cross products, read in the reals. -/
theorem ratio_bounds (A B lo hi k : ℕ) (hB : 0 < B) (hk : 0 < k) (h1 : lo * B ≤ k * A) (h2 : k * A < hi * B) :
    (lo : ℝ) / k ≤ (A : ℝ) / B ∧ (A : ℝ) / B < (hi : ℝ) / k := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have c1 : (lo : ℝ) * B ≤ k * A := by exact_mod_cast h1
  have c2 : (k : ℝ) * A < hi * B := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ hk' hB']; linarith
  · rw [div_lt_div_iff₀ hB' hk']; linarith

set_option exponentiation.threshold 20000 in
/-- **Restarting the allowance at each round (Appendix D, round 4).** Under a rule that restarts the allotment
`a = 9/100,000` at each round, every round is covered (`harmNext ≤ a` at every history), and yet the chance of a
severe harm within `T` rounds is exactly `1 − (1 − a)^T`: `0.086` over `1,000` rounds and `0.59` over `10,000`
(to the printed digits). The ledger at that allotment admits `100` rounds in all: after `100` rounds nothing remains of
`L₀ = 9/1000`, and the next allotment would overspend. -/
theorem restart_appB :
    (∀ h, harmNext coinB harmB h ≤ 9 / 100000) ∧
    (∀ T, harmWithin coinB harmB T [] = 1 - (1 - 9 / 100000) ^ T) ∧
    (0.0855 ≤ harmWithin coinB harmB 1000 [] ∧ harmWithin coinB harmB 1000 [] < 0.0865) ∧
    (0.585 ≤ harmWithin coinB harmB 10000 [] ∧ harmWithin coinB harmB 10000 [] < 0.595) ∧
    (∀ h : List Bool, remaining (9 / 1000) (fun _ => 9 / 100000) h = 9 / 1000 - h.length * (9 / 100000)) ∧
    (∀ h : List Bool, h.length = 100 → remaining (9 / 1000) (fun _ => 9 / 100000) h = 0) := by
  have hnext : ∀ h, harmNext coinB harmB h = 9 / 100000 := by
    intro h; norm_num [harmNext, Fintype.sum_bool, coinB, harmB]
  have hT : ∀ T, harmWithin coinB harmB T [] = 1 - (1 - 9 / 100000) ^ T :=
    fun T => Guarantee.harmWithin_const coinB harmB (9 / 100000) (fun h _ => hnext h) T [] trivial
  have hrem : ∀ h : List Bool, remaining (9 / 1000) (fun _ => 9 / 100000) h = 9 / 1000 - h.length * (9 / 100000) := by
    intro h
    induction h with
    | nil => simp [remaining]
    | cons x h ih => simp only [remaining, ih, List.length_cons]; push_cast; ring
  obtain ⟨d1, d2, d3, d4⟩ := restart_digits_nat
  have key : ∀ T : ℕ, (1 - (1 - 9 / 100000 : ℝ) ^ T) = ((100000 ^ T - 99991 ^ T : ℕ) : ℝ) / ((100000 ^ T : ℕ) : ℝ) := by
    intro T
    have hle : 99991 ^ T ≤ 100000 ^ T := Nat.pow_le_pow_left (by norm_num) T
    rw [Nat.cast_sub hle]
    push_cast
    have hp : (0 : ℝ) < 100000 ^ T := by positivity
    field_simp
    rw [div_pow]
    field_simp
    norm_num
  have b1 := ratio_bounds (100000 ^ 1000 - 99991 ^ 1000) (100000 ^ 1000) 855 865 10000 (pow_pos (by norm_num) 1000) (by norm_num) d1 d2
  have b2 := ratio_bounds (100000 ^ 10000 - 99991 ^ 10000) (100000 ^ 10000) 585 595 1000 (pow_pos (by norm_num) 10000) (by norm_num) d3 d4
  have e1 : ((855 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 0.0855 := by norm_num
  have e2 : ((865 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 0.0865 := by norm_num
  have e3 : ((585 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = 0.585 := by norm_num
  have e4 : ((595 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = 0.595 := by norm_num
  refine ⟨fun h => (hnext h).le, hT, ?_, ?_, hrem, fun h hl => by rw [hrem, hl]; norm_num⟩
  · rw [hT, key, ← e1, ← e2]
    exact b1
  · rw [hT, key, ← e3, ← e4]
    exact b2

/-! ## Part 3. The probabilistic parts of Propositions 12.9, 13.6, 13.10 and 13.14, on general laws -/

open MeasureTheory

/-- **Proposition 12.9, part 1, as a statement about events.** On any probability space, let `Adv` be the event that the
drawn seat is the adversary's, with chance at most `q̄`, and `Take` the event that the seat takes the adversary's offer,
where an honest seat takes it with chance at most `b ≤ 1` given that it is honest (independence of the draw gives
exactly this). Then the drawn seat acts as the adversary's, the event `Adv ∪ Take`, with chance at most
`q̄' = q̄ + (1 − q̄) b`. -/
theorem offers_turn_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Adv Take : Set Ω) (hA : MeasurableSet Adv) (hT : MeasurableSet Take) (q b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hq : μ.real Adv ≤ q) (htake : μ.real (Advᶜ ∩ Take) ≤ μ.real Advᶜ * b) :
    μ.real (Adv ∪ Take) ≤ q + (1 - q) * b := by
  have hsplit : Adv ∪ Take = Adv ∪ (Advᶜ ∩ Take) := by
    ext x; by_cases hx : x ∈ Adv <;> simp [hx]
  have hdisj : Disjoint Adv (Advᶜ ∩ Take) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx'.1 hx
  have hU : μ.real (Adv ∪ Take) = μ.real Adv + μ.real (Advᶜ ∩ Take) := by
    rw [hsplit, measureReal_union hdisj (hA.compl.inter hT)]
  have hc : μ.real Advᶜ = 1 - μ.real Adv := by
    rw [measureReal_compl hA, probReal_univ]
  rw [hU]
  rw [hc] at htake
  have h0 : 0 ≤ μ.real Adv := measureReal_nonneg
  have h1 : μ.real Adv ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ Adv); rwa [probReal_univ] at this
  have := Levers.offers_turn_le (μ.real Adv) q b b h0 h1 hq hb0 le_rfl hb1
  linarith

/-- **Proposition 12.9, part 2.** An adversary that can pay at most `β`, at a price of at least `P > 0` a seat, turns
at most `⌊β/P⌋` seats; and Proposition 7.3's share `q̄_k = A/(n − k + 1)` with the turned seats added is at most the
share with `A + ⌊β/P⌋` adversarial seats. -/
theorem offers_capital_floor (t A N : ℕ) (P β : ℝ) (hP : 0 < P) (h : (t : ℝ) * P ≤ β) :
    t ≤ ⌊β / P⌋₊ ∧ ((A + t : ℕ) : ℝ) / N ≤ ((A + ⌊β / P⌋₊ : ℕ) : ℝ) / N := by
  have ht : t ≤ ⌊β / P⌋₊ := Nat.le_floor (Levers.offers_capital t P β hP h)
  refine ⟨ht, ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.add_le_add_left ht A

/-- **Proposition 13.6, part 2, for every law.** For a pass chance `θ` with values in `[0, 1]`, under any finite
measure, the steps `E[θ^k] − E[θ^(k+1)] = E[θ^k(1 − θ)]` are never negative and never rise with `k`. -/
theorem moment_steps_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (θ : Ω → ℝ)
    (hθm : Measurable θ) (hθ : ∀ ω, 0 ≤ θ ω ∧ θ ω ≤ 1) (k : ℕ) :
    0 ≤ (∫ ω, θ ω ^ (k + 1) ∂μ) - ∫ ω, θ ω ^ (k + 2) ∂μ ∧
    (∫ ω, θ ω ^ (k + 1) ∂μ) - ∫ ω, θ ω ^ (k + 2) ∂μ ≤ (∫ ω, θ ω ^ k ∂μ) - ∫ ω, θ ω ^ (k + 1) ∂μ := by
  have hint : ∀ j : ℕ, Integrable (fun ω => θ ω ^ j) μ := by
    intro j
    refine Integrable.of_bound (hθm.pow_const j).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hθ ω).1 j)]
    exact pow_le_one₀ (hθ ω).1 (hθ ω).2
  rw [← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _)]
  constructor
  · apply integral_nonneg
    intro ω
    have h1 := (hθ ω).1
    have h2 := (hθ ω).2
    have : θ ω ^ (k + 2) ≤ θ ω ^ (k + 1) := pow_le_pow_of_le_one h1 h2 (by omega)
    simp only [Pi.zero_apply]; linarith
  · apply integral_mono ((hint _).sub (hint _)) ((hint _).sub (hint _))
    intro ω
    have h1 := (hθ ω).1
    have h2 := (hθ ω).2
    have hk : 0 ≤ θ ω ^ k * (1 - θ ω) ^ 2 := mul_nonneg (pow_nonneg h1 k) (sq_nonneg _)
    have e : θ ω ^ k - θ ω ^ (k + 1) - (θ ω ^ (k + 1) - θ ω ^ (k + 2)) = θ ω ^ k * (1 - θ ω) ^ 2 := by ring
    simp only [Pi.sub_apply]
    linarith

/-- **Proposition 13.6, part 2, the power form.** For `0 ≤ s ≤ 1` and `0 ≤ ρ ≤ 1`, the steps of
`ῑ(k) = s + (1 − s)ρ^k` are never negative and never rise with `k`. -/
theorem escape_steps_antitone (s ρ : ℝ) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    0 ≤ Effects.escBound s ρ (k + 1) - Effects.escBound s ρ (k + 2) ∧
    Effects.escBound s ρ (k + 1) - Effects.escBound s ρ (k + 2) ≤ Effects.escBound s ρ k - Effects.escBound s ρ (k + 1) := by
  rw [Effects.escape_step_ratio]
  have e : Effects.escBound s ρ k - Effects.escBound s ρ (k + 1) = (1 - s) * ρ ^ k * (1 - ρ) := by
    unfold Effects.escBound; ring
  rw [e]
  have h0 : 0 ≤ (1 - s) * ρ ^ k * (1 - ρ) := mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hρ0 k)) (by linarith)
  constructor
  · exact mul_nonneg hρ0 h0
  · nlinarith

/-- **Proposition 13.10, part 1, on a general probability space (Markov's inequality).** If the successor is compromised
(the event `K`) and at most `n_ε` bad units reach it with chance at most `ε`, it is compromised with chance at most
`ε + E[X]/(n_ε + 1)`, `X` the number of bad units that reach it. -/
theorem inputs_compromise_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℕ) (hXi : Integrable (fun ω => (X ω : ℝ)) μ) (K : Set Ω) (nε : ℕ) (ε : ℝ) (hε : μ.real (K ∩ {ω | X ω ≤ nε}) ≤ ε) :
    μ.real K ≤ ε + (∫ ω, (X ω : ℝ) ∂μ) / (nε + 1) := by
  have hn : (0 : ℝ) < (nε : ℝ) + 1 := by positivity
  have hsub : K ⊆ (K ∩ {ω | X ω ≤ nε}) ∪ {ω | ((nε : ℝ) + 1) ≤ (X ω : ℝ)} := by
    intro ω hω
    by_cases hX : X ω ≤ nε
    · exact Or.inl ⟨hω, hX⟩
    · right
      have : nε + 1 ≤ X ω := by omega
      show ((nε : ℝ) + 1) ≤ (X ω : ℝ)
      exact_mod_cast this
  have h1 : μ.real K ≤ μ.real (K ∩ {ω | X ω ≤ nε}) + μ.real {ω | ((nε : ℝ) + 1) ≤ (X ω : ℝ)} :=
    le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (X ω))
    hXi ((nε : ℝ) + 1)
  have h2 : μ.real {ω | ((nε : ℝ) + 1) ≤ (X ω : ℝ)} ≤ (∫ ω, (X ω : ℝ) ∂μ) / (nε + 1) := by
    rw [le_div_iff₀ hn, mul_comm]; exact hmarkov
  linarith

/-- **Proposition 13.10, part 2, on a general probability space.** Let the bad units that reach the successor be
`X = Σ_{i < M} Y_i`, `Y_i` the count from unit `i` of the input, each with expectation at most `(1 − d)(mq + ψ)`: a
unit is bad with chance at most `mq + ψ` (the coalition's share and the newcomers'), and screening stops a bad unit
with chance at least `d`. Then `E[X] ≤ (1 − d)(mq + ψ)M`, and if `mq + ψ ≤ ε₂(n_ε + 1)/((1 − d)M)`, the successor is
compromised with chance at most `ε + ε₂`. -/
theorem inputs_share_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (Y : ℕ → Ω → ℕ) (hYi : ∀ i, Integrable (fun ω => (Y i ω : ℝ)) μ)
    (m q ψ d ε ε₂ : ℝ) (hM : 0 < M) (hd : d < 1)
    (hY : ∀ i < M, ∫ ω, (Y i ω : ℝ) ∂μ ≤ (1 - d) * (m * q + ψ))
    (K : Set Ω) (nε : ℕ)
    (hε : μ.real (K ∩ {ω | ∑ i ∈ Finset.range M, Y i ω ≤ nε}) ≤ ε)
    (hshare : m * q + ψ ≤ ε₂ * (nε + 1) / ((1 - d) * M)) :
    ∫ ω, ((∑ i ∈ Finset.range M, Y i ω : ℕ) : ℝ) ∂μ ≤ (1 - d) * (m * q + ψ) * M ∧ μ.real K ≤ ε + ε₂ := by
  have hcast : (fun ω => ((∑ i ∈ Finset.range M, Y i ω : ℕ) : ℝ)) = fun ω => ∑ i ∈ Finset.range M, (Y i ω : ℝ) := by
    funext ω; push_cast; rfl
  have hXi : Integrable (fun ω => ((∑ i ∈ Finset.range M, Y i ω : ℕ) : ℝ)) μ := by
    rw [hcast]; exact integrable_finsetSum _ fun i _ => hYi i
  have hE : ∫ ω, ((∑ i ∈ Finset.range M, Y i ω : ℕ) : ℝ) ∂μ ≤ (1 - d) * (m * q + ψ) * M := by
    rw [hcast, integral_finsetSum _ fun i _ => hYi i]
    calc ∑ i ∈ Finset.range M, ∫ ω, (Y i ω : ℝ) ∂μ ≤ ∑ _i ∈ Finset.range M, (1 - d) * (m * q + ψ) :=
          Finset.sum_le_sum fun i hi => hY i (Finset.mem_range.mp hi)
      _ = (1 - d) * (m * q + ψ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine ⟨hE, ?_⟩
  have h1 := inputs_compromise_measure μ _ hXi K nε ε hε
  have hn : (0 : ℝ) < (nε : ℝ) + 1 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 := inputs_share m q ψ M d (nε + 1) ε₂ hMr hd hn hshare
  have h3 : (∫ ω, ((∑ i ∈ Finset.range M, Y i ω : ℕ) : ℝ) ∂μ) / (nε + 1) ≤
      (1 - d) * (m * q * M + ψ * M) / (nε + 1) := by
    apply div_le_div_of_nonneg_right _ hn.le
    linarith
  linarith

/-- **Proposition 13.14, the draw.** Roles are the numbers below `N`; the `k` roles are drawn uniformly without
replacement, that is, as a set of `k` drawn uniformly from all `C(N, k)` such sets. A coalition holding the set `S`
of `|S|` roles completes the outcome alone when every drawn role is its own; of the `C(N, k)` draws, exactly
`C(|S|, k)` do so, and the chance `C(|S|, k)/C(N, k)` is at most `(|S|/N)^k`. -/
theorem composite_draw (N k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (((Finset.range N).powersetCard k).filter (· ⊆ S)).card = S.card.choose k ∧
    ((((Finset.range N).powersetCard k).filter (· ⊆ S)).card : ℝ) / ((Finset.range N).powersetCard k).card ≤
      ((S.card : ℝ) / N) ^ k := by
  have hf : ((Finset.range N).powersetCard k).filter (· ⊆ S) = S.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hc⟩, hT⟩; exact ⟨hT, hc⟩
    · rintro ⟨hT, hc⟩; exact ⟨⟨hT.trans hS, hc⟩, hT⟩
  have hc : S.card ≤ N := by simpa using Finset.card_le_card hS
  refine ⟨by rw [hf, Finset.card_powersetCard], ?_⟩
  rw [hf, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range]
  exact composite_le_general S.card N k hc

/-- **Qualification on a calendar (Section 12).** Let `U j` be the event that a rise is still unseen after `j`
qualifications, so that `U (j + 1) ⊆ U j`, and let each qualification find it with chance at least `d_q` given the
past: `P(U (j+1)) ≤ (1 − d_q) P(U j)`. Then the rise is unseen after `j` qualifications with chance at most
`(1 − d_q)^j`; with one every `50` rounds and `d_q = 1/2`, after `200` rounds (`4` qualifications) at most `1/16`. -/
theorem requalify_unseen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ℕ → Set Ω)
    (dq : ℝ) (hdq : dq ≤ 1) (hstep : ∀ j, μ.real (U (j + 1)) ≤ (1 - dq) * μ.real (U j)) :
    (∀ j, μ.real (U j) ≤ (1 - dq) ^ j) ∧ (200 / 50 = 4 ∧ (1 - 1 / 2 : ℝ) ^ 4 = 1 / 16) := by
  refine ⟨fun j => ?_, by norm_num⟩
  induction j with
  | zero =>
    simp only [pow_zero]
    have := measureReal_mono (μ := μ) (Set.subset_univ (U 0)); rwa [probReal_univ] at this
  | succ j ih =>
    calc μ.real (U (j + 1)) ≤ (1 - dq) * μ.real (U j) := hstep j
      _ ≤ (1 - dq) * (1 - dq) ^ j := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - dq) ^ (j + 1) := by ring

/-! ## Part 4. The exchange rule and the box -/

/-- **Proposition 13.6, part 1, the test by rates as the paper states it.** Let each class's steps `δ j i` (the hazard
saved by its `(i+1)`-th review, potency-weighted) never rise with `i`, let one more review of class `j` take
`w j > 0` units, and let `ς ≥ 0` be at least every next step's rate, `δ j (k j)/w j ≤ ς`, and at most every last
step's rate, `ς ≤ δ j (k j − 1)/w j` for each class with `k j > 0`. Then no allocation of cost at most `K` saves more
than `k` by more than `ς` times the seat-time `k` leaves idle. -/
theorem rate_test_le {J : ℕ} (δ : Fin J → ℕ → ℝ) (w k : Fin J → ℕ) (K : ℕ) (ς : ℝ) (hς : 0 ≤ ς)
    (hanti : ∀ j, Antitone (δ j)) (hw : ∀ j, 0 < w j)
    (hlast : ∀ j, 0 < k j → ς ≤ δ j (k j - 1) / w j) (hnext : ∀ j, δ j (k j) / w j ≤ ς) :
    ∀ k' : Fin J → ℕ, ∑ j, w j * k' j ≤ K →
      Spillover.layerSaving δ k' ≤ Spillover.layerSaving δ k + ς * ((K : ℝ) - ∑ j, (w j : ℝ) * (k j : ℝ)) := by
  apply Spillover.priced_allocation_le δ w k K ς hς
  · intro j i hi
    have hwj : (0 : ℝ) < w j := by exact_mod_cast hw j
    have h := hlast j (by omega)
    rw [le_div_iff₀ hwj] at h
    have := hanti j (show i ≤ k j - 1 by omega)
    linarith
  · intro j i hi
    have hwj : (0 : ℝ) < w j := by exact_mod_cast hw j
    have h := hnext j
    rw [div_le_iff₀ hwj] at h
    have := hanti j hi
    linarith

/-- **Proposition 13.6, part 1: with unequal seat-time the test by rates is not necessary.** Two units of seat-time;
class `0` has one request, whose review saves `1/2` (`w = 1`); class `1` has two, whose review saves `8/10` (`w = 2`).
Steps never rise and are never negative. The allocation `k = (0, 1)` uses both units and has the least certified
hazard, yet its last step's rate `8/10/2 = 0.4` is below the next step's rate `0.5` of class `0`: it fails the test
by rates. -/
theorem rate_test_not_necessary :
    ∃ (δ : Fin 2 → ℕ → ℝ) (w k : Fin 2 → ℕ),
      (∀ j, Antitone (δ j)) ∧ (∀ j i, 0 ≤ δ j i) ∧ (∀ j, 0 < w j) ∧ ∑ j, w j * k j = 2 ∧
      (∀ k' : Fin 2 → ℕ, ∑ j, w j * k' j ≤ 2 → Spillover.layerSaving δ k' ≤ Spillover.layerSaving δ k) ∧
      δ 1 (k 1 - 1) / w 1 < δ 0 (k 0) / w 0 := by
  refine ⟨fun j i => if i = 0 then (if j = 0 then 1 / 2 else 8 / 10) else 0, ![1, 2], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a b hab
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ite_false]; split_ifs <;> norm_num
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  · intro j i; simp only; split_ifs <;> norm_num
  · intro j; fin_cases j <;> simp
  · simp [Fin.sum_univ_two]
  · intro k' hk'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk'
    have hc : k' 1 = 0 ∨ (k' 1 = 1 ∧ k' 0 = 0) := by omega
    have hsum : ∀ (j : Fin 2) (t : ℕ), ∑ i ∈ Finset.range t,
        (if i = 0 then (if j = 0 then (1 / 2 : ℝ) else 8 / 10) else 0) =
        if t = 0 then 0 else (if j = 0 then 1 / 2 else 8 / 10) := by
      intro j t
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ih]; by_cases ht : t = 0 <;> simp [ht]
    simp only [Spillover.layerSaving, Fin.sum_univ_two, hsum]
    rcases hc with h1 | ⟨h1, h0⟩
    · rw [h1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> simp_all <;> norm_num
    · rw [h1, h0]; simp
  · norm_num

/-- **Proposition 13.6, part 4, on any box (a set, a continuum included).** If `A` is the largest value of `v_a` and
`B` the least of `v_b` over the box `S`, then at every point `v_b − v_a ≥ B − A`. -/
theorem box_gap_ge_set {X : Type*} (S : Set X) (va vb : X → ℝ) (A B : ℝ) (hA : IsGreatest (va '' S) A)
    (hB : IsLeast (vb '' S) B) : ∀ x ∈ S, B - A ≤ vb x - va x := by
  intro x hx
  have h1 : va x ≤ A := hA.2 ⟨x, hx, rfl⟩
  have h2 : B ≤ vb x := hB.2 ⟨x, hx, rfl⟩
  linarith

/-- **Proposition 13.6, part 4, when the tests agree, on any box.** If one point `x₀` of the box gives `v_b` its least
value `B` and `v_a` its largest `A`, the move gains at every point exactly when `A < B`. -/
theorem box_common_point_set {X : Type*} (S : Set X) (va vb : X → ℝ) (A B : ℝ) (hA : IsGreatest (va '' S) A)
    (hB : IsLeast (vb '' S) B) (x₀ : X) (hx₀ : x₀ ∈ S) (ha : va x₀ = A) (hb : vb x₀ = B) :
    (∀ x ∈ S, va x < vb x) ↔ A < B := by
  constructor
  · intro h; have := h x₀ hx₀; rw [ha, hb] at this; exact this
  · intro h x hx; have := box_gap_ge_set S va vb A B hA hB x hx; linarith

/-- **On a compact box the extremes exist.** For a nonempty compact box and continuous savings, `v_a` has a largest
and `v_b` a least value, so the comparison of separate ends is defined. -/
theorem box_extremes_exist {X : Type*} [TopologicalSpace X] (S : Set X) (hS : IsCompact S) (hne : S.Nonempty)
    (va vb : X → ℝ) (hva : ContinuousOn va S) (hvb : ContinuousOn vb S) :
    ∃ A B : ℝ, IsGreatest (va '' S) A ∧ IsLeast (vb '' S) B := by
  obtain ⟨xa, hxa, hmax⟩ := hS.exists_isMaxOn hne hva
  obtain ⟨xb, hxb, hmin⟩ := hS.exists_isMinOn hne hvb
  exact ⟨va xa, vb xb, ⟨⟨xa, hxa, rfl⟩, fun y ⟨x, hx, hy⟩ => hy ▸ hmax hx⟩,
    ⟨⟨xb, hxb, rfl⟩, fun y ⟨x, hx, hy⟩ => hy ▸ hmin hx⟩⟩

/-- **Proposition 13.6, part 4, the example on the interval.** `v_a = 1 + x` and `v_b = 4 − x` on `[0, 1]` share their
one input: the largest `v_a` is `2`, the least `v_b` is `3`, both at `x = 1`, and the least of `v_b − v_a` is `1`, equal
to the least `v_b` less the largest `v_a`. -/
theorem box_interval_example :
    IsGreatest ((fun x : ℝ => 1 + x) '' Set.Icc 0 1) 2 ∧ IsLeast ((fun x : ℝ => 4 - x) '' Set.Icc 0 1) 3 ∧
    IsLeast ((fun x : ℝ => (4 - x) - (1 + x)) '' Set.Icc 0 1) 1 := by
  refine ⟨⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩, ⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩,
    ⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩⟩
  · rintro y ⟨x, ⟨_, h1⟩, rfl⟩; simp only; linarith
  · rintro y ⟨x, ⟨_, h1⟩, rfl⟩; simp only; linarith
  · rintro y ⟨x, ⟨_, h1⟩, rfl⟩; simp only; linarith

/-- **The worked box at a ratio of 9, with its margin.** On `ρ ∈ [0.12, 0.154]`, `s ∈ [0, 1/100]`, the move gains at
least `0.0083` per unit at every point (`0.008364` at `ρ = 0.12`, `s = 1/100`), while the least new saving, `0.113`, is
below the largest saving displaced, `0.130`. -/
theorem ratio_nine_margin :
    (∀ ρ s : ℝ, 12 / 100 ≤ ρ → ρ ≤ 154 / 1000 → 0 ≤ s → s ≤ 1 / 100 →
      83 / 10000 ≤ 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) - (1 - s) * ρ * (1 - ρ)) ∧
    |9 * ((1 - 1 / 100) * (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100)) - (1 - 1 / 100) * (12 / 100) * (1 - 12 / 100) -
      0.008364| ≤ 5 / 10 ^ 7 ∧
    |9 * ((1 - 1 / 100) * (12 / 100 : ℝ) ^ 2 * (1 - 12 / 100)) - 0.113| ≤ 5 / 10 ^ 4 ∧
    |(154 / 1000 : ℝ) * (1 - 154 / 1000) - 0.130| ≤ 5 / 10 ^ 4 := by
  refine ⟨fun ρ s h0 h1 hs0 hs1 => ?_, by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le]⟩
  have e : 9 * ((1 - s) * ρ ^ 2 * (1 - ρ)) - (1 - s) * ρ * (1 - ρ) = (1 - s) * (ρ * (1 - ρ) * (9 * ρ - 1)) := by ring
  rw [e]
  have hg : 8448 / 1000000 ≤ ρ * (1 - ρ) * (9 * ρ - 1) := by
    have hd : 0 ≤ ρ - 12 / 100 := by linarith
    have hd' : 0 ≤ 154 / 1000 - ρ := by linarith
    nlinarith [mul_nonneg hd hd, mul_nonneg hd hd', mul_nonneg (mul_nonneg hd hd) hd]
  have hg0 : 0 ≤ ρ * (1 - ρ) * (9 * ρ - 1) := le_trans (by norm_num) hg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - s) hg0]

/-! ## Part 5. Worked numbers of Sections 12 and 13 -/

/-- **A majority panel at a third (Section 12, `examples/majority_panel.py`).** Six units of five seats and a room of
two hold `32` of the `95` seats left when a requester's five are excluded, `q̄ = 32/95 ≈ 0.34`; with an honest miss
`1/10`, a seat passes an attempt with chance `p = q̄ + (1 − q̄)/10 = 383/950 ≈ 0.403`. A panel of `61` seats drawn
independently that acts when `31` pass lets an attempt through, outside blind rounds, with chance
`P[Bin(61, p) ≥ 31] = 0.06258`, and with blind rounds (`s = 1/100`) with chance `s + (1 − s)·0.06258 = 0.07195`, which
is `0.072` and `4.80` times the target `0.015`. -/
theorem worked_majority_panel :
    let p : ℝ := 32 / 95 + (1 - 32 / 95) * (1 / 10)
    let tail : ℝ := ∑ j ∈ Finset.Icc 31 61, (Nat.choose 61 j : ℝ) * p ^ j * (1 - p) ^ (61 - j)
    (6 * 5 + 2 : ℝ) / (100 - 5) = 32 / 95 ∧ p = 383 / 950 ∧ |p - 0.403| ≤ 5 / 10 ^ 4 ∧
    |tail - 0.06258| ≤ 5 / 10 ^ 6 ∧ |1 / 100 + (1 - 1 / 100) * tail - 0.07195| ≤ 5 / 10 ^ 6 ∧
    |1 / 100 + (1 - 1 / 100) * tail - 0.072| ≤ 5 / 10 ^ 4 ∧
    |(1 / 100 + (1 - 1 / 100) * tail) / (15 / 1000) - 4.80| ≤ 5 / 10 ^ 3 := by
  intro p tail
  have hp : p = 383 / 950 := by norm_num [p]
  have hIcc : Finset.Icc 31 61 = Finset.Ico 31 62 := rfl
  have ht : |tail - 0.06258| ≤ 5 / 10 ^ 6 ∧ |1 / 100 + (1 - 1 / 100) * tail - 0.07195| ≤ 5 / 10 ^ 6 ∧
      |1 / 100 + (1 - 1 / 100) * tail - 0.072| ≤ 5 / 10 ^ 4 ∧
      |(1 / 100 + (1 - 1 / 100) * tail) / (15 / 1000) - 4.80| ≤ 5 / 10 ^ 3 := by
    simp only [tail, hp, hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial, abs_le]
  exact ⟨by norm_num, hp, by rw [hp]; norm_num [abs_le], ht⟩

/-- **Unanimity at a third (Section 12).** With `q̄ = 32/95`, honest miss `1/10`, blind rounds `1/100` and honest
refusal `f = 1/100`, the least number of authorizers whose escape chance `s + (1 − s)(q̄ + (1 − q̄)/10)^k` meets the
target `0.015` is six, and six refuse `1 − (1 − q̄ − (1 − q̄)f)^6 = 0.9199`, `92%`, of honest actions. With one
adversarial lineage in five and the party count's `6/100`, `q̄ = 0.26`, five authorizers refuse `0.789`, `79%`. -/
theorem worked_unanimity :
    let ι : ℝ → ℕ → ℝ := fun q k => 1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ k
    let ref : ℝ → ℕ → ℝ := fun q k => 1 - (1 - q - (1 - q) * (1 / 100)) ^ k
    ι (32 / 95) 6 ≤ 15 / 1000 ∧ 15 / 1000 < ι (32 / 95) 5 ∧ |ref (32 / 95) 6 - 0.9199| ≤ 5 / 10 ^ 5 ∧
    (1 / 5 + 6 / 100 : ℝ) = 0.26 ∧ |ref 0.26 5 - 0.789| ≤ 5 / 10 ^ 4 := by
  intro ι ref
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩ <;> norm_num [ι, ref, abs_le]

/-- (helper) The escape chance at two or fewer authorizers is above the target `0.015` for every share `q̄ ∈ [0, 1]`,
since each authorizer passes with chance at least `1/10`. -/
theorem iota_le_target_needs_three (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ)
    (h : 1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ k ≤ 15 / 1000) : 3 ≤ k := by
  by_contra hk
  have hx0 : 1 / 10 ≤ q + (1 - q) * (1 / 10) := by nlinarith
  have hx1 : q + (1 - q) * (1 / 10) ≤ 1 := by nlinarith
  have hpow : (q + (1 - q) * (1 / 10)) ^ 2 ≤ (q + (1 - q) * (1 / 10)) ^ k :=
    pow_le_pow_of_le_one (by linarith) hx1 (by omega)
  have h2 : (1 / 10 : ℝ) ^ 2 ≤ (q + (1 - q) * (1 / 10)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx0 2
  nlinarith

/-- **What unanimity needs of the share (Section 12).** With the inputs above, meeting the target `0.015` while
refusing at most `10%` of honest actions needs `q̄ ≤ 0.0248` (the paper's `0.025`), and `q̄ = 0.0247` meets both at
three authorizers; refusing at most `5%` needs `q̄ ≤ 0.00703` (the paper's `0.007`), and `q̄ = 0.0070` meets both at
three. -/
theorem worked_unanimity_share :
    let ι : ℝ → ℕ → ℝ := fun q k => 1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ k
    let ref : ℝ → ℕ → ℝ := fun q k => 1 - (1 - q - (1 - q) * (1 / 100)) ^ k
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ k : ℕ, ι q k ≤ 15 / 1000 → ref q k ≤ 1 / 10 → q ≤ 0.0248) ∧
    (ι 0.0247 3 ≤ 15 / 1000 ∧ ref 0.0247 3 ≤ 1 / 10) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ k : ℕ, ι q k ≤ 15 / 1000 → ref q k ≤ 5 / 100 → q ≤ 0.00703) ∧
    (ι 0.0070 3 ≤ 15 / 1000 ∧ ref 0.0070 3 ≤ 5 / 100) := by
  intro ι ref
  have key : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ k : ℕ, ι q k ≤ 15 / 1000 →
      ((1 - q) * (99 / 100)) ^ k ≤ ((1 - q) * (99 / 100)) ^ 3 := by
    intro q hq0 hq1 k hι
    have hk := iota_le_target_needs_three q hq0 hq1 k hι
    exact pow_le_pow_of_le_one (by nlinarith) (by nlinarith) hk
  have e : ∀ q : ℝ, ∀ k : ℕ, ref q k = 1 - ((1 - q) * (99 / 100)) ^ k := by
    intro q k; simp only [ref]; ring_nf
  refine ⟨fun q hq0 hq1 k hι hr => ?_, by norm_num [ι, ref], fun q hq0 hq1 k hι hr => ?_, by norm_num [ι, ref]⟩
  · have h3 := key q hq0 hq1 k hι
    rw [e] at hr
    by_contra hq
    replace hq := not_le.mp hq
    have hy0 : 0 ≤ (1 - q) * (99 / 100) := by nlinarith
    have hy : (1 - q) * (99 / 100) < (1 - 0.0248) * (99 / 100) := by nlinarith
    have := pow_lt_pow_left₀ hy hy0 (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    nlinarith
  · have h3 := key q hq0 hq1 k hι
    rw [e] at hr
    by_contra hq
    replace hq := not_le.mp hq
    have hy0 : 0 ≤ (1 - q) * (99 / 100) := by nlinarith
    have hy : (1 - q) * (99 / 100) < (1 - 0.00703) * (99 / 100) := by nlinarith
    have := pow_lt_pow_left₀ hy hy0 (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    nlinarith

/-- **Vetoes in review's arrival curve (Section 13).** With `f_A = q̄ + (1 − q̄)f` at `q̄ = 6/100`, `f = 1/100`, three
authorizers veto at most `1 − (1 − f_A)^3 = 0.194` of requests; and the wait bound in whole rounds of the flood
example is `⌈T + Y₀/Ω⌉ = ⌈1 + 50/20⌉ = ⌈3.5⌉ = 4`, which is not below `τ = 4`, so a class irreversible within four
rounds is held. -/
theorem worked_vetoes_and_deadline :
    |1 - (1 - (6 / 100 + (1 - 6 / 100) * (1 / 100) : ℝ)) ^ 3 - 0.194| ≤ 5 / 10 ^ 4 ∧
    (1 + 50 / 20 : ℝ) = 3.5 ∧ ⌈(3.5 : ℝ)⌉₊ = 4 ∧ ¬ (⌈(1 + 50 / 20 : ℝ)⌉₊ < 4) := by
  have hc : ⌈(3.5 : ℝ)⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  refine ⟨by norm_num [abs_le], by norm_num, hc, ?_⟩
  rw [show (1 + 50 / 20 : ℝ) = 3.5 by norm_num, hc]; omega

/-- **The quorum figure's bare majority, and the seats left after a loss.** With `N = 100`, the harmful level of the
bare majority `Q = 51` is `2` and of `Q = 67` is `34`; with `32` seats withholding and two lost, `66` seats remain,
below the quorum `67`. -/
theorem worked_quorum_levels :
    harmfulLevel 100 51 = 2 ∧ harmfulLevel 100 67 = 34 ∧ 100 - 32 - 2 = 66 ∧ 66 < 67 := by
  decide

/-- **Loose bounds (Section 12, after Proposition 12.1).** If the only admitted outage is ready at round `2` and runs
`2` rounds, `R = D = 4` are valid bounds, a start at round `2` meets a deadline of `5`, and yet `R + D ≤ T` fails: the
condition is sufficient and not necessary when the bounds are not attained. -/
theorem worked_loose_bounds : (2 ≤ 4 ∧ 2 ≤ 4) ∧ 2 + 2 ≤ 5 ∧ ¬ (4 + 4 ≤ 5) := by
  decide

/-- **Screening a successor (Section 13, after Proposition 13.11).** Proposition 7.3's bound with lineages in place of
seats, `B_k = Σ_j C(k, j) q̄_k^(k−j) π_j` with `q̄_k = A_L/(n_L − k + 1)`, at `n_L = 10`, `A_L = 1`, `k = 3` and
`π_j = 1/100 + (99/100)(1/10)^j`, is `0.025515`, the paper's `0.026`. -/
theorem worked_screening_B3 :
    let qk : ℝ := 1 / (10 - 3 + 1)
    let π : ℕ → ℝ := fun j => if j = 0 then 1 else 1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j
    |∑ j ∈ Finset.range 4, (Nat.choose 3 j : ℝ) * qk ^ (3 - j) * π j - 0.025515| ≤ 5 / 10 ^ 7 ∧
    |∑ j ∈ Finset.range 4, (Nat.choose 3 j : ℝ) * qk ^ (3 - j) * π j - 0.026| ≤ 5 / 10 ^ 4 := by
  intro qk π
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qk, π]
  norm_num [Nat.choose, abs_le]

/-- **A checker's own inputs (Section 13).** By Markov's inequality, as in Proposition 13.10
(`inputs_compromise_measure`), an answer certified at radius `r` falls with chance at most `E[X]/(r + 1)`: with
`E[X] = 5`, `5/101 = 0.0495` at `r = 100` and `5/501 = 0.0100` at `r = 500`. -/
theorem worked_radius :
    |(5 : ℝ) / (100 + 1) - 0.0495| ≤ 5 / 10 ^ 5 ∧ |(5 : ℝ) / (500 + 1) - 0.0100| ≤ 5 / 10 ^ 5 := by
  norm_num [abs_le]

/-- **Whole-lineage removal (Section 13).** At the bound on the rate, an honest member of a lineage run by `20`
parties loses its standing wrongfully at the rate `1376/10⁷ · 199/10⁴ · 20` a round, and its chance of a wrongful loss
first reaches `1%` at round `184`: `(1 − rate)^183 > 0.99 ≥ (1 − rate)^184`. -/
theorem worked_lineage_removal :
    let r : ℝ := 1376 / 10 ^ 7 * (199 / 10000) * 20
    1 - (1 - r) ^ 183 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - r) ^ 184 := by
  intro r
  norm_num [r]

/-- **Proposition 13.4(c), the least case.** With `γ = 0.1`, `ῑ_j = 0.5 → 0.1`, `λ̄_A = 0.95` and one of two requests
delayed: the certified hazard goes from `0.100` to `0.105`; `G° = 0.080`, `H_D = 0.045`, `G = 0.040`, and
`H_D − G = 0.005` is the rise exactly. -/
theorem worked_least_case :
    (0.1 * 0.5 * 2 : ℝ) = 0.100 ∧ (0.1 * (0.1 + 0.95) : ℝ) = 0.105 ∧ (0.1 * 0.4 * 2 : ℝ) = 0.080 ∧
    (0.1 * 0.45 : ℝ) = 0.045 ∧ (0.1 * 0.4 * 1 : ℝ) = 0.040 ∧ (0.045 - 0.040 : ℝ) = 0.105 - 0.100 := by
  norm_num

end Veil.BottleneckII
