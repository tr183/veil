/-
veil: the verified admission kernel with holds by case (Section 13, items 1 to 4; Section 11, "The hold at referral"). PROOFS, 4 December 2026.
The definitions and statements are those of statements/KernelCases_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
`Veil.Kernel` keeps one Boolean `held p` for each party: a referral sets it and a resolution clears it. With two
referrals outstanding against one party, resolving the first clears the bit while the second is still open, and that
kernel then admits the party new work and lets it exit. Its `held_blocks` is true of the bit; the paper's sentence, "a
party with a referral pending is admitted no new work and cannot exit", is about referrals.
This module restates the whole of `Veil.Kernel` with the bit replaced by the set of the party's outstanding cases, each
referral carrying a case identifier. A referral whose identifier is already outstanding for the party is refused
(identifiers are not reused while open), a resolution is accepted only for an outstanding case and removes that case
alone, and new work and exit are refused until no case is outstanding. Items 1 to 3 are `Veil.Kernel`'s, word for word,
on the new state; item 4 is new.
-/
import Mathlib

open scoped BigOperators

namespace Veil.KernelCases

variable {n : ℕ}

/-- The certified inputs a round is checked against: the adversary's size `m`, the certified deliberate hazard `c`
per unit of exposure (`γ ῑ`), and each party's certified non-deliberate hazard `u p` per unit. -/
structure Params (n : ℕ) where
  m : ℕ
  c : ℕ
  u : Fin n → ℕ

/-- The kernel's state: what remains of the allowance, what has been allotted so far, the round's allotment, cap and
stated demands, the exposure admitted to each party this round, the identifiers of each party's outstanding cases
(referrals not yet resolved), and which parties are gone. -/
structure State (n : ℕ) where
  remaining : ℕ
  spent : ℕ
  allot : ℕ
  cap : ℕ
  dem : Fin n → ℕ
  exp : Fin n → ℕ
  cases : Fin n → Finset ℕ
  gone : Fin n → Bool

/-- The events a broker may submit. A referral and a resolution name a case by its identifier `k`. There is no event
that credits the ledger. -/
inductive Event (n : ℕ) where
  | newRound (a θ : ℕ) (D : Fin n → ℕ)
  | admit (p : Fin n) (x : ℕ)
  | refer (p : Fin n) (k : ℕ)
  | resolve (p : Fin n) (k : ℕ)
  | exit (p : Fin n)

/-- What a round at cap `θ` with stated demands `D` can cost at most: `c·m·θ` for the deliberate term (no `m`
parties hold more than `m·θ`) plus `Σ_p u_p · min(D_p, θ)` for the parties' own hazard. -/
def capCost (P : Params n) (θ : ℕ) (D : Fin n → ℕ) : ℕ :=
  P.c * P.m * θ + ∑ p, P.u p * min (D p) θ

/-- One step: `none` is a refusal, and a refused event changes nothing. New work and exit are refused while the party
has an outstanding case; a referral is refused if its identifier is already outstanding for the party; a resolution is
refused unless its case is outstanding, and removes that case alone. -/
def step (P : Params n) (s : State n) : Event n → Option (State n)
  | .newRound a θ D =>
      if a ≤ s.remaining ∧ capCost P θ D ≤ a then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, cap := θ, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if s.cases p = ∅ ∧ s.gone p = false ∧ s.exp p + x ≤ min (s.dem p) s.cap then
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
def run (P : Params n) : State n → List (Event n) → Option (State n)
  | s, [] => some s
  | s, e :: es =>
    match step P s e with
    | none => none
    | some s' => run P s' es

/-- The kernel's invariant: every party within its demand and the cap, and the cap within the allotment. -/
def Inv (P : Params n) (s : State n) : Prop :=
  (∀ p, s.exp p ≤ min (s.dem p) s.cap) ∧ capCost P s.cap s.dem ≤ s.allot

/-- What one event does to the outstanding cases, read from the event alone: a referral adds its case to its party's
set and a resolution removes it. -/
def applyCase (c : Fin n → Finset ℕ) : Event n → Fin n → Finset ℕ
  | .refer p k => Function.update c p (insert k (c p))
  | .resolve p k => Function.update c p ((c p).erase k)
  | _ => c

/-- The outstanding cases after the events `es` (oldest first), from the cases `c` at the start: every case referred
and not since resolved. -/
def outstanding (c : Fin n → Finset ℕ) (es : List (Event n)) : Fin n → Finset ℕ :=
  es.foldl applyCase c

/-- The hold of `Veil.Kernel`, for comparison: one bit for each party, set by a referral and cleared by a resolution. -/
def heldBit (b : Fin n → Bool) (es : List (Event n)) : Fin n → Bool :=
  es.foldl (fun b e => match e with
    | .refer p _ => Function.update b p true
    | .resolve p _ => Function.update b p false
    | _ => b) b

/-! ### Items 1 to 3: what every accepted step and trace keeps (`Veil.Kernel`'s statements, on the new state) -/

/-- **Item 1 (step).** No step raises what remains of the allowance, and a step moves allowance only into what has been
allotted. -/
theorem step_conserves (P : Params n) (s s' : State n) (e : Event n) (h : step P s e = some s') :
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  cases e with
  | newRound a θ D =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp only; omega
  | admit p x =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp
  | refer p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp
  | resolve p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp
  | exit p =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; simp

/-- **Item 1 (the ledger).** Along every accepted trace the allowance is conserved between what remains and what has
been allotted, and what remains never rises: no restart, no earning back, no refund. -/
theorem run_conserves (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), run P s es = some s' →
    s'.remaining + s'.spent = s.remaining + s.spent ∧ s'.remaining ≤ s.remaining := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [run, Option.some.injEq] at h; subst h; exact ⟨rfl, le_rfl⟩
  | cons e es ih =>
    intro s s' h
    simp only [run] at h
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := step_conserves P s s1 e hs
      obtain ⟨h3, h4⟩ := ih s1 s' h
      exact ⟨by omega, by omega⟩

/-- **Item 1 (spend).** From a fresh ledger with allowance `L₀`, every accepted trace allots at most `L₀` in all. -/
theorem run_spent_le (P : Params n) (es : List (Event n)) (s s' : State n) (h0 : s.spent = 0)
    (h : run P s es = some s') : s'.spent ≤ s.remaining := by
  have := (run_conserves P es s s' h).1
  omega

/-- **Item 2 (step).** Every accepted step keeps the invariant. -/
theorem step_inv (P : Params n) (s s' : State n) (e : Event n) (hI : Inv P s) (h : step P s e = some s') :
    Inv P s' := by
  obtain ⟨hexp, hcost⟩ := hI
  cases e with
  | newRound a θ D =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h
      exact ⟨fun p => Nat.zero_le _, hg.2⟩
  | admit p x =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h
      refine ⟨fun q => ?_, hcost⟩
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; exact hg.2.2
      · simp only [Function.update_of_ne hq]; exact hexp q
  | refer p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩
  | resolve p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩
  | exit p =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; exact ⟨hexp, hcost⟩

/-- **Item 2 (trace).** Every accepted trace keeps the invariant. -/
theorem run_inv (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), Inv P s → run P s es = some s' →
    Inv P s' := by
  intro es
  induction es with
  | nil => intro s s' hI h; simp only [run, Option.some.injEq] at h; subst h; exact hI
  | cons e es ih =>
    intro s s' hI h
    simp only [run] at h
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 => rw [hs] at h; exact ih s1 s' (step_inv P s s1 e hI hs) h

/-- **Item 3 (cover's arithmetic).** In every state the kernel keeps, any set of at most `m` parties carries a certified
deliberate hazard that, added to every party's own, is within the round's allotment. -/
theorem cover_nat (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  obtain ⟨hexp, hcost⟩ := hI
  have h1 : ∑ p ∈ A, s.exp p ≤ P.m * s.cap := by
    calc ∑ p ∈ A, s.exp p ≤ ∑ _p ∈ A, s.cap := Finset.sum_le_sum fun p _ => le_trans (hexp p) (min_le_right _ _)
      _ = A.card * s.cap := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.m * s.cap := Nat.mul_le_mul_right _ hA
  have h2 : ∑ p, P.u p * s.exp p ≤ ∑ p, P.u p * min (s.dem p) s.cap :=
    Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (hexp p)
  have h3 : P.c * ∑ p ∈ A, s.exp p ≤ P.c * P.m * s.cap := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  unfold capCost at hcost
  omega

/-- **Item 3 (cover).** With premise (H) for the round, the adversary holding a set `A` of at most `m` parties and the
routes outside the bottleneck left out, the chance of a severe harm in the round is within its allotment. The integers
are read in a unit `scale > 0`. -/
theorem cover_real (P : Params n) (s : State n) (hI : Inv P s) (A : Finset (Fin n)) (hA : A.card ≤ P.m)
    (scale harm : ℝ) (hscale : 0 < scale)
    (hH : harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale) :
    harm ≤ (s.allot : ℝ) / scale := by
  have h := cover_nat P s hI A hA
  have hc : ((P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p : ℕ) : ℝ) ≤ (s.allot : ℝ) := by exact_mod_cast h
  push_cast at hc
  exact le_trans hH (div_le_div_of_nonneg_right hc hscale.le)

/-- (helper) A fresh ledger, with no cap set and nothing admitted, satisfies the invariant (the cost of cap `0` is
`0`). -/
theorem fresh_inv (P : Params n) (s : State n) (hcap : s.cap = 0) (hexp : ∀ p, s.exp p = 0) : Inv P s := by
  refine ⟨fun p => by rw [hexp p]; exact Nat.zero_le _, ?_⟩
  simp [capCost, hcap]

/-- (helper) Cover in every state the kernel keeps: along every accepted trace from a fresh ledger, any set of at
most `m` parties carries, with every party's own hazard, at most the round's allotment. -/
theorem run_cover (P : Params n) (es : List (Event n)) (s s' : State n) (hcap : s.cap = 0)
    (hexp : ∀ p, s.exp p = 0) (h : run P s es = some s') (A : Finset (Fin n)) (hA : A.card ≤ P.m) :
    P.c * ∑ p ∈ A, s'.exp p + ∑ p, P.u p * s'.exp p ≤ s'.allot :=
  cover_nat P s' (run_inv P es s s' (fresh_inv P s hcap hexp) h) A hA

/-! ### Item 4: holds by case, and exit -/

/-- **Item 4 (the hold).** A party with an outstanding case is admitted no new work and cannot exit. -/
theorem open_blocks (P : Params n) (s : State n) (p : Fin n) (hp : (s.cases p).Nonempty) (x : ℕ) :
    step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  have hne : s.cases p ≠ ∅ := hp.ne_empty
  constructor <;> simp [step, hne]

/-- **Item 4 (a resolution closes one case).** Resolving the case `k` leaves every other outstanding case of the party
outstanding, so the party is still admitted no new work and still cannot exit. -/
theorem resolve_keeps_others (P : Params n) (s s' : State n) (p : Fin n) (k k' : ℕ) (hk : k' ≠ k)
    (hk' : k' ∈ s.cases p) (h : step P s (.resolve p k) = some s') (x : ℕ) :
    k' ∈ s'.cases p ∧ step P s' (.admit p x) = none ∧ step P s' (.exit p) = none := by
  have hk2 : k ∈ s.cases p := by
    by_contra hn
    simp [step, hn] at h
  simp only [step, hk2, ↓reduceIte, Option.some.injEq] at h
  have hmem : k' ∈ s'.cases p := by
    rw [← h]
    simp [Finset.mem_erase, hk, hk']
  exact ⟨hmem, open_blocks P s' p ⟨k', hmem⟩ x⟩

/-- (helper) An accepted step changes the record of cases as `applyCase` reads it from the event. -/
theorem step_cases (P : Params n) (s s' : State n) (e : Event n) (h : step P s e = some s') :
    s'.cases = applyCase s.cases e := by
  cases e with
  | newRound a θ D =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; rfl
  | admit p x =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; rfl
  | refer p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; rfl
  | resolve p k =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; rfl
  | exit p =>
    simp only [step] at h
    split_ifs at h with hg
    · cases h; rfl

/-- **Item 4 (the state is the outstanding cases).** Along every accepted trace the kernel's record of cases is the set
of cases referred and not since resolved, read from the trace. -/
theorem run_cases (P : Params n) : ∀ (es : List (Event n)) (s s' : State n), run P s es = some s' →
    s'.cases = outstanding s.cases es := by
  intro es
  induction es with
  | nil => intro s s' h; simp only [run, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro s s' h
    simp only [run] at h
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      rw [ih s1 s' h, step_cases P s s1 e hs]
      rfl

/-- (helper) A trace accepted with one more event at its end was accepted up to that event, and the last step from the
state it reached was accepted. -/
theorem run_snoc (P : Params n) (e : Event n) : ∀ (es : List (Event n)) (s s' : State n),
    run P s (es ++ [e]) = some s' → ∃ t, run P s es = some t ∧ step P t e = some s' := by
  intro es
  induction es with
  | nil =>
    intro s s' h
    simp only [List.nil_append, run] at h
    refine ⟨s, rfl, ?_⟩
    cases hs : step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      have h1 : s1 = s' := Option.some.inj h
      rw [h1]
  | cons a es ih =>
    intro s s' h
    simp only [List.cons_append, run] at h
    cases hs : step P s a with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨t, ht, hst⟩ := ih s1 s' h
      refine ⟨t, ?_, hst⟩
      simp only [run]
      rw [hs]
      exact ht

/-- **Item 4 (exit needs no outstanding case).** If a trace that ends with the party's exit is accepted, no case
referred against the party before the exit is still unresolved. -/
theorem exit_needs_none_outstanding (P : Params n) (es : List (Event n)) (s s' : State n) (p : Fin n)
    (h : run P s (es ++ [.exit p]) = some s') :
    outstanding s.cases es p = ∅ := by
  obtain ⟨t, ht, hst⟩ := run_snoc P (.exit p) es s s' h
  rw [← run_cases P es s t ht]
  by_contra hne
  simp [step, hne] at hst

/-- **Item 4 (new work needs no outstanding case).** The same for a trace that ends with new work for the party. -/
theorem admit_needs_none_outstanding (P : Params n) (es : List (Event n)) (s s' : State n) (p : Fin n) (x : ℕ)
    (h : run P s (es ++ [.admit p x]) = some s') :
    outstanding s.cases es p = ∅ := by
  obtain ⟨t, ht, hst⟩ := run_snoc P (.admit p x) es s s' h
  rw [← run_cases P es s t ht]
  by_contra hne
  simp [step, hne] at hst

/-- **Item 4 (exit).** A party that has exited is admitted no new work. -/
theorem gone_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.gone p = true) (x : ℕ) :
    step P s (.admit p x) = none := by
  simp [step, hp]

/-! ### Seeded faults: a broker that tries what the simulations showed breaks the bound is refused -/

/-- Three parties; `c = 3`, `m = 2`, `u = (1, 1, 5)`. -/
def P0 : Params 3 := ⟨2, 3, ![1, 1, 5]⟩

/-- A fresh ledger with allowance 100 and no case outstanding. -/
def s0 : State 3 := ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩

def D1 : Fin 3 → ℕ := ![4, 4, 4]

-- capCost at θ = 4: 3·2·4 + (1 + 1 + 5)·4 = 24 + 28 = 52.

theorem seeded_capCost : capCost P0 4 D1 = 52 := by
  decide

/-- A sound round: allot 60 at cap 4, admit 4 to each party. Accepted, with 40 remaining. -/
theorem seeded_sound_round :
    (run P0 s0 [.newRound 60 4 D1, .admit 0 4, .admit 1 4, .admit 2 4]).map (·.remaining) = some 40 := by
  decide

/-- Fault 1, overspend: a second round of 60 when 40 remains. Refused. -/
theorem seeded_overspend : (run P0 s0 [.newRound 60 4 D1, .newRound 60 4 D1]).isNone = true := by
  decide

/-- Fault 2, a cap outside the allotment: allot 50 at cap 4 (cost 52). Refused. -/
theorem seeded_cap_outside : (run P0 s0 [.newRound 50 4 D1]).isNone = true := by
  decide

/-- Fault 3, exposure beyond the cap. Refused. -/
theorem seeded_beyond_cap : (run P0 s0 [.newRound 60 4 D1, .admit 0 3, .admit 0 2]).isNone = true := by
  decide

/-- Fault 4, exit or new work while a referral is pending. Refused; after resolution, exit is accepted. -/
theorem seeded_exit_pending : (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .exit 1]).isNone = true := by
  decide

theorem seeded_admit_pending : (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .admit 1 1]).isNone = true := by
  decide

theorem seeded_exit_after_resolve :
    (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .resolve 1 7, .exit 1]).isSome = true := by
  decide

/-- Fault 5, exit with one of two cases resolved (two referrals, one resolution). Refused. -/
theorem seeded_exit_one_of_two :
    (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 8, .resolve 1 7, .exit 1]).isNone = true := by
  decide

/-- Fault 5, new work with one of two cases resolved. Refused. -/
theorem seeded_admit_one_of_two :
    (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 8, .resolve 1 7, .admit 1 1]).isNone = true := by
  decide

/-- After both cases are resolved, exit is accepted. -/
theorem seeded_exit_after_both :
    (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 8, .resolve 1 7, .resolve 1 8, .exit 1]).isSome = true := by
  decide

/-- Fault 6, resolving a case that is not outstanding. Refused. -/
theorem seeded_resolve_unknown : (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .resolve 1 8]).isNone = true := by
  decide

/-- Fault 7, a second referral under an identifier that is still outstanding. Refused. -/
theorem seeded_refer_twice : (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 7]).isNone = true := by
  decide

/-- **Control: the one-bit hold clears early.** On the trace of two referrals against party `1` and the resolution of
the first, `Veil.Kernel`'s bit for party `1` is clear while case `8` is outstanding. A kernel that guards exit by the
bit accepts the exit that `seeded_exit_one_of_two` refuses. -/
theorem bit_clears_early :
    heldBit (fun _ : Fin 3 => false) [.refer 1 7, .refer 1 8, .resolve 1 7] 1 = false ∧
      outstanding (fun _ : Fin 3 => (∅ : Finset ℕ)) [.refer 1 7, .refer 1 8, .resolve 1 7] 1 = {8} := by
  decide

end Veil.KernelCases
