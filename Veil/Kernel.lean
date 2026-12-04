/-
veil: the verified admission kernel, one hold for each party (Section 13). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Kernel_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Section 13, the verified admission kernel: a model of the kernel's state and events, with conservation of the allowance,
the invariant, the cover, the hold and exit, and the seeded faults it refuses. Written from a draft module that had
proofs, not read blind; the proofs were removed mechanically, the namespace renamed, the unnamed examples named, nothing
else changed. Items 1 to 4 are those of Section 13's list.
This kernel keeps one Boolean `held p` for each party, set by a referral and cleared by a resolution, so `held_blocks`
is about that bit: it is the hold of Section 9.4 only while at most one referral against the party is outstanding.
`Veil.KernelCases` keeps the outstanding cases and states the general case.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Kernel

variable {n : ℕ}

/-- The certified inputs a round is checked against: the adversary's size `m`, the certified deliberate hazard `c`
per unit of exposure (`γ ῑ`), and each party's certified non-deliberate hazard `u p` per unit. -/
structure Params (n : ℕ) where
  m : ℕ
  c : ℕ
  u : Fin n → ℕ

/-- The kernel's state: what remains of the allowance, what has been allotted so far, the round's allotment, cap and
stated demands, the exposure admitted to each party this round, and which parties are held or gone. -/
structure State (n : ℕ) where
  remaining : ℕ
  spent : ℕ
  allot : ℕ
  cap : ℕ
  dem : Fin n → ℕ
  exp : Fin n → ℕ
  held : Fin n → Bool
  gone : Fin n → Bool

/-- The events a broker may submit. There is no event that credits the ledger. -/
inductive Event (n : ℕ) where
  | newRound (a θ : ℕ) (D : Fin n → ℕ)
  | admit (p : Fin n) (x : ℕ)
  | refer (p : Fin n)
  | resolve (p : Fin n)
  | exit (p : Fin n)

/-- What a round at cap `θ` with stated demands `D` can cost at most: `c·m·θ` for the deliberate term (no `m`
parties hold more than `m·θ`) plus `Σ_p u_p · min(D_p, θ)` for the parties' own hazard. -/
def capCost (P : Params n) (θ : ℕ) (D : Fin n → ℕ) : ℕ :=
  P.c * P.m * θ + ∑ p, P.u p * min (D p) θ

/-- One step: `none` is a refusal, and a refused event changes nothing. -/
def step (P : Params n) (s : State n) : Event n → Option (State n)
  | .newRound a θ D =>
      if a ≤ s.remaining ∧ capCost P θ D ≤ a then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, cap := θ, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if s.held p = false ∧ s.gone p = false ∧ s.exp p + x ≤ min (s.dem p) s.cap then
        some { s with exp := Function.update s.exp p (s.exp p + x) }
      else none
  | .refer p => some { s with held := Function.update s.held p true }
  | .resolve p => some { s with held := Function.update s.held p false }
  | .exit p => if s.held p = false then some { s with gone := Function.update s.gone p true } else none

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

/-! ### What every accepted step and trace keeps -/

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
  | refer p => simp only [step, Option.some.injEq] at h; cases h; simp
  | resolve p => simp only [step, Option.some.injEq] at h; cases h; simp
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
  | refer p => simp only [step, Option.some.injEq] at h; cases h; exact ⟨hexp, hcost⟩
  | resolve p => simp only [step, Option.some.injEq] at h; cases h; exact ⟨hexp, hcost⟩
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

/-- **Item 4 (the hold).** A held party is admitted no new work and cannot exit, while at most one referral against the
party is outstanding: the hold is one bit for each party, set by a referral and cleared by a resolution
(`Veil.KernelCases` states the general case). -/
theorem held_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.held p = true) (x : ℕ) :
    step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  constructor <;> simp [step, hp]

/-- **Item 4 (exit).** A party that has exited is admitted no new work. -/
theorem gone_blocks (P : Params n) (s : State n) (p : Fin n) (hp : s.gone p = true) (x : ℕ) :
    step P s (.admit p x) = none := by
  simp [step, hp]

/-! ### Seeded faults: a broker that tries what the simulations showed breaks the bound is refused -/

/-- Three parties; `c = 3`, `m = 2`, `u = (1, 1, 5)`. -/
def P0 : Params 3 := ⟨2, 3, ![1, 1, 5]⟩

/-- A fresh ledger with allowance 100. -/
def s0 : State 3 := ⟨100, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

def D1 : Fin 3 → ℕ := ![4, 4, 4]

-- capCost at θ = 4: 3·2·4 + (1 + 1 + 5)·4 = 24 + 28 = 52.

theorem seeded_capCost : capCost P0 4 D1 = 52 := by
  decide

/-- A sound round: allot 60 at cap 4, admit 4 to each party. Accepted, with 40 remaining. -/
theorem seeded_sound_round : (run P0 s0 [.newRound 60 4 D1, .admit 0 4, .admit 1 4, .admit 2 4]).map (·.remaining) = some 40 := by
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
theorem seeded_exit_pending : (run P0 s0 [.newRound 60 4 D1, .refer 1, .exit 1]).isNone = true := by
  decide

theorem seeded_admit_pending : (run P0 s0 [.newRound 60 4 D1, .refer 1, .admit 1 1]).isNone = true := by
  decide

theorem seeded_exit_after_resolve : (run P0 s0 [.newRound 60 4 D1, .refer 1, .resolve 1, .exit 1]).isSome = true := by
  decide

end Veil.Kernel
