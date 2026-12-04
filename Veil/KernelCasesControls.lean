/-
veil: negative controls for `Veil.KernelCases`. PROOFS, 4 December 2026.
The statements are those of statements/KernelCasesControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.KernelCases

open scoped BigOperators

namespace Veil.KernelCasesControls

open Veil.KernelCases

variable {n : ℕ}

/-! ### Premises -/

/-- `run_spent_le` needs a fresh ledger: with `5` already allotted and `0` remaining, the empty trace ends with
`spent = 5 > 0`. -/
theorem run_spent_le_needs_h0 :
    ¬ ∀ (P : Params 1) (es : List (Event 1)) (s s' : State 1), run P s es = some s' → s'.spent ≤ s.remaining := by
  intro H
  have := H ⟨0, 0, fun _ => 0⟩ [] ⟨0, 5, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ _ rfl
  exact absurd this (by decide)

/-- `step_inv` needs the invariant before the step: an accepted referral keeps exposure `1` past cap `0`. -/
theorem step_inv_needs_hI :
    ¬ ∀ (P : Params 1) (s s' : State 1) (e : Event 1), step P s e = some s' → Inv P s' := by
  intro H
  have := H ⟨0, 0, fun _ => 1⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => ∅, fun _ => false⟩
    ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, Function.update (fun _ => ∅) 0 (insert 0 ∅), fun _ => false⟩ (.refer 0 0)
    (by simp [step])
  exact absurd (this.1 0) (by simp)

/-- `run_inv` needs the invariant at the start: the empty trace from a state outside it. -/
theorem run_inv_needs_hI :
    ¬ ∀ (P : Params 1) (es : List (Event 1)) (s s' : State 1), run P s es = some s' → Inv P s' := by
  intro H
  have := H ⟨0, 0, fun _ => 1⟩ [] ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => ∅, fun _ => false⟩ _ rfl
  exact absurd (this.1 0) (by decide)

/-- `cover_nat` needs `|A| ≤ m`: one party, `m = 0`, `c = 1`, `u = 0`, cap, demand and exposure `1`, allotment `0`;
the invariant holds, and the set of that party carries `1 > 0`. -/
theorem cover_nat_needs_hA :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1),
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  intro H
  have hI : Inv (⟨0, 1, fun _ => 0⟩ : Params 1)
      (⟨0, 0, 0, 1, fun _ => 1, fun _ => 1, fun _ => ∅, fun _ => false⟩ : State 1) := by
    refine ⟨fun p => ?_, ?_⟩
    · decide +revert
    · decide
  have := H _ _ hI Finset.univ
  exact absurd this (by decide)

/-- `cover_nat` needs the invariant: exposure `1` past cap `0`, `u = 1`, allotment `0`, the empty set. -/
theorem cover_nat_needs_hI :
    ¬ ∀ (P : Params 1) (s : State 1) (A : Finset (Fin 1)), A.card ≤ P.m →
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  intro H
  have := H ⟨0, 0, fun _ => 1⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => ∅, fun _ => false⟩ ∅ (by decide)
  exact absurd this (by decide)

/-- `cover_real` needs `0 < scale`: at `scale = -1`, with nothing admitted and allotment `5`, the harm `0` meets (H)
and `0 ≤ -5` is false. -/
theorem cover_real_needs_hscale :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1), A.card ≤ P.m → ∀ scale harm : ℝ,
      harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale →
      harm ≤ (s.allot : ℝ) / scale := by
  intro H
  have hI : Inv (⟨0, 0, fun _ => 0⟩ : Params 1)
      (⟨0, 0, 5, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ : State 1) := by
    refine ⟨fun p => ?_, ?_⟩
    · decide +revert
    · decide
  have := H _ _ hI ∅ (by decide) (-1) 0 (by simp)
  norm_num at this

/-- `cover_real` needs (H): a harm of `1` above an allotment of `0`. -/
theorem cover_real_needs_hH :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1), A.card ≤ P.m → ∀ scale harm : ℝ,
      0 < scale → harm ≤ (s.allot : ℝ) / scale := by
  intro H
  have hI : Inv (⟨0, 0, fun _ => 0⟩ : Params 1)
      (⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ : State 1) := by
    refine ⟨fun p => ?_, ?_⟩
    · decide +revert
    · decide
  have := H _ _ hI ∅ (by decide) 1 1 one_pos
  norm_num at this

/-- `open_blocks` needs an outstanding case: a party with none, room under its demand and the cap, is admitted. -/
theorem open_blocks_needs_hp :
    ¬ ∀ (P : Params 1) (s : State 1) (p : Fin 1) (x : ℕ),
      step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  intro H
  have := (H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ 0 0).1
  simp [step] at this

/-- `resolve_keeps_others` needs `k' ≠ k`: a party whose only case `7` is resolved exits. -/
theorem resolve_keeps_others_needs_hk :
    ¬ ∀ (P : Params 1) (s s' : State 1) (p : Fin 1) (k k' : ℕ), k' ∈ s.cases p → step P s (.resolve p k) = some s' →
      ∀ x : ℕ, k' ∈ s'.cases p ∧ step P s' (.admit p x) = none ∧ step P s' (.exit p) = none := by
  intro H
  have := (H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => {7}, fun _ => false⟩
    ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, Function.update (fun _ => {7}) 0 (({7} : Finset ℕ).erase 7), fun _ => false⟩
    0 7 7 (by simp) (by simp [step]) 0).1
  simp at this

/-- `resolve_keeps_others` needs `k'` outstanding before the resolution: a party with case `7` alone, case `7`
resolved; the case `8` is not kept, and the party exits. -/
theorem resolve_keeps_others_needs_hk' :
    ¬ ∀ (P : Params 1) (s s' : State 1) (p : Fin 1) (k k' : ℕ), k' ≠ k → step P s (.resolve p k) = some s' →
      ∀ x : ℕ, k' ∈ s'.cases p ∧ step P s' (.admit p x) = none ∧ step P s' (.exit p) = none := by
  intro H
  have := (H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => {7}, fun _ => false⟩
    ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, Function.update (fun _ => {7}) 0 (({7} : Finset ℕ).erase 7), fun _ => false⟩
    0 7 8 (by decide) (by simp [step]) 0).1
  simp at this

/-- `resolve_keeps_others` needs the resolution accepted: otherwise `s'` is any state, here one with no case. -/
theorem resolve_keeps_others_needs_h :
    ¬ ∀ (P : Params 1) (s s' : State 1) (p : Fin 1) (k k' : ℕ), k' ≠ k → k' ∈ s.cases p →
      ∀ x : ℕ, k' ∈ s'.cases p ∧ step P s' (.admit p x) = none ∧ step P s' (.exit p) = none := by
  intro H
  have := (H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => {7}, fun _ => false⟩
    ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ 0 0 7 (by decide) (by simp) 0).1
  simp at this

/-- `exit_needs_none_outstanding` needs the trace accepted: `[refer 0 1]` leaves case `1` outstanding (the trace with
the exit is refused). -/
theorem exit_needs_none_outstanding_needs_h :
    ¬ ∀ (es : List (Event 1)) (s : State 1) (p : Fin 1), outstanding s.cases es p = ∅ := by
  intro H
  have := H [.refer 0 1] ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ 0
  exact absurd this (by decide)

/-- `gone_blocks` needs the exit flag: a party that has not exited, with no case, is admitted work. -/
theorem gone_blocks_needs_hp :
    ¬ ∀ (P : Params 1) (s : State 1) (p : Fin 1) (x : ℕ), step P s (.admit p x) = none := by
  intro H
  have := H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => false⟩ 0 0
  simp [step] at this

/-! ### The paper's negative control -/

/-- The claim that the kernel accepts the overspending sequence (a second round of `60` when `40` remains) is false. -/
theorem overspend_not_accepted :
    ¬ (run P0 s0 [.newRound 60 4 D1, .newRound 60 4 D1]).isSome = true := by
  decide

/-! ### Mutants of the case guards -/

/-- The guards on cases: a referral under an identifier already outstanding is refused (`noDup`); a resolution of a
case not outstanding is refused (`known`); a resolution removes its case alone (`one`). -/
inductive Guard where
  | noDup
  | known
  | one
  deriving DecidableEq

/-- `step` with the one guard `g` changed: without `noDup` a repeated identifier is accepted (the set is unchanged);
without `known` a resolution of any identifier is accepted; without `one` a resolution of an outstanding case clears
all the party's cases, as the earlier kernel's bit does. Everything else is `step`'s. -/
def stepWithout (g : Guard) (P : Params n) (s : State n) : Event n → Option (State n)
  | .refer p k =>
      if g ≠ .noDup ∧ k ∈ s.cases p then none
      else some { s with cases := Function.update s.cases p (insert k (s.cases p)) }
  | .resolve p k =>
      if g = .known ∨ k ∈ s.cases p then
        some { s with cases := Function.update s.cases p (if g = .one then ∅ else (s.cases p).erase k) }
      else none
  | e => step P s e

/-- `run` over `stepWithout g`. -/
def runWithout (g : Guard) (P : Params n) : State n → List (Event n) → Option (State n)
  | s, [] => some s
  | s, e :: es =>
    match stepWithout g P s e with
    | none => none
    | some s' => runWithout g P s' es

/-- Without `noDup`, two referrals filed under one identifier are closed by one resolution, and the party exits: the
kernel refuses this trace at the second referral (`seeded_refer_twice`). -/
theorem mutant_noDup_exits :
    (runWithout .noDup P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 7, .resolve 1 7, .exit 1]).isSome = true ∧
      (run P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 7, .resolve 1 7, .exit 1]).isNone = true := by
  decide

/-- Without `known`, a resolution naming the wrong case is accepted (the kernel refuses it, `seeded_resolve_unknown`). -/
theorem mutant_known_accepts_unknown :
    (runWithout .known P0 s0 [.newRound 60 4 D1, .refer 1 7, .resolve 1 8]).isSome = true := by
  decide

/-- Without `one`, the trace of two referrals is accepted: two referrals, one resolution, and the party exits with case
`8` unresolved (the kernel refuses it, `seeded_exit_one_of_two`). -/
theorem mutant_one_exits_one_of_two :
    (runWithout .one P0 s0 [.newRound 60 4 D1, .refer 1 7, .refer 1 8, .resolve 1 7, .exit 1]).isSome = true ∧
      outstanding s0.cases [.newRound 60 4 D1, .refer 1 7, .refer 1 8, .resolve 1 7] 1 = {8} := by
  decide

end Veil.KernelCasesControls
