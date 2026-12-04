/-
veil: negative controls for `Veil.Kernel`. PROOFS, 4 December 2026.
The statements are those of statements/KernelControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Kernel

open scoped BigOperators

namespace Veil.KernelControls

open Veil.Kernel

variable {n : ℕ}

/-! ### Premises -/

/-- `run_spent_le` needs a fresh ledger: with `5` already allotted and `0` remaining, the empty trace ends with
`spent = 5 > 0`. -/
theorem run_spent_le_needs_h0 :
    ¬ ∀ (P : Params 1) (es : List (Event 1)) (s s' : State 1), run P s es = some s' → s'.spent ≤ s.remaining := by
  intro H
  have := H ⟨0, 0, fun _ => 0⟩ [] ⟨0, 5, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩ _ rfl
  exact absurd this (by decide)

/-- `step_inv` needs the invariant before the step: an accepted referral keeps exposure `1` past cap `0`. -/
theorem step_inv_needs_hI :
    ¬ ∀ (P : Params 1) (s s' : State 1) (e : Event 1), step P s e = some s' → Inv P s' := by
  intro H
  have := H ⟨0, 0, fun _ => 1⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => false, fun _ => false⟩ _ (.refer 0) rfl
  exact absurd (this.1 0) (by decide)

/-- `run_inv` needs the invariant at the start: the empty trace from a state outside it. -/
theorem run_inv_needs_hI :
    ¬ ∀ (P : Params 1) (es : List (Event 1)) (s s' : State 1), run P s es = some s' → Inv P s' := by
  intro H
  have := H ⟨0, 0, fun _ => 1⟩ [] ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => false, fun _ => false⟩ _ rfl
  exact absurd (this.1 0) (by decide)

/-- `cover_nat` needs `|A| ≤ m`: one party, `m = 0`, `c = 1`, `u = 0`, cap, demand and exposure `1`, allotment `0`;
the invariant holds, and the set of that party carries `1 > 0`. -/
theorem cover_nat_needs_hA :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1),
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  intro H
  have hI : Inv (⟨0, 1, fun _ => 0⟩ : Params 1)
      (⟨0, 0, 0, 1, fun _ => 1, fun _ => 1, fun _ => false, fun _ => false⟩ : State 1) := by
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
  have := H ⟨0, 0, fun _ => 1⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 1, fun _ => false, fun _ => false⟩ ∅ (by decide)
  exact absurd this (by decide)

/-- `cover_real` needs `0 < scale`: at `scale = -1`, with nothing admitted and allotment `5`, the harm `0` meets (H)
and `0 ≤ -5` is false. -/
theorem cover_real_needs_hscale :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1), A.card ≤ P.m → ∀ scale harm : ℝ,
      harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale →
      harm ≤ (s.allot : ℝ) / scale := by
  intro H
  have hI : Inv (⟨0, 0, fun _ => 0⟩ : Params 1)
      (⟨0, 0, 5, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩ : State 1) := by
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
      (⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩ : State 1) := by
    refine ⟨fun p => ?_, ?_⟩
    · decide +revert
    · decide
  have := H _ _ hI ∅ (by decide) 1 1 one_pos
  norm_num at this

/-- `held_blocks` needs the hold: a party that is not held is admitted work within its demand and the cap. -/
theorem held_blocks_needs_hp :
    ¬ ∀ (P : Params 1) (s : State 1) (p : Fin 1) (x : ℕ),
      step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  intro H
  have := (H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩ 0 0).1
  simp [step] at this

/-- `gone_blocks` needs the exit flag: a party that has not exited (nor is held) is admitted work. -/
theorem gone_blocks_needs_hp :
    ¬ ∀ (P : Params 1) (s : State 1) (p : Fin 1) (x : ℕ), step P s (.admit p x) = none := by
  intro H
  have := H ⟨0, 0, fun _ => 0⟩ ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩ 0 0
  simp [step] at this

/-! ### The paper's negative control -/

/-- The claim that the kernel accepts the overspending sequence (a second round of `60` when `40` remains) is false. -/
theorem overspend_not_accepted :
    ¬ (run P0 s0 [.newRound 60 4 D1, .newRound 60 4 D1]).isSome = true := by
  decide

/-! ### Mutants: each guard of the step is exercised -/

/-- The guards of `step`: the allotment within what remains, the cap's cost within the allotment, the exposure within
the demand and the cap, no admission while held, no admission once gone, no exit while held. -/
inductive Guard where
  | remaining
  | capCost
  | within
  | heldAdmit
  | gone
  | heldExit
  deriving DecidableEq

/-- `step` with the one guard `g` removed (that conjunct always passes); everything else is `step`'s. -/
def stepWithout (g : Guard) (P : Params n) (s : State n) : Event n → Option (State n)
  | .newRound a θ D =>
      if (g = .remaining ∨ a ≤ s.remaining) ∧ (g = .capCost ∨ capCost P θ D ≤ a) then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, cap := θ, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if (g = .heldAdmit ∨ s.held p = false) ∧ (g = .gone ∨ s.gone p = false) ∧
          (g = .within ∨ s.exp p + x ≤ min (s.dem p) s.cap) then
        some { s with exp := Function.update s.exp p (s.exp p + x) }
      else none
  | .refer p => some { s with held := Function.update s.held p true }
  | .resolve p => some { s with held := Function.update s.held p false }
  | .exit p =>
      if g = .heldExit ∨ s.held p = false then some { s with gone := Function.update s.gone p true } else none

/-- `run` over `stepWithout g`. -/
def runWithout (g : Guard) (P : Params n) : State n → List (Event n) → Option (State n)
  | s, [] => some s
  | s, e :: es =>
    match stepWithout g P s e with
    | none => none
    | some s' => runWithout g P s' es

/-- (helper) An option that maps to `some true` under a Boolean test holds a value that passes it. -/
theorem exists_of_map {α : Type} {o : Option α} {f : α → Bool} (h : o.map f = some true) :
    ∃ s, o = some s ∧ f s = true := by
  cases o with
  | none => simp at h
  | some s => exact ⟨s, rfl, by simpa using h⟩

/-- Without the guard on what remains, the overspending sequence is accepted and `120` is allotted from a ledger of
`100`: the spend bound `run_spent_le` fails. -/
theorem mutant_remaining_overspends :
    ∃ s, runWithout .remaining P0 s0 [.newRound 60 4 D1, .newRound 60 4 D1] = some s ∧ s0.remaining < s.spent := by
  obtain ⟨s, hs, hf⟩ := exists_of_map (f := fun s => decide (s0.remaining < s.spent))
    (o := runWithout .remaining P0 s0 [.newRound 60 4 D1, .newRound 60 4 D1]) (by decide)
  exact ⟨s, hs, of_decide_eq_true hf⟩

/-- Without the guard on the cap's cost, an allotment of `50` at cap `4` (cost `52`) is accepted; after `4` is
admitted to each party, the two parties `{0, 2}` carry `3·8 + 28 = 52 > 50`: cover fails. -/
theorem mutant_capCost_breaks_cover :
    ∃ s, runWithout .capCost P0 s0 [.newRound 50 4 D1, .admit 0 4, .admit 1 4, .admit 2 4] = some s ∧
      ({0, 2} : Finset (Fin 3)).card ≤ P0.m ∧
      s.allot < P0.c * ∑ p ∈ ({0, 2} : Finset (Fin 3)), s.exp p + ∑ p, P0.u p * s.exp p := by
  obtain ⟨s, hs, hf⟩ := exists_of_map
    (f := fun s => decide (s.allot < P0.c * ∑ p ∈ ({0, 2} : Finset (Fin 3)), s.exp p + ∑ p, P0.u p * s.exp p))
    (o := runWithout .capCost P0 s0 [.newRound 50 4 D1, .admit 0 4, .admit 1 4, .admit 2 4]) (by decide)
  exact ⟨s, hs, by decide, of_decide_eq_true hf⟩

/-- Without the guard on exposure, `3 + 2` is admitted to a party at cap `4`: the invariant fails. -/
theorem mutant_within_breaks_inv :
    ∃ s, runWithout .within P0 s0 [.newRound 60 4 D1, .admit 0 3, .admit 0 2] = some s ∧ ¬ Inv P0 s := by
  obtain ⟨s, hs, hf⟩ := exists_of_map (f := fun s => decide (min (s.dem 0) s.cap < s.exp 0))
    (o := runWithout .within P0 s0 [.newRound 60 4 D1, .admit 0 3, .admit 0 2]) (by decide)
  exact ⟨s, hs, fun hI => absurd (hI.1 0) (not_le.mpr (of_decide_eq_true hf))⟩

/-- Without the hold on admission, a party with a referral pending is admitted work. -/
theorem mutant_heldAdmit_admits_pending :
    ∃ s, runWithout .heldAdmit P0 s0 [.newRound 60 4 D1, .refer 1, .admit 1 1] = some s ∧ s.held 1 = true ∧
      0 < s.exp 1 := by
  obtain ⟨s, hs, hf⟩ := exists_of_map (f := fun s => decide (s.held 1 = true ∧ 0 < s.exp 1))
    (o := runWithout .heldAdmit P0 s0 [.newRound 60 4 D1, .refer 1, .admit 1 1]) (by decide)
  exact ⟨s, hs, of_decide_eq_true hf⟩

/-- Without the exit flag on admission, a party that has exited is admitted work. -/
theorem mutant_gone_admits_gone :
    ∃ s, runWithout .gone P0 s0 [.newRound 60 4 D1, .exit 0, .admit 0 1] = some s ∧ s.gone 0 = true ∧
      0 < s.exp 0 := by
  obtain ⟨s, hs, hf⟩ := exists_of_map (f := fun s => decide (s.gone 0 = true ∧ 0 < s.exp 0))
    (o := runWithout .gone P0 s0 [.newRound 60 4 D1, .exit 0, .admit 0 1]) (by decide)
  exact ⟨s, hs, of_decide_eq_true hf⟩

/-- Without the hold on exit, a party with a referral pending exits. -/
theorem mutant_heldExit_exits_pending :
    ∃ s, runWithout .heldExit P0 s0 [.newRound 60 4 D1, .refer 1, .exit 1] = some s ∧ s.held 1 = true ∧
      s.gone 1 = true := by
  obtain ⟨s, hs, hf⟩ := exists_of_map (f := fun s => decide (s.held 1 = true ∧ s.gone 1 = true))
    (o := runWithout .heldExit P0 s0 [.newRound 60 4 D1, .refer 1, .exit 1]) (by decide)
  exact ⟨s, hs, of_decide_eq_true hf⟩

end Veil.KernelControls
