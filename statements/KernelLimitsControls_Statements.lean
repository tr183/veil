/-
veil: negative controls for `Veil.KernelLimits`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/KernelLimitsControls.lean` repeats every statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.KernelLimits

open scoped BigOperators

namespace Veil.KernelLimitsControls

open Veil.Kernel (Params)
open Veil.KernelLimits

variable {n : ℕ}

/-! ### Premises -/

/-- `run_spent_le` needs a fresh ledger: with `5` already allotted and `0` remaining, the empty trace ends with
`spent = 5 > 0`. -/
theorem run_spent_le_needs_h0 :
    ¬ ∀ (P : Params 1) (es : List (Event 1)) (s s' : State 1), run P s es = some s' → s'.spent ≤ s.remaining := by
  sorry

/-- `step_inv` needs the invariant before the step: an accepted referral keeps exposure `1` past limit `0`. -/
theorem step_inv_needs_hI :
    ¬ ∀ (P : Params 1) (s s' : State 1) (e : Event 1), step P s e = some s' → Inv P s' := by
  sorry

/-- `cover_nat` needs `|A| ≤ m`: one party, `m = 0`, `c = 1`, `u = 0`, threshold, limit, demand and exposure `1`,
allotment `0` (the certificate is `1·(0·1 + (1 − 1)⁺) = 0`); the invariant holds, and the set of that party carries
`1 > 0`. -/
theorem cover_nat_needs_hA :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1),
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  sorry

/-- `cover_nat` needs the invariant: exposure `1` past limit `0`, `u = 1`, allotment `0`, the empty set. -/
theorem cover_nat_needs_hI :
    ¬ ∀ (P : Params 1) (s : State 1) (A : Finset (Fin 1)), A.card ≤ P.m →
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  sorry

/-- `cover_real` needs `0 < scale`: at `scale = -1`, with nothing admitted and allotment `5`, the harm `0` meets (H)
and `0 ≤ -5` is false. -/
theorem cover_real_needs_hscale :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1), A.card ≤ P.m → ∀ scale harm : ℝ,
      harm ≤ ((P.c : ℝ) * ∑ p ∈ A, (s.exp p : ℝ) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale →
      harm ≤ (s.allot : ℝ) / scale := by
  sorry

/-- `cover_real` needs (H): a harm of `1` above an allotment of `0`. -/
theorem cover_real_needs_hH :
    ¬ ∀ (P : Params 1) (s : State 1), Inv P s → ∀ A : Finset (Fin 1), A.card ≤ P.m → ∀ scale harm : ℝ,
      0 < scale → harm ≤ (s.allot : ℝ) / scale := by
  sorry

/-- `held_blocks` needs the hold: a party that is not held is admitted work within its demand and its limit. -/
theorem held_blocks_needs_hp :
    ¬ ∀ (P : Params 1) (s : State 1) (p : Fin 1) (x : ℕ),
      step P s (.admit p x) = none ∧ step P s (.exit p) = none := by
  sorry

/-- `lp_complete` needs `m ≤ n`: one party, `m = 2`, `c = 1`, `u = 0`, limit `1`, allotment `0`. `Top_2` of one party
is `0` by convention, so the true cost `0` is within the allotment, but the certificate `2·θ + (1 − θ)⁺` is at least
`1` at every threshold. -/
theorem lp_complete_needs_hm :
    ¬ ∀ (P : Params 1) (e : Fin 1 → ℕ) (a : ℕ),
      (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ) →
      ∃ θ, lpCost P θ e ≤ a := by
  sorry

/-! ### Conclusions a reader might expect -/

/-- One common cap does not admit every plan within the allotment: the three-tier plan `E2` has true certified hazard
`26` (its certificate at threshold `2`), and no cap `θ` and demands `D` with `E2 ≤ min (D, θ)` have
`Veil.Kernel.capCost` within `26` (the cap must be at least `6`, and then the cost is at least `30`). This is the gap
`Veil.KernelLimits` closes. -/
theorem common_cap_not_complete :
    ¬ ∀ (P : Params 4) (e : Fin 4 → ℕ) (a : ℕ),
      (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ) →
      ∃ θ D, Kernel.capCost P θ D ≤ a ∧ ∀ p, e p ≤ min (D p) θ := by
  sorry

/-- The threshold `0` does not always pass: the plan `E2`, of true certified hazard `26`, has certificate `30` at
threshold `0`. Completeness needs the threshold chosen (the `m`-th largest limit). -/
theorem zero_threshold_not_complete :
    ¬ ∀ (P : Params 4) (e : Fin 4 → ℕ) (a : ℕ),
      (P.c : ℝ) * topSum P.m (fun p => (e p : ℝ)) + ∑ p, (P.u p : ℝ) * (e p : ℝ) ≤ (a : ℝ) →
      lpCost P 0 e ≤ a := by
  sorry

/-- The certificate's excess term carries weight: a check of only `c·m·θ + Σ_p u p · e p` within the allotment, with
every exposure within its limit, does not give cover. One party, `m = 1`, `c = 1`, `u = 0`, threshold `0`, limit,
demand and exposure `1`, allotment `0`: the party carries `1 > 0`. -/
theorem excess_term_needed :
    ¬ ∀ (P : Params 1) (s : State 1), (∀ p, s.exp p ≤ min (s.dem p) (s.lim p)) →
      P.c * P.m * s.thr + ∑ p, P.u p * s.lim p ≤ s.allot → ∀ A : Finset (Fin 1), A.card ≤ P.m →
      P.c * ∑ p ∈ A, s.exp p + ∑ p, P.u p * s.exp p ≤ s.allot := by
  sorry

/-! ### The paper's negative control -/

/-- The claim that the kernel accepts the overspending sequence (a second round of `80` when `74` remains) is false. -/
theorem overspend_not_accepted :
    ¬ (run P1 s1 [.newRound 26 2 E2 D2, .newRound 80 2 E2 D2]).isSome = true := by
  sorry

end Veil.KernelLimitsControls
