/-
veil: negative controls for `Veil.LedgerForever`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/LedgerForeverControls.lean` repeats every definition and statement word
for word. Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.LedgerForever

open scoped BigOperators ENNReal NNReal

namespace Veil.LedgerForeverControls

open Veil Veil.LedgerForever Veil.Viability

noncomputable section

/-- (definition) The process with one outcome, which occurs every round. -/
def one : Process Unit where
  law _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

/-! ### Premises -/

/-- `ledger_ever` needs the spending rule: one outcome, a harm in every round, the certificate always holding, the
allotment `1` covering each round's hazard `1`, and allowance `L₀ = 0`. The chance of a harm ever is `1`, while the
certificate never fails and the allowance is `0`. -/
theorem ledger_ever_needs_hspend :
    ¬ ∀ (P : Process Unit) (harm : List Unit → Unit → Bool) (G : List Unit → Bool) (L₀ : ℝ) (a : List Unit → ℝ),
      (∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) →
      ∀ h, Reach P h → G h = true → harmEver P harm h ≤ failEver P G h + remaining L₀ a h := by
  sorry

/-- `ledger_total_ever` needs the failure chances to be summable: one outcome; the certificate holds at the start and
fails after the first round (chance `1 ≤ ε 0`, with `ε ≡ 1`); a harm in every round after the first; allotments and
allowance `0`. The chance of a harm ever is `1`, while `∑' t, ε t` is `0` (Lean's value for a series that does not
converge) and `L₀ = 0`: without summability the sum is not a bound. -/
theorem ledger_total_ever_needs_hsum :
    ¬ ∀ (P : Process Unit) (harm : List Unit → Unit → Bool) (G : List Unit → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ) (ε : ℕ → ℝ),
      (∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h) →
      (∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) →
      (∀ t, 0 ≤ ε t) →
      (∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length) →
      G [] = true →
      harmEver P harm [] ≤ (∑' t, ε t) + L₀ := by
  sorry

/-- `strata_debit_round` needs the stratum law in `W`: two strata of chance `1/2` each, the harm in the second (its
hazard `u = 1`), none in the first (`u = 0`), and `W` the single law that puts all weight on the first. Every law in
`W` asks for `0`, so `a = 0` passes the check, while the joint chance of the harm is `1/2`. -/
theorem strata_debit_needs_hW :
    ¬ ∀ (P : Bool → ℝ) (Z : Bool → Bool) (j : Bool → ℝ) (u : Bool → ℝ) (W : Set (Bool → ℝ)) (a : ℝ),
      (∀ z, ∑ ω, (if Z ω = z then P ω * j ω else 0) ≤ u z * ∑ ω, (if Z ω = z then P ω else 0)) →
      (∀ w ∈ W, ∑ z, w z * u z ≤ a) →
      ∑ ω, P ω * j ω ≤ a := by
  sorry

/-! ### Conclusions -/

/-- `seq_viable_iff` is not the round check: with only the pause on the menu, the schedule that carries hazard `1` in
every round passes the check of the first round against allowance `1` (`r 0 ≤ 1`), yet it is not viable, since what
it carries over all rounds is unbounded. -/
theorem seq_round_check_admits_endless :
    ∃ (r : ℕ → ℝ≥0) (ℓ : ℝ≥0), r 0 ≤ ℓ ∧ ¬ Viable (seqGame (fun _ => {0})) r ℓ := by
  sorry

/-- `ledger_ever` bounds the chance ever, not only the chance within each `T`: one outcome, a harm in the first
round, the certificate always holding, allotment `1` from allowance `1`. The bound `harmEver ≤ 0 + 1` holds with
equality, so it cannot be lowered to the allowance left after the first round (`0`). -/
theorem ledger_ever_tight :
    harmEver one (fun _ _ => true) [] =
      failEver one (fun _ => true) [] + remaining (1 : ℝ) (fun _ : List Unit => 1) [] := by
  sorry

end

end Veil.LedgerForeverControls
