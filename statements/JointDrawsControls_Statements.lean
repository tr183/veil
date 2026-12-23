/-
veil: release 57, negative controls for `Veil.JointDraws` (from independent or successive events to the products that
Sections 7, 8, 11, and 13 use). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/JointDrawsControls.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
import Mathlib
import Veil.JointDraws

/-!
# Veil.JointDrawsControls: what the premises of the products are for

1. Two authorizers that err together: each passes with chance `1/2`, both with chance `1/2`, not `1/4`
   (`same_error_breaks_product`). So the independence that Proposition 7.1 asks for outside blind rounds is needed.
2. Rounds that harm by one cause: every round harms with chance `1/2`, a sum without end, and no harm ever comes with
   chance `1/2` (`one_cause_harms`). So `p t` in Proposition 11.13 is the chance given no harm before.
3. Honest authorizers that pass every attempt and no plant: the bound of Proposition 7.2 is zero and the attempt passes
   (`plants_need_alike`).
4. A draw that sees the verdicts: each seat passes with chance `1/2` and is drawn with chance `1/2`, and the seat drawn
   always passes (`draw_needs_independence`).
5. An excuse that comes exactly when a finding does sets every finding aside, though its chance is that of a finding
   (`excuse_needs_independence`).
6. The premises can be met: a panel of `k` independent seats for every `k` and pass chance (`mixed_panel_met`), and a
   bad party removed with a constant chance (`excused_met`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.JointDraws

namespace Veil.JointDrawsControls

/-- (definition) A fair coin's chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) A fair coin shows either side with chance `1/2`. -/
theorem half_side (b : Bool) : (BlindRace.coin half).real {b} = 1 / 2 := by
  sorry

/-- **Authorizers that err together.** On one fair coin two authorizers each pass with chance `1/2`, and both with
chance `1/2`, above the product `1/4`; they are not independent. -/
theorem same_error_breaks_product : ∃ A : Fin 2 → Set Bool,
    (∀ i, (BlindRace.coin half).real (A i) = 1 / 2) ∧ (BlindRace.coin half).real (⋂ i, A i) = 1 / 2 ∧
      ∏ i, (BlindRace.coin half).real (A i) = 1 / 4 ∧ ¬ iIndepSet A (BlindRace.coin half) := by
  sorry

/-- **Rounds that harm by one cause.** On one fair coin every round harms with chance `1/2`, so the rounds' own chances
have no finite sum, and yet no harm comes in the first `T` rounds with chance at least `1/2`, whatever `T` is. -/
theorem one_cause_harms : ∃ H : ℕ → Set Bool, (∀ t, (BlindRace.coin half).real (H t) = 1 / 2) ∧
    (¬ Summable fun t => (BlindRace.coin half).real (H t)) ∧
      ∀ T, 1 / 2 ≤ (BlindRace.coin half).real (noneBefore H T) := by
  sorry

/-- **Plants that honest authorizers catch and attempts that they pass.** Without the premise that honest authorizers
pass an attempt and a plant alike, every other premise of `plants_certify_events` holds, no seat is the adversary's, the
bound is zero, and the attempt passes for certain. -/
theorem plants_need_alike : ∃ (V A Pl : Fin 1 → Set Bool) (π : ℕ → ℝ),
    IndepGiven ⊥ A (BlindRace.coin half) ∧ IndepGiven ⊥ Pl (BlindRace.coin half) ∧
      (∀ i, ∀ᵐ ω ∂BlindRace.coin half, ((BlindRace.coin half)⟦V i|⊥⟧) ω ≤ 0) ∧
      (∀ S : Finset (Fin 1), (BlindRace.coin half).real (⋂ i ∈ S, Pl i) = π #S) ∧
      ∑ j ∈ range (Fintype.card (Fin 1) + 1),
        ((Fintype.card (Fin 1)).choose j : ℝ) * 0 ^ (Fintype.card (Fin 1) - j) * π j = 0 ∧
      (BlindRace.coin half).real (⋂ i, A i) = 1 := by
  sorry

/-- **A draw that sees the verdicts.** Of two seats one passes, a fair coin deciding which. A draw that takes each seat
with chance `1/2`, but always the one that passes, lets the attempt through for certain; the average over the two seats
is `1/2`. -/
theorem draw_needs_independence : ∃ (D : Bool → Finset Bool) (E : Finset Bool → Set Bool),
    (∀ S ∈ (univ : Finset Bool).powersetCard 1,
      (BlindRace.coin half).real {ω | D ω = S} = 1 / ((Fintype.card Bool).choose 1 : ℝ)) ∧
    (BlindRace.coin half).real {ω | ω ∈ E (D ω)} = 1 ∧
      (∑ S ∈ (univ : Finset Bool).powersetCard 1, (BlindRace.coin half).real (E S)) /
        ((Fintype.card Bool).choose 1 : ℝ) = 1 / 2 := by
  sorry

/-- **An excuse that knows of the finding.** On one fair coin a finding comes with chance `1/2` and an excuse with
chance `1/2`, always together: no finding survives, though the text's `(1 − πx) κx`, for an excuse independent of the
finding, would be `1/4`. -/
theorem excuse_needs_independence : ∃ X Z : Set Bool, (BlindRace.coin half).real X = 1 / 2 ∧
    (BlindRace.coin half).real Z = 1 / 2 ∧ (BlindRace.coin half).real (X \ Z) = 0 ∧
      (1 - (BlindRace.coin half).real Z) * (BlindRace.coin half).real X = 1 / 4 := by
  sorry

/-- **Independent seats, for every number of them.** `k` seats that each pass with chance `p`, independently, with no
blind round and no adversarial seat, meet every premise of `MixedPanel`. -/
theorem mixed_panel_met (k : ℕ) (p : unitInterval) :
    MixedPanel (LedgerSpace.coins p) ∅ (fun _ : Fin k => ∅) (fun i => {ω | ω i = true}) 0 0 p := by
  sorry

/-- **A bad party removed with a constant chance.** Findings on its declines that come with chance `p` a round, whatever
came before, with no other cause and no excuse, meet every premise of `Excused`. -/
theorem excused_met (p : unitInterval) :
    Excused (LedgerSpace.coins p) (BlindRace.past Bool) (fun _ => ∅) (fun t => {ω | ω t = true}) (fun _ => ∅)
      0 p 0 := by
  sorry

end Veil.JointDrawsControls
