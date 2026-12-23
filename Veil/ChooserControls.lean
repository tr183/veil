/-
veil: release 55, negative controls for `Veil.Chooser` (Section 10). PROOFS, 22 December 2026.
The statements are those of statements/ChooserControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Chooser

/-!
# Veil.ChooserControls: negative controls for `Veil.Chooser`

Each control drops a premise of `Veil.Chooser` on a round with one party of unit demand: for refusing all, that refused
work is no riskier outside; for serving all, that the share is at least the escape chance; shares of at most 1; the
premise of the corrected test for coverage; and as many parties as the adversary holds.
-/

open Finset
open Veil.Chooser

namespace Veil.ChooserControls

/-- (helper) The chooser's hazard with one party. -/
theorem one_party (g ib l u uo D e : ℝ) :
    chooserHazard 1 g ib (fun _ : Fin 1 => l) (fun _ => u) (fun _ => uo) (fun _ => D) (fun _ => e) =
      g * (max ib l * e + l * (D - e)) + (u * e + l * uo * (D - e)) := by
  have hc : (1 : ℕ) ≤ Fintype.card (Fin 1) := by simp
  unfold chooserHazard chosen own
  rw [Chooser.topSum_const 1 _ hc]
  simp

/-- **Refusing all needs outside work that is no riskier.** Every refused unit runs outside, where it carries a hazard of
`4` of its own; inside it carries none. Refusing has the hazard `5`, serving `1`. -/
theorem refusing_needs_own :
    chooserHazard 1 1 (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 4) (fun _ => 1) (fun _ => 1) <
      chooserHazard 1 1 (1 / 2) (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 4) (fun _ => 1) (fun _ => 0) := by
  rw [one_party, one_party]; norm_num

/-- **Serving all needs a share of at least the escape chance.** Nothing refused runs outside, and a served unit escapes
with chance `1/2`: serving has the hazard `1/2`, refusing `0`. -/
theorem serving_needs_share :
    chooserHazard 1 1 (1 / 2) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) <
      chooserHazard 1 1 (1 / 2) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  rw [one_party, one_party]; norm_num

/-- **`refusing_never_riskier` needs shares of at most `1`.** If each refused unit ran twice outside, refusing would have
the hazard `2` and serving `1`, though a unit is as risky outside as inside. -/
theorem refusing_needs_share_at_most_one :
    chooserHazard 1 0 0 (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) <
      chooserHazard 1 0 0 (fun _ : Fin 1 => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  rw [one_party, one_party]; norm_num

/-- **The printed test needs a low share.** One party, `γ = 1`, both escape chances `1/2`, no own hazard inside and `4`
outside; the shares are `3/4` and `1`. V's share is above the switch `1/10`, and V is the safer: `3/4` against `1`. -/
theorem printed_test_needs_low_share :
    leastValue 1 1 1 0 4 (1 / 2) (3 / 4) < leastValue 1 1 1 0 4 (1 / 2) 1 ∧
      ¬ (3 / 4 : ℝ) < ((1 : ℕ) * 1 * (1 / 2) + (1 : ℕ) * 0) / ((1 : ℕ) * 1 + (1 : ℕ) * 4) := by
  constructor
  · unfold leastValue; norm_num
  · norm_num

/-- **`switch_chooser` needs as many parties as the adversary holds.** With one party and `m = 2` no set of two parties
exists, and the deliberate term is `0` by convention. Serving then has the smaller hazard, `0` against `1`, and the
printed inequality says otherwise. -/
theorem switch_needs_parties :
    chooserHazard 2 1 1 (fun _ : Fin 1 => 1 / 2) (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) <
        chooserHazard 2 1 1 (fun _ : Fin 1 => 1 / 2) (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 0) ∧
      ¬ ((2 : ℕ) : ℝ) * 1 * max 1 (1 / 2) + 0 < 1 / 2 * ((2 : ℕ) * 1 + 2) := by
  constructor
  · unfold chooserHazard chosen own
    rw [Chooser.topSum_of_lt _ (by simp), Chooser.topSum_of_lt _ (by simp)]
    simp
  · norm_num

end Veil.ChooserControls
