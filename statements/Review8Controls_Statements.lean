/-
veil: negative controls for `Veil.Review8`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review8Controls.lean` repeats every statement word for word. This file
was made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of `Veil.Review8` dropped, or
its conclusion changed to a form a reader might expect.
-/
import Veil.Review8

open scoped BigOperators

namespace Veil.Review8Controls

open Veil Veil.Review8 Veil.Guarantee3

noncomputable section

/-- **`recovery_iff_strict` is strict: `f_N(x) ≤ δ` is not enough.** At `x = 1/2` and `δ = 3/8`, after an event at the
first draw and two clean draws (`N = 2`, `m = 3`, `k = 1 ≤ m·x`), `f_2(1/2) = 3/8 = δ`, and no adapted sequence valid for
every `n` at once lies below `1/2` both after `2` clean draws and after that record. -/
theorem recovery_needs_strict :
    fTwo 2 3 1 (1 / 2) = 3 / 8 ∧
      ¬ ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 2 (fun _ => false) < 1 / 2 ∧
        U 3 (fun i => decide (i = 0)) < 1 / 2 := by
  sorry

/-- **`recovery_iff_strict` needs `x ≥ k/m`.** After a record of two events in two draws (`k/m = 1 > x = 1/2`) and with
`N = 4`, `f_4(1/2) = 5/16 < 3/8`, yet no adapted sequence valid for every `n` at once at `3/8` lies below `1/2` both after
`4` clean draws and after that record: `f_4(1) = 1`. -/
theorem strict_needs_mode :
    fTwo 4 2 2 (1 / 2) < 3 / 8 ∧
      ¬ ∃ U, Adapted U ∧ AnytimeValid (3 / 8) U ∧ U 4 (fun _ => false) < 1 / 2 ∧
        U 2 (fun i => decide (i < 2)) < 1 / 2 := by
  sorry

/-- **`affine_slope_subgrad` needs every demand positive.** With one party of demand `0`, `H(e) = |e|` is convex and
equal on the box `{0}` to the affine function `2e`, but the slope `2` is no subgradient at `0`: `0 + 2·(1 − 0) > |1|`. -/
theorem affine_slope_needs_pos_demand :
    ConvexOn ℝ Set.univ (fun e : Fin 1 → ℝ => |e 0|) ∧
      (∀ e ∈ planBox (fun _ : Fin 1 => (0 : ℝ)), |e 0| = 0 + ∑ p, (fun _ => (2 : ℝ)) p * e p) ∧
      ¬ ∀ e es : Fin 1 → ℝ, es ∈ planBox (fun _ : Fin 1 => (0 : ℝ)) →
        |es 0| + ∑ p, (fun _ => (2 : ℝ)) p * (e p - es p) ≤ |e 0| := by
  sorry

/-- **The cap-only installations do not give the equal share.** At `h = a = q̄ = 2/5`, `h + a ≤ 1`, so
`honest_not_identified_cap` gives the three-seat installations; but no seats and draw chances give an installation in
which the adversary holds the share `2/5` of the draws while the honest seats contribute `4/5`. -/
theorem cap_only_not_equal_share :
    (∃ w : Fin 3 → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧ ∃ I₁ I₂ : Installation 3,
      wAdvWeight w I₁ ≤ 2 / 5 ∧ wAdvWeight w I₂ ≤ 2 / 5 ∧
      wHonestShare w I₁ = 2 / 5 ∧ wAdvShare w I₁ = 2 / 5 ∧ wHonestShare w I₂ = 2 / 5 + 2 / 5 ∧ wAdvShare w I₂ = 0) ∧
      ¬ ∃ (M : ℕ) (w : Fin M → ℝ) (I : Installation M), (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
        wAdvWeight w I = 2 / 5 ∧ wHonestShare w I = 4 / 5 := by
  sorry

/-- **The least over all rules is not the admission charge (`joint_admit_committed`).** In the example of
`joint_reassign_undercharges`, some rules keep both obligations within `2`, but no rule for the newcomer does so with
the first obligation kept on its route. -/
theorem admission_needs_committed :
    (∃ rules : Unit ⊕ Unit → Unit → Fin 2, Panels4.JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) rules) ∧
      ¬ ∃ rN : Unit → Unit → Fin 2, Panels4.JointKeeps 2 (fun _ => (0 : ℝ)) (fun _ (_ : Fin 2) => ()) exElig
        (fun _ j s => exRoute j s) (Sum.elim (fun _ _ => 0) rN) := by
  sorry

/-- **A fresh level at each attempt does not keep it (`attempts_share_level`).** With 20 independent attempts, each
qualifying falsely with chance `(19/20)^59` (no errors in 59 grades at a `5%` error rate), the chance of at least one
false qualification exceeds `3/5` (`examples/validation_program.py`: `0.629979`). The chance is named `q` so that the
statement with its proof replaced by `sorry` elaborates (Lean 4.36 reaches its recursion limit on the closed form). -/
theorem fresh_level_inflates :
    ∀ q : ℝ, q = (19 / 20 : ℝ) ^ 59 → 1 - (1 - q) ^ 20 > 3 / 5 := by
  sorry

end

end Veil.Review8Controls
