/-
veil: negative controls for `Veil.Stock3`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Stock3Controls.lean` repeats every statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample from the paper's examples. Its docstring names the instance.
-/

import Mathlib
import Veil.Stock2
import Veil.Stock3

open scoped BigOperators
open Matrix

namespace Veil.Stock3Controls

open Veil.Stock2 Veil.Stock3

/-! ## Controls of Proposition 11.5(f) and the text after it -/

/-- **The orbit of (d) is not a bound when effects land late.** One stock with recovery `1/2` and potency `1`: one
unit admitted in step `0` with latest step `1`, landing whole in step `1`, takes the stock to `1` in round `2`, while
the charge of immediate landing, `C(1; 0) = 1/2`, puts the bound of (d) at `1/2`. The charge of (f) with the recorded
latest step, `C(1; 1) = 1`, is attained. So the window in `C(k; Δ)` carries weight. -/
theorem immediate_charge_not_bound :
    ∃ L : ℕ → ℕ → Unit → ℝ, (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + 1 < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + 1), L s j m ≤ (if s = 0 then 1 else 0) * 1) ∧
      ∀ X : ℕ → Unit → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
        delayBound (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) 0 (fun s => if s = 0 then 1 else 0)
            (fun _ => 0) 2 () = 1 / 2 ∧
          X 2 () = 1 ∧
          delayBound (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) 0 (fun s => if s = 0 then 1 else 0)
            (fun _ => 1) 2 () = 1 := by
  sorry

/-- **The weighted register is not the most a sound gate sustains (Proposition 11.5(f), the example).** With every
delay `3`, the gate of (f) admits `210/563` forever (every stock within its threshold at that rate), more than the
`15/109` of the register kept on the weighted stock. -/
theorem weighted_register_not_sharp :
    (∀ i, (210 / 563 : ℝ) * delayG coupledAbarEx coupledBEx 3 i ≤ coupledXEx i) ∧ (15 / 109 : ℝ) < 210 / 563 := by
  sorry

/-- **Folding is not exact (Proposition 11.5(f), the text after it).** In the example with every delay `3`, the
folded gate's rate `1/G'_1` is below `210/563`, a rate the gate of (f) admits forever: folding refuses what some sound
gate admits. -/
theorem fold_not_sharp :
    1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) < 210 / 563 ∧
    (∀ i, (210 / 563 : ℝ) * delayG coupledAbarEx coupledBEx 3 i ≤ coupledXEx i) := by
  sorry

/-! ## Control of Proposition 11.2(3) -/

/-- **The pooled mean age is not the age to carry (Proposition 11.2(3), the worked failover).** In the worked
failover, the rates `0` at `A` and the ramp from `3/25` at `B` (`1/50` in `B`'s round `−9`) lie in `[0, 1]`, rise by
at most `1/100` a round, have aged pooled record exactly `1/100`, and reach `3/25` at `B` in round `1`: above
`3/40`, `B`'s bound `1/50` of part 1 carried forward by the pooled record's mean age `11/2`. -/
theorem pooled_mean_age_not_bound :
    ∃ p : Fin 2 → ℤ → ℝ, (∀ s τ, 0 ≤ p s τ ∧ p s τ ≤ 1) ∧ (∀ s τ, p s (τ + 1) ≤ p s τ + 1 / 100) ∧
      ∑ s, ∑ τ ∈ ({0, -9} : Finset ℤ), failW s τ * p s τ = 1 / 100 ∧
      (1 / 100 : ℝ) / (1 / 2) + 1 / 100 * ((1 + 10) / 2) < p 1 1 := by
  sorry

end Veil.Stock3Controls
