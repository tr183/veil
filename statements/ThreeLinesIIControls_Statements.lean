/-
veil: negative controls for `Veil.ThreeLinesII`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/ThreeLinesIIControls.lean` repeats every definition and statement
word for word. This file was made from the proof file by replacing each proof with `sorry`.
-/
import Veil.ThreeLinesII

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.ThreeLinesIIControls

open Veil.ThreeLinesII

/-- (helper) The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- (helper) Each side of the fair coin has chance one half. -/
theorem coin_true : coin {true} = 1 / 2 := by
  sorry

/-- (helper) Each side of the fair coin has chance one half. -/
theorem coin_false : coin {false} = 1 / 2 := by
  sorry

/-- **Control for `nested_attains`: without nesting the Fréchet bound need not be attained.** On the fair coin, lines
that fail on `{true}`, on `{false}` and always fail all together with chance `0`, below the least of their chances,
`1/2`. -/
theorem frechet_not_attained_without_nesting :
    coin ({true} ∩ {false} ∩ Set.univ) < min (coin {true}) (min (coin {false}) (coin Set.univ)) := by
  sorry

/-- **Control for `lines_multiply`: bounds on each line alone do not multiply.** On the fair coin, three lines that fail
together on `{true}` each fail with chance `1/2`, and all three fail together with chance `1/2`, above
`(1/2)^3`: the conditional bounds of `lines_multiply` (each line given the others' failure) are needed. -/
theorem multiply_needs_conditional_bounds :
    coin.real {true} ≤ 1 / 2 ∧ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) < coin.real ({true} ∩ {true} ∩ {true}) := by
  sorry

/-- **Control for `certain_iff_not_summable`: the hazards must stay below one.** On the point mass at `true`, a harm
in round `0` for certain (hazard `1`) and none after (hazard `0`) has exact hazards whose sum is finite, and yet a harm
is certain. -/
theorem exact_hazard_needs_lt_one :
    let G : ℕ → Set Bool := fun t => if t = 0 then Set.univ else ∅
    let q : ℕ → ℝ := fun t => if t = 0 then 1 else 0
    (∀ t, (Measure.dirac true).real (G t ∩ Free G t) = q t * (Measure.dirac true).real (Free G t)) ∧
      Summable q ∧ Measure.dirac true {ω | ∀ t, ω ∉ G t} = 0 := by
  sorry

end Veil.ThreeLinesIIControls
