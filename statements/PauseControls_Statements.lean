/-
veil: release 55, negative controls for `Veil.Pause` (Section 10). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/PauseControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Pause

/-!
# Veil.PauseControls: negative controls for `Veil.Pause`

What `pause_better_iff` needs, and what it does not. It needs a generation with the work to be worth something,
`0 < v + b`, and some generation at stake; it does not need the work to bring a gain. `endless_is_not_one_round` shows
the distinction on which Section 10 turns.
-/

open Veil.Pause

namespace Veil.PauseControls

/-- **A gain is not needed.** With `v = 2` the work costs a generation `b = -1`. The threshold `b / (v + b)` is `-1`, below
every chance, and the pause is worth more even at `P = 0`: the two sides agree. -/
theorem gain_not_needed :
    (1 - 0 : ℝ) * (1 * 2 + 1 * -1) < 1 * 2 ∧ (-1 : ℝ) / (2 + -1) < 0 ∧ ¬ (0 : ℝ) < -1 := by
  sorry

/-- **`0 < v + b` is needed.** With `v = 1` and `b = -2` a generation with the work is worth less than nothing. At `P = 0`
the pause is worth more; the threshold `b / (v + b)` is `2`, and the two sides disagree. -/
theorem pause_needs_worth :
    (1 - 0 : ℝ) * (1 * 1 + 1 * -2) < 1 * 1 ∧ ¬ (-2 : ℝ) / (1 + -2) < 0 := by
  sorry

/-- **Some generation must be at stake.** With `N = 0` both sides are worth nothing, at every chance. -/
theorem pause_needs_generations :
    ¬ (1 - 1 : ℝ) * (0 * 1 + 0 * 1) < 0 * 1 ∧ (1 : ℝ) / (1 + 1) < 1 := by
  sorry

/-- **`refuse_one_iff` needs a total above zero.** With `v = 1`, `N = 1`, and `b = -2`, refusing is worth more at `P = 0`;
the threshold is `2`. -/
theorem refuse_one_needs_worth :
    (1 - 0 : ℝ) * (1 * 1 + -2) < 1 * 1 ∧ ¬ (-2 : ℝ) / (1 * 1 + -2) < 0 := by
  sorry

/-- **Refusing forever is not refusing one round.** Ten generations, each worth `1` without the work and `2` with it, and
a chance `1/4` of a catastrophe. Refusing one generation's work is worth more than doing it, `10` against `33/4`; refusing
the work of all ten is worth less, `10` against `15`. -/
theorem endless_is_not_one_round :
    (1 - 1 / 4 : ℝ) * (10 * 1 + 1) < 10 * 1 ∧ (10 : ℝ) * 1 < (1 - 1 / 4) * (10 * 1 + 10 * 1) := by
  sorry

end Veil.PauseControls
