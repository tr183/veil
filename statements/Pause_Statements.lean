/-
veil: release 55, a pause without end against work whose value grows with the generations (Section 10, "Risk
aversion"). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/Pause.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.Pause: a pause without end against work whose value grows with the generations

"Refusing forever is a choice" in Section 10 of version 5. `N` generations are each worth `v` without the work and
`v + b` with it. A catastrophe counts as the loss of them all, whenever it comes, and the pause as safe; both favor the
pause. `P` is the work's chance of a catastrophe over all `N` generations.

1. `pause_better_iff`: the pause is worth more exactly when `P` exceeds `b / (v + b)`, whatever `N` is. The one premise on
   the values is `0 < v + b`: that the work brings a gain, `0 < b`, is not needed.
2. `refuse_one_iff`, `refuse_one_threshold_tendsto`: when one generation's work is in question, the threshold is
   `b / (N v + b)`, which tends to zero as the generations at stake grow.
3. `no_gain_prefers_pause`: for a position that gains nothing from the work the threshold is zero.
-/

namespace Veil.Pause

/-- **Refusing forever.** The pause, worth `N v`, is worth more than the work, worth `(1 - P) (N v + N b)`, exactly when
`P` exceeds `b / (v + b)`. The number of generations does not enter. The paper prints it for `v > 0` and `b > 0`; all
that is needed of the two is that a generation with the work is worth something, `0 < v + b`. -/
theorem pause_better_iff {v b N : ℝ} (hvb : 0 < v + b) (hN : 0 < N) (P : ℝ) :
    (1 - P) * (N * v + N * b) < N * v ↔ b / (v + b) < P := by
  sorry

/-- **Refusing one generation's work.** When only one generation's work is in question, and `N` generations are at
stake, the threshold is `b / (N v + b)`. -/
theorem refuse_one_iff {v b N : ℝ} (hv : 0 < v) (hb : 0 < b) (hN : 0 < N) (P : ℝ) :
    (1 - P) * (N * v + b) < N * v ↔ b / (N * v + b) < P := by
  sorry

/-- **That threshold vanishes.** It tends to zero as the number of generations at stake grows. -/
theorem refuse_one_threshold_tendsto {v b : ℝ} (hv : 0 < v) :
    Filter.Tendsto (fun N : ℕ => b / ((N : ℝ) * v + b)) Filter.atTop (nhds 0) := by
  sorry

/-- **No gain.** A position that gains nothing from the work (`b = 0`) prefers the pause at every positive chance. -/
theorem no_gain_prefers_pause {v N P : ℝ} (hv : 0 < v) (hN : 0 < N) (hP : 0 < P) :
    (1 - P) * (N * v + N * 0) < N * v := by
  sorry

end Veil.Pause
