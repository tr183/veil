/-
veil: release 56, negative controls for `Veil.CaptureHorizon` (Proposition 10.24). PROOFS, 23 December 2026.
The statements are those of statements/CaptureHorizonControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.CaptureHorizon

/-!
# Veil.CaptureHorizonControls: what the capture charge leaves out, and what it needs

1. `after_the_horizon_uncovered`: a capture after the horizon is not covered by Proposition 10.24(e).
2. `given_the_capture_needed`: `h_f` must bound the harm given the capture, and not on its own.
3. `last_bound_rises_with_margin`: the last bound of Proposition 10.21(b) can rise with the margin.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Veil.CaptureHorizon

namespace Veil.CaptureHorizonControls

/-- **A capture after the horizon is not covered (control for Proposition 10.24(e)).** A function captured for certain
in round `T`, the first after the horizon, and harmful for certain: nothing is charged over the horizon, and harm is
certain. -/
theorem after_the_horizon_uncovered (T : ℕ) : ∃ (σ : Unit → WithTop ℕ) (H : Set Unit), (∀ ω ∈ H, σ ω ≠ ⊤) ∧
    (Measure.dirac ()) {ω | σ ω < T} = 0 ∧ (Measure.dirac ()) (H ∩ {ω | σ ω < T}) = 0 ∧ (Measure.dirac ()) H = 1 := by
  exact ⟨fun _ => T, Set.univ, fun _ _ => WithTop.coe_ne_top, by simp, by simp, by simp⟩

/-- **The harm must be bounded given the capture (control for Proposition 10.24(a)).** Capture and harm both come when
a fair coin shows heads. The harm has chance `1/2` on its own, and `1/2 · 1/2` does not bound it. -/
theorem given_the_capture_needed : ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (C H : Set Bool),
    H ⊆ C ∧ μ.real C = 1 / 2 ∧ μ.real H ≤ 1 / 2 ∧ ¬ μ.real H ≤ μ.real C * (1 / 2) := by
  have h1 : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) := ⟨by
    simp [ENNReal.inv_two_add_inv_two]⟩
  have h2 : ((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).real {true} = 1 / 2 := by
    rw [measureReal_def]; simp
  exact ⟨_, h1, {true}, {true}, subset_rfl, h2, h2.le, by rw [h2]; norm_num⟩

/-- **The last bound can rise with the margin (control for Proposition 10.24(c)).** With entries of mean `1/100` in one
round only and `τ = 1/1000`, `Σ_t b_t^m / ((m − 1)! τ^(m − 1))` is `1/10` at `m = 2` and `1/2` at `m = 3`. -/
theorem last_bound_rises_with_margin :
    (1 / 100 : ℝ) ^ 2 / ((2 - 1).factorial * (1 / 1000) ^ (2 - 1)) = 1 / 10 ∧
      (1 / 100 : ℝ) ^ 3 / ((3 - 1).factorial * (1 / 1000) ^ (3 - 1)) = 1 / 2 := by
  norm_num [Nat.factorial]

end Veil.CaptureHorizonControls
