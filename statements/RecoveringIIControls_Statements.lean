/-
veil: release 55, negative controls for `Veil.RecoveringII` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RecoveringIIControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.RecoveringII

/-!
# Veil.RecoveringIIControls: negative controls for `Veil.RecoveringII`

Each control shows that a premise of a theorem in `Veil.RecoveringII` is needed. Rounds that fail together, by one
coin, may never bring a run of failures; a gate whose working rounds do not bring the level back is passed without two
failures in a row; an effect that outlasts its term breaks the bound on constant work; the metering gate refuses when a
term is longer than the bound it was built for; and headroom that grows at exactly the critical rate is not enough.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Veil.RecoveringII

namespace Veil.RecoveringIIControls

/-- (definition) One fair coin. -/
noncomputable def fair : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- (helper) The chance that the coin shows `b`. -/
theorem fair_eq (b : Bool) : fair {ω | ω = b} = 1 / 2 := by
  sorry

/-- **`run_certain` needs independence.** One fair coin decides for all rounds whether the gate fails. It fails in each
round with chance `1/2`; yet with chance `1/2` no failure ever comes, so the wait even for one has no end. -/
theorem run_needs_independence :
    (∀ _t : ℕ, fair {ω | ω = true} = 1 / 2) ∧ fair {ω | waitRun (fun _ => {ω | ω = true}) 1 ω = ⊤} = 1 / 2 := by
  sorry

/-- **`over_needs_run` needs working rounds that bring the level back.** The gate fails in even rounds only, each
failure adds `1`, and in the other rounds nothing recovers. No two failures come in a row; yet the level after `2 n`
rounds is `n`, past every threshold. -/
theorem over_needs_return :
    ∃ X : ℕ → ℝ, X 0 ≤ 0 ∧ (∀ t, Even t → X (t + 1) ≤ X t + 1) ∧ (∀ t : ℕ, ¬ (Even t ∧ Even (t + 1))) ∧
      ∀ n : ℕ, X (2 * n) = n := by
  sorry

/-- **`constant_work_iff` needs the term enforced.** With the term `D = 1`, `νbar = 1`, and the threshold `1`, constant
work `1` is the most the bound allows. If the effect lasts one round longer than its term, the level in round `1` is
`2`. -/
theorem term_must_be_enforced :
    ∃ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) ∧ (∀ s k, y s k ≤ 1 * 1) ∧ (∀ s k, 1 + 1 ≤ k → y s k = 0) ∧
      (1 : ℝ) ≤ 1 / (1 * (1 : ℕ)) ∧ lvl y 1 = 2 := by
  sorry

/-- **`gate_never_refuses` needs terms within the bound.** One request of size `1` comes in each round, and the threshold
is `1`, enough for terms of one round. The first request's term is two rounds; so the gate refuses the second. -/
theorem gate_refuses_longer_terms :
    gated 1 id (fun _ => 2) (fun _ => 1) 0 = 1 ∧ gated 1 id (fun _ => 2) (fun _ => 1) 1 = 0 := by
  sorry

/-- **`headroom_summable` needs a rate above the critical one.** Let failures have chance `1/2` and the headroom at round
`t` take `⌈log₂ t⌉` failures in a row, which is at least `ln t / ln 2`: the rate with `η = 0`. The chances
`2^(-⌈log₂ t⌉)` do not have a finite sum. -/
theorem critical_headroom_not_summable :
    (∀ t : ℕ, 1 ≤ t → Real.log t / Real.log 2 ≤ Nat.clog 2 t) ∧
      ¬ Summable fun t : ℕ => (1 / 2 : ℝ) ^ Nat.clog 2 t := by
  sorry

end Veil.RecoveringIIControls
