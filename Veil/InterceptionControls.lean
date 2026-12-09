/-
veil: release 47, negative controls for `Veil.Interception` (Section 7). PROOFS, 9 December 2026.
The statements are those of statements/InterceptionControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.Interception

/-!
# Veil.InterceptionControls

Negative controls for `Veil.Interception` (Section 7, "Interception and findings"). Each control is a true statement,
the negation of a nearby claim: a premise of a statement of the module dropped (every other premise kept), or its
conclusion changed to a form a reader might expect. Its docstring names the instance.

## A seat's own rate, party by party

* `per_party_needs_sum`: the levels of the tests run party by party must sum to at most `ε_S`.

## What can be certified

* `certify_needs_truth`: the bound on the chance of certifying holds at the truth, not below it.

## Configurations re-drawn by batch

* `zero_event_needs_kappa_pos`, `zero_event_needs_room`: the least valid bound needs `κ > 0` and `κ·x ≤ 1`.

## Wrongful findings

* `charges_need_sum_le_one`: charges that sum to more than one do not keep the budget.
-/

open scoped BigOperators

namespace Veil.InterceptionControls

open Veil Veil.Interception

/-! ## A seat's own rate, party by party -/

/-- **Control for `per_party_tests`: the levels must sum to at most `ε_S` (Section 7, after Proposition 7.8).** One
outcome of chance `1`, one party whose test fails on it, its level `ε = 1` and `ε_S = 0`: the test fails with chance
`1`, above `ε_S`. -/
theorem per_party_needs_sum :
    ¬ ∀ (P : Unit → ℝ) (fail : Fin 1 → Unit → Bool) (ε : Fin 1 → ℝ) (εS : ℝ), (∀ ω, 0 ≤ P ω) →
      (∀ p, ∑ ω, (if fail p ω = true then P ω else 0) ≤ ε p) →
      ∑ ω, (if ∃ p, fail p ω = true then P ω else 0) ≤ εS := by
  intro H
  have := H (fun _ => 1) (fun _ _ => true) (fun _ => 1) 0 (fun _ => zero_le_one) (fun _ => by simp)
  norm_num at this

/-! ## What can be certified -/

/-- **Control for `certify_at_truth`: the truth must be the bound (Section 7, "What can be certified").** With one
plant, `x₀ = 1/2` and `δ = 1/2`, a count of `0` is certified (its tail under `x₀` is `1/2`); if plants are in truth
never passed (`p = 0`), the test certifies with chance `1`, above `δ`. -/
theorem certify_needs_truth :
    ¬ ∀ (n : ℕ) (x0 δ p : ℝ), 0 < x0 → x0 < 1 → 0 ≤ δ → δ ≤ 1 → 0 ≤ p → p ≤ 1 →
      MeasuredIII.testPower n x0 δ p ≤ δ := by
  intro H
  have := H 1 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  norm_num [MeasuredIII.testPower, MeasuredIII.binCdf, Finset.sum_range_succ] at this

/-! ## Configurations re-drawn by batch -/

/-- **Control for `zero_event_least`: `κ > 0` is needed (Section 7, "Configurations re-drawn by batch").** With
`κ = 0`, `δ = 1/2`, `x = 0` and one round, the record `(1 − κ·x)^1 = 1` is not within `δ`, while the bound divided by
`κ = 0` is `0 ≤ x`. -/
theorem zero_event_needs_kappa_pos :
    ¬ ∀ (κ δ x : ℝ) (n : ℕ), n ≠ 0 → 0 ≤ κ → 0 < δ → 0 ≤ 1 - κ * x →
      ((1 - κ * x) ^ n ≤ δ ↔ (1 - δ ^ ((1 : ℝ) / n)) / κ ≤ x) := by
  intro H
  have := H 0 (1 / 2) 0 1 one_ne_zero le_rfl (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `zero_event_least`: `κ·x ≤ 1` is needed (Section 7, "Configurations re-drawn by batch").** With
`κ = 1`, `δ = 1/2`, `x = 3` and two rounds, `(1 − κ·x)^2 = 4` is not within `δ`, while `(1 − δ^(1/2))/κ ≤ 1 ≤ x`. -/
theorem zero_event_needs_room :
    ¬ ∀ (κ δ x : ℝ) (n : ℕ), n ≠ 0 → 0 < κ → 0 < δ →
      ((1 - κ * x) ^ n ≤ δ ↔ (1 - δ ^ ((1 : ℝ) / n)) / κ ≤ x) := by
  intro H
  have hr := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) ((1 : ℝ) / ((2 : ℕ) : ℝ))
  have := (H 1 (1 / 2) 3 2 two_ne_zero one_pos (by norm_num)).mpr (by rw [div_one]; linarith)
  norm_num at this

/-! ## Wrongful findings -/

/-- **Control for `any_charges_serve`: the charges must sum to at most one (Section 7, "Wrongful findings").** With
`ε_W = 1` and a first trial charged `2·ε_W` (`γ_0 = 2`, every other `γ_j = 0`, a summable sequence), a first trial
whose wrongful chance is its charge exceeds the budget. -/
theorem charges_need_sum_le_one :
    ¬ ∀ (εW : ℝ), 0 ≤ εW → ∀ (γ p : ℕ → ℝ), (∀ j, 0 ≤ γ j) → Summable γ → (∀ j, p j ≤ εW * γ j) →
      ∀ J : ℕ, ∑ j ∈ Finset.range J, p j ≤ εW := by
  intro H
  have := H 1 zero_le_one (fun j => if j = 0 then 2 else 0) (fun j => if j = 0 then 2 else 0)
    (fun j => by split_ifs <;> norm_num) (hasSum_ite_eq 0 (2 : ℝ)).summable (fun j => by simp) 1
  norm_num [Finset.sum_range_one] at this

end Veil.InterceptionControls
