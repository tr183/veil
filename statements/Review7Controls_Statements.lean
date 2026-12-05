/-
veil: W22, negative controls for `Veil.Review7`. STATEMENTS, 5 December 2026. Every proof here is `sorry`; the proof file repeats every
definition and statement word for word, helper lemmas included.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of `Veil.Review7` dropped,
or its conclusion changed to a form a reader might expect.
-/
import Veil.Review7

open scoped BigOperators

namespace Veil.Review7Controls

open Veil Veil.Review5 Veil.Review7

noncomputable section

/-! ## Proposition 11.4(d): a stopping test on every stock -/

section Checks

open Matrix

/-- **A test on every stock need not end** (control; `examples/zero_threshold_check.py`, part A): `Abar = I/2`,
`v = (1, 0)`, `x* = (1, 0)`: the orbit is below `x*` at every `k`, and `w' Abar^k v = 2^(1−k) > 0 = w₂ x*₂`. -/
theorem stopping_test_zero_threshold :
    (∀ k i, (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ k *ᵥ ![1, 0]) i ≤ (![1, 0] : Fin 2 → ℝ) i) ∧
      ∀ k : ℕ, ¬ (2 * (1 / 2 : ℝ) ^ k ≤ 2 * 0) := by
  sorry

end Checks

/-! ## Proposition 10.22(b): the boundary `λ = ῑ` -/

section Baseline

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **At `λ = ῑ` the common cap is not the rule** (control; `examples/premise_boundaries.py`, part D): with
`u_p = λu°_p`, every plan has hazard `H(0)`, so full service lies within the slack `0`. -/
theorem slack_boundary_full_service [Nonempty ι] (m : ℕ) (g ib d : ℝ) (lam u uo D : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hDd : ∀ p, D p = d) (hlam : ∀ p, lam p = ib) (hu : ∀ p, u p = ib * uo p) (hd : 0 ≤ d) :
    (fun _ => d) ∈ slackSet m g ib lam u uo D 0 := by
  sorry

end Baseline

/-! ## Proposition 13.15(5b): the warm start -/

/-- **The empty-start bound fails from a warm start** (control; `examples/standby_warm_start.py`): one marked
incumbent, one marked and one unmarked eligible standby, `n = 1`, `j = 2`: chance `1/2`, while `C(1, 2) · … = 0`.
The warm-start bound of `sequence_union_bound_warm` at `h₀ = 1`, `A = 2`, `e_min = 2` is `1/2`, the chance. -/
theorem warm_start_needed : (1 : ℝ) / 2 > (Nat.choose 1 2 : ℝ) * ((2 - 0 : ℕ) / 2) * ((2 - 1 : ℕ) / 2) ∧
    ∑ g ∈ Finset.range (min 1 2 + 1),
      ((Nat.choose 1 (2 - g) : ℝ) * ∏ l ∈ Finset.Ico g 2, ((2 - l : ℕ) : ℝ) / (2 : ℕ)) = 1 / 2 := by
  sorry

/-! ## Proposition 11.11(1): one rule and one entitlement -/

/-- **Different entitlements or rules, different projections** (`examples/premise_boundaries.py`, part C): volume
`1/2` under the rule `2x` projects `1` at entitlement `1` and `1/2` at entitlement `1/2`; volume `1` at entitlement
`2` projects `1` under the rule `x` and `2` under the rule `2x`. -/
theorem proj_rule_matters :
    projNext 1 (fun t v => 2 * v (Fin.last t)) (fun _ => 1 / 2) 0 ≠
      projNext (1 / 2) (fun t v => 2 * v (Fin.last t)) (fun _ => 1 / 2) 0 ∧
    projNext 2 (fun t v => v (Fin.last t)) (fun _ => 1) 0 ≠ projNext 2 (fun t v => 2 * v (Fin.last t)) (fun _ => 1) 0 := by
  sorry

/-! ## Proposition 13.18(3): a separator without attestation -/

/-- **A separator without attestation**: one required route whose veto-capable visit shows `true`, a prohibited
route with one veto-capable visit showing `false`; the minimal gate separates them, and the observation is a bit. -/
theorem separator_without_attestation :
    let good : Finset (List (Visit Bool)) := {[⟨true, true⟩]}
    let P : List (Visit Bool) := [⟨false, true⟩]
    (∀ r ∈ good, passes (minimalGate good) r = true) ∧ passes (minimalGate good) P = false := by
  sorry

/-! ## Proposition S4.3(3): a resource capped at zero -/

/-- **A resource capped at zero** (control): with `X̄ = 0`, `Ȳ = κ = 1` and `γ = (0, 0)` the bound holds on the box,
while `γ_x ≥ κȲ` fails; `bilinear_one_coeff` needs `X̄ > 0`. -/
theorem bilinear_zero_axis :
    (∀ x y : ℝ, 0 ≤ x → x ≤ 0 → 0 ≤ y → y ≤ 1 → 1 * x * y ≤ 0 * x + 0 * y) ∧ ¬ ((1 : ℝ) * 1 ≤ 0) := by
  sorry

/-! ## The capstones: one rate, and own hazard on average -/

/-- **No common rate for two regimes** (`examples/premise_boundaries.py`, part E): a regime that needs the rate at
least `1/10` and one that needs it at least `9/10`, each with equality, admit no common rate. -/
theorem no_common_rate : ¬ ∃ ρ : ℝ, (1 / 10 ≤ ρ ∧ 9 / 10 ≤ ρ) ∧ (ρ ≤ 1 / 10 ∧ ρ ≤ 9 / 10) := by
  sorry

/-- **Own hazard on average, not at each history** (part G): two equally likely histories with own hazard `0` and
`2/10` meet a cap of `1/10` on average (the capstone's `hown`) and not at each history (`capstone_with_removal`'s). -/
theorem own_average_not_pointwise : ((0 : ℝ) + 2 / 10) / 2 ≤ 1 / 10 ∧ ¬ ((2 : ℝ) / 10 ≤ 1 / 10) := by
  sorry

end

end Veil.Review7Controls
