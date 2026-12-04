/-
veil: negative controls for `Veil.Evidence`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/EvidenceControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Evidence

open scoped BigOperators

namespace Veil.EvidenceControls

/-! ### `div_one_add_le_one_sub_exp` -/

/-- Without `0 ≤ y`: at `y = -1` the left side is `-1 / 0 = 0` and the right side is `1 - e < 0`. -/
theorem div_one_add_le_one_sub_exp_needs_hy : ¬ ∀ y : ℝ, y / (1 + y) ≤ 1 - Real.exp (-y) := by
  sorry

/-! ### `zero_record_bound` -/

/-- Without `δ < 1`: `δ = 1`, `N = 1`, `b = -1` and the failure chance `1` meet the other premises, and `0 ≤ -1` is
false. -/
theorem zero_record_bound_needs_hδ1 :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  sorry

/-- Without the premise that the rule fails on the zero record: `δ = 1/2`, `N = 1`, `b = -1`, failure chance `0`. -/
theorem zero_record_bound_needs_hfail :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  sorry

/-- Without validity: `δ = 1/2`, `N = 1`, `b = -1`, failure chance `1`. -/
theorem zero_record_bound_needs_hvalid :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  sorry

/-- Redundancy witness: `zero_record_bound` holds without `0 < N` and without `0 < δ`. -/
theorem zero_record_bound_without_hN_hδ0 :
    ∀ (δ b : ℝ) (N : ℕ), δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  sorry

/-! ### `zero_record_bound_records` -/

/-- Without validity: any rule, here the constant `-1`, at `δ = 1/2`, `N = 1`. -/
theorem zero_record_bound_records_needs_hvalid :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ U : (Fin N → Bool) → ℝ,
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  sorry

/-- Without `δ < 1`: `δ = 2`, `N = 1`, the constant rule `-2`; the two records' chances add to at most `2`. -/
theorem zero_record_bound_records_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ → ∀ U : (Fin N → Bool) → ℝ,
      (∀ x : ℝ, 0 < x → x < 1 →
        ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  sorry

/-- Redundancy witness: `zero_record_bound_records` holds without `0 < N` and without `0 < δ`. -/
theorem zero_record_bound_records_without_hN_hδ0 :
    ∀ (δ : ℝ) (N : ℕ), δ < 1 → ∀ U : (Fin N → Bool) → ℝ,
      (∀ x : ℝ, 0 < x → x < 1 →
        ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  sorry

/-! ### `zero_record_bound_ge` -/

/-- Without `0 < N`: at `N = 0`, `δ = 1/2`, the left side is `1` and the right side `0`. -/
theorem zero_record_bound_ge_needs_hN :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ < 1 →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  sorry

/-- Without `0 < δ`: at `δ = -e`, `N = 1`, the left side is `-1 / 0 = 0` and the right side `1 - e < 0`. -/
theorem zero_record_bound_ge_needs_hδ0 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → δ < 1 →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  sorry

/-- Without `δ < 1`: at `δ = e`, `N = 1`, the left side is `-1 / 0 = 0` and the right side `1 - e < 0`. -/
theorem zero_record_bound_ge_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  sorry

/-! ### `evidence_floor_not_summable` -/

/-- Without `0 < a`: at `a = 0` every term is `0`. -/
theorem evidence_floor_not_summable_needs_ha :
    ¬ ∀ (a B N₀ : ℝ), 0 < B → 0 ≤ N₀ → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  sorry

/-- Without both `0 < B` and `0 ≤ N₀`: at `B = 0`, `N₀ = -a`, every term is `a / 0 = 0`. -/
theorem evidence_floor_not_summable_needs_hB_or_hN₀ :
    ¬ ∀ (a B N₀ : ℝ), 0 < a → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  sorry

/-- Redundancy witness: with `0 < B`, the premise `0 ≤ N₀` is not needed. -/
theorem evidence_floor_not_summable_without_hN₀ :
    ∀ (a B N₀ : ℝ), 0 < a → 0 < B → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  sorry

/-- Redundancy witness: with `0 ≤ N₀`, the premise `0 < B` is not needed (`B = 0` gives a positive constant, and
`B < 0` terms like `a / (B t)`). -/
theorem evidence_floor_not_summable_without_hB :
    ∀ (a B N₀ : ℝ), 0 < a → 0 ≤ N₀ → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  sorry

/-! ### `evidence_floors_not_summable` -/

/-- Without `0 < g`: `g = 0` and the floors `0`. -/
theorem evidence_floors_not_summable_needs_hg :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < a → 0 < B → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-- Without `0 < a`: `a = 0` and the floors `0`. -/
theorem evidence_floors_not_summable_needs_ha :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < B → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-- Without both `0 < B` and `0 ≤ N₀`: `B = 0`, `N₀ = -1`, `a = 1`, and the floors `0`. -/
theorem evidence_floors_not_summable_needs_hB_or_hN₀ :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-- Without the floor's lower bound: the floors `0`. -/
theorem evidence_floors_not_summable_needs_hφ :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ → ¬ Summable φ := by
  sorry

/-- Without `0 < B` (added after the first proofs): `B = -1`, `N₀ = 0`, `a = g = 1`. The bounds are
`1, 0, -1, -1/2, …`, so the floors `1, 0, 0, …` meet the premise and have a finite sum. -/
theorem evidence_floors_not_summable_needs_hB :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-- Redundancy witness (added after the first proofs): `evidence_floors_not_summable` holds without `0 ≤ N₀`. -/
theorem evidence_floors_not_summable_without_hN₀ :
    ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-! ### `no_work_on_linear_evidence` -/

/-- Without `0 < g`: `g = 0`, floors and hazards `0`, work `1 = W`, and `L = 0` is never passed. -/
theorem no_work_on_linear_evidence_needs_hg :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without `0 < a`: `a = 0`, floors and hazards `0`, work `1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_ha :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without `0 < B`: `B = -1`, `N₀ = 0`, `a = g = W = 1`. The bounds are `1, 0, -1, -1/2, …`, so the floors
`1, 0, 0, …` meet the premise, the work is `1`, the hazards equal the floors, and `L = 1` is never passed. -/
theorem no_work_on_linear_evidence_needs_hB :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without `0 < W`: work and hazards `0`, `W = 0`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hW0 :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without the floor's lower bound: floors and hazards `0`, work `1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hφ :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without `h ≥ φ w`: hazards `0`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hh :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Without `W ≤ w`: work and hazards `0`, `W = 1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hW :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- Redundancy witness: `no_work_on_linear_evidence` holds without `0 ≤ N₀`. -/
theorem no_work_on_linear_evidence_without_hN₀ :
    ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-! ### `summable_needs_draws` -/

/-- Without `0 < g`: `g = 0`, floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_hg :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < a → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  sorry

/-- Without `0 < a`: `a = 0`, floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_ha :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  sorry

/-- Without `1 ≤ N t`: `N t = -a` with `a = 1`, so the bound is `a / 0 = 0`, the floors are `0`, and `1 / N t = -1`. -/
theorem summable_needs_draws_needs_hN :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  sorry

/-- Without the floor's lower bound: floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_hφ :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 1 ≤ N t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  sorry

/-- Without a finite sum of the floors: `N = 1`, floors the constant `g a / (1 + a)` with `g = a = 1`. -/
theorem summable_needs_draws_needs_hs :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) →
      Summable (fun t => 1 / N t) := by
  sorry

end Veil.EvidenceControls
