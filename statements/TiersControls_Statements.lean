/-
veil: negative controls for `Veil.Tiers`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/TiersControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Tiers

open scoped BigOperators

namespace Veil.TiersControls

open Veil Veil.Tiers

/-- **Control for `three_tiers`: the common level is not always the `m`-th largest exposure.** A first reading of
Proposition S4.1 is "a common level `ℓ ≥ φ` (the `m`-th largest exposure)". Three parties, `m = 2`, `c = 1`, no records,
demands `(1, 1, 10)`, allotment `3`, `ϖ = 1/2`: the allocation `(1, 1, 2)` is optimal (it has the largest floor, `2`,
and the largest total, `4`), and its second largest exposure is `1`, below the floor `2`. So no `m`-th largest exposure
is at least the floor, and `three_tiers` must take `ℓ = max φ v`. -/
theorem mth_below_floor :
    ¬ ∀ (c a ϖ α φ : ℝ) (u D e : Fin 3 → ℝ), 0 < c → (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ D p) → 0 ≤ ϖ → ϖ < 1 →
      α = (1 - ϖ) / 3 → a < hazard 2 c u D → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) → hazard 2 c u e ≤ a →
      IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ →
      (∀ e' : Fin 3 → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard 2 c u e' ≤ a →
        ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) →
      ∃ v : ℝ, IsMth 2 e v ∧ φ ≤ v := by
  sorry

/-- **Control for `hazard_raise_top`: the party must hold at least the `m`-th largest exposure.** Exposures `(0, 1)`,
`m = 1`, `c = 1`, no records: raising party `0` by `1/2` leaves `Top_1 = 1`, so the hazard does not rise by
`(c + u p)·δ = 1/2`. -/
theorem raise_top_needs_level :
    ¬ ∀ (e : Fin 2 → ℝ) (v δ : ℝ) (p : Fin 2), IsMth 1 e v → 0 ≤ δ →
      hazard 1 1 (fun _ => 0) (Function.update e p (e p + δ)) = hazard 1 1 (fun _ => 0) e + (1 + 0) * δ := by
  sorry

/-- **Control for `hazard_raise_below`: the raise must stop at the common level.** Exposures `(0, 1)`, `m = 1`,
`c = 1`, no records, `v = 1`: raising party `0` by `2` takes it past `v`, and `Top_1` rises from `1` to `2`, so the
hazard does not rise by `u p·δ = 0` only. -/
theorem raise_below_needs_cap :
    ¬ ∀ (e : Fin 2 → ℝ) (v δ : ℝ) (p : Fin 2), IsMth 1 e v → e p < v → 0 ≤ δ →
      hazard 1 1 (fun _ => 0) (Function.update e p (e p + δ)) = hazard 1 1 (fun _ => 0) e + 0 * δ := by
  sorry

end Veil.TiersControls
