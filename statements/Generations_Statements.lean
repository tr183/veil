/-
veil: sustainability across generations (V3). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Generations.lean` repeats every statement word for word.
Round `t` has useful work `w t`, a certified hazard `h t`, and a floor `φ t ≥ 0`: the least certified hazard per unit
of work (blind rounds times potency times the adversary's share of the parties, by V2's averaging).
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **V3(a).** If each round's certified hazard is at least its floor times its work, the certified hazards of `T`
rounds add up to at most `L`, and every round's work is at least `W`, then `W · (φ 0 + … + φ (T − 1)) ≤ L`. -/
theorem work_floor_le (T : ℕ) (φ w h : ℕ → ℝ) (W L : ℝ) (hφ : ∀ t, 0 ≤ φ t)
    (hh : ∀ t < T, φ t * w t ≤ h t) (hL : ∑ t ∈ Finset.range T, h t ≤ L) (hW : ∀ t < T, W ≤ w t) :
    W * ∑ t ∈ Finset.range T, φ t ≤ L := by
  sorry

/-- **V3(b).** If the floors `φ t ≥ 0` have no finite sum, no allowance `L` keeps every round's work at least
`W > 0` forever: over some horizon the certified hazards exceed `L`. -/
theorem no_work_floor_forever (φ w h : ℕ → ℝ) (W L : ℝ) (hφ : ∀ t, 0 ≤ φ t) (hdiv : ¬ Summable φ)
    (hW0 : 0 < W) (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- **V3(c).** If the floor falls geometrically, `φ t = φ₀ ρ^t` with `φ₀ > 0` and `0 ≤ ρ < 1`, then work
`L(1 − ρ)/φ₀` in every round, certified at exactly its floor, spends at most `L ≥ 0` over every horizon `T`. -/
theorem geometric_work_sustained (φ₀ ρ L : ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * (L * (1 - ρ) / φ₀) ≤ L := by
  sorry

/-- **V3(d), the floor is not an artifact of certificates.** Let the chances `x t ∈ [0, 1]` of a harm in successive
independent rounds be such that no harm occurs in `T` rounds with chance `∏ (1 − x t)`, and let that chance be at
least `1 − ε`, with `ε < 1`. Then `x 0 + … + x (T − 1) ≤ −log (1 − ε)`. -/
theorem sum_le_neg_log (T : ℕ) (x : ℕ → ℝ) (ε : ℝ) (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∀ t, x t ≤ 1) (hε : ε < 1)
    (hsurv : 1 - ε ≤ ∏ t ∈ Finset.range T, (1 - x t)) :
    ∑ t ∈ Finset.range T, x t ≤ -Real.log (1 - ε) := by
  sorry

end Veil
