/-
veil: the role lottery (the veil's family of objectives). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/RoleLottery.lean` repeats every statement word for word.
After Theorem 2 ("Finite role test") of the outside AI-built package "Governing AI at Enforceable Bottlenecks"
(ChatGPT, 4 December 2026), whose contamination weight (a mixture weight, called a radius there) is called `ϖ` here
(`ε` is the harm tolerance in this paper).
Behind the veil a party's role is drawn from the nominal lottery `π₀` contaminated by weight `ϖ`: from
`(1 − ϖ)π₀ + ϖq` for an arbitrary lottery `q` on the roles.
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **The role lottery's floor.** Roles of a finite nonempty set have values `v r`. Whatever the contaminating
lottery `q`, the expected value under `(1 − ϖ)π₀ + ϖq` is at least `(1 − ϖ)·Σ π₀ v + ϖ·min v`. -/
theorem lottery_floor_le {ι : Type} [Fintype ι] [Nonempty ι] (π₀ q v : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ ≤ 1) (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) :
    (1 - ϖ) * ∑ r, π₀ r * v r + ϖ * Finset.univ.inf' Finset.univ_nonempty v ≤
      ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r := by
  sorry

/-- **The floor is attained.** Some contaminating lottery `q` gives exactly `(1 − ϖ)·Σ π₀ v + ϖ·min v`. (The witness
used in the proof puts all of `q`'s weight on a role of least value; the statement asserts only that some `q`
exists.) -/
theorem lottery_floor_attained {ι : Type} [Fintype ι] [Nonempty ι] (π₀ v : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ ≤ 1) (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) :
    ∃ q : ι → ℝ, (∀ r, 0 ≤ q r) ∧ ∑ r, q r = 1 ∧
      ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r =
        (1 - ϖ) * ∑ r, π₀ r * v r + ϖ * Finset.univ.inf' Finset.univ_nonempty v := by
  sorry

/-- **Role vertices suffice.** A value `z` is guaranteed under every contaminated lottery exactly when, for every
role `r`, `z ≤ (1 − ϖ)·Σ π₀ v + ϖ·v r`. No `Nonempty` instance is assumed: `Σ π₀ = 1` already implies a role. -/
theorem guaranteed_iff_roles {ι : Type} [Fintype ι] (π₀ v : ι → ℝ) (ϖ z : ℝ) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) :
    (∀ q : ι → ℝ, (∀ r, 0 ≤ q r) → ∑ r, q r = 1 → z ≤ ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r) ↔
      ∀ r, z ≤ (1 - ϖ) * ∑ r', π₀ r' * v r' + ϖ * v r := by
  sorry

/-- **The choice between contracts depends on `ϖ` (the outside package's example).** Two roles of nominal chance
1/2 each. The values `(4, −1)` have the floor `3/2 − 5ϖ/2` and the values `(1, 1)` the floor `1`; for `ϖ ∈ [0, 1]`
the first floor is at least the second exactly when `ϖ ≤ 1/5`. -/
theorem ranking_switch (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    (1 - ϖ) * ∑ r, (1 / 2 : ℝ) * ![(1 : ℝ), 1] r + ϖ * Finset.univ.inf' Finset.univ_nonempty ![(1 : ℝ), 1] ≤
        (1 - ϖ) * ∑ r, (1 / 2 : ℝ) * ![(4 : ℝ), -1] r + ϖ * Finset.univ.inf' Finset.univ_nonempty ![(4 : ℝ), -1] ↔
      ϖ ≤ 1 / 5 := by
  sorry

end Veil
