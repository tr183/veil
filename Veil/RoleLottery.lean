/-
veil: the role lottery (the veil's family of objectives). PROOFS, 4 December 2026.
The statements are those of statements/RoleLottery_Statements.lean, word for word.
After Theorem 2 ("Finite role test") of the outside AI-built package "Governing AI at Enforceable Bottlenecks"
(ChatGPT, 4 December 2026), whose contamination weight (a mixture weight, called a radius there) is called `ϖ` here
(`ε` is the harm tolerance in this paper).
Behind the veil a party's role is drawn from the nominal lottery `π₀` contaminated by weight `ϖ`: from
`(1 − ϖ)π₀ + ϖq` for an arbitrary lottery `q` on the roles.
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- The contaminated expectation splits: `Σ ((1 − ϖ)π₀ + ϖq)v = (1 − ϖ)·Σ π₀ v + ϖ·Σ q v`. -/
theorem mix_sum {ι : Type} [Fintype ι] (π₀ q v : ι → ℝ) (ϖ : ℝ) :
    ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r = (1 - ϖ) * ∑ r, π₀ r * v r + ϖ * ∑ r, q r * v r := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Under a probability vector `q`, the expected value is at least the least value. -/
theorem inf_le_wsum {ι : Type} [Fintype ι] [Nonempty ι] (q v : ι → ℝ) (hq0 : ∀ r, 0 ≤ q r)
    (hq1 : ∑ r, q r = 1) :
    Finset.univ.inf' Finset.univ_nonempty v ≤ ∑ r, q r * v r := by
  calc Finset.univ.inf' Finset.univ_nonempty v = ∑ r, q r * Finset.univ.inf' Finset.univ_nonempty v := by
        rw [← Finset.sum_mul, hq1, one_mul]
    _ ≤ ∑ r, q r * v r := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ r)) (hq0 r)

/-- **The role lottery's floor.** Roles of a finite nonempty set have values `v r`. Whatever the contaminating
lottery `q`, the expected value under `(1 − ϖ)π₀ + ϖq` is at least `(1 − ϖ)·Σ π₀ v + ϖ·min v`. -/
theorem lottery_floor_le {ι : Type} [Fintype ι] [Nonempty ι] (π₀ q v : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ ≤ 1) (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) :
    (1 - ϖ) * ∑ r, π₀ r * v r + ϖ * Finset.univ.inf' Finset.univ_nonempty v ≤
      ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r := by
  rw [mix_sum]
  have := mul_le_mul_of_nonneg_left (inf_le_wsum q v hq0 hq1) hϖ0
  linarith

/-- **The floor is attained.** Some contaminating lottery `q` gives exactly `(1 − ϖ)·Σ π₀ v + ϖ·min v`. (The witness
used in the proof puts all of `q`'s weight on a role of least value; the statement asserts only that some `q`
exists.) -/
theorem lottery_floor_attained {ι : Type} [Fintype ι] [Nonempty ι] (π₀ v : ι → ℝ) (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ ≤ 1) (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) :
    ∃ q : ι → ℝ, (∀ r, 0 ≤ q r) ∧ ∑ r, q r = 1 ∧
      ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r =
        (1 - ϖ) * ∑ r, π₀ r * v r + ϖ * Finset.univ.inf' Finset.univ_nonempty v := by
  classical
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  refine ⟨fun r => if r = r₀ then 1 else 0, fun r => by by_cases h : r = r₀ <;> simp [h], by simp, ?_⟩
  rw [mix_sum π₀ (fun r => if r = r₀ then 1 else 0) v ϖ, hr₀]
  simp

/-- **Role vertices suffice.** A value `z` is guaranteed under every contaminated lottery exactly when, for every
role `r`, `z ≤ (1 − ϖ)·Σ π₀ v + ϖ·v r`. No `Nonempty` instance is assumed: `Σ π₀ = 1` already implies a role. -/
theorem guaranteed_iff_roles {ι : Type} [Fintype ι] (π₀ v : ι → ℝ) (ϖ z : ℝ) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1)
    (hπ0 : ∀ r, 0 ≤ π₀ r) (hπ1 : ∑ r, π₀ r = 1) :
    (∀ q : ι → ℝ, (∀ r, 0 ≤ q r) → ∑ r, q r = 1 → z ≤ ∑ r, ((1 - ϖ) * π₀ r + ϖ * q r) * v r) ↔
      ∀ r, z ≤ (1 - ϖ) * ∑ r', π₀ r' * v r' + ϖ * v r := by
  classical
  constructor
  · intro h r
    have hq := h (fun r' => if r' = r then 1 else 0) (fun r' => by by_cases h' : r' = r <;> simp [h']) (by simp)
    rw [mix_sum] at hq
    simpa using hq
  · intro h q hq0 hq1
    rw [mix_sum]
    set A := (1 - ϖ) * ∑ r', π₀ r' * v r' with hA
    calc z = ∑ r, q r * z := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ ∑ r, q r * (A + ϖ * v r) := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hq0 r)
      _ = (∑ r, q r) * A + ϖ * ∑ r, q r * v r := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = A + ϖ * ∑ r, q r * v r := by rw [hq1, one_mul]

/-- **The choice between contracts depends on `ϖ` (the outside package's example).** Two roles of nominal chance
1/2 each. The values `(4, −1)` have the floor `3/2 − 5ϖ/2` and the values `(1, 1)` the floor `1`; for `ϖ ∈ [0, 1]`
the first floor is at least the second exactly when `ϖ ≤ 1/5`. -/
theorem ranking_switch (ϖ : ℝ) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    (1 - ϖ) * ∑ r, (1 / 2 : ℝ) * ![(1 : ℝ), 1] r + ϖ * Finset.univ.inf' Finset.univ_nonempty ![(1 : ℝ), 1] ≤
        (1 - ϖ) * ∑ r, (1 / 2 : ℝ) * ![(4 : ℝ), -1] r + ϖ * Finset.univ.inf' Finset.univ_nonempty ![(4 : ℝ), -1] ↔
      ϖ ≤ 1 / 5 := by
  have h1 : Finset.univ.inf' Finset.univ_nonempty ![(1 : ℝ), 1] = 1 := by
    apply le_antisymm
    · simp
    · exact Finset.le_inf' _ _ fun r _ => by fin_cases r <;> simp
  have h2 : Finset.univ.inf' Finset.univ_nonempty ![(4 : ℝ), -1] = -1 := by
    apply le_antisymm
    · simp
    · exact Finset.le_inf' _ _ fun r _ => by fin_cases r <;> norm_num
  have s1 : ∑ r, (1 / 2 : ℝ) * ![(1 : ℝ), 1] r = 1 := by norm_num [Fin.sum_univ_two]
  have s2 : ∑ r, (1 / 2 : ℝ) * ![(4 : ℝ), -1] r = 3 / 2 := by norm_num [Fin.sum_univ_two]
  rw [h1, h2, s1, s2]
  constructor <;> intro h <;> linarith

end Veil
