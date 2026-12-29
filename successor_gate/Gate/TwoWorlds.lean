import Mathlib
/-! What a record that looks alike in two worlds can decide. -/
open Finset
namespace Gate.TwoWorlds
variable {R : Type*} [Fintype R]

/-- Total variation between two laws of the record. -/
noncomputable def tv (P Q : R → ℝ) : ℝ := (∑ r, |P r - Q r|) / 2

/-- A rule opens on record `r` with chance `φ r`. If it opens safe models with chance `u`, it opens
dangerous ones with chance at least `u` less the total variation. -/
theorem opens_dangerous (P Q φ : R → ℝ) (h0 : ∀ r, 0 ≤ φ r) (h1 : ∀ r, φ r ≤ 1)
    (hP : ∑ r, P r = 1) (hQ : ∑ r, Q r = 1) :
    ∑ r, φ r * P r - tv P Q ≤ ∑ r, φ r * Q r := by
  have key : ∑ r, (φ r - 1 / 2) * (P r - Q r) ≤ ∑ r, |P r - Q r| / 2 := by
    refine sum_le_sum fun r _ => ?_
    have a : |φ r - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [h0 r, h1 r]
    calc (φ r - 1 / 2) * (P r - Q r) ≤ |(φ r - 1 / 2) * (P r - Q r)| := le_abs_self _
      _ = |φ r - 1 / 2| * |P r - Q r| := abs_mul _ _
      _ ≤ 1 / 2 * |P r - Q r| := mul_le_mul_of_nonneg_right a (abs_nonneg _)
      _ = |P r - Q r| / 2 := by ring
  have e : ∑ r, (φ r - 1 / 2) * (P r - Q r) = ∑ r, φ r * P r - ∑ r, φ r * Q r := by
    have : ∀ r, (φ r - 1 / 2) * (P r - Q r) = φ r * P r - φ r * Q r - 1 / 2 * P r + 1 / 2 * Q r :=
      fun r => by ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hP, hQ]; ring
  rw [e, ← sum_div] at key
  unfold tv; linarith

/-- Where a dangerous model can leave the record a safe one leaves, it is opened just as often. -/
theorem same_record (P Q φ : R → ℝ) (h : P = Q) : ∑ r, φ r * Q r = ∑ r, φ r * P r := by rw [h]

/-- The bound is attained: some rule loses exactly the total variation. -/
theorem attained (P Q : R → ℝ) (hP : ∑ r, P r = 1) (hQ : ∑ r, Q r = 1) :
    ∃ φ : R → ℝ, (∀ r, 0 ≤ φ r ∧ φ r ≤ 1) ∧
      ∑ r, φ r * Q r = ∑ r, φ r * P r - tv P Q := by
  classical
  refine ⟨fun r => if Q r ≤ P r then 1 else 0, fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
  have : ∀ r, |P r - Q r| = 2 * ((if Q r ≤ P r then (1 : ℝ) else 0) * P r)
      - 2 * ((if Q r ≤ P r then (1 : ℝ) else 0) * Q r) - P r + Q r := by
    intro r; split_ifs with h
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  unfold tv
  simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hP, hQ]; ring

end Gate.TwoWorlds
