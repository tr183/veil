import Mathlib
/-! What the steps cost: the floor that no number of copies removes. -/
open Finset
namespace Gate.Steps

/-- **The floor.** If each of `k` attempts is charged `s i * (h i + u i) + a i` with `h i ≥ 0`, `s i ≥ s`, `u i ≥ u`,
`a i ≥ a`, and the charges sum to at most `S`, then `k ≤ S / (s * u + a)`, whatever the `h i`. -/
theorem attempts_at_most {k : ℕ} (s' h' u' a' : Fin k → ℝ) {s u a S : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hf : 0 < s * u + a) (h1 : ∀ i, s ≤ s' i) (h2 : ∀ i, 0 ≤ h' i) (h3 : ∀ i, u ≤ u' i) (h4 : ∀ i, a ≤ a' i)
    (hS : ∑ i, (s' i * (h' i + u' i) + a' i) ≤ S) : (k : ℝ) ≤ S / (s * u + a) := by
  rw [le_div_iff₀ hf]
  have key : ∀ i, s * u + a ≤ s' i * (h' i + u' i) + a' i := fun i => by
    have : s * u ≤ s' i * (h' i + u' i) :=
      mul_le_mul (h1 i) (by linarith [h2 i, h3 i]) hu (hs.trans (h1 i))
    linarith [h4 i]
  have e : (k : ℝ) * (s * u + a) = ∑ _i : Fin k, (s * u + a) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]
  exact (sum_le_sum fun i _ => key i).trans hS

/-- **Without end.** If the charges have a finite sum, so has each of their three parts. -/
theorem parts_summable (s h u a : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (hh : ∀ i, 0 ≤ h i) (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ i, 0 ≤ a i) (hS : Summable fun i => s i * (h i + u i) + a i) :
    (Summable fun i => s i * h i) ∧ (Summable fun i => s i * u i) ∧ Summable a := by
  have p1 := fun i => mul_nonneg (hs i) (hh i)
  have p2 := fun i => mul_nonneg (hs i) (hu i)
  refine ⟨hS.of_nonneg_of_le p1 fun i => ?_, hS.of_nonneg_of_le p2 fun i => ?_,
    hS.of_nonneg_of_le ha fun i => ?_⟩ <;> nlinarith [p1 i, p2 i, ha i]

/-- The worked example: the charges of steps 1 and 2, the floor above step 3's share, and five attempts at most. -/
theorem worked :
    (1 / 100 : ℝ) * (1 / (99 + 1) + 1 / 100) + 1 / 10000 = 3 / 10000 ∧
    (1 / 100 : ℝ) * (1 / (199 + 1) + 1 / 100) + 1 / 10000 = 1 / 4000 ∧
    (1 / 8000 : ℝ) < 1 / 100 * (1 / 100) + 1 / 10000 ∧
    (1 / 1000 : ℝ) / (1 / 100 * (1 / 100) + 1 / 10000) = 5 := by norm_num

end Gate.Steps
