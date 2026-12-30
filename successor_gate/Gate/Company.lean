import Mathlib

/-! Harm that several opened systems cause together. -/
namespace Gate.Company
open Finset

/-- **Examined apart, nothing is shown.**  System `i` holds a bit `x i`.  In the harmless collection the bits are drawn evenly from
those with an even sum, in the other from those with an odd sum.  Whatever is done with all systems but `i`, and whatever number `T`
comes out, its average is the same in both. -/
theorem apart {m : ℕ} (i : Fin (m + 1)) (T : (Fin m → ZMod 2) → ℝ) :
    ∑ x : Fin (m + 1) → ZMod 2 with ∑ j, x j = 0, T (fun j => x (i.succAbove j)) =
      ∑ x : Fin (m + 1) → ZMod 2 with ∑ j, x j = 1, T (fun j => x (i.succAbove j)) := by
  have key : ∀ c : ZMod 2, ∑ x : Fin (m + 1) → ZMod 2 with ∑ j, x j = c, T (fun j => x (i.succAbove j)) = ∑ y, T y := by
    intro c
    refine sum_bij' (fun x _ => fun j => x (i.succAbove j)) (fun y _ => i.insertNth (c - ∑ j, y j) y) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_univ _
    · intro y _; simp [Fin.sum_univ_succAbove _ i]
    · intro x hx
      have hx' : x i + ∑ j, x (i.succAbove j) = c := by
        rw [← Fin.sum_univ_succAbove _ i]; exact (mem_filter.1 hx).2
      funext j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simp [← hx']
      · simp
    · intro y _; funext j; simp
    · intro x _; rfl
  rw [key, key]

/-- Hence a gate that never examines all of them together, and opens the collection with the same chance `o` in both cases, opens the
harmless one with chance at most `S` if it opens the other with chance at most `S`; with equally many collections of either kind the
two chances are the averages of `apart`. -/
theorem same_number {m : ℕ} :
    #{x : Fin (m + 1) → ZMod 2 | ∑ j, x j = 0} = #{x : Fin (m + 1) → ZMod 2 | ∑ j, x j = 1} := by
  have := apart (m := m) 0 (fun _ => 1)
  simpa using this

/-- **A lot without a cap.**  `q u`: the chance that exactly the set `B` of places is missed when the candidate stands at `u`; `B` has
`k` of the `n + 1` places.  Opening with chance `(n + 1 - k) / (k n)` costs at most `Γ / n` times the chance of a refusal with `B`. -/
theorem lot_without_cap {n : ℕ} (hn : 0 < n) {Γ : ℝ} (B : Finset (Fin (n + 1))) (hB : B.Nonempty) (q : Fin (n + 1) → ℝ)
    (gap : ∀ u ∈ B, ∀ v ∉ B, q u ≤ Γ * q v) :
    ((n + 1 - #B) / (#B * n) : ℝ) * ∑ u ∈ B, q u ≤ Γ / n * ∑ v ∈ Bᶜ, q v := by
  have hk : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c : ((#Bᶜ : ℕ) : ℝ) = n + 1 - #B := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ B)]; push_cast; ring
  have : (n + 1 - #B : ℝ) * ∑ u ∈ B, q u ≤ Γ * #B * ∑ v ∈ Bᶜ, q v := by
    calc _ = ∑ v ∈ Bᶜ, ∑ u ∈ B, q u := by rw [sum_const, nsmul_eq_mul, c]
      _ ≤ ∑ v ∈ Bᶜ, ∑ _u ∈ B, Γ * q v := sum_le_sum fun v hv => sum_le_sum fun u hu => gap u hu v (mem_compl.1 hv)
      _ = _ := by simp_rw [sum_const, nsmul_eq_mul, mul_sum]; exact sum_congr rfl fun v _ => by ring
  calc _ = ((n + 1 - #B : ℝ) * ∑ u ∈ B, q u) / (#B * n) := by ring
    _ ≤ (Γ * #B * ∑ v ∈ Bᶜ, q v) / (#B * n) := div_le_div_of_nonneg_right this (by positivity)
    _ = _ := by field_simp

end Gate.Company
