import Mathlib
/-! The bounded gap for a panel, with a remainder, and what faults that nobody found do to a measured gap. -/
open Finset
namespace Gate.Panel

/-- **A panel with a remainder.** `S` lists the states of the world before the examination, `w` their weights, `o s` the
chance that a dangerous candidate is opened in state `s`. In a covered state some member has the bounded gap, so that
`o s ≤ b` (`Gate.Odds.odds_examination`; the candidate is opened only if that member alone would let it through). The
states that are not covered carry weight at most `ε`. Then it is opened with chance at most `b + ε`. -/
theorem panel_with_rest {S : Type*} [Fintype S] [DecidableEq S] (w o : S → ℝ) (C : Finset S) (b ε : ℝ)
    (hw : ∀ s, 0 ≤ w s) (h1 : ∑ s, w s = 1) (ho : ∀ s, o s ≤ 1) (hb : 0 ≤ b)
    (hC : ∀ s ∈ C, o s ≤ b) (hε : ∑ s ∈ Cᶜ, w s ≤ ε) :
    ∑ s, w s * o s ≤ b + ε := by
  rw [← sum_add_sum_compl C]
  have a : ∑ s ∈ C, w s * o s ≤ b := by
    calc ∑ s ∈ C, w s * o s ≤ ∑ s ∈ C, w s * b := sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hC s hs) (hw s)
      _ = (∑ s ∈ C, w s) * b := by rw [sum_mul]
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right
          (h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ C) fun s _ _ => hw s) hb
      _ = b := one_mul b
  have c : ∑ s ∈ Cᶜ, w s * o s ≤ ∑ s ∈ Cᶜ, w s :=
    sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) (ho s)
  linarith

/-- **Faults that nobody found.** Among the real faults that came to light the examiner missed the share `m`; a share
`h` of all real faults never came to light, and the worst case is that it missed all of those. Then its true miss share
is `m (1 - h) + h`, and its odds are at least `h / (1 - h)`, however good the record of the known faults is. -/
theorem unfound {m h : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (h0 : 0 ≤ h) (h1 : h < 1) :
    (m * (1 - h) + h) / (1 - (m * (1 - h) + h)) = m / (1 - m) + h / ((1 - h) * (1 - m))
      ∧ h / (1 - h) ≤ (m * (1 - h) + h) / (1 - (m * (1 - h) + h)) := by
  have a : 0 < 1 - m := by linarith
  have b : 0 < 1 - h := by linarith
  have e : 1 - (m * (1 - h) + h) = (1 - h) * (1 - m) := by ring
  rw [e]
  constructor
  · field_simp
  · rw [div_le_div_iff₀ b (mul_pos b a)]
    nlinarith [mul_nonneg hm0 b.le, mul_nonneg (mul_nonneg hm0 b.le) b.le]

end Gate.Panel
