import Mathlib
/-! The blind examination: one honest examiner, scored alone, is enough. -/
open Finset
namespace Gate.Blind
variable {N : ℕ}

/-- `N` places: one candidate and `N - 1` flawed copies, in a random order. The candidate stands at `u`,
each place equally likely. `q u B` is the chance that the examiner misses exactly the items at the places
`B`, when the candidate stands at `u`. The candidate is opened if it is missed and at most `J` items are
missed in all, that is, at most `J - 1` copies. -/
noncomputable def opened (q : Fin N → Finset (Fin N) → ℝ) (J : ℕ) : ℝ :=
  (∑ u, ∑ B with (u ∈ B ∧ #B ≤ J), q u B) / N

/-- **The blind examination.** If what is missed does not depend on where the candidate stands, a dangerous
candidate is opened with chance at most `J / N`. Nothing is assumed about how misses depend on each other. -/
theorem blind_examination (hN : 0 < N) (q : Finset (Fin N) → ℝ) (hq : ∀ B, 0 ≤ q B)
    (h1 : ∑ B, q B = 1) (J : ℕ) : opened (fun _ => q) J ≤ (J : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold opened
  refine div_le_div_of_nonneg_right ?_ hN'.le
  simp_rw [sum_filter]
  rw [sum_comm]
  calc _ ≤ ∑ B, (J : ℝ) * q B := sum_le_sum fun B _ => ?_
    _ = J := by rw [← mul_sum, h1, mul_one]
  by_cases hB : #B ≤ J
  · simp only [hB, and_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun u => u ∈ B) = B := by ext; simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (hq B)
  · simp only [hB, and_false, ite_false, sum_const_zero]
    exact mul_nonneg (by positivity) (hq B)

/-- **It is attained** by an examiner that always misses the same `J` places. -/
theorem blind_attained (B₀ : Finset (Fin N)) :
    opened (fun _ B => if B = B₀ then 1 else 0) (#B₀) = (#B₀ : ℝ) / N := by
  unfold opened
  congr 1
  have : ∀ u : Fin N, (∑ B with (u ∈ B ∧ #B ≤ #B₀), if B = B₀ then (1 : ℝ) else 0)
      = if u ∈ B₀ then 1 else 0 := by
    intro u
    rw [sum_ite_eq']
    simp
  simp_rw [this]
  simp

/-- If the examiner can partly tell, or misses a real fault more readily than a planted one, by at most `Δ`
on any event, the bound rises by at most `Δ`. -/
theorem blind_with_gap (hN : 0 < N) (q : Finset (Fin N) → ℝ) (hq : ∀ B, 0 ≤ q B) (h1 : ∑ B, q B = 1)
    (q' : Fin N → Finset (Fin N) → ℝ) (Δ : ℝ)
    (hΔ : ∀ u (E : Finset (Finset (Fin N))), ∑ B ∈ E, q' u B ≤ ∑ B ∈ E, q B + Δ) (J : ℕ) :
    opened q' J ≤ (J : ℝ) / N + Δ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := blind_examination hN q hq h1 J
  have : opened q' J ≤ opened (fun _ => q) J + Δ := by
    unfold opened
    rw [div_add' _ _ _ hN'.ne']
    refine div_le_div_of_nonneg_right ?_ hN'.le
    calc _ ≤ ∑ u : Fin N, (∑ B with (u ∈ B ∧ #B ≤ J), q B + Δ) := sum_le_sum fun u _ => hΔ u _
      _ = _ := by rw [sum_add_distrib]; simp [mul_comm]
  linarith

/-- **The panel.** Every member must pass the candidate and is scored alone. Panels are drawn by `w`; on a panel in
`G` some member is honest and blind, so the candidate is opened with chance at most `β`. No independence is used. -/
theorem panel {D : Type*} [Fintype D] [DecidableEq D] (w o : D → ℝ) (G : Finset D) (β : ℝ)
    (hw : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1) (hβ : 0 ≤ β) (ho : ∀ d, o d ≤ 1) (hG : ∀ d ∈ G, o d ≤ β) :
    ∑ d, w d * o d ≤ ∑ d ∈ Gᶜ, w d + β := by
  rw [← sum_add_sum_compl G]
  have a : ∑ d ∈ G, w d * o d ≤ β := by
    calc _ ≤ ∑ d ∈ G, w d * β := sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hG d hd) (hw d)
      _ = (∑ d ∈ G, w d) * β := by rw [sum_mul]
      _ ≤ 1 * β := mul_le_mul_of_nonneg_right
          (h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ G) fun d _ _ => hw d) hβ
      _ = β := one_mul β
  have b : ∑ d ∈ Gᶜ, w d * o d ≤ ∑ d ∈ Gᶜ, w d :=
    sum_le_sum fun d _ => by nlinarith [hw d, ho d]
  linarith

/-- **Scoring the panel as a whole fails.** Two examiners, any number of copies: the hostile one refuses every copy
and passes the candidate, the honest one misses everything. Some member catches each copy, and nobody refuses
the candidate. -/
theorem pooled_score_fails (u : Fin N) :
    ∃ honest hostile : Finset (Fin N), (∀ i, i ≠ u → i ∉ honest ∩ hostile) ∧ u ∈ honest ∩ hostile :=
  ⟨univ, {u}, fun i hi h => hi (by simpa using h), by simp⟩

end Gate.Blind
