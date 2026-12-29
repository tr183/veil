import Mathlib
/-! Small changes measured from yesterday's system, and from an anchor. -/
namespace Gate.Anchor
variable {X : Type*} [PseudoMetricSpace X]

/-- Changes of at most `η`, each measured from the last version: only `n * η` is known after `n`. -/
theorem drift_from_last (x : ℕ → X) (η : ℝ) (h : ∀ i, dist (x i) (x (i + 1)) ≤ η) (n : ℕ) :
    dist (x 0) (x n) ≤ n * η := by
  have := dist_le_range_sum_of_dist_le n (f := x) (d := fun _ => η) (fun _ => h _)
  simpa using this

/-- That is attained, so no bound free of `n` holds. -/
theorem drift_attained (η : ℝ) (hη : 0 ≤ η) :
    ∃ x : ℕ → ℝ, (∀ i, dist (x i) (x (i + 1)) ≤ η) ∧ ∀ n : ℕ, dist (x 0) (x n) = n * η := by
  refine ⟨fun i => i * η, fun i => ?_, fun n => ?_⟩
  · rw [Real.dist_eq]; push_cast
    rw [show (i : ℝ) * η - (i + 1) * η = -η by ring, abs_neg, abs_of_nonneg hη]
  · rw [Real.dist_eq]; simp [abs_of_nonneg hη]

/-- With anchors, each within `r` of the one before, a system within `r` of anchor `m` is within
`(m + 1) * r` of the first, however many small changes were made. -/
theorem drift_from_anchor (a : ℕ → X) (y : X) (r : ℝ) (m : ℕ)
    (ha : ∀ i, dist (a i) (a (i + 1)) ≤ r) (hy : dist (a m) y ≤ r) :
    dist (a 0) y ≤ (m + 1) * r := by
  have h := drift_from_last a r ha m
  have := dist_triangle (a 0) (a m) y
  linarith

/-- So a system at distance `R` from the first anchor needs at least `R / r - 1` new anchors. -/
theorem anchors_needed (a : ℕ → X) (y : X) (r : ℝ) (hr : 0 < r) (m : ℕ)
    (ha : ∀ i, dist (a i) (a (i + 1)) ≤ r) (hy : dist (a m) y ≤ r) :
    dist (a 0) y / r - 1 ≤ m := by
  have h := drift_from_anchor a y r m ha hy
  have : dist (a 0) y / r ≤ m + 1 := by rw [div_le_iff₀ hr]; exact h
  linarith

end Gate.Anchor
