/-
veil: sustainability across generations (V3). PROOFS, 4 December 2026.
The statements are those of statements/Generations_Statements.lean, word for word.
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
  calc W * ∑ t ∈ Finset.range T, φ t = ∑ t ∈ Finset.range T, φ t * W := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    _ ≤ ∑ t ∈ Finset.range T, h t := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htT := Finset.mem_range.mp ht
        calc φ t * W ≤ φ t * w t := mul_le_mul_of_nonneg_left (hW t htT) (hφ t)
          _ ≤ h t := hh t htT
    _ ≤ L := hL

/-- **V3(b).** If the floors `φ t ≥ 0` have no finite sum, no allowance `L` keeps every round's work at least
`W > 0` forever: over some horizon the certified hazards exceed `L`. -/
theorem no_work_floor_forever (φ w h : ℕ → ℝ) (W L : ℝ) (hφ : ∀ t, 0 ≤ φ t) (hdiv : ¬ Summable φ)
    (hW0 : 0 < W) (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  have htend : Filter.Tendsto (fun T => ∑ t ∈ Finset.range T, φ t) Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hφ).mp hdiv
  obtain ⟨T, hT⟩ := (htend.eventually_gt_atTop (L / W)).exists
  refine ⟨T, ?_⟩
  have h1 : L < W * ∑ t ∈ Finset.range T, φ t := by
    rw [div_lt_iff₀ hW0] at hT; linarith
  have h2 : W * ∑ t ∈ Finset.range T, φ t ≤ ∑ t ∈ Finset.range T, h t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc W * φ t = φ t * W := mul_comm _ _
      _ ≤ φ t * w t := mul_le_mul_of_nonneg_left (hW t) (hφ t)
      _ ≤ h t := hh t
  linarith

/-- **V3(c).** If the floor falls geometrically, `φ t = φ₀ ρ^t` with `φ₀ > 0` and `0 ≤ ρ < 1`, then work
`L(1 − ρ)/φ₀` in every round, certified at exactly its floor, spends at most `L ≥ 0` over every horizon `T`. -/
theorem geometric_work_sustained (φ₀ ρ L : ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * (L * (1 - ρ) / φ₀) ≤ L := by
  have hφ₀' : φ₀ ≠ 0 := ne_of_gt hφ₀
  have hsum : ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * (L * (1 - ρ) / φ₀)
      = L * ((∑ t ∈ Finset.range T, ρ ^ t) * (1 - ρ)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have hgeom : (∑ t ∈ Finset.range T, ρ ^ t) * (1 - ρ) = 1 - ρ ^ T := by
    have := geom_sum_mul ρ T
    linarith
  rw [hsum, hgeom]
  have : 0 ≤ ρ ^ T := pow_nonneg hρ0 T
  nlinarith

/-- **V3(d), the floor is not an artifact of certificates.** Let the chances `x t ∈ [0, 1]` of a harm in successive
independent rounds be such that no harm occurs in `T` rounds with chance `∏ (1 − x t)`, and let that chance be at
least `1 − ε`, with `ε < 1`. Then `x 0 + … + x (T − 1) ≤ −log (1 − ε)`. -/
theorem sum_le_neg_log (T : ℕ) (x : ℕ → ℝ) (ε : ℝ) (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∀ t, x t ≤ 1) (hε : ε < 1)
    (hsurv : 1 - ε ≤ ∏ t ∈ Finset.range T, (1 - x t)) :
    ∑ t ∈ Finset.range T, x t ≤ -Real.log (1 - ε) := by
  have hpos : 0 < 1 - ε := by linarith
  have hprod : ∏ t ∈ Finset.range T, (1 - x t) ≤ Real.exp (-∑ t ∈ Finset.range T, x t) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun t _ => by linarith [hx1 t]) fun t _ => ?_
    have := Real.add_one_le_exp (-x t)
    linarith
  have h1 : 1 - ε ≤ Real.exp (-∑ t ∈ Finset.range T, x t) := le_trans hsurv hprod
  have h2 : Real.log (1 - ε) ≤ -∑ t ∈ Finset.range T, x t := by
    rw [Real.log_le_iff_le_exp hpos]; exact h1
  linarith

end Veil
