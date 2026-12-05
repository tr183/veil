/-
veil: negative controls for `Veil.RoundII`. PROOFS, 5 December 2026.
The statements are those of statements/RoundIIControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The supplements, marked so, record two printed figures the module's numbers do not support: the third composite step is
not `0.0145` to the printed places, and `G/n` is not the confidence level's least point `6.7 × 10⁻⁴`.
-/
import Veil.RoundII

open scoped BigOperators

namespace Veil.RoundIIControls

open Veil Veil.RoundII

noncomputable section

/-- **`custody_alone` needs `ῑ ≤ 1`.** With `ῑ = 2`, `γ = 1`, `λ_A = 0` and `u = 0`, the margin condition of
Proposition 10.9(d) fails at `f_out = 1`, `λ_H = 1`: `γ·(ῑ − λ_A)⁺ = 2 > 1 = λ_H·u° − u`. -/
theorem custody_alone_needs_hib :
    ¬ ∀ p : Fin 1, (1 : ℝ) * max (2 - (fun _ : Fin 1 => (0 : ℝ)) p) 0 ≤
      1 * ((fun _ : Fin 1 => (0 : ℝ)) p + 1 * 1) - (fun _ : Fin 1 => (0 : ℝ)) p := by
  intro h
  have := h 0
  norm_num at this

/-- **`commit_cost_nonneg` needs `x > 0`.** At `x = −1` (where Mathlib's `Real.log` reads `ln |x|`) the cost is `−2`. -/
theorem commit_cost_needs_hx : ¬ 0 ≤ (-1 : ℝ) - 1 - Real.log (-1) := by
  rw [Real.log_neg_eq_log, Real.log_one]
  norm_num

/-- **`zeroPass_least_point (c)` needs `G/n < G·(G/n/6)^{1/n}`.** With one plant and `G = 3` (so `G/n = 3 < 6`, the other
premises kept) the premise fails and the trivial level `δ = 0` is a least point: the bound `K + 3·(1 − δ/6) + δ` rises
with `δ`. -/
theorem zeroPass_positive_needs_premise (K : ℝ) :
    ¬ ((3 : ℝ) / (1 : ℕ) < 3 * ((3 : ℝ) / (1 : ℕ) / 6) ^ ((1 : ℝ) / (1 : ℕ))) ∧
      ∀ δ : ℝ, 0 ≤ δ → zeroPassBound K 3 1 0 ≤ zeroPassBound K 3 1 δ := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · simp only [Nat.cast_one, div_one, Real.rpow_one]
    norm_num
  · unfold zeroPassBound
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    linarith

/-- **`room_level_unique` needs `c > 0`.** With `c = 0`, no newcomers, one party with `u = 0`, `u₀ = 0` and allotment `1`,
the level `a/(c·m + U + N·(c + u₀))` is `1/0 = 0` in Lean's division: the round is within the allotment and the party is
served at least that level, but it is served `1`, not the level. -/
theorem room_level_unique_needs_hc :
    (0 : ℝ) * (topSum 1 (fun _ : Fin 1 => (1 : ℝ)) + ∑ j : Fin 0, (fun _ => (0 : ℝ)) j) +
        ∑ p : Fin 1, (fun _ => (0 : ℝ)) p * (fun _ => (1 : ℝ)) p + 0 * ∑ j : Fin 0, (fun _ => (0 : ℝ)) j ≤ 1 ∧
      (1 : ℝ) / (0 * (1 : ℕ) + ∑ p : Fin 1, (fun _ => (0 : ℝ)) p + (0 : ℕ) * (0 + 0)) ≤ 1 ∧
      ¬ ((1 : ℝ) = 1 / (0 * (1 : ℕ) + ∑ p : Fin 1, (fun _ => (0 : ℝ)) p + (0 : ℕ) * (0 + 0))) := by
  simp

/-- **`slopeR_eq` needs `c ≥ 0`.** With `c = −1`, `m = 0` and one party with `u = h = 0`, `D = 1`, the party is not served
(`h ≤ u`), so its right slope is `0`, but the formula counts it in the top tier (`u + c < h`): the slope is `0`, the
formula `1`. -/
theorem slopeR_eq_needs_hc :
    slopeR 0 (-1) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => 1) 0 = 0 ∧
      (-1 : ℝ) * (0 : ℕ) - (-1) * ((Finset.univ.filter (fun _p : Fin 1 => (0 : ℝ) + -1 < 0 ∧ (0 : ℝ) < 1)).card : ℝ) -
        ∑ _p ∈ Finset.univ.filter (fun _p : Fin 1 => (0 : ℝ) < 0 ∧ (0 : ℝ) ≤ 0 + -1 ∧ (0 : ℝ) < 1), ((0 : ℝ) - 0) = 1 := by
  constructor
  · unfold slopeR partSlope
    simp
  · norm_num

/-- **Supplement: the third composite step is `0.0144` to three figures, not `0.0145`.** With `6` of `20` roles held,
`C(6, 3)/C(20, 3) − C(6, 4)/C(20, 4) = 0.014448…` (`examples/spillover.py` prints `0.01445`), which is not within
`5 × 10⁻⁵` of `0.0145` (`Veil.RoundII.worked_composite_steps` places it within that of `0.0144`). -/
theorem composite_third_step_not_0145 :
    ¬ |((Nat.choose 6 3 : ℝ) / Nat.choose 20 3 - Nat.choose 6 4 / Nat.choose 20 4) - 145 / 10000| ≤ 1 / 20000 := by
  have c3 : (Nat.choose 6 3 : ℝ) = 20 := by norm_num [Nat.choose]
  have c4 : (Nat.choose 6 4 : ℝ) = 15 := by norm_num [Nat.choose]
  have d3 : (Nat.choose 20 3 : ℝ) = 1140 := by norm_num [Nat.choose]
  have d4 : (Nat.choose 20 4 : ℝ) = 4845 := by norm_num [Nat.choose]
  rw [c3, c4, d3, d4, abs_le]
  norm_num

/-- **Supplement: `G/n` is not the confidence level's least point to the printed figures.** For the worked report of
`100` rounds and `866` plants, `G/n = 100·(1/1000)·6·(1 − (77/500)²)/866 = 6.764 × 10⁻⁴` is not within `5 × 10⁻⁶` of
`6.7 × 10⁻⁴`; the least point, which `Veil.RoundII.worked_least_points` places in `[6.65, 6.74] × 10⁻⁴`, is. -/
theorem least_point_is_not_G_over_n :
    ¬ |100 * (1 / 1000) * 6 * (1 - (77 / 500 : ℝ) ^ 2) / 866 - 67 / 100000| ≤ 5 / 10 ^ 6 := by
  rw [abs_le]
  norm_num

end

end Veil.RoundIIControls
