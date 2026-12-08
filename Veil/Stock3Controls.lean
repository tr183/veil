/-
veil: negative controls for `Veil.Stock3`. PROOFS, 5 December 2026.
The statements are those of statements/Stock3Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample from the paper's examples. Its docstring names the instance.
-/

import Mathlib
import Veil.Stock2
import Veil.Stock3

open scoped BigOperators
open Matrix

namespace Veil.Stock3Controls

open Veil.Stock2 Veil.Stock3

/-! ## Controls of Proposition 11.5(f) and the text after it -/

/-- **The orbit of (d) is not a bound when effects land late.** One stock with recovery `1/2` and potency `1`: one
unit admitted in step `0` with latest step `1`, landing whole in step `1`, takes the stock to `1` in round `2`, while
the charge of immediate landing, `C(1; 0) = 1/2`, puts the bound of (d) at `1/2`. The charge of (f) with the recorded
latest step, `C(1; 1) = 1`, is attained. So the window in `C(k; Δ)` carries weight. -/
theorem immediate_charge_not_bound :
    ∃ L : ℕ → ℕ → Unit → ℝ, (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + 1 < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + 1), L s j m ≤ (if s = 0 then 1 else 0) * 1) ∧
      ∀ X : ℕ → Unit → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
        delayBound (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) 0 (fun s => if s = 0 then 1 else 0)
            (fun _ => 0) 2 () = 1 / 2 ∧
          X 2 () = 1 ∧
          delayBound (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) 0 (fun s => if s = 0 then 1 else 0)
            (fun _ => 1) 2 () = 1 := by
  have hc : ∀ Δ k, delayCharge (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) Δ k () = (1 / 2) ^ (k - Δ) := by
    intro Δ k
    have := scalar_charge (1 / 2) 1 (by norm_num) (by norm_num) Δ k ()
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_mul] at this
    exact this
  have hB : ∀ Δ, delayBound (Matrix.of fun _ _ : Unit => (1 / 2 : ℝ)) (fun _ => 1) 0
      (fun s => if s = 0 then 1 else 0) (fun _ => Δ) 2 () = (1 / 2) ^ (1 - Δ) := by
    intro Δ
    unfold delayBound
    rw [Matrix.mulVec_zero, Pi.zero_apply, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, hc, hc]
    norm_num
  refine ⟨fun s j _ => if s = 0 ∧ j = 1 then 1 else 0, fun s j m => by dsimp only; split_ifs <;> norm_num,
    fun s j h => by funext m; simp only [Pi.zero_apply]; split_ifs with h' <;> [omega; rfl], fun s m => ?_,
    fun X hX0 hX => ?_⟩
  · by_cases hs : s = 0
    · subst hs; simp
    · simp [hs]
  · have h1 : X 1 = fun _ => 0 := by
      rw [hX 0, hX0]; funext m; simp
    have h2 : X 2 = fun _ => 1 := by
      rw [hX 1, h1]; funext m; simp [Matrix.mulVec, dotProduct, Finset.sum_range_succ]
    refine ⟨by rw [hB]; norm_num, by rw [h2], by rw [hB]; norm_num⟩

/-- **The weighted register is not the most a sound gate sustains (Proposition 11.5(f), the example).** With every
delay `3`, the gate of (f) admits `210/563` forever (every stock within its threshold at that rate), more than the
`15/109` of the register kept on the weighted stock. -/
theorem weighted_register_not_sharp :
    (∀ i, (210 / 563 : ℝ) * delayG coupledAbarEx coupledBEx 3 i ≤ coupledXEx i) ∧ (15 / 109 : ℝ) < 210 / 563 := by
  obtain ⟨-, -, -, -, h, -⟩ := worked_delay_rates
  exact ⟨(h (210 / 563) (by norm_num)).mpr le_rfl, by norm_num⟩

/-- **Folding is not exact (Proposition 11.5(f), the text after it).** In the example with every delay `3`, the
folded gate's rate `1/G'_1` is below `210/563`, a rate the gate of (f) admits forever: folding refuses what some sound
gate admits. -/
theorem fold_not_sharp :
    1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) < 210 / 563 ∧
    (∀ i, (210 / 563 : ℝ) * delayG coupledAbarEx coupledBEx 3 i ≤ coupledXEx i) := by
  obtain ⟨-, -, -, -, -, h⟩ := worked_delay_fold
  exact ⟨h, weighted_register_not_sharp.1⟩

/-! ## Control of Proposition 11.2(3) -/

/-- **The pooled mean age is not the age to carry (Proposition 11.2(3), the worked failover).** In the worked
failover, the rates `0` at `A` and the ramp from `3/25` at `B` (`1/50` in `B`'s round `−9`) lie in `[0, 1]`, rise by
at most `1/100` a round, have aged pooled record exactly `1/100`, and reach `3/25` at `B` in round `1`: above
`3/40`, `B`'s bound `1/50` of part 1 carried forward by the pooled record's mean age `11/2`. -/
theorem pooled_mean_age_not_bound :
    ∃ p : Fin 2 → ℤ → ℝ, (∀ s τ, 0 ≤ p s τ ∧ p s τ ≤ 1) ∧ (∀ s τ, p s (τ + 1) ≤ p s τ + 1 / 100) ∧
      ∑ s, ∑ τ ∈ ({0, -9} : Finset ℤ), failW s τ * p s τ = 1 / 100 ∧
      (1 / 100 : ℝ) / (1 / 2) + 1 / 100 * ((1 + 10) / 2) < p 1 1 := by
  let q : Fin 2 → ℝ := ![0, 3 / 25]
  have hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1 := by intro s; fin_cases s <;> norm_num [q]
  refine ⟨fun s τ => agedRamp (q s) (1 / 100) 0 τ,
    fun s τ => (agedRamp_props (q s) (1 / 100) 0 (hq s) (by norm_num)).1 τ,
    fun s τ => (agedRamp_props (q s) (1 / 100) 0 (hq s) (by norm_num)).2 τ, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, failW]
    rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
    norm_num [agedRamp, q]
  · norm_num [agedRamp, q]

end Veil.Stock3Controls
