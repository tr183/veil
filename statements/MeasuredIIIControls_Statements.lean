/-
veil: negative controls for `Veil.MeasuredIII`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/MeasuredIIIControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.MeasuredIII

open scoped BigOperators

namespace Veil.MeasuredIIIControls

open Veil.MeasuredIII

set_option maxRecDepth 100000

/-! ### Conclusions changed -/

/-- `worked_power_minima_two`: the power does not stay at `0.8` once it is reached at `3,065` plants; at `3,090` it is
below again. -/
theorem power_minima_two_not_monotone :
    ¬ ∀ n : ℕ, 3065 ≤ n → 4 / 5 ≤ testPower n (2 / 100 : ℝ) (1 / 6000) (1 / 100) := by
  sorry

/-- `worked_power_minima_fifteen`: the power does not stay at `0.8` once it is reached at `10,010` plants; at
`10,017` it is below again. -/
theorem power_minima_fifteen_not_monotone :
    ¬ ∀ n : ℕ, 10010 ≤ n → 4 / 5 ≤ testPower n (15 / 1000 : ℝ) (1 / 6000) (1 / 100) := by
  sorry

/-- `worked_hold_many_plants`: the allowance at `126` plants a batch pays for fewer than `22,672` rounds of full
service at that floor (`L/q < 22,672`; its whole part is `22,671`). -/
theorem hold_allowance_below_22672 :
    (9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1) < 22672 := by
  sorry

/-! ### Premises -/

/-- `worked_logsq_panels` needs the normalizer `Z` at least the sum of the terms: with `Z = 1/2` the first charge alone,
`1/((1/2)·2·ln² 2) = 1/ln² 2`, exceeds the whole budget `1`. -/
theorem logsq_panels_needs_normalizer :
    ¬ ∀ J : ℕ, ∑ j ∈ Finset.range J,
      1 / ((1 / 2 : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * Real.log ((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  sorry

/-- `independent_draw_conditional` needs the load drawn independently of the past: with the past and the load the same
fair bit, the load given the past `false` is `false` for certain, not the fair marginal. -/
theorem independent_draw_needs_independence :
    (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) false false /
        ∑ x' : Bool, (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) false x' ≠
      ∑ h' : Bool, (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) h' false := by
  sorry

/-- `ville_reach` needs a supermartingale: a process at `0` on the empty record and `1` after any draw reaches `1`
within one draw with chance `1`, above `M([])/1 = 0`. -/
theorem ville_needs_supermartingale :
    ¬ (1 : ℝ) * reachChance (fun _ : Unit => (1 : ℝ)) 1 1 (fun l => if l = [] then 0 else 1) ≤ 0 := by
  sorry

/-- `hazard_eq_choquet` needs `m ≤ n`: with one party, `m = 2`, `c = 1`, `u = 0` and `z = 1`, the hazard is `0`
(`Top_2` of one party is `0` by convention) while the sum over levels is `1`. -/
theorem hazard_choquet_needs_m_le_n :
    hazard 2 1 (fun _ : Fin 1 => 0) (fun _ => 1) = 0 ∧
      ∑ y ∈ (Finset.univ.image (fun _ : Fin 1 => (1 : ℝ))).filter (0 < ·),
        (y - predLevel ((Finset.univ.image (fun _ : Fin 1 => (1 : ℝ))).filter (0 < ·)) y) *
          (1 * ((min (Finset.univ.filter (fun p : Fin 1 => y ≤ (fun _ => (1 : ℝ)) p)).card 2 : ℕ) : ℝ) +
            ∑ p ∈ Finset.univ.filter (fun p : Fin 1 => y ≤ (fun _ => (1 : ℝ)) p), (fun _ : Fin 1 => (0 : ℝ)) p) = 1 := by
  sorry

end Veil.MeasuredIIIControls
