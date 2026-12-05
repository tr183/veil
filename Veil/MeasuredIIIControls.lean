/-
veil: negative controls for `Veil.MeasuredIII`. PROOFS, 5 December 2026.
The statements are those of statements/MeasuredIIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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
  intro H
  have h := ((worked_power_minima_two.2.2.1 3090 (by norm_num)).mpr (by decide +kernel))
  have := H 3090 (by norm_num)
  linarith

/-- `worked_power_minima_fifteen`: the power does not stay at `0.8` once it is reached at `10,010` plants; at
`10,017` it is below again. -/
theorem power_minima_fifteen_not_monotone :
    ¬ ∀ n : ℕ, 10010 ≤ n → 4 / 5 ≤ testPower n (15 / 1000 : ℝ) (1 / 6000) (1 / 100) := by
  intro H
  have h := ((worked_power_minima_fifteen.2.2.1 10017 (by norm_num)).mpr (by decide +kernel))
  have := H 10017 (by norm_num)
  linarith

/-- `worked_hold_many_plants`: the allowance at `126` plants a batch pays for fewer than `22,672` rounds of full
service at that floor (`L/q < 22,672`; its whole part is `22,671`). -/
theorem hold_allowance_below_22672 :
    (9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1) < 22672 := by
  have h := worked_hold_many_plants.2.2.2.2.1
  have := Nat.lt_floor_add_one ((9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1))
  rw [h] at this
  push_cast at this
  linarith

/-! ### Premises -/

/-- `worked_logsq_panels` needs the normalizer `Z` at least the sum of the terms: with `Z = 1/2` the first charge alone,
`1/((1/2)·2·ln² 2) = 1/ln² 2`, exceeds the whole budget `1`. -/
theorem logsq_panels_needs_normalizer :
    ¬ ∀ J : ℕ, ∑ j ∈ Finset.range J,
      1 / ((1 / 2 : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * Real.log ((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  intro H
  have h := H 1
  simp only [Finset.sum_range_one] at h
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have : Real.log 2 ^ 2 < 1 := by nlinarith
  norm_num at h
  rw [inv_le_one₀ (by positivity)] at h
  linarith

/-- `independent_draw_conditional` needs the load drawn independently of the past: with the past and the load the same
fair bit, the load given the past `false` is `false` for certain, not the fair marginal. -/
theorem independent_draw_needs_independence :
    (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) false false /
        ∑ x' : Bool, (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) false x' ≠
      ∑ h' : Bool, (fun h x : Bool => if h = x then (1 / 2 : ℝ) else 0) h' false := by
  simp

/-- `ville_reach` needs a supermartingale: a process at `0` on the empty record and `1` after any draw reaches `1`
within one draw with chance `1`, above `M([])/1 = 0`. -/
theorem ville_needs_supermartingale :
    ¬ (1 : ℝ) * reachChance (fun _ : Unit => (1 : ℝ)) 1 1 (fun l => if l = [] then 0 else 1) ≤ 0 := by
  simp [reachChance]

/-- `hazard_eq_choquet` needs `m ≤ n`: with one party, `m = 2`, `c = 1`, `u = 0` and `z = 1`, the hazard is `0`
(`Top_2` of one party is `0` by convention) while the sum over levels is `1`. -/
theorem hazard_choquet_needs_m_le_n :
    hazard 2 1 (fun _ : Fin 1 => 0) (fun _ => 1) = 0 ∧
      ∑ y ∈ (Finset.univ.image (fun _ : Fin 1 => (1 : ℝ))).filter (0 < ·),
        (y - predLevel ((Finset.univ.image (fun _ : Fin 1 => (1 : ℝ))).filter (0 < ·)) y) *
          (1 * ((min (Finset.univ.filter (fun p : Fin 1 => y ≤ (fun _ => (1 : ℝ)) p)).card 2 : ℕ) : ℝ) +
            ∑ p ∈ Finset.univ.filter (fun p : Fin 1 => y ≤ (fun _ => (1 : ℝ)) p), (fun _ : Fin 1 => (0 : ℝ)) p) = 1 := by
  constructor
  · unfold Veil.hazard
    rw [Veil.topSum_of_lt _ (by simp)]
    simp
  · have him : (Finset.univ.image (fun _ : Fin 1 => (1 : ℝ))).filter (0 < ·) = {1} := by
      ext y; simp [eq_comm]; rintro rfl; norm_num
    have hf : ({x ∈ ({1} : Finset ℝ) | x < 1}) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; norm_num
    rw [him, Finset.sum_singleton]
    simp [predLevel, hf]

end Veil.MeasuredIIIControls
