/-
veil: negative controls for `Veil.OutsideStock`. PROOFS, 7 December 2026.
The statements are those of statements/OutsideStockControls_Statements.lean, word for word. The statements file was
made from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a
build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.OutsideStock

open scoped BigOperators
open Filter Topology

namespace Veil.OutsideStockControls

open Veil.OutsideStock

noncomputable section

/-- **The gate of Proposition 11.4 needs the inflow in its upper stock (control).** With `r = 1/2`, `ν̄ = 1`, `x* = 1`
and a request of `1/2` a round, a gate whose upper stock leaves out an inflow of `1/4` a round sees `3/4` after two
rounds from empty and admits, while the stock with the inflow, at its bounds, is `9/8`, above `x*`. -/
theorem inflow_blind_gate_overshoots :
    (1 - (1 : ℝ) / 2) * ((1 - 1 / 2) * 0 + 1 * (1 / 2)) + 1 * (1 / 2) = 3 / 4 ∧
      (1 - (1 : ℝ) / 2) * ((1 - 1 / 2) * 0 + 1 * (1 / 2) + 1 / 4) + 1 * (1 / 2) + 1 / 4 = 9 / 8 ∧
      (1 : ℝ) < 9 / 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **`outside_breaks` needs `w > r x*` strictly (control).** With `r = 1/2`, `x* = 1` and an inflow of exactly
`r x* = 1/2` a round, the stock from empty, `1 − (1/2)^t`, meets the recursion with equality and never exceeds `1`. -/
theorem outside_boundary_holds :
    ∀ t : ℕ, (1 - (1 : ℝ) / 2) * (1 - (1 / 2) ^ t) + 1 / 2 = 1 - (1 / 2) ^ (t + 1) ∧ 1 - ((1 : ℝ) / 2) ^ t ≤ 1 := by
  intro t
  constructor
  · rw [pow_succ]
    ring
  · have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    linarith

/-- **`growing_inflow_breaks` needs the inflow to grow (control).** With `ρ = 1`, an inflow of `1/4` a round and full
recovery, the stock is `1/4` in every round, below `x* = 1`. -/
theorem growth_needs_rho : ∀ t : ℕ, (1 - (1 : ℝ)) * (1 / 4) + 1 / 4 * 1 ^ t < 1 := by
  intro t
  rw [one_pow]
  norm_num

end

end Veil.OutsideStockControls
