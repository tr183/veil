/-
veil: negative controls for `Veil.Limits`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/LimitsControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Limits

open scoped BigOperators

namespace Veil.LimitsControls

open Veil.Limits

/-- **Control for `removal_selects`: averages over kinds are not a bound for the least detectable kind.** In the
worked example the average detection after two rounds, `0.32`, exceeds the poorly caught kind's `1/10`: an average
over classes overstates detection for the class that matters. -/
theorem average_overstates_worst :
    (1 / 10 : ℝ) < ((9 / 10 : ℝ) * (1 / 5) ^ 2 * (4 / 5) + 1 / 10 * (9 / 10) ^ 2 * (1 / 10)) /
      (9 / 10 * (1 / 5) ^ 2 + 1 / 10 * (9 / 10) ^ 2) := by
  sorry

/-- **Control for `once_bound`: the exponent cannot be dropped.** A procedure that certifies after exactly `n = 1`
unit (`ν 1 = 1`, `β = 1`) with `x = 1/2` has `δ = 1/2`; at `p = 1/4` it certifies before the harm with chance `3/4`,
more than `δ/β = 1/2`: the bound `(δ/β)^r` with `r < 1` is needed, not `δ/β`. -/
theorem once_needs_exponent :
    (1 - (1 / 2 : ℝ)) ^ 1 ≤ 1 / 2 ∧ (1 / 2 : ℝ) / 1 < (1 - 1 / 4) ^ 1 / 1 := by
  sorry

/-- **Control for `cumulative_charge`: a cap on each lease does not bound the total.** If each of `T` leases is capped
at `Ē` but leases are not counted by party, cumulative exposure reaches `T·Ē`; with `g` the identity, `T = 3` and
`Ē = 1`, the charge is `3`, more than `g(m·Ē) − g(0) = 1` for one party. -/
theorem lease_cap_not_bound :
    ∑ t ∈ Finset.range 3, (((t + 1 : ℕ) : ℝ) - (t : ℝ)) = 3 ∧ (1 : ℝ) * 1 - 0 < 3 := by
  sorry

/-- **Control for `participation_commitment`: without the commitment, adopting is not an equilibrium.** In the plain
game a provider facing an adopter gains by not adopting. -/
theorem plain_game_defects : payoff true true < payoff false true := by
  sorry

end Veil.LimitsControls
