/-
veil: negative controls for `Veil.Limits`. PROOFS, 4 December 2026.
The statements are those of statements/LimitsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  norm_num

/-- **Control for `once_bound`: the exponent cannot be dropped.** A procedure that certifies after exactly `n = 1`
unit (`ν 1 = 1`, `β = 1`) with `x = 1/2` has `δ = 1/2`; at `p = 1/4` it certifies before the harm with chance `3/4`,
more than `δ/β = 1/2`: the bound `(δ/β)^r` with `r < 1` is needed, not `δ/β`. -/
theorem once_needs_exponent :
    (1 - (1 / 2 : ℝ)) ^ 1 ≤ 1 / 2 ∧ (1 / 2 : ℝ) / 1 < (1 - 1 / 4) ^ 1 / 1 := by
  constructor <;> norm_num

/-- **Control for `cumulative_charge`: a cap on each lease does not bound the total.** If each of `T` leases is capped
at `Ē` but leases are not counted by party, cumulative exposure reaches `T·Ē`; with `g` the identity, `T = 3` and
`Ē = 1`, the charge is `3`, more than `g(m·Ē) − g(0) = 1` for one party. -/
theorem lease_cap_not_bound :
    ∑ t ∈ Finset.range 3, (((t + 1 : ℕ) : ℝ) - (t : ℝ)) = 3 ∧ (1 : ℝ) * 1 - 0 < 3 := by
  constructor <;> norm_num [Finset.sum_range_succ]

/-- **Control for `participation_commitment`: without the commitment, adopting is not an equilibrium.** In the plain
game a provider facing an adopter gains by not adopting. -/
theorem plain_game_defects : payoff true true < payoff false true := by
  decide

end Veil.LimitsControls
