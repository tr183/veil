/-
veil: negative controls for `Veil.Channels`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/ChannelsControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Channels

open scoped BigOperators

namespace Veil.ChannelsControls

open Veil.Channels

/-- **Control for `info_le_log_card`: the weights must form a law.** With a one-point secret and a one-point message
and the single weight `1/4` (not summing to one), both marginals and the joint have `bits = (1/4)·log₂ 4 = 1/2`, so
`info = 1/2 > 0 = log₂ 1`. -/
theorem info_needs_law :
    ¬ ∀ P : Unit → Unit → ℝ, (∀ s y, 0 ≤ P s y) → info P ≤ Real.logb 2 1 := by
  sorry

/-- **Control for `itemwise_info`: a count carries less.** With two items (`n = 2`), item-by-item feedback carries
`2` bits, more than the `log₂ 3` that a count can carry. -/
theorem itemwise_beats_count : Real.logb 2 (2 + 1) < 2 := by
  sorry

/-- **Control for `worked_typed_channel`: four records do not take the key.** `(10⁴)^{16}·5 < 2^{256}`, so four records
of four fields of `10,000` values cannot carry `256` bits (restated alone). -/
theorem four_records_short : (4 + 1) * (10 ^ 4 : ℕ) ^ (4 * 4) < 2 ^ 256 := by
  sorry

end Veil.ChannelsControls
