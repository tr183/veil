/-
veil: negative controls for `Veil.Channels`. PROOFS, 4 December 2026.
The statements are those of statements/ChannelsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro h
  have h1 := h (fun _ _ => 1 / 4) (fun _ _ => by norm_num)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hq : Real.negMulLog ((1 : ℝ) / 4) / Real.log 2 = 1 / 2 := by
    have h4 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    unfold Real.negMulLog
    rw [h4]
    field_simp
    ring
  have e : info (fun (_ : Unit) (_ : Unit) => (1 : ℝ) / 4) = 1 / 2 := by
    unfold info bits
    simp only [Fintype.sum_unique]
    rw [hq]
    norm_num
  rw [e, Real.logb_one] at h1
  norm_num at h1

/-- **Control for `itemwise_info`: a count carries less.** With two items (`n = 2`), item-by-item feedback carries
`2` bits, more than the `log₂ 3` that a count can carry. -/
theorem itemwise_beats_count : Real.logb 2 (2 + 1) < 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [show ((2 : ℝ) + 1) = 3 by norm_num, ← Real.log_div_log, div_lt_iff₀ hl2]
  linarith

/-- **Control for `worked_typed_channel`: four records do not take the key.** `(10⁴)^{16}·5 < 2^{256}`, so four records
of four fields of `10,000` values cannot carry `256` bits (restated alone). -/
theorem four_records_short : (4 + 1) * (10 ^ 4 : ℕ) ^ (4 * 4) < 2 ^ 256 := by
  norm_num

end Veil.ChannelsControls
