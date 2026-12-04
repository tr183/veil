/-
veil: how much a count, a template or a gate lets through (Sections 10 and 11). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Channels.lean` repeats every definition and statement word for word.
Mathlib v4.36.0 has no Shannon entropy, so this module defines it for finite laws, in bits, from mathlib's
`Real.negMulLog` (`x ↦ −x·log x`): `bits q = Σ_y −q y·log₂ q y`, and the information a message `Y` carries about a
secret `S` with joint law `P` is `I(S; Y) = H(S) + H(Y) − H(S, Y)`. The paper's "carries at most `log₂ C` bits" is read
as this mutual information.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Channels

noncomputable section

/-- Shannon entropy in bits of a finite law `q`. -/
def bits {β : Type} [Fintype β] (q : β → ℝ) : ℝ :=
  ∑ y, Real.negMulLog (q y) / Real.log 2

/-- The information, in bits, that the message carries about the secret under the joint law `P s y`:
`H(S) + H(Y) − H(S, Y)`. -/
def info {σ β : Type} [Fintype σ] [Fintype β] (P : σ → β → ℝ) : ℝ :=
  bits (fun s => ∑ y, P s y) + bits (fun y => ∑ s, P s y) - bits (fun sy : σ × β => P sy.1 sy.2)

/-- **A channel of at most `C` values carries at most `log₂ C` bits (Section 11).** Whatever the joint law of a secret
and a message, if the message takes values in a set of at most `C` elements its readers can tell apart, it carries at
most `log₂ C` bits about the secret. -/
theorem info_le_log_card {σ β : Type} [Fintype σ] [Fintype β] (P : σ → β → ℝ) (C : ℕ)
    (hP0 : ∀ s y, 0 ≤ P s y) (hP1 : ∑ s, ∑ y, P s y = 1) (hC : Fintype.card β ≤ C) :
    info P ≤ Real.logb 2 C := by
  sorry

/-- **A count over `n` items tells at most `log₂(n + 1)` bits (Section 10).** Whatever law the items planted among `n`
follow, a count of passes (a value in `0, …, n`) carries at most `log₂(n + 1)` bits about which were planted. -/
theorem count_info_le (n : ℕ) (P : (Fin n → Bool) → Fin (n + 1) → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∑ s, ∑ y, P s y = 1) :
    info P ≤ Real.logb 2 (n + 1) := by
  sorry

/-- **Item by item, `n` bits (Section 10).** With the planted set uniform over all `2^n` subsets and the feedback
reporting every item, the feedback carries exactly `n` bits. -/
theorem itemwise_info (n : ℕ) :
    info (fun s y : Fin n → Bool => if s = y then (1 : ℝ) / 2 ^ n else 0) = n := by
  sorry

/-- What the recipient of a typed channel receives: some number `j ≤ n_r` of records, each giving every one of the
`m_f` fields of the template, in the template's order, one of `V` values (an absent value read as zero). -/
abbrev Filing (nr mf V : ℕ) := Σ j : Fin (nr + 1), Fin j → Fin mf → Fin V

/-- **The typed channel's count (Section 11).** For `V ≥ 1`, there are at most `(n_r + 1)·V^{m_f·n_r}` filings a
recipient can tell apart. -/
theorem filing_card_le (nr mf V : ℕ) (hV : 1 ≤ V) :
    Fintype.card (Filing nr mf V) ≤ (nr + 1) * V ^ (mf * nr) := by
  sorry

/-- **A typed channel carries at most `n_r·m_f·log₂ V + log₂(n_r + 1)` bits (Section 11).** Whatever the holder knows
and however it names or orders fields, what the recipient receives is a filing, so for `V ≥ 1` it carries at most
`n_r·m_f·log₂ V` bits in the values and `log₂(n_r + 1)` in how many records are filed. -/
theorem typed_channel_bits {σ : Type} [Fintype σ] (nr mf V : ℕ) (hV : 1 ≤ V) (P : σ → Filing nr mf V → ℝ)
    (hP0 : ∀ s y, 0 ≤ P s y) (hP1 : ∑ s, ∑ y, P s y = 1) :
    info P ≤ nr * mf * Real.logb 2 V + Real.logb 2 (nr + 1) := by
  sorry

/-- **The typed channel, worked (Section 11).** Four fields of `10,000` values carry about `53` bits a record
(`4·log₂ 10⁴ = 53.15`); seven billion parameters at `16` bits take about `2.1 × 10⁹` records at that rate; and a key of
`256` bits takes five records: four records give at most `5·(10⁴)^{16} < 2^{256}` filings, five give
`(10⁴)^{20} ≥ 2^{256}` filings with five records alone. -/
theorem worked_typed_channel :
    |4 * Real.logb 2 (10 ^ 4) - 53| ≤ 1 / 2 ∧
      |7 * 10 ^ 9 * 16 / (4 * Real.logb 2 (10 ^ 4)) - 21 / 10 * 10 ^ 9| ≤ 5 * 10 ^ 7 ∧
      (4 + 1) * (10 ^ 4) ^ (4 * 4) < 2 ^ 256 ∧ 2 ^ 256 ≤ (10 ^ 4) ^ (4 * 5) := by
  sorry

end

end Veil.Channels
