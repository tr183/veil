/-
veil: negative controls for `Veil.Efficiency`. PROOFS, 7 December 2026.
The statements are those of statements/EfficiencyControls_Statements.lean, word for word. The statements file was made
from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Efficiency

open scoped BigOperators
open Filter Topology

namespace Veil.EfficiencyControls

open Veil.Efficiency

noncomputable section

/-- **`persistent_cover_crosses` needs efficiency that grows (control).** With `ρ = 1`, one unit of uncovered compute of
capability `1` never reaches `K = 2`. -/
theorem cross_needs_growth : ¬ ∃ t : ℕ, (2 : ℝ) ≤ 1 * 1 * 1 ^ t := by
  rintro ⟨t, ht⟩
  rw [one_pow] at ht
  norm_num at ht

/-- **`persistent_cover_crosses` needs uncovered compute bounded below (control).** Uncovered compute `(1/2)^t`, always
positive but with no positive lower bound, of capability `1` per unit at round `0` and efficiency `ρ = 2`, stays at
capability `1`, below `K = 2`, in every round. -/
theorem cross_needs_floor : ∀ t : ℕ, (1 / 2 : ℝ) ^ t * 1 * 2 ^ t < 2 := by
  intro t
  rw [mul_one, ← mul_pow]
  norm_num

/-- **`ceiling_never_crosses` needs `c_max · E_max < K` strictly (control).** With `c_max = E_max = K = 1` and the
compute and capability at their ceilings, round `0` reaches `K`. -/
theorem ceiling_needs_strict : ¬ ((fun _ : ℕ => (1 : ℝ)) 0 * (fun _ : ℕ => (1 : ℝ)) 0 < 1) := by
  norm_num

/-- **`shared_efficiency_share` needs the efficiency shared (control).** If only the outsider's compute doubles its
capability (`E_out = 2`, `E_in = 1`), equal compute (`c_out = c_in = 1`) gives the outsider `2/3` of the capability,
not its share of the compute, `1/2`. -/
theorem outsider_only_efficiency :
    (1 : ℝ) * 2 / (1 * 2 + 1 * 1) = 2 / 3 ∧ (1 : ℝ) * 2 / (1 * 2 + 1 * 1) ≠ 1 / (1 + 1) := by
  constructor <;> norm_num

/-- **`survival_tendsto_zero` needs a gap `δ > 0` (control).** With every round passing without harm for certain
(`q t = 1`, `δ = 0`), the chance of no harm in `T` rounds is `1` for every `T` and does not tend to `0`. -/
theorem survival_needs_gap :
    ¬ Tendsto (fun T : ℕ => ∏ t ∈ Finset.range T, (fun _ : ℕ => (1 : ℝ)) t) atTop (𝓝 0) := by
  simp only [Finset.prod_const_one]
  intro h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

/-- **`survival_tendsto_zero_of_not_summable` needs the infinite sum (control).** With the chance of a harm in round `t`,
given none before, `p t = 1/(t + 2)^2`, whose sum is finite, the chance of no harm in the first `T` rounds is
`(T + 2)/(2(T + 1))`, above `1/2` for every `T`, so it does not tend to `0`. -/
theorem survival_needs_divergence :
    Summable (fun t : ℕ => 1 / ((t : ℝ) + 2) ^ 2) ∧
      ∀ T : ℕ, (1 / 2 : ℝ) < ∏ t ∈ Finset.range T, (1 - 1 / ((t : ℝ) + 2) ^ 2) := by
  constructor
  · have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact_mod_cast h
  · have key : ∀ T : ℕ, ∏ t ∈ Finset.range T, (1 - 1 / ((t : ℝ) + 2) ^ 2) =
        ((T : ℝ) + 2) / (2 * ((T : ℝ) + 1)) := by
      intro T
      induction T with
      | zero => norm_num
      | succ T ih =>
        rw [Finset.prod_range_succ, ih]
        push_cast
        field_simp
        ring
    intro T
    rw [key T, lt_div_iff₀ (by positivity)]
    linarith

/-- **`efficiency_floor_le_iff` counts the growth of potency (control).** With `φ₀ = 1`, the other factors falling by
`ζ = 1/2`, potency per metered unit growing by `ρ = 3/2` and `L = 1`, the level computed without efficiency,
`L(1 − ζ)/φ₀ = 1/2`, overspends the allowance by the third round: the floors of rounds `0` to `2` sum to `37/32`. -/
theorem ignoring_efficiency_overspends :
    ∑ t ∈ Finset.range 3, (1 : ℝ) * (3 / 2) ^ t * (1 / 2) ^ t * (1 * (1 - 1 / 2) / 1) = 37 / 32 ∧
      (1 : ℝ) < 37 / 32 := by
  constructor
  · simp [Finset.sum_range_succ]
    norm_num
  · norm_num

/-- **`reservation_short` is strict when potency grows (control).** With `ρ = 2` and `T = 2`, a reservation of `2`
rounds of round `0`'s charge meets `1 + 2 = 3` rounds of it. -/
theorem reservation_short_strict : (2 : ℝ) < ∑ k ∈ Finset.range 2, (2 : ℝ) ^ k := by
  norm_num [Finset.sum_range_succ]

/-- **`growing_use_floor_le_iff` counts the growth of use (control).** With `χ₀ = 1`, the other factors falling by
`ζ = 1/2`, potency constant (`ρ = 1`), use growing by `g = 3/2` a round and `L = 1`, the level computed without the
growth of use, `L(1 − ζρ)/χ₀ = 1/2`, overspends the allowance by the third round: the floors of the work `(1/2)(3/2)^t`
in rounds `0` to `2` sum to `37/32`. The level that counts the growth is `L(1 − ζρg)/χ₀ = 1/4`. -/
theorem ignoring_use_growth_overspends :
    ∑ t ∈ Finset.range 3, (1 : ℝ) * 1 ^ t * (1 / 2) ^ t * (1 * (1 - 1 / 2 * 1) / 1 * (3 / 2) ^ t) = 37 / 32 ∧
      (1 : ℝ) < 37 / 32 := by
  constructor
  · norm_num [Finset.sum_range_succ]
  · norm_num

end

end Veil.EfficiencyControls
