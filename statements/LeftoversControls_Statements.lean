/-
veil: negative controls for `Veil.Leftovers`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/LeftoversControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Leftovers

open scoped BigOperators

namespace Veil.LeftoversControls

section PartAControls

open Veil.Leftovers

set_option maxRecDepth 100000

/-- `worked_removal_cases`: the printed `3,645` is not the least count at a true chance `1/50`; fewer cases already
certify the need with chance at least `0.8` (`3,580` do). -/
theorem removal_cases_3645_not_least :
    ¬ ∀ n < 3645, klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5 := by
  sorry

/-- `worked_removal_cases`: the power does not stay at `0.8` once it is reached at `3,580` cases; at `3,581` the
count needed rises to `66` and the power is below `0.8` again. -/
theorem removal_cases_not_monotone :
    ¬ ∀ n : ℕ, 3580 ≤ n → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50) := by
  sorry

end PartAControls

section PartBControls

open Veil.Leftovers

/-- `removal_beats_other_inputs`: the judges' power `d_J` is not among the inputs that leave the decision alone over
their range: at `d_J = 9/19`, a tenth of the worked odds `9`, removal no longer beats the ledger alone. -/
theorem judges_power_moves_decision :
    ¬ ∀ dJ : ℝ, 9 / 19 ≤ dJ → dJ ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1 := by
  sorry

/-- `removal_beats_iff_qJ`: the decision does not hold over the whole range of the judges' wrongful chance, from a tenth
to ten times the worked odds `1/3` (`q_J` from `1/31` to `10/13`): at `10/13` removal does not beat the ledger. -/
theorem judges_error_moves_decision :
    ¬ ∀ qJ : ℝ, 1 / 31 ≤ qJ → qJ ≤ 10 / 13 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) qJ (9 / 10) (1 / 10000) 1 := by
  sorry

end PartBControls

section PartCControls

open Veil Veil.Leftovers

/-- `np_threshold_most_powerful` needs the alternative rate at most `x₀` (`p ≤ x₀`): with one draw, `x₀ = 1/4` and
`p = 3/4`, the threshold test `npThreshold 0 (1/3)` (certify with chance `1/3` on no event) has chance `1/4` at `x₀`,
and the test that certifies on one event has the same chance at `x₀` but power `3/4` at `p`, against `1/12`. -/
theorem np_threshold_needs_p_le_x0 :
    ¬ ∀ φ : ℕ → ℝ, (∀ i, 0 ≤ φ i ∧ φ i ≤ 1) →
      npExp 1 (1 / 4) φ ≤ npExp 1 (1 / 4) (npThreshold 0 (1 / 3)) →
      npExp 1 (3 / 4) φ ≤ npExp 1 (3 / 4) (npThreshold 0 (1 / 3)) := by
  sorry

/-- `exposure_le_allot` needs `m > 0`: with no adversarial party (`m = 0`) and no records, one party's exposure `2`
costs nothing, so it is within the allotment `1` and above `a/c = 1`. -/
theorem exposure_le_allot_needs_m_pos :
    ¬ ∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → hazard 0 1 (fun _ => 0) e ≤ 1 → ∀ p, e p ≤ 1 / 1 := by
  sorry

end PartCControls

section PartDControls

open Veil Veil.Leftovers

/-- `foresight_round_finite` needs the adversary's positions capped at `m` (premise `hA`): with `m = 1` and the
adversary holding both of two parties, each at exposure `1/2` with `γ = 1`, no authorizers and no own term, each
position harms with chance `1/2 = γ·e p` (in complementary halves of the round), yet some position harms with chance
`1`, above the hazard `γ·ῑ·Top_1(e) = 1/2`. -/
theorem union_needs_position_cap :
    ∃ (w : Bool → ℝ) (hit : Bool → Fin 2 → Bool), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      1 < (Finset.univ : Finset (Fin 2)).card ∧
      (∀ p, ∑ ω, w ω * (if hit ω p = true then 1 else 0) ≤ 1 * (1 / 2 : ℝ)) ∧
      hazard 1 1 (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1 / 2) <
        ∑ ω, w ω * (if ∃ p ∈ (Finset.univ : Finset (Fin 2)), hit ω p = true then 1 else 0) := by
  sorry

end PartDControls

section PartEControls

open scoped ENNReal

noncomputable section

/-- `Veil.Leftovers.level_exists_compact` needs the least hazard continuous in the level (its premises give it): a
single round whose least hazard is nonincreasing in the level, at its trivial value `1` at `0`, and drops to `0` past
`δ = 1/2`, has no least point of `E(δ) = (H*(δ) − H*(1))⁺ + δ` on `[0, 1]` (the infimum `1/2` is approached from above
and not attained). -/
theorem level_needs_continuity :
    ¬ ∃ δ ∈ Set.Icc (0 : ℝ) 1, ∀ δ' ∈ Set.Icc (0 : ℝ) 1,
      (∑' t : ℕ, ENNReal.ofReal ((if t = 0 ∧ δ ≤ 1 / 2 then (1 : ℝ) else 0) -
          (if t = 0 ∧ (1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0))) + ENNReal.ofReal δ ≤
        (∑' t : ℕ, ENNReal.ofReal ((if t = 0 ∧ δ' ≤ 1 / 2 then (1 : ℝ) else 0) -
          (if t = 0 ∧ (1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0))) + ENNReal.ofReal δ' := by
  sorry

end

end PartEControls

end Veil.LeftoversControls
