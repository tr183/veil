/-
veil: negative controls for `Veil.SimulationsII` and `Veil.SimulationsIIB` (release 47). PROOFS, 9 December 2026.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.SimulationsIIB

open scoped BigOperators

namespace Veil.SimulationsIIControls

open Veil

/-- **Control for `Veil.SimulationsII.all_attempt_worst`: each round must be a mixture of rounds of the model.** With
one party (`m = 1`), no blind round (`s = 0`), every attempt escaping (`c = 1`) and harming with chance `1/2`, a round
of the model harms with chance `0` or `1/2`; a process whose every round harms with chance `3/4` is no such mixture, and
in one round it harms with chance `3/4`, above the bound `1/2` of all attempting. -/
theorem all_attempt_needs_round_model :
    SimulationsII.roundHarm 0 1 (1 / 2) 0 = 0 ∧ SimulationsII.roundHarm 0 1 (1 / 2) 1 = 1 / 2 ∧
      harmNext (InBrief.everyRound (3 / 4) (by norm_num) (by norm_num)) (fun _ x => x) [] = 3 / 4 ∧
      ¬ harmWithin (InBrief.everyRound (3 / 4) (by norm_num) (by norm_num)) (fun _ x => x) 1 [] ≤
        1 - ∏ t ∈ Finset.range 1, (1 - SimulationsII.roundHarm 0 1 ((fun _ : ℕ => (1 / 2 : ℝ)) t) 1) := by
  refine ⟨by unfold SimulationsII.roundHarm; norm_num, by unfold SimulationsII.roundHarm; norm_num,
    InBrief.everyRound_harmNext _ _ _ [], ?_⟩
  rw [InBrief.everyRound_harmWithin]
  unfold SimulationsII.roundHarm
  norm_num

/-- **Control for `Veil.SimulationsII.fronts_two_at_once_worse`: the blind round must be common to the fronts.** With
no blind round (`s = 0`), `ρ = g = r = 1/2` (so `θ = 1/2`), two fronts attacking together from two lives give exactly
`1 − θ^2 = 3/4`, not less: without a common blind round, attacking with several fronts at once is no worse. -/
theorem two_at_once_needs_common_blind :
    ¬ (SimulationsII.frontHarm 0 (1 / 2) (1 / 2) 2 +
        ∑ i ∈ Finset.range (2 + 1), SimulationsII.frontMove 0 (1 / 2) (1 / 2) (1 / 2) 2 i *
          (1 - SimulationsII.frontsTheta 0 (1 / 2) (1 / 2) (1 / 2) ^ (2 - i)) <
        1 - SimulationsII.frontsTheta 0 (1 / 2) (1 / 2) (1 / 2) ^ 2) := by
  have hθ : SimulationsII.frontsTheta 0 (1 / 2) (1 / 2) (1 / 2) = 1 / 2 := by
    unfold SimulationsII.frontsTheta SimulationsII.frontsEta SimulationsII.frontsKappa
    norm_num
  rw [hθ, not_lt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  unfold SimulationsII.frontHarm SimulationsII.frontMove
  norm_num

/-- **Control for `Veil.SimulationsII.captured_share_rises`: the drawn unit must hold seats.** Drawing an honest unit
with no seats (`c = 0`) leaves the captured share of one captured and one honest seat at `1/2`: it does not rise. -/
theorem captured_share_needs_seats : ¬ ((1 : ℝ) / (1 + 1) < 1 / (1 + (1 - 0))) := by
  norm_num

/-- **Control for `Veil.SimulationsII.geometric_partial_sums`: the schedule must decay.** With `ζ = 1` the allotments
`L(1 − ζ)ζ^t` are all zero, and the partial sums do not tend to `L = 1`. -/
theorem partial_sums_need_decay :
    ¬ Filter.Tendsto (fun T : ℕ => ∑ t ∈ Finset.range T, (1 : ℝ) * (1 - 1) * 1 ^ t) Filter.atTop (nhds 1) := by
  intro h
  have h0 : (fun T : ℕ => ∑ t ∈ Finset.range T, (1 : ℝ) * (1 - 1) * 1 ^ t) = fun _ => 0 := by
    funext T
    simp
  rw [h0] at h
  exact absurd (tendsto_nhds_unique tendsto_const_nhds h) (by norm_num)

/-- **Control for `Veil.SimulationsIIB.pass_rate_not_identifying`: the pass rates must lie above the fixed chance.**
A pass rate `0` below a fixed blind-round chance `1/2` is fitted by no chance `b ∈ [0, 1]`. -/
theorem pass_rate_needs_floor :
    ¬ ∃ b : ℕ → ℝ, ∀ t, 0 ≤ b t ∧ b t ≤ 1 ∧ (0 : ℝ) = 1 / 2 + (1 - 1 / 2) * b t := by
  rintro ⟨b, hb⟩
  obtain ⟨h0, -, h⟩ := hb 0
  linarith

end Veil.SimulationsIIControls
