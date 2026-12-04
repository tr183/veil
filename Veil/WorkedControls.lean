/-
veil: negative controls for `Veil.Worked`. PROOFS, 4 December 2026.
The statements are those of statements/WorkedControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control states, as a negation, that a nearby reading of a worked example is false: an input left out, a count off
by one, or a different formula. Each is a true statement and must be provable; the nearby claim itself must not be.
-/
import Veil.Worked

open scoped BigOperators

namespace Veil.WorkedControls

open Veil Veil.Worked

/-- **Control for `worked_round_cap`: the records count.** Without them the cap is `375000/836971`, not `θ*`. -/
theorem round_cap_needs_records :
    ¬ ((9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6) = 1125000 / 3873413) := by
  norm_num

/-- **Control for `worked_round_price`: serving everyone is not the best ratio.** The ratio of size to hazard at
`k = 100` is below the ratio at `k = 90`. -/
theorem round_price_not_all :
    ¬ ((90 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 90 * (1 / 10 ^ 7)) ≤
      100 / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 + 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) := by
  norm_num

/-- **Control for `worked_round_others`: room exposure is charged at `c + u₀`.** Charging the ten newcomers `u₀` only
gives a level near `0.22`, not `0.121`. -/
theorem newcomers_charged_c_plus_u0 :
    ¬ |(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) + 10 * (1 / 10 ^ 5)) - 121 / 1000| ≤ 1 / 2000 := by
  rw [abs_le]
  norm_num

/-- **Control for `worked_lineage`: the top term is discounted.** Without the factor `1 − 1/L` on `Top_m` the cap with
five lineages is near `0.0919`, not `0.0958`. -/
theorem lineage_discounts_top :
    ¬ |(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 +
        1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 100 / 5 +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 958 / 10000| ≤ 1 / 20000 := by
  rw [abs_le]
  norm_num

/-- **Control for `worked_proportional`: the rule divides by `Top_2`, not the sum.** `min(1, 6/16) ≠ 6/13`. -/
theorem proportional_not_sum : ¬ (min 1 ((6 : ℝ) / (10 + 3 + 3)) = 6 / 13) := by
  norm_num

/-- **Control for `worked_generations`: at the factor `0.999` work `150` is not sustainable.** Its costs sum to
`9/100`, ten times the allowance. -/
theorem generations_not_150 :
    ¬ HasSum (fun t : ℕ => 150 * (3 / 5000000 : ℝ) * (999 / 1000) ^ t) (9 / 1000) := by
  intro h
  have h2 := (hasSum_geometric_of_lt_one (r := (999 / 1000 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (150 * (3 / 5000000))
  have := h.unique h2
  norm_num at this

/-- **Control for `worked_spells`: persistence matters at the same share.** The spell's chance of an escape,
`1/20`, is not the independent rounds' `1 − (19/20)^40`. -/
theorem spells_not_share : ¬ ((1 / 20 : ℝ) = 1 - (19 / 20) ^ 40) := by
  norm_num

/-- **Control for `worked_panel_sizes`: `23` judges do not meet the millionth charge.** -/
theorem panel_sizes_not_23 : ¬ ((1 / 4 : ℝ) ^ 23 ≤ (1 / 100) / (10 ^ 6 * (10 ^ 6 + 1))) := by
  norm_num

/-- **Control for `worked_trial_floor`: the hundredth trial is past the floor.** -/
theorem trial_floor_not_100 : ¬ ((1 / 10 ^ 6 : ℝ) < (1 / 100) / (100 * (100 + 1))) := by
  norm_num

/-- **Control for `worked_lock_numbers`: a window set at the first round's rate does not leave at most `1/20`.** -/
theorem lock_not_first_rate : ¬ ((1 / 4 : ℝ) * (7 / 10) ^ 32 + 3 / 4 * (49 / 50) ^ 32 ≤ 1 / 20) := by
  norm_num

/-- **Control for `worked_stake`: `G` is for three authorizers.** With two, `G` is near `2.01·10⁻⁴`. -/
theorem stake_two_authorizers :
    ¬ |(1 / 1000 : ℝ) * 6 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) - 817 / 10 ^ 7| ≤ 1 / (2 * 10 ^ 7) := by
  rw [abs_le]
  norm_num

/-- **Control for `worked_tightening`: the threshold is `0.2/4.2`, not `0.2/5.0`.** At `x = 0.045` the hazard does not
rise, though `x > 0.2/5`. -/
theorem tightening_not_ratio :
    ¬ ∀ x : ℝ, (1 - x) * (8 / 10 ^ 7) + x * (5 / 10 ^ 6) ≤ 1 / 10 ^ 6 ↔ x ≤ (2 / 10) / 5 := by
  intro h
  have := (h (45 / 1000)).1 (by norm_num)
  norm_num at this

/-- **Control for `worked_potency`: the product of the means is not a bound.** The example of two kinds. -/
theorem potency_not_mean_product :
    ¬ ∀ (w γ ι : Fin 2 → ℝ), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ γ i) → (∀ i, 0 ≤ ι i) → ∑ i, w i = 1 →
      ∑ i, w i * γ i * ι i ≤ (∑ i, w i * γ i) * (∑ i, w i * ι i) := by
  intro h
  have := h ![1 / 2, 1 / 2] ![0, 1] ![0, 1] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at this

/-- **Control for `worked_seats`: the quorum is `67`, not `66`.** At `66` the harmful level is `32`. -/
theorem seats_quorum_two_thirds : ¬ (min (2 * 66 - 100) (100 - 66 + 1) = 34) := by
  norm_num

/-- **Control for `worked_catch_up`: not at the seventeenth generation.** -/
theorem catch_up_not_17 : ¬ (1 - (1 / 100 : ℝ) ≤ 1 / 100 * (1 + 3 / 10) ^ 17) := by
  norm_num

/-- **Control for `worked_backlog`: the adversary's quotas count.** The honest burst and rate alone give `30`. -/
theorem backlog_counts_adversary : ¬ ((20 : ℝ) + 10 * 1 = 66) := by
  norm_num

/-- **Control for `worked_plants_deter`: the cost `e` enters as `L − e`.** -/
theorem plants_deter_cost : ¬ ((1 + 10 : ℝ) / ((1 + 10) + (1 - 0) * 100) = 11 / 101) := by
  norm_num

/-- **Control for `worked_composite`: the reported chance is `C(S, k)/C(N, k)`, not `(S/N)^k`.** -/
theorem composite_not_power : ¬ |(32 / 100 : ℝ) ^ 4 - 92 / 10000| ≤ 1 / 20000 := by
  rw [abs_le]
  norm_num

/-- **Control for `worked_lock_simple`: the simpler bound does not ask `149`.** -/
theorem lock_simple_not_149 : ¬ (Real.log (1 / (1 / 20 : ℝ)) / (1 / 50) ≤ 149) := by
  intro h
  rw [show (1 : ℝ) / (1 / 20) = 20 by norm_num, div_le_iff₀ (by norm_num)] at h
  linarith [log_20.1]

/-- **Control for `worked_inputs`: screening counts.** Without it (`d = 0`) the allowance is one unit, not `100`. -/
theorem inputs_need_screening : ¬ ((1 / 100 : ℝ) * 100 / (1 - 0) = 100) := by
  norm_num

end Veil.WorkedControls
