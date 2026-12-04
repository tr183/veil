/-
veil: negative controls for `Veil.Reports`. PROOFS, 4 December 2026.
The statements are those of statements/ReportsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Reports

open scoped BigOperators

namespace Veil.ReportsControls

open Veil.Reports

/-- **Control for `stake_beats_withholding_iff`: care must be charged with positive chance.** Options `true` (care)
and `false` (withholding); care has benefit `1` and is never charged, `V = 5`: care beats withholding (`1 > 0`), but
`5 < 1/0 = 0` is false. -/
theorem withholding_needs_charge :
    ¬ ∀ (b F : Bool → ℝ) (V : ℝ), b false = 0 → F false = 0 →
      (stakeValue b F V false < stakeValue b F V true ↔ V < b true / F true) := by
  intro h
  have h1 := h (fun o => if o then 1 else 0) (fun _ => 0) 5 (by simp) rfl
  unfold stakeValue at h1
  norm_num at h1

/-- **Control for `stake_dominated_no_window`: the stake must be nonnegative.** Equal benefits, care charged with
chance `1` and the other option never, `V = −1`: care is worth `1` and the other `0`, so care is the unique best
choice although the other option dominates it. -/
theorem dominated_needs_nonneg_stake :
    ¬ ∀ (b F : Bool → ℝ) (V : ℝ), b true ≤ b false → F false ≤ F true →
      ¬ ∀ o', o' ≠ true → stakeValue b F V o' < stakeValue b F V true := by
  intro h
  refine h (fun _ => 0) (fun o => if o then 1 else 0) (-1) (le_refl _) (by norm_num) ?_
  intro o' ho'
  cases o'
  · unfold stakeValue
    norm_num
  · exact absurd rfl ho'

/-- **Control for `stake_monotone`: the larger stake must be strictly larger.** Benefits `0` and `1`, charge chances
`0` and `1`, `V = V' = 1`: both options are worth `0`, so both are best at the same stake, and the second has the
larger charge chance. -/
theorem monotone_needs_strict :
    ¬ ∀ (b F : Bool → ℝ) (o o' : Bool) (V V' : ℝ), V ≤ V' →
      (∀ x, stakeValue b F V x ≤ stakeValue b F V o) → (∀ x, stakeValue b F V' x ≤ stakeValue b F V' o') →
      F o' ≤ F o := by
  intro h
  have h1 := h (fun o => if o then 1 else 0) (fun o => if o then 1 else 0) false true 1 1 (le_refl _)
    (fun x => by cases x <;> simp [stakeValue]) (fun x => by cases x <;> simp [stakeValue])
  norm_num at h1

/-- **Control for `decoy_theta_lt`: at least one decoy is needed.** With no decoy, `ϑ = 1 = 1/(0 + 1)`. -/
theorem decoy_needs_one :
    ¬ decoyTheta 0 (1 / 2) < 1 / (((0 : ℕ) : ℝ) + 1) := by
  unfold decoyTheta
  norm_num

/-- **Control for `stake_window_box`: the best corners are not enough.** Care in `[1/100, 3/100]`, the shortcut in
`[8/100, 12/100]`, `Δb = 1`, `bc = 9`, `V = 15`: at the best corners `(12/100 − 1/100)·15 = 1.65 > 1` and
`(1/100)·15 < 9`, but at care `3/100` and the shortcut `8/100`, `(5/100)·15 = 0.75 < 1`. -/
theorem window_best_corner_not_enough :
    ¬ ∀ a₁ a₂ f₁ f₂ Δb bc V : ℝ, a₁ ≤ a₂ → f₁ ≤ f₂ → 0 ≤ V → (Δb < (f₂ - a₁) * V ∧ a₁ * V < bc) →
      ∀ fc ∈ Set.Icc a₁ a₂, ∀ fo ∈ Set.Icc f₁ f₂, Δb < (fo - fc) * V ∧ fc * V < bc := by
  intro h
  have h1 := h (1 / 100) (3 / 100) (8 / 100) (12 / 100) 1 9 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (3 / 100) ⟨by norm_num, by norm_num⟩ (8 / 100) ⟨by norm_num, by norm_num⟩
  norm_num at h1

/-- **Control for `split_stake_iff`: a split stake must be `n` times the whole.** Ten members, `s = 1/10`,
`δF = 8/1000`, a stake `V = 13` above the `12.5` one member needs: split evenly, each holds `1.3`, and
`(8/1000)·1.3 < 1/10`, so each skips. -/
theorem split_needs_count :
    ¬ ∀ (n : ℕ) (s δF V : ℝ), 0 < n → 0 < δF → s / δF < V → s < δF * (V / n) := by
  intro h
  have h1 := h 10 (1 / 10) (8 / 1000) 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `round_divides_fund`: a blind round that is certain leaves no rule.** With one candidate,
care costing `1` and the blind chance `1`, no charge is ever found, so no rule `w` and no fund `B` make care pay. -/
theorem certain_no_rule :
    ¬ ∃ (P : ℕ → Fin 2 → ℝ) (w : Fin 2 → ℝ) (B : ℝ), RewardWorks (N := 1) 1 1 P w B := by
  rintro ⟨P, w, B, -, h⟩
  have h1 := h 0 (by norm_num)
  norm_num [blindLaw] at h1

/-- **Control for `scores_reveal`: the probe that answers every item `false` is needed.** With two items, the two
one-item probes alone give the key that is all `true` and the key that is all `false` the same scores, `1` and `1`. -/
theorem probes_need_baseline :
    ¬ Function.Injective fun (k : Fin 2 → Bool) (i : Fin 2) => score k (probe (some i)) := by
  intro h
  have h1 : (fun _ : Fin 2 => true) = (fun _ : Fin 2 => false) := by
    apply h
    funext i
    fin_cases i <;> decide
  exact Bool.noConfusion (congrFun h1 0)

/-- **Control for `hold_share`: a held party is not referred again.** The share `1 − (1 − p)^d`, which counts a party
as held in a round whenever it was referred in one of the `d` rounds before, as if a held party could be referred
again, is not the share: at `d = 1` and `p = 1/2` it is `1/2`, against `(1/2)/(1 + 1/2) = 1/3`. -/
theorem hold_share_not_rereferral :
    ¬ ∀ (d : ℕ) (p : ℝ), 1 ≤ d → 0 ≤ p → p ≤ 1 → (d : ℝ) * p / (1 + d * p) = 1 - (1 - p) ^ d := by
  intro h
  have h1 := h 1 (1 / 2) (le_refl _) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `hold_stationary_iff`: a hold must last at least one round.** With `d = 0` the free state's row sums
to `1 − p`; at `p = 1/2` the law `1` on the free state is the formula's but is not stationary. -/
theorem hold_needs_a_round :
    ¬ (((∑ i : Fin 1, (fun _ => (1 : ℝ)) i = 1) ∧
        ∀ j, ∑ i, (fun _ => (1 : ℝ)) i * holdStep 0 (1 / 2) i j = (fun _ => (1 : ℝ)) j) ↔
      (fun _ => (1 : ℝ)) = fun i : Fin 1 =>
        if (i : ℕ) = 0 then 1 / (1 + (0 : ℕ) * (1 / 2 : ℝ)) else (1 / 2) / (1 + (0 : ℕ) * (1 / 2 : ℝ))) := by
  intro h
  have hR : (fun _ => (1 : ℝ)) = fun i : Fin 1 =>
      if (i : ℕ) = 0 then 1 / (1 + (0 : ℕ) * (1 / 2 : ℝ)) else (1 / 2) / (1 + (0 : ℕ) * (1 / 2 : ℝ)) := by
    funext i
    have hi : (i : ℕ) = 0 := by omega
    rw [if_pos hi]
    norm_num
  have h1 := (h.mpr hR).2 0
  norm_num [holdStep, Fin.sum_univ_one] at h1

/-- **Control for `report_reward_window_iff`: a reward does not only add to `g`.** Read literally, "a reward adds to
`g`" would leave the upper end of the window at `pv·S`. It does not: with `g = 0`, `pv = S = 1`, a reward `B = 1` and
`r = 3/2 > pv·S`, reporting still beats concealing (`−1 < −1/2`) and not making still beats making and reporting
(`−1/2 < 0`). -/
theorem reward_shifts_window :
    ¬ ∀ g r pv S B : ℝ, 0 ≤ B → (g - pv * S < g + B - r ∧ g + B - r < 0) → r < pv * S := by
  intro h
  have h1 := h 0 (3 / 2) 1 1 1 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `first_report_threshold`: the report must cost something.** At `r = 0` the threshold is exactly
`1/2`. -/
theorem first_report_needs_cost :
    ¬ ∀ r S : ℝ, 0 ≤ r → 0 < S → 1 / 2 < (r + S) / (2 * S) := by
  intro h
  have h1 := h 0 1 (le_refl _) (by norm_num)
  norm_num at h1

/-- **Control for `report_widens_gamble`: the report must cost the reporter.** A "report" that pays the party `5`
(`r = −5`) raises what it can lose from `1` to `6`: with `pc = 1`, `P = 10` and `Ψ = 2`, the route beats honesty
before (`1 < 2`) and not after (`6 < 2` is false). -/
theorem widens_needs_cost :
    ¬ ∀ pc P Z r Ψ : ℝ, 0 ≤ pc → pc * min P Z < Ψ → pc * min P (Z - r) < Ψ := by
  intro h
  have h1 := h 1 10 1 (-5) 2 (by norm_num) (by rw [min_eq_right (by norm_num)]; norm_num)
  rw [min_eq_right (by norm_num)] at h1
  norm_num at h1

end Veil.ReportsControls
