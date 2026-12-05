/-
veil: negative controls for `Veil.MeasuredII`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/MeasuredIIControls.lean` repeats every statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.MeasuredII

open scoped BigOperators

namespace Veil.MeasuredIIControls

open Veil.MeasuredII

/-! ### Premises -/

/-- `drawn_seats_unbiased` needs every seat drawn to answer: one plant, one seat drawn, `k = 1`, the seat would refuse
and gives no answer. The rule's chance is `0` (and `hdraw` holds), but the estimate counts the silent seat as passing
and is `C(1, 1)/C(1, 1) = 1`. -/
theorem drawn_seats_unbiased_needs_answers :
    (∑ K ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
        ∑ _ω : Unit, (1 : ℝ) * (if True ∧ ∀ i ∈ K, (fun _ : Fin 1 => false) i = true then 1 else 0) =
      (((Finset.univ : Finset (Fin 1)).card.choose 1 : ℕ) : ℝ) * 0 * ∑ _ω : Unit, (1 : ℝ) * 1) ∧
      (∑ _ω : Unit, (1 : ℝ) * 0 ≠
        ∑ _ω : Unit, (1 : ℝ) * (((((Finset.univ : Finset (Fin 1)).filter
          (fun i => (fun _ : Fin 1 => false) i = true ∨ (fun _ : Fin 1 => false) i = false)).card.choose 1 : ℕ) : ℝ) /
            (((Finset.univ : Finset (Fin 1)).card.choose 1 : ℕ) : ℝ))) := by
  sorry

/-- `load_envelope` needs the bound `ϑ` on the change per unit of load: tested at load `0` with bound `0`, a chance
that is `0` below load `1` and `1` from it on is `1 > 0 + 0·|1 − 0|` at load `1`. -/
theorem load_envelope_needs_lipschitz :
    ¬ ∀ f : ℝ → ℝ, f 0 ≤ 0 → f 1 ≤ 1 → f 1 ≤ 0 + 0 * |1 - 0| := by
  sorry

/-- `monotone_load_premise` needs a nondecreasing response: with all `k` passing with chance `1` below load `1` and `0`
from it on, and loads `{0, 1}`, the chance at the upper end `ℓ* = 1` is not the largest. -/
theorem monotone_load_premise_needs_mono :
    ¬ IsGreatest ((fun l : ℝ => if l < 1 then (1 : ℝ) else 0) '' {0, 1}) ((fun l : ℝ => if l < 1 then (1 : ℝ) else 0) 1) := by
  sorry

/-- `boole_split` needs the errors' chances to be summed, not each compared with `δ_s`: two tests that err on disjoint
events of chance `1/2` each err with chance at most `1/2`, and one of them errs with chance `1`. -/
theorem boole_split_needs_sum :
    (∑ ω : Bool, (1 / 2 : ℝ) * (if ω then 1 else 0) ≤ 1 / 2 ∧ ∑ ω : Bool, (1 / 2 : ℝ) * (if !ω then 1 else 0) ≤ 1 / 2) ∧
      ¬ (∑ ω : Bool, (1 / 2 : ℝ) * (if ω = true ∨ (!ω) = true then 1 else 0) ≤ 1 / 2) := by
  sorry

/-- `randomization_p_floor` needs at least one pair: with `K = 0` there is one assignment, and the p-value is
`1 < 2/2^0`. -/
theorem randomization_p_floor_needs_pairs (T : (Fin 0 → Bool) → ℝ) (σ : Fin 0 → Bool) :
    ((Finset.univ.filter fun σ' => |T σ| ≤ |T σ'|).card : ℝ) / 2 ^ 0 < (2 : ℝ) / 2 ^ 0 := by
  sorry

/-! ### Conclusions -/

/-- `joint_miss_le_min` cannot give the product of the marginal bounds: two checks that miss together on one event of
chance `1/10` miss jointly with chance `1/10 > (1/10)·(1/10)`. -/
theorem joint_miss_not_product :
    ¬ (∑ ω : Bool, (if ω then (1 / 10 : ℝ) else 9 / 10) * (if ω && ω then 1 else 0) ≤ (1 / 10) * (1 / 10)) := by
  sorry

/-- `access_lower` needs the share reaching intake, not the rate alone: with `2` eligible people of whom `1` applies
and is served, the rate among applicants is `1` and access is `1/2 < 1`. -/
theorem access_not_rate :
    ((1 : ℝ) / 1 = 1) ∧ ((1 : ℝ) / 2 < 1) := by
  sorry

/-- `worked_panel_counts_all` says "`17` or more": panels of `16` cover only `9,997` trials, not `9,999`. -/
theorem panel_counts_sixteen : ⌊(1 / 100 : ℝ) / wk 16⌋₊ = 9997 := by
  sorry

/-- `worked_half_crossing` pins `253,135` rounds, not the `253,136` of `Veil.Panels.worked_unbounded`'s docstring: the
bound is already at `50%` in round `253,136`, so "`50%` no sooner than after `253,136`" would be false. -/
theorem half_crossing_not_253136 :
    let rate : ℝ := 1376 / 10 ^ 7 * (199 / 10000)
    ¬ (1 - (1 - rate) ^ 253136 < 1 / 2) := by
  sorry

end Veil.MeasuredIIControls
