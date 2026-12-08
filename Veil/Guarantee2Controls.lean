/-
veil: negative controls for `Veil.Guarantee2`. PROOFS, 5 December 2026.
The statements are those of statements/Guarantee2Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Guarantee2

open scoped BigOperators

namespace Veil.Guarantee2Controls

open Veil Veil.Guarantee2

noncomputable section

/-! ### The guarantee and the race -/

/-- **The sum of the allotments along the history that occurs is not the bound (Section 10, "The guarantee";
`examples/guarantee_routes.py`, part 1).** An observed fair coin sets a round's allotment to `0` or `1/10`, and the
round harms with exactly the chance set: the chance of a harm is `1/20`, while on half the histories the allotment, and
so the sum along the history, is `0`. -/
theorem coin_realized_sum_not_bound :
    ∃ (w a : Bool → ℝ), (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ ∑ c, w c * a c = 1 / 20 ∧ w false = 1 / 2 ∧
      a false = 0 ∧ a false < ∑ c, w c * a c := by
  refine ⟨fun _ => 1 / 2, fun c => if c then 1 / 10 else 0, fun c => by norm_num, ?_, ?_, rfl, rfl, ?_⟩ <;>
    norm_num

/-- (helper) The two-step chain of the race control: the first attempt waits, the second harms. -/
def raceLaw (h : List Bool) (x : Bool) : ℝ := if h.isEmpty then (if x then 0 else 1) else (if x then 1 else 0)

/-- **`race_running_max` needs the premise at the ratio in force, not at the starting one (Section 10, "The
guarantee"; `examples/guarantee_routes.py`, part 8).** A chain whose first attempt neither harms nor is caught and whose
second harms surely: with the running ratio `0` then `1` (which never falls), `H ≤ r·(H + C)` holds at every history,
yet the chance of a harm, `1`, exceeds the ratio at the start, `0`. Debiting each rise is needed. -/
theorem race_needs_running_ratio :
    ∃ (law : List Bool → Bool → ℝ) (harm caught : List Bool → Bool → Bool) (r : List Bool → ℝ),
      (∀ h x, 0 ≤ law h x) ∧ (∀ h, ∑ x, law h x = 1) ∧ (∀ h, 0 ≤ r h) ∧ (∀ h x, r h ≤ r (x :: h)) ∧
      (∀ h, raceHarmNext law harm h ≤ r h * (raceHarmNext law harm h + raceCatchNext law harm caught h)) ∧
      r [] < raceHarm law harm caught 2 [] := by
  refine ⟨raceLaw, fun h x => !h.isEmpty && x, fun _ _ => false, fun h => if h.isEmpty then 0 else 1,
    fun h x => ?_, fun h => ?_, fun h => ?_, fun h x => ?_, fun h => ?_, ?_⟩
  · unfold raceLaw; split_ifs <;> norm_num
  · unfold raceLaw; cases h <;> simp
  · dsimp only; split_ifs <;> norm_num
  · cases h <;> simp
  · cases h <;> simp [raceHarmNext, raceCatchNext, raceLaw]
  · simp [raceHarm, raceLaw]

/-! ### Section 7 -/

/-- **Proposition 7.16(c), passage given submission has no such bound.** Terms leak with chance `p_ℓ ∈ (0, 1)` and the
adversary submits exactly in those that have, and every submission passes: submission and passage together have chance
`p_ℓ`, at most the leak's, but the chance of passage given submission is `1`, above `p_ℓ + (1 − p_ℓ)·ῑ` for every
`ῑ < 1`. -/
theorem term_pass_given_submit_unbounded (pl ι : ℝ) (hpl0 : 0 < pl) (hpl1 : pl < 1) (hι : ι < 1) :
    ∃ P : Bool → ℝ, (∀ b, 0 ≤ P b) ∧ ∑ b, P b = 1 ∧ ∑ b, (if b = true then P b else 0) ≤ pl ∧
      (∑ b, (if b = true ∧ b = true then P b else 0)) / (∑ b, (if b = true then P b else 0)) = 1 ∧
      pl + (1 - pl) * ι < 1 := by
  refine ⟨fun b => if b then pl else 1 - pl, fun b => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> linarith
  · simp
  · simp
  · simp [hpl0.ne']
  · nlinarith

/-- **Proposition 7.12(2)(i) needs a pass chance that does not fall within the band.** Plants at the top of the band
`[1, 2]` bound nothing below it: the pass chance `1` at load `1` and `0` at load `2`. -/
theorem band_top_needs_monotone :
    ¬ ∀ f : ℝ → ℝ, ∀ x ∈ Set.Icc (1 : ℝ) 2, f x ≤ f 2 := by
  intro h
  have := h (fun x => if x = 1 then 1 else 0) 1 ⟨le_rfl, by norm_num⟩
  norm_num at this

/-- **Proposition 7.12(2)(ii) needs the vector of class loads.** Two classes and a pass chance that changes by at most
`1/1000` per unit of the sum of the classes' differences: the mixes `(40, 20)` and `(20, 40)` have one total, but the
chance at the second exceeds the bound at the first plus `1/1000` times the difference of the totals. -/
theorem scalar_envelope_needs_fixed_mix :
    ∃ f : (Fin 2 → ℝ) → ℝ, (∀ x y, |f x - f y| ≤ (1 / 1000) * ∑ c, |x c - y c|) ∧
      f ![40, 20] = 4 / 1000 ∧ f ![20, 40] > 4 / 1000 + (1 / 1000) * |(20 + 40 : ℝ) - (40 + 20)| := by
  refine ⟨fun x => 4 / 1000 + 1 / 1000 * |x 0 - 40|, fun x y => ?_, by norm_num, by norm_num⟩
  rw [Fin.sum_univ_two]
  have h1 : |(4 / 1000 + 1 / 1000 * |x 0 - 40|) - (4 / 1000 + 1 / 1000 * |y 0 - 40|)| =
      1 / 1000 * abs (|x 0 - 40| - |y 0 - 40|) := by
    rw [show (4 / 1000 + 1 / 1000 * |x 0 - 40|) - (4 / 1000 + 1 / 1000 * |y 0 - 40|) =
      1 / 1000 * (|x 0 - 40| - |y 0 - 40|) by ring, abs_mul]
    norm_num
  rw [h1]
  have h2 : abs (|x 0 - 40| - |y 0 - 40|) ≤ |x 0 - y 0| := by
    have := abs_abs_sub_abs_le_abs_sub (x 0 - 40) (y 0 - 40)
    simpa using this
  have h3 := abs_nonneg (x 1 - y 1)
  nlinarith

/-! ### Section 10 -/

/-- **A least level needs a closed range (Section 10, "The confidence level"; `examples/level_existence.py`).** A design
with no hazard has the bound `δ` alone, which has no least point on `0 < δ < 1`. -/
theorem level_no_min_open : ¬ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ' ∈ Set.Ioo (0 : ℝ) 1, δ ≤ δ' := by
  rintro ⟨δ, hδ, h⟩
  have := h (δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  linarith [hδ.1]

/-- (helper) `Top_0` is `0`. -/
theorem topSum_zero_m {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) : topSum 0 e = 0 := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq 0 e (Nat.zero_le _)
  rw [← hAe, Finset.card_eq_zero.mp hA, Finset.sum_empty]

/-- **Proposition 10.1 needs `m ≥ 1`.** With `m = 0`, `u = (1, 0)`, `D = (2, 2)`, `a = 1` and `c = 1`, the allocations
`(1, 1)` and `(1, 2)` are both within the allotment and serve both parties to the floor `1`, and the second has more
work: the maximizer of work at the floor is not unique, and not the common cap. -/
theorem cap_unique_needs_m_pos :
    hazard 0 1 ![1, 0] ![1, 1] ≤ 1 ∧ hazard 0 1 ![1, 0] ![1, 2] ≤ 1 ∧
      (∀ p, min (![2, 2] p) 1 ≤ ![1, 1] p) ∧ (∀ p, min (![2, 2] p) 1 ≤ ![1, 2] p) ∧
      (∑ p, ![1, 1] p : ℝ) < ∑ p, ![1, 2] p := by
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_, ?_⟩
  · simp [hazard, topSum_zero_m, Fin.sum_univ_two]
  · simp [hazard, topSum_zero_m, Fin.sum_univ_two]
  · fin_cases p <;> norm_num
  · fin_cases p <;> norm_num
  · simp [Fin.sum_univ_two]

/-- (helper) `Top_2` of `(1, 1, 2)` is `3`. -/
theorem topSum_112 : topSum 2 (![1, 1, 2] : Fin 3 → ℝ) = 3 := by
  apply le_antisymm
  · have := topSum_le_lp 2 (![1, 1, 2] : Fin 3 → ℝ) 1 (by simp)
    simp [Fin.sum_univ_three] at this; norm_num at this; linarith
  · have := le_topSum 2 (![1, 1, 2] : Fin 3 → ℝ) {0, 2} (by decide)
    simp at this; norm_num at this; linarith

/-- (helper) `Top_2` of `(1, 1, 3/2)` is `5/2`. -/
theorem topSum_11h : topSum 2 (![1, 1, 3 / 2] : Fin 3 → ℝ) = 5 / 2 := by
  apply le_antisymm
  · have := topSum_le_lp 2 (![1, 1, 3 / 2] : Fin 3 → ℝ) 1 (by simp)
    simp [Fin.sum_univ_three] at this; norm_num at this; linarith
  · have := le_topSum 2 (![1, 1, 3 / 2] : Fin 3 → ℝ) {0, 2} (by decide)
    simp at this; norm_num at this; linarith

/-- **Proposition S2.1: the saving of a cut is read from the `m`-th largest exposure, not from the common level.** With
`m = 2`, `c = 1`, `u = 0` and `e = (1, 1, 2)`, cutting the third party from `2` to `3/2` saves `1/2`, `c` a unit,
though every unit moved lies at or below the common level `2` of the example of S2.1's proof. -/
theorem cut_below_level_costs_c :
    hazard 2 1 (fun _ : Fin 3 => 0) ![1, 1, 3 / 2] = hazard 2 1 (fun _ => 0) ![1, 1, 2] - 1 / 2 := by
  simp only [hazard, topSum_112, topSum_11h]
  norm_num

/-! ### Supplement -/

/-- **Debits from qualified strata need the estimated set inside the certificate event (Section 5).** One stratum of
weight `1`, an estimated set `{0}` of certified risks, so the debit `0` meets `sup_W Σ w u ≤ a`; where the estimate
fails and the certificates are not made to fail with it, the stratum harms with chance `1 > 0`. -/
theorem strata_needs_failure_charged :
    ∃ (wstar : Unit → ℝ) (W : Set (Unit → ℝ)) (ucert pz : Unit → ℝ),
      (∀ w ∈ W, ∑ z, w z * ucert z ≤ 0) ∧ wstar ∉ W ∧ 0 < ∑ z, wstar z * pz z := by
  refine ⟨fun _ => 1, {fun _ => 0}, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro w hw; simp
  · intro h
    have := congrFun (Set.mem_singleton_iff.mp h) ()
    norm_num at this
  · simp

/-- **`hazard_comonotone_add` needs comonotonic allocations (`examples/choquet_topm.py`).** `(1, 0)` and `(0, 1)` are
not comonotonic, and with `m = 1`, `c = 1/100` and own hazards `(0, 3/100)` the hazard of their sum, `1/25`, is below
the sum of their hazards, `1/20`. -/
theorem comonotone_needed :
    ¬ Comonotone (![1, 0] : Fin 2 → ℝ) ![0, 1] ∧
      hazard 1 (1 / 100) ![0, 3 / 100] (fun p => (![1, 0] : Fin 2 → ℝ) p + ![0, 1] p) = 1 / 25 ∧
      hazard 1 (1 / 100) ![0, 3 / 100] (![1, 0] : Fin 2 → ℝ) + hazard 1 (1 / 100) ![0, 3 / 100] ![0, 1] = 1 / 20 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h 0 1; norm_num at this
  · simp only [hazard, Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num
  · simp only [hazard, Rule.topSum_one_fin2, Fin.sum_univ_two]; norm_num

end

end Veil.Guarantee2Controls
