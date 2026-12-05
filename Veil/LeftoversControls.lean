/-
veil: negative controls for `Veil.Leftovers`. PROOFS, 5 December 2026.
The statements are those of statements/LeftoversControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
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
  intro h
  have := h 3580 (by norm_num)
  have := worked_removal_cases.2.1.1
  linarith

/-- `worked_removal_cases`: the power does not stay at `0.8` once it is reached at `3,580` cases; at `3,581` the
count needed rises to `66` and the power is below `0.8` again. -/
theorem removal_cases_not_monotone :
    ¬ ∀ n : ℕ, 3580 ≤ n → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50) := by
  intro h
  have hc : lowCheck 250000 24163029 6000 1 50 (2 ^ 700) 3581 65 = true := by decide +kernel
  have hlt := lowCheck_sound 250000 24163029 6000 1 50 (2 ^ 700) 3581 65 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc
  rw [← a_casts.1, ← a_casts.2.1, ← a_casts.2.2.1] at hlt
  have := h 3581 (by norm_num)
  linarith

end PartAControls

section PartBControls

open Veil.Leftovers

/-- `removal_beats_other_inputs`: the judges' power `d_J` is not among the inputs that leave the decision alone over
their range: at `d_J = 9/19`, a tenth of the worked odds `9`, removal no longer beats the ledger alone. -/
theorem judges_power_moves_decision :
    ¬ ∀ dJ : ℝ, 9 / 19 ≤ dJ → dJ ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1 := by
  intro h
  have h1 := h (9 / 19) le_rfl (by norm_num)
  have h2 := removal_dJ_switch.2.1 (9 / 19) (by norm_num) (by norm_num)
  linarith

/-- `removal_beats_iff_qJ`: the decision does not hold over the whole range of the judges' wrongful chance, from a tenth
to ten times the worked odds `1/3` (`q_J` from `1/31` to `10/13`): at `10/13` removal does not beat the ledger. -/
theorem judges_error_moves_decision :
    ¬ ∀ qJ : ℝ, 1 / 31 ≤ qJ → qJ ≤ 10 / 13 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) qJ (9 / 10) (1 / 10000) 1 := by
  intro h
  have h1 := (removal_beats_iff_qJ (10 / 13) (by norm_num) (by norm_num)).mp (h (10 / 13) (by norm_num) le_rfl)
  have h2 := qJStar_bounds.2.1
  norm_num at h1 h2
  linarith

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
  intro h
  have h1 := h (fun i => if i = 1 then 1 else 0) (fun i => by split_ifs <;> norm_num)
    (by simp [npExp, npPmf, npThreshold]; norm_num)
  simp [npExp, npPmf, npThreshold] at h1
  norm_num at h1

/-- `exposure_le_allot` needs `m > 0`: with no adversarial party (`m = 0`) and no records, one party's exposure `2`
costs nothing, so it is within the allotment `1` and above `a/c = 1`. -/
theorem exposure_le_allot_needs_m_pos :
    ¬ ∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → hazard 0 1 (fun _ => 0) e ≤ 1 → ∀ p, e p ≤ 1 / 1 := by
  intro h
  have h1 := h (fun _ => 2) (fun _ => by norm_num) (by
    unfold hazard topSum
    simp) 0
  norm_num at h1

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
  refine ⟨fun _ => 1 / 2, fun ω p => decide ((p = 0) = ω), fun _ => by norm_num, ?_, by decide, ?_, ?_⟩
  · simp
  · intro p
    fin_cases p <;> simp
  · unfold hazard
    rw [topSum_const 1 (1 / 2 : ℝ) (by simp)]
    simp
    norm_num

end PartDControls

section PartEControls

open scoped ENNReal

noncomputable section

/-- (helper) The level's part of the bound for a single round whose least hazard drops from `1` to `0` past `1/2`. -/
theorem e_jump_value (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑' t : ℕ, ENNReal.ofReal ((if t = 0 ∧ δ ≤ 1 / 2 then (1 : ℝ) else 0) -
        (if t = 0 ∧ (1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0))) + ENNReal.ofReal δ =
      ENNReal.ofReal ((if δ ≤ 1 / 2 then (1 : ℝ) else 0) + δ) := by
  have hz : ∀ t : ℕ, (if t = 0 ∧ (1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) = 0 := fun t => ite_eq_right_iff.mpr fun h => absurd h.2 (by norm_num)
  simp only [hz, sub_zero]
  rw [tsum_eq_single 0 (fun t ht => by simp [ht]), ← ENNReal.ofReal_add (by split_ifs <;> norm_num) hδ]
  simp only [true_and]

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
  rintro ⟨δ, ⟨h0, h1⟩, hmin⟩
  set δ' : ℝ := if δ ≤ 1 / 2 then 3 / 4 else (δ + 1 / 2) / 2 with hδ'
  have hd0 : 0 ≤ δ' := by rw [hδ']; split_ifs <;> linarith
  have hd1 : δ' ≤ 1 := by rw [hδ']; split_ifs <;> linarith
  have := hmin δ' ⟨hd0, hd1⟩
  rw [e_jump_value δ h0, e_jump_value δ' hd0] at this
  have hpos : 0 ≤ (if δ' ≤ 1 / 2 then (1 : ℝ) else 0) + δ' := by split_ifs <;> linarith
  rw [ENNReal.ofReal_le_ofReal_iff hpos] at this
  by_cases h : δ ≤ 1 / 2
  · have hd : δ' = 3 / 4 := by rw [hδ', if_pos h]
    have hn : ¬ δ' ≤ 1 / 2 := by rw [hd]; norm_num
    rw [if_pos h, if_neg hn, hd] at this; linarith
  · have hd : δ' = (δ + 1 / 2) / 2 := by rw [hδ', if_neg h]
    have hn : ¬ δ' ≤ 1 / 2 := by rw [hd]; push_neg at h ⊢; linarith
    rw [if_neg h, if_neg hn, hd] at this; push_neg at h; linarith

end

end PartEControls

end Veil.LeftoversControls
