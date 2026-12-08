/-
veil: negative controls for `Veil.Frontier`. PROOFS, 5 December 2026.
The statements are those of statements/FrontierControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Frontier

open scoped BigOperators

namespace Veil.FrontierControls

/-! ## Part A. Refused work that runs elsewhere, and the price of the box (Section 10) -/

section PartA


open Veil Veil.Frontier

/-- **Control: `refusal_safer_iff` with the certified upper end in place of the lower end.** `λ_A ≤ ῑ` does not make
refusal safer in every world of the range: with one party (`m = 1`, `g = 1`, no own hazard), escape chances in
`[1/100, ῑ]`, `ῑ = 1/100 + (99/100)·(77/500)²` (the worked `k = 2` value) and `λ_A = ῑ`, some world of the range has
refusal's worst case above service's. -/
theorem refusal_safer_needs_lower_end :
    ¬ ∀ ib : ℝ, 1 / 100 ≤ ib → ib ≤ 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 →
      splitHazard 1 1 ib (fun _ : Fin 1 => 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 0) ≤
        splitHazard 1 1 ib (fun _ : Fin 1 => 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  intro h
  have := (refusal_safer_iff 1 1 (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (1 / 100)
    (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (fun _ : Fin 1 => 0) (by norm_num) (by simp) (by norm_num)
    (by norm_num)).mp h
  norm_num at this

/-- **Control: `small_party_refused` needs the refused party to be small (`L·D q ≤ ib`).** Two parties of demand `1`,
`m = 1`, `g = 1`, escape chance `1/10`, every refusal run elsewhere (`L = 1`), no own hazard: refusing party `1`
raises the worst case from `1/10` to `1`, so the change is not `−(1 − L)·u q·D q = 0`. -/
theorem small_party_needs_small :
    riskHazard 1 1 (1 / 10) (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
        (Function.update (fun _ => 1) 1 0) ≠
      riskHazard 1 1 (1 / 10) (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) -
        (1 - 1) * 0 * 1 := by
  have hR : riskHazard 1 1 (1 / 10) (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (Function.update (fun _ => 1) 1 0) = 1 := by
    unfold riskHazard
    rw [a_topSum_eq_of_cap 1 _ 1 {1} rfl]
    · simp
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      simp
    · intro p
      by_cases hp : p = 1
      · subst hp; simp
      · rw [Function.update_of_ne hp]; norm_num
  have hS : riskHazard 1 1 (1 / 10) (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) =
      1 / 10 := by
    unfold riskHazard
    rw [show (fun _ : Fin 2 => (1 : ℝ) * (1 / 10 * 1 + 1 * (1 - 1))) = fun _ => 1 / 10 by funext; ring,
      topSum_const 1 _ (by simp)]
    simp
  rw [hR, hS]
  norm_num

end PartA

/-! ## Part B. Horizon, level and installation numbers (Section 10) -/

section PartB

open Filter Topology
open Veil Veil.Frontier

/-- **Control: the power fall needs `p > 1`.** At `p = 1/2` the allotments do not sum, yet `tsum` reads `0`, below the
budget `9/1000`: the bound on the sum says nothing without summability, which `worked_power_fall` takes from `p > 1`. -/
theorem power_fall_needs_summable :
    ¬ Summable (fun t : ℕ => 6 / 10 ^ 5 * ((t : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ∧
      ∑' t : ℕ, 6 / 10 ^ 5 * ((t : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 9 / 1000 := by
  have h := ((worked_power_fall (1 / 2)).2.2.1) (by norm_num)
  exact ⟨h, by rw [tsum_eq_zero_of_not_summable h]; norm_num⟩

/-- **Control: partial coverage needs `ῑ ≤ 1`.** With one party, left uncovered, `γ = 1`, `ῑ = 2` and no own hazard,
refusing it has hazard at most `1`, below the floor `γῑ·min(m, |U|) = 2` of `partial_cover_least`: when the outside
route is safer than the check the adversary does not need the bottleneck. -/
theorem partial_cover_needs_ib_le_one :
    riskHazard 1 1 2 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) <
      1 * 2 * ((min 1 (Finset.univ : Finset (Fin 1)).card : ℕ) : ℝ) + ∑ _p ∈ (Finset.univ : Finset (Fin 1)), (0 : ℝ) := by
  unfold riskHazard
  have := topSum_le_lp 1 (fun p : Fin 1 => (1 : ℝ) * (2 * (fun _ => (0 : ℝ)) p + (fun _ => (1 : ℝ)) p *
    ((fun _ => (1 : ℝ)) p - (fun _ => (0 : ℝ)) p))) 1 (by simp)
  simp at this ⊢
  linarith

/-- **Control: the worked lower bound needs `h̄ ≤ 10⁻⁵`.** At `h̄ = 1`, above the poor records' own hazard, serving all
has total hazard below `min(0, 90(c/15 + 10⁻⁷ − h̄)) + 100h̄` (stated as: that bound is not at most the total): refusing
the ten is no longer free, so the dual weights of `b_worked_lower` no longer bound the least. -/
theorem worked_lower_needs_low_outside (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    ¬ (min 0 (90 * (c / 15 + 1 / 10 ^ 7 - 1)) + 100 * 1 ≤
      totalHazard 6 c recB (fun _ => 1) (fun _ => 1) (fun _ => 1)) := by
  rw [not_le]
  rw [(b_worked_plans c 1).2.2]
  have hm : min 0 (90 * (c / 15 + 1 / 10 ^ 7 - 1)) = 90 * (c / 15 + 1 / 10 ^ 7 - 1) :=
    min_eq_right (by rw [hc]; norm_num)
  rw [hm, hc]; norm_num

end PartB

/-! ## Part C. Changes counted from the settlement: how many approvals are needed (Proposition 12.17) -/

section PartC

open Finset
open Veil.Frontier

/-- `every_step_settled` needs each version to fall by more than `G`: with versions of one point and `G = 1` (the
worked example's ten versions, `f i = 95 − i`) approving only the even versions passes the settlement test, and
version `1` is not a settlement. -/
theorem every_step_settled_needs_fall :
    ¬ ∀ (S : ℕ → Prop) [DecidablePred S], SettlementTest S 1 (fun i => 95 - i) 10 → ∀ i, 1 ≤ i → i ≤ 10 → S i := by
  intro H
  have hT : SettlementTest (fun i => i % 2 = 0) 1 (fun i => 95 - i) 10 := by
    intro i hi1 _ hodd
    have hb : lastSettlement (fun i => i % 2 = 0) (i - 1) = i - 1 := Nat.findGreatest_eq (by omega)
    rw [hb]
    push_cast [Nat.cast_sub hi1]
    linarith
  have := H (fun i => i % 2 = 0) hT 1 le_rfl (by norm_num)
  norm_num at this

end PartC

/-! ## Part D. The slack frontier, a schedule of service, welfare and weights (Propositions 10.11, 10.14, 10.15) -/

section PartD


open Veil Veil.Frontier

/-- (helper) The non-convex hazard of the control `frontier_concave_needs_convex`: one party, `H(e) = min(2e, e/2 + 3/4)`
(concave, increasing). -/
noncomputable def ctlHazard (e : Fin 1 → ℝ) : ℝ := min (2 * e 0) (e 0 / 2 + 3 / 4)

/-- (helper) The control's frontier at three slacks: `𝓕(0) = 0`, `𝓕(1) = 1/2`, `𝓕(5/4) = 1`. -/
theorem d_ctl_values :
    slackFrontier ctlHazard (fun _ => 1) (ctlHazard fun _ => 0) 0 = 0 ∧
      slackFrontier ctlHazard (fun _ => 1) (ctlHazard fun _ => 0) 1 = 1 / 2 ∧
      slackFrontier ctlHazard (fun _ => 1) (ctlHazard fun _ => 0) (5 / 4) = 1 := by
  have h0 : ctlHazard (fun _ => 0) = 0 := by norm_num [ctlHazard]
  rw [h0]
  refine ⟨?_, ?_, ?_⟩ <;> unfold slackFrontier <;> apply IsGreatest.csSup_eq
  · refine ⟨⟨fun _ => 0, d_mem_box.mpr fun _ => ⟨le_rfl, zero_le_one⟩, by simp [ctlHazard], fun _ => le_rfl⟩, ?_⟩
    rintro φ ⟨e, he, hH, hφ⟩
    have hb := (d_mem_box.mp he) 0
    have h := hφ 0
    simp only [ctlHazard] at hH
    rcases le_total (2 * e 0) (e 0 / 2 + 3 / 4) with h2 | h2
    · rw [min_eq_left h2] at hH; linarith
    · rw [min_eq_right h2] at hH; linarith
  · refine ⟨⟨fun _ => 1 / 2, d_mem_box.mpr fun _ => ⟨by norm_num, by norm_num⟩, ?_, fun _ => le_rfl⟩, ?_⟩
    · simp only [ctlHazard]; norm_num
    · rintro φ ⟨e, he, hH, hφ⟩
      have hb := (d_mem_box.mp he) 0
      have h := hφ 0
      simp only [ctlHazard] at hH
      rcases le_total (2 * e 0) (e 0 / 2 + 3 / 4) with h2 | h2
      · rw [min_eq_left h2] at hH; linarith
      · rw [min_eq_right h2] at hH; linarith
  · refine ⟨⟨fun _ => 1, d_mem_box.mpr fun _ => ⟨zero_le_one, le_rfl⟩, ?_, fun _ => le_rfl⟩, ?_⟩
    · simp only [ctlHazard]; norm_num
    · rintro φ ⟨e, he, -, hφ⟩
      exact (hφ 0).trans ((d_mem_box.mp he) 0).2

/-- **Control for `slackFrontier_concave`: the convexity of `H` is needed.** With one party, `D = 1` and the continuous,
nondecreasing but concave hazard `H(e) = min(2e, e/2 + 3/4)` (least plan `0`), the frontier is `0`, `1/2` and `1` at
the slacks `0`, `1` and `5/4`, below its chord at `1` (`4/5`): not concave. -/
theorem frontier_concave_needs_convex :
    ¬ ∀ (H : (Fin 1 → ℝ) → ℝ) (D es : Fin 1 → ℝ), ContinuousOn H (planBox D) → es ∈ planBox D →
      (∀ e ∈ planBox D, H es ≤ H e) → ConcaveOn ℝ (Set.Ici 0) (slackFrontier H D (H es)) := by
  intro h
  have hc : ContinuousOn ctlHazard (planBox fun _ => (1 : ℝ)) :=
    (Continuous.min (continuous_const.mul (continuous_apply 0))
      (((continuous_apply 0).div_const 2).add continuous_const)).continuousOn
  have hes : (fun _ => (0 : ℝ)) ∈ planBox fun _ : Fin 1 => (1 : ℝ) := d_mem_box.mpr fun _ => ⟨le_rfl, zero_le_one⟩
  have hmin : ∀ e ∈ planBox fun _ : Fin 1 => (1 : ℝ), ctlHazard (fun _ => 0) ≤ ctlHazard e := by
    intro e he
    have hb := (d_mem_box.mp he) 0
    simp only [ctlHazard]
    norm_num
    exact ⟨by linarith, by linarith⟩
  have hconc := (h ctlHazard _ _ hc hes hmin).2 (Set.mem_Ici.mpr le_rfl)
    (show (5 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    (by norm_num)
  obtain ⟨v0, v1, v54⟩ := d_ctl_values
  have e1 : (1 / 5 : ℝ) • (0 : ℝ) + (4 / 5 : ℝ) • (5 / 4 : ℝ) = 1 := by norm_num
  rw [e1, v0, v1, v54] at hconc
  norm_num at hconc

/-- **Control for `welfare_after_third`: uniqueness on the first three keys is needed.** With two plans tied on the
first three keys, a fourth key (welfare) picks the one that is not the given least plan. -/
theorem welfare_acts_on_ties :
    ¬ ∀ (k₁ k₂ k₃ W : Bool → ℝ) (x₀ x : Bool), (∀ z, key3 k₁ k₂ k₃ x₀ ≤ key3 k₁ k₂ k₃ z) →
      (∀ y, key4 k₁ k₂ k₃ W x ≤ key4 k₁ k₂ k₃ W y) → x = x₀ := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun b => if b then 0 else 1) false true (fun _ => le_rfl)
    (fun y => by cases y <;> simp [key4, Prod.Lex.toLex_le_toLex])
  exact Bool.noConfusion this

/-- **Control for `weighted_value`: `c > 0` is needed.** With one party, `c = 0` and no own hazard, every plan is free:
the set's ratio is read as `1/0 = 0`, so the bound would be `0`, but the plan `e = 1` has weighted work `1`. -/
theorem weighted_value_needs_c_pos :
    ¬ ∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → hazard 1 0 (fun _ => 0) e ≤ 0 →
      ∑ p, (fun _ => (1 : ℝ)) p * e p ≤
        0 * ((∑ _p ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ)) /
          (0 * ((min 1 (Finset.univ : Finset (Fin 1)).card : ℕ) : ℝ) + ∑ _p ∈ (Finset.univ : Finset (Fin 1)), (0 : ℝ))) := by
  intro h
  have := h (fun _ => 1) (fun _ => zero_le_one) (by simp [hazard])
  norm_num at this

end PartD

/-! ## Part E. What a floor costs in hazard (Proposition 10.13) -/

section PartE


open Veil Veil.Frontier

/-- `gamma_all_refused` needs every party's net own hazard nonnegative: one party (`m = 1`, `c = 1`, `D = f = 1`)
with `u = 0` and `h = 2` (`κ = −2 ≤ −c`, served in full anyway) has `Γ(f) = 0`, while `c·Top_1(f) = 1`. -/
theorem gamma_all_refused_needs_refused :
    floorGamma 1 1 (fun _ : Fin 1 => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) ≠ 1 * topSum 1 (fun _ : Fin 1 => (1 : ℝ)) := by
  have htop : topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    have := e_topSum_all (fun _ : Fin 1 => (1 : ℝ)); simpa using this
  have hphi : ∀ t : ℝ, 0 ≤ t → benchPhi 1 1 (fun _ : Fin 1 => 0) (fun _ => 2) (fun _ => 1) 1 ≤
      benchPhi 1 1 (fun _ : Fin 1 => 0) (fun _ => 2) (fun _ => 1) t := by
    intro t ht
    unfold benchPhi partCost tier
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
    rcases le_total t 1 with h | h
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]; linarith
    · rw [max_eq_right (by linarith : 1 - t ≤ 0)]; linarith
  have h0 := (gamma_zero_iff 1 1 (fun _ : Fin 1 => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by simp) (fun _ => ⟨by norm_num, le_rfl⟩)).mpr ⟨1, by norm_num, hphi, fun _ hp => by norm_num at hp⟩
  rw [h0, htop]; norm_num

/-- `floor_price_subgradient` needs `g·(e − e*) ≥ 0` on the box (that `e*` is a least plan): with `H(e) = e₀` on
`[0, 1]`, `e* = 1` and `g = 1`, `g` is a subgradient at `e*`, yet with no floor the plan `0` has
`H(0) − H(e*) = −1 < 0`. -/
theorem floor_bound_needs_least_plan :
    (∀ e : Fin 1 → ℝ, (fun e : Fin 1 → ℝ => e 0) (fun _ => 1) + ∑ p, (1 : ℝ) * (e p - 1) ≤ e 0) ∧
      ¬ ∀ e : Fin 1 → ℝ, (∀ p, (0 : ℝ) ≤ e p ∧ e p ≤ 1) →
        ∑ _p : Fin 1, max (1 : ℝ) 0 * 0 ≤ (fun e : Fin 1 → ℝ => e 0) e - (fun e : Fin 1 → ℝ => e 0) (fun _ => 1) := by
  refine ⟨fun e => by simp, fun h => ?_⟩
  have := h (fun _ => 0) fun _ => ⟨le_rfl, by norm_num⟩
  norm_num at this

end PartE

/-! ## Part F. Leftover numbers of Sections 7, 12 and 13 (rebuild tails, majority panel, the move box, delayed review, the hold) -/

section PartF


open Veil Veil.Frontier

/-- `move_box_thresholds` separates the corner from the box: at `R = 7`, between `6.49` and `8.33`, the move lowers the
certified hazard at the box's corner, where the least-hazard rule evaluates, and not at every point of the box. -/
theorem move_corner_not_pointwise :
    (7 : ℝ) * (Effects.escBound (1 / 100) (154 / 1000) 2 - Effects.escBound (1 / 100) (154 / 1000) 3) >
        Effects.escBound (1 / 100) (154 / 1000) 1 - Effects.escBound (1 / 100) (154 / 1000) 2 ∧
      ¬ (∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 100),
          (7 : ℝ) * (Effects.escBound s ρ 2 - Effects.escBound s ρ 3) > Effects.escBound s ρ 1 - Effects.escBound s ρ 2) := by
  obtain ⟨h1, h2, -, -⟩ := move_box_thresholds 7
  exact ⟨h1.mpr (by norm_num), fun h => absurd (h2.mp h) (by norm_num)⟩

/-- `outside_test_free_of_gamma` needs `γ > 0`: at `γ = 0` every term vanishes, the review never reads as paying,
while the `γ`-free test with `G₁ = 1`, `D₁ = O₁ = 0` passes. -/
theorem outside_test_needs_gamma_pos :
    ¬ ((0 : ℝ) * 1 > 0 * 0 + ((0 + 0 * 1) - 0) * 0 ↔ (1 : ℝ) > 0 + 0) := by
  norm_num

end PartF

end Veil.FrontierControls
