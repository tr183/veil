import Veil.Contract
import Veil.ContractB

/-!
veil: release 47, controls for `Veil.Contract` and `Veil.ContractB` (Section 14.3, Appendices B.3 and D.7).
PROOFS, 9 December 2026.

Each control is a concrete instance where a hypothesis of a theorem fails and its conclusion fails too.

## Section 14.3 and Appendix B.3

* `least_plan_may_refuse`: with fewer parties charged than served (`m < n`), a party that meets the weak premises of
  Proposition 10.7(c) can be refused by a least plan; `Veil.Contract.rule_serves_full` is about the plan the rule
  serves.
* `rule_serves_needs_lam`: without `ῑ ≤ λ_q`, the plan the rule serves can refuse the party
  (`Veil.Contract.rule_serves_full`).
* `common_share_lowers_service`: with `m < n`, raising a common outside share can lower a party's service under the
  least-hazard rule (`Veil.Contract.rule_service_mono` needs `m = n`).

## Appendix D.7

* `zero_debits_unbounded`: with debits of zero allowed, any number of rounds fits a whole-unit allowance
  (`Veil.Contract.positive_debits_finite` needs positive debits).
-/

open scoped BigOperators

namespace Veil.ContractControls

open Veil Veil.Contract

noncomputable section

/-- (helper) Over two parties, `Top_1` is at least each entry. -/
theorem top1_ge (f : Fin 2 → ℝ) (p : Fin 2) : f p ≤ topSum 1 f := by
  have h := le_topSum 1 f {p} (Finset.card_singleton p)
  rwa [Finset.sum_singleton] at h

/-- (helper) Over two parties, `Top_1` is at most a common bound on the entries. -/
theorem top1_le (f : Fin 2 → ℝ) (θ : ℝ) (h : ∀ p, f p ≤ θ) : topSum 1 f ≤ θ := by
  have := topSum_le_of_cap 1 f θ (by simp) h
  simpa using this

/-- (helper) A plan that refuses party `0` of positive demand is served to no positive level. -/
theorem served_le_zero (D y : Fin 2 → ℝ) (hD : 0 < D 0) (hy : y 0 = 0) (φ : ℝ) (h : Rule.ServedTo D y φ) :
    φ ≤ 0 := by
  have h0 := h 0
  rw [hy] at h0
  rcases min_le_iff.mp h0 with h1 | h1
  · linarith
  · exact h1

/-- (helper) A plan of nonnegative service is served to every level at most zero. -/
theorem served_of_le_zero (D e : Fin 2 → ℝ) (he : ∀ p, 0 ≤ e p) (φ : ℝ) (hφ : φ ≤ 0) : Rule.ServedTo D e φ := by
  exact fun p => le_trans (min_le_right _ _) (le_trans hφ (he p))

/-- **Control for `Veil.Contract.rule_serves_full`: a least plan may refuse (Appendix B.3; Section 14.3).** With
`m = 1` of `n = 2` parties charged, `γ = 1`, `ῑ = 1/10`, demands `(1, 10)`, outside shares `(1/2, 1/10)`, and no own
hazards, party `0` meets the weak premises (`ῑ ≤ λ₀`, `u₀ ≤ λ₀u°₀`), yet the plan that serves nothing is least: the
second party's term is `1` in every plan. So "every least plan serves" fails when `m < n`. -/
theorem least_plan_may_refuse :
    (1 / 10 : ℝ) ≤ (![1 / 2, 1 / 10] : Fin 2 → ℝ) 0 ∧ (0 : ℝ) ≤ (![1 / 2, 1 / 10] : Fin 2 → ℝ) 0 * 0 ∧
    Rule.LeastPlan 1 1 (1 / 10) ![1 / 2, 1 / 10] (fun _ => 0) (fun _ => 0) ![1, 10] (fun _ => 0) ∧
    (fun _ : Fin 2 => (0 : ℝ)) 0 < (![1, 10] : Fin 2 → ℝ) 0 := by
  have hH : ∀ e : Fin 2 → ℝ,
      riskHazard 1 1 (1 / 10) ![1 / 2, 1 / 10] (fun _ => 0) (fun _ => 0) ![1, 10] e =
        topSum 1 (fun p => 1 * (1 / 10 * e p + (![1 / 2, 1 / 10] : Fin 2 → ℝ) p *
          ((![1, 10] : Fin 2 → ℝ) p - e p))) := by
    intro e
    unfold riskHazard
    simp
  refine ⟨by norm_num, by norm_num, ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, fun e' _ => ?_⟩, by norm_num⟩
  rw [hH, hH]
  refine le_trans (top1_le _ 1 (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩))
    (le_trans (le_of_eq ?_) (top1_ge _ 1))
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- **Control for `Veil.Contract.rule_serves_full`: the escape chance must not exceed the outside share.** With one
party (`m = n = 1`), `γ = 1`, `ῑ = 1/4`, outside share `λ = 1/5 < ῑ`, no own hazards, and demand `1`, the plan that
serves nothing is the plan the rule serves, and every plan the rule serves refuses the party. -/
theorem rule_serves_needs_lam :
    (1 / 5 : ℝ) < 1 / 4 ∧
    Chosen 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    ∀ e : Fin 1 → ℝ, Chosen 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) e →
      e 0 < 1 := by
  have hm : (1 : ℕ) = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
  have hs : ∀ p : Fin 1, 0 < unitSlope 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) p := by
    intro p
    unfold unitSlope
    norm_num
  have hleast : ∀ y : Fin 1 → ℝ,
      Rule.LeastPlan 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) y → y = 0 := by
    intro y hy
    funext p
    exact ((least_iff_card 1 hm _ _ _ _ _ _ y).1 hy).2 p |>.2 (hs p)
  have h0 : Rule.LeastPlan 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => 0) := by
    rw [least_iff_card 1 hm]
    exact ⟨fun p => ⟨le_rfl, by norm_num⟩, fun p => ⟨fun h => absurd h (not_lt.mpr (hs p).le), fun _ => rfl⟩⟩
  refine ⟨by norm_num, ⟨h0, fun y hy φ hφ => ?_, fun y hy _ => ?_⟩, fun e he => ?_⟩
  · rw [hleast y hy] at hφ
    exact hφ
  · rw [hleast y hy]
    simp
  · rw [chosen_card 1 hm _ _ _ _ _ _ e he 0, ite_eq_right (not_le.mpr (hs 0))]
    norm_num

/-- **Control for `Veil.Contract.rule_service_mono`: a common share that rises can lower service when `m < n`
(Section 14.3; Appendix A.5).** With `m = 1` of `n = 2` parties charged, `γ = ῑ = 1/10`, demands `(2, 3)`, own
hazards `u = (1/20, 1/50)`, `u° = (1/100, 0)`, and a common outside share `λ`: at `λ = 3/10` the plan the rule serves
is `(0, 3/2)`, and at `λ = 7/10` it is `(0, 7/6)`; every plan the rule serves at `7/10` gives the second party less
than every plan it serves at `3/10`. -/
theorem common_share_lowers_service :
    Chosen 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] ![0, 3 / 2] ∧
    Chosen 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] ![0, 7 / 6] ∧
    ∀ e e' : Fin 2 → ℝ,
      Chosen 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e →
      Chosen 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e' → e' 1 < e 1 := by
  have hH : ∀ (lam : ℝ) (e : Fin 2 → ℝ),
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => lam) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e =
        topSum 1 (fun p => 1 / 10 * (1 / 10 * e p + lam * ((![2, 3] : Fin 2 → ℝ) p - e p))) +
          (1 / 20 * e 0 + lam * (1 / 100) * (2 - e 0) + (1 / 50 * e 1 + lam * 0 * (3 - e 1))) := by
    intro lam e
    unfold riskHazard
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  -- lower bounds from each entry of `Top_1`, and an upper bound at a given plan
  have lb : ∀ (lam : ℝ) (e : Fin 2 → ℝ) (p : Fin 2),
      1 / 10 * (1 / 10 * e p + lam * ((![2, 3] : Fin 2 → ℝ) p - e p)) +
          (1 / 20 * e 0 + lam * (1 / 100) * (2 - e 0) + (1 / 50 * e 1 + lam * 0 * (3 - e 1))) ≤
        riskHazard 1 (1 / 10) (1 / 10) (fun _ => lam) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e := by
    intro lam e p
    rw [hH]
    have : 1 / 10 * (1 / 10 * e p + lam * ((![2, 3] : Fin 2 → ℝ) p - e p)) ≤
        topSum 1 (fun p => 1 / 10 * (1 / 10 * e p + lam * ((![2, 3] : Fin 2 → ℝ) p - e p))) := top1_ge _ p
    linarith
  have lb3a : ∀ e : Fin 2 → ℝ, 96 / 1000 + 47 / 1000 * e 0 ≤
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e := by
    intro e
    have := lb (3 / 10) e 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  have lb3b : ∀ e : Fin 2 → ℝ, 66 / 1000 + 27 / 1000 * e 0 + 2 / 100 * e 1 ≤
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e := by
    intro e
    have := lb (3 / 10) e 0
    simp only [Matrix.cons_val_zero] at this
    linarith
  have lb7a : ∀ e : Fin 2 → ℝ, 224 / 1000 + 43 / 1000 * e 0 - 4 / 100 * e 1 ≤
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e := by
    intro e
    have := lb (7 / 10) e 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  have lb7b : ∀ e : Fin 2 → ℝ, 154 / 1000 - 17 / 1000 * e 0 + 2 / 100 * e 1 ≤
      riskHazard 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] e := by
    intro e
    have := lb (7 / 10) e 0
    simp only [Matrix.cons_val_zero] at this
    linarith
  have ub3 : riskHazard 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3]
      ![0, 3 / 2] ≤ 96 / 1000 := by
    rw [hH]
    have ht : topSum 1 (fun p => 1 / 10 * (1 / 10 * (![0, 3 / 2] : Fin 2 → ℝ) p + 3 / 10 *
        ((![2, 3] : Fin 2 → ℝ) p - (![0, 3 / 2] : Fin 2 → ℝ) p))) ≤ 6 / 100 :=
      top1_le _ _ (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
    have hown : 1 / 20 * (![0, 3 / 2] : Fin 2 → ℝ) 0 + 3 / 10 * (1 / 100) * (2 - (![0, 3 / 2] : Fin 2 → ℝ) 0) +
        (1 / 50 * (![0, 3 / 2] : Fin 2 → ℝ) 1 + 3 / 10 * 0 * (3 - (![0, 3 / 2] : Fin 2 → ℝ) 1)) = 36 / 1000 := by
      norm_num
    linarith
  have ub7 : riskHazard 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3]
      ![0, 7 / 6] ≤ 133 / 750 := by
    rw [hH]
    have ht : topSum 1 (fun p => 1 / 10 * (1 / 10 * (![0, 7 / 6] : Fin 2 → ℝ) p + 7 / 10 *
        ((![2, 3] : Fin 2 → ℝ) p - (![0, 7 / 6] : Fin 2 → ℝ) p))) ≤ 14 / 100 :=
      top1_le _ _ (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
    have hown : 1 / 20 * (![0, 7 / 6] : Fin 2 → ℝ) 0 + 7 / 10 * (1 / 100) * (2 - (![0, 7 / 6] : Fin 2 → ℝ) 0) +
        (1 / 50 * (![0, 7 / 6] : Fin 2 → ℝ) 1 + 7 / 10 * 0 * (3 - (![0, 7 / 6] : Fin 2 → ℝ) 1)) = 28 / 750 := by
      norm_num
    linarith
  -- the least plans at each share
  have least3 : ∀ y : Fin 2 → ℝ,
      Rule.LeastPlan 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] y →
        y 0 = 0 ∧ y 1 ≤ 3 / 2 := by
    intro y hy
    have hbox : ∀ p : Fin 2, 0 ≤ (![0, 3 / 2] : Fin 2 → ℝ) p ∧ (![0, 3 / 2] : Fin 2 → ℝ) p ≤ (![2, 3] : Fin 2 → ℝ) p :=
      Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
    have h := hy.2 _ hbox
    have h0 := (hy.1 0).1
    have ha := lb3a y
    have hb := lb3b y
    constructor <;> linarith
  have least7 : ∀ y : Fin 2 → ℝ,
      Rule.LeastPlan 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3] y →
        y 0 = 0 ∧ y 1 ≤ 7 / 6 := by
    intro y hy
    have hbox : ∀ p : Fin 2, 0 ≤ (![0, 7 / 6] : Fin 2 → ℝ) p ∧ (![0, 7 / 6] : Fin 2 → ℝ) p ≤ (![2, 3] : Fin 2 → ℝ) p :=
      Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
    have h := hy.2 _ hbox
    have h0 := (hy.1 0).1
    have ha := lb7a y
    have hb := lb7b y
    constructor <;> linarith
  have hD : (0 : ℝ) < (![2, 3] : Fin 2 → ℝ) 0 := by norm_num
  have isLeast3 : Rule.LeastPlan 1 (1 / 10) (1 / 10) (fun _ => 3 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3]
      ![0, 3 / 2] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, fun e' he' => ?_⟩
    · have := lb3a e'
      have := (he' 0).1
      linarith
  have isLeast7 : Rule.LeastPlan 1 (1 / 10) (1 / 10) (fun _ => 7 / 10) ![1 / 20, 1 / 50] ![1 / 100, 0] ![2, 3]
      ![0, 7 / 6] := by
    refine ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, fun e' he' => ?_⟩
    · have ha := lb7a e'
      have hb := lb7b e'
      have := (he' 0).1
      linarith
  have nn3 : ∀ p, 0 ≤ (![0, 3 / 2] : Fin 2 → ℝ) p := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  have nn7 : ∀ p, 0 ≤ (![0, 7 / 6] : Fin 2 → ℝ) p := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  have sum2 : ∀ y : Fin 2 → ℝ, ∑ p, y p = y 0 + y 1 := fun y => Fin.sum_univ_two y
  refine ⟨⟨isLeast3, fun y hy φ hφ => ?_, fun y hy _ => ?_⟩, ⟨isLeast7, fun y hy φ hφ => ?_, fun y hy _ => ?_⟩,
    fun e e' he he' => ?_⟩
  · exact served_of_le_zero _ _ nn3 φ (served_le_zero _ y hD (least3 y hy).1 φ hφ)
  · rw [sum2, sum2, (least3 y hy).1]
    have := (least3 y hy).2
    norm_num
    linarith
  · exact served_of_le_zero _ _ nn7 φ (served_le_zero _ y hD (least7 y hy).1 φ hφ)
  · rw [sum2, sum2, (least7 y hy).1]
    have := (least7 y hy).2
    norm_num
    linarith
  · have he0 := (least3 e he.1).1
    have hnn : ∀ p, 0 ≤ e p := fun p => (he.1.1 p).1
    have hy := he.2.2 ![0, 3 / 2] isLeast3 (fun φ hφ =>
      served_of_le_zero _ _ nn3 φ (served_le_zero _ e hD he0 φ hφ))
    rw [sum2, sum2, he0] at hy
    have h7 := (least7 e' he'.1).2
    norm_num at hy
    linarith

/-- **Control for `Veil.Contract.positive_debits_finite`: debits must be positive (Appendix D.7).** With debits of
zero allowed, `L + 1` rounds, more than `L`, fit an allowance of `L` units. -/
theorem zero_debits_unbounded (L : ℕ) :
    ∑ t ∈ Finset.range (L + 1), (fun _ : ℕ => (0 : ℕ)) t ≤ L ∧ ¬ (L + 1 ≤ L) := by
  simp

end

end Veil.ContractControls
