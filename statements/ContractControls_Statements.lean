import Veil.Contract
import Veil.ContractB

/-!
veil: release 47, controls for `Veil.Contract` and `Veil.ContractB` (Section 14.3, Appendices B.3 and D.7).
STATEMENTS, 9 December 2026.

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
  sorry

/-- (helper) Over two parties, `Top_1` is at most a common bound on the entries. -/
theorem top1_le (f : Fin 2 → ℝ) (θ : ℝ) (h : ∀ p, f p ≤ θ) : topSum 1 f ≤ θ := by
  sorry

/-- (helper) A plan that refuses party `0` of positive demand is served to no positive level. -/
theorem served_le_zero (D y : Fin 2 → ℝ) (hD : 0 < D 0) (hy : y 0 = 0) (φ : ℝ) (h : Rule.ServedTo D y φ) :
    φ ≤ 0 := by
  sorry

/-- (helper) A plan of nonnegative service is served to every level at most zero. -/
theorem served_of_le_zero (D e : Fin 2 → ℝ) (he : ∀ p, 0 ≤ e p) (φ : ℝ) (hφ : φ ≤ 0) : Rule.ServedTo D e φ := by
  sorry

/-- **Control for `Veil.Contract.rule_serves_full`: a least plan may refuse (Appendix B.3; Section 14.3).** With
`m = 1` of `n = 2` parties charged, `γ = 1`, `ῑ = 1/10`, demands `(1, 10)`, outside shares `(1/2, 1/10)`, and no own
hazards, party `0` meets the weak premises (`ῑ ≤ λ₀`, `u₀ ≤ λ₀u°₀`), yet the plan that serves nothing is least: the
second party's term is `1` in every plan. So "every least plan serves" fails when `m < n`. -/
theorem least_plan_may_refuse :
    (1 / 10 : ℝ) ≤ (![1 / 2, 1 / 10] : Fin 2 → ℝ) 0 ∧ (0 : ℝ) ≤ (![1 / 2, 1 / 10] : Fin 2 → ℝ) 0 * 0 ∧
    Rule.LeastPlan 1 1 (1 / 10) ![1 / 2, 1 / 10] (fun _ => 0) (fun _ => 0) ![1, 10] (fun _ => 0) ∧
    (fun _ : Fin 2 => (0 : ℝ)) 0 < (![1, 10] : Fin 2 → ℝ) 0 := by
  sorry

/-- **Control for `Veil.Contract.rule_serves_full`: the escape chance must not exceed the outside share.** With one
party (`m = n = 1`), `γ = 1`, `ῑ = 1/4`, outside share `λ = 1/5 < ῑ`, no own hazards, and demand `1`, the plan that
serves nothing is the plan the rule serves, and every plan the rule serves refuses the party. -/
theorem rule_serves_needs_lam :
    (1 / 5 : ℝ) < 1 / 4 ∧
    Chosen 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    ∀ e : Fin 1 → ℝ, Chosen 1 1 (1 / 4) (fun _ : Fin 1 => 1 / 5) (fun _ => 0) (fun _ => 0) (fun _ => 1) e →
      e 0 < 1 := by
  sorry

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
  sorry

/-- **Control for `Veil.Contract.positive_debits_finite`: debits must be positive (Appendix D.7).** With debits of
zero allowed, `L + 1` rounds, more than `L`, fit an allowance of `L` units. -/
theorem zero_debits_unbounded (L : ℕ) :
    ∑ t ∈ Finset.range (L + 1), (fun _ : ℕ => (0 : ℕ)) t ≤ L ∧ ¬ (L + 1 ≤ L) := by
  sorry

end

end Veil.ContractControls
