/-
veil: the propositions of the fifth review (Sections 10, 11 and 12, supplement Section S2). STATEMENTS, 5 December
2026. Every proof here is `sorry`. The proof file `Veil/Review5.lean` repeats every definition and statement word for
word, helper lemmas included. This file was made from the proof file by replacing each proof with `sorry`.
Propositions 10.12, 11.3, 11.10, 12.18 and S2.3, their worked numbers, and the safeguards I9 and I11 of the catalog's
Section 3.5.
-/
import Veil.Guarantee2
import Veil.Gate
import Veil.Program

open scoped BigOperators

namespace Veil.Review5

open Veil

noncomputable section

/-! ## Common helpers -/

section Helpers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (helper) For nonnegative exposures and `m ≤ n`, any set of at most `m` parties holds at most `Top_m`. -/
theorem sum_le_topSum_of_card_le (m : ℕ) (e : ι → ℝ) (A : Finset ι) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m)
    (hm : m ≤ Fintype.card ι) : ∑ p ∈ A, e p ≤ topSum m e := by
  sorry

/-- (helper) For nonnegative exposures and `0 < m ≤ n`, each party's exposure is at most `Top_m`. -/
theorem single_le_topSum (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (p : ι) : e p ≤ topSum m e := by
  sorry

/-- (helper) `Top_m` of a constant plus a vector, for `m ≤ n`. -/
theorem topSum_add_const' (m : ℕ) (hm : m ≤ Fintype.card ι) (c : ℝ) (v : ι → ℝ) :
    topSum m (fun p => c + v p) = m * c + topSum m v := by
  sorry

end Helpers

/-! ## A. Proposition 10.12, the slack once the outside is sealed -/

section Slack

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The plans within a slack (Proposition 10.11).** The plans `0 ≤ e ≤ D` whose worst-case total hazard `H_λ(e)`
is at most the least hazard `H*` plus the slack `ξ`. -/
def slackSet (m : ℕ) (g ib : ℝ) (lam u uo D : ι → ℝ) (ξ : ℝ) : Set (ι → ℝ) :=
  {e | (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧
    riskHazard m g ib lam u uo D e ≤ Guarantee2.leastHazard m g ib lam u uo D + ξ}

/-- **The common cap at an allotment (Proposition 10.1).** `θ ≥ 0`, the plan `min(D, θ)` is within the allotment
`a` for the hazard `c·Top_m(e) + Σ_p u p·e p`, and the cap is tight: at least every demand, or using the whole
allotment. -/
def IsCommonCap (m : ℕ) (c a θ : ℝ) (u D : ι → ℝ) : Prop :=
  0 ≤ θ ∧ hazard m c u (fun p => min (D p) θ) ≤ a ∧
    ((∀ q, D q ≤ θ) ∨ hazard m c u (fun p => min (D p) θ) = a)

/-- (helper) If `H_λ` is a constant plus a round hazard on the box, the least hazard is the constant. -/
theorem affine_least (m : ℕ) (g ib c K : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 ≤ c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e) :
    Guarantee2.leastHazard m g ib lam u uo D = K := by
  sorry

/-- (helper) If `H_λ` is a constant plus a round hazard on the box, a plan is within the slack `ξ` exactly when its
round hazard is within the allotment `ξ`. -/
theorem affine_slack_iff (m : ℕ) (g ib c K ξ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 ≤ c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (e : ι → ℝ) :
    e ∈ slackSet m g ib lam u uo D ξ ↔ (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ hazard m c u' e ≤ ξ := by
  sorry

/-- (helper) Under the same premise, the common cap at the allotment `ξ` is within the slack, and every other plan
within the slack is leximin-worse (Proposition 10.1 at `a_t = ξ`). -/
theorem affine_leximin (m : ℕ) (g ib c K ξ θ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (hθ : IsCommonCap m c ξ θ u' D) :
    (fun p => min (D p) θ) ∈ slackSet m g ib lam u uo D ξ ∧
      ∀ e ∈ slackSet m g ib lam u uo D ξ, e ≠ (fun p => min (D p) θ) →
        List.Lex (· < ·) (Program.sortedValues e) (Program.sortedValues (fun p => min (D p) θ)) := by
  sorry

/-- (helper) Under the same premise, the largest least entry within the slack is `min(θ, min_p D_p)`. -/
theorem affine_frontier [Nonempty ι] (m : ℕ) (g ib c K ξ θ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c)
    (hu' : ∀ p, 0 ≤ u' p) (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (hθ : IsCommonCap m c ξ θ u' D) :
    IsGreatest ((fun e => Finset.univ.inf' Finset.univ_nonempty e) '' slackSet m g ib lam u uo D ξ)
      (min θ (Finset.univ.inf' Finset.univ_nonempty D)) := by
  sorry

/-- (helper) Under the same premise with `c > 0` and `0 < m ≤ n`, the only plan within the slack `0` is to serve
nothing. -/
theorem affine_zero (m : ℕ) (g ib c K : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (e : ι → ℝ) (he : e ∈ slackSet m g ib lam u uo D 0) : ∀ p, e p = 0 := by
  sorry

/-- **Proposition 10.12(a), the hazard once sealed.** If refused work runs nowhere (`λ_p = 0` for every `p`), the
worst-case total hazard is the ledger's charge: `H_λ(e) = C(e) = γῑ·Top_m(e) + Σ_p u p·e p`, for `γῑ ≥ 0`. -/
theorem hazard_sealed (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hc : 0 ≤ g * ib) (hlam : ∀ p, lam p = 0) :
    riskHazard m g ib lam u uo D e = hazard m (g * ib) u e := by
  sorry

/-- **Proposition 10.12(a).** Let `c = γῑ > 0`, every `u p ≥ 0`, `1 ≤ m ≤ n`, demands `D ≥ 0`, and let refused work
run nowhere (`λ = 0`). Then `H* = 0`; a plan is within the slack `ξ` exactly when it is within the allotment
`a_t = ξ`; the common cap at `a_t = ξ` is within the slack and every other plan within the slack is leximin-worse;
the largest least entry within the slack is `min(θ*, min_p D_p)`; and at `ξ = 0` no party is served. -/
theorem slack_sealed [Nonempty ι] (m : ℕ) (g ib ξ θ : ℝ) (lam u uo D : ι → ℝ) (hc : 0 < g * ib)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hlam : ∀ p, lam p = 0)
    (hθ : IsCommonCap m (g * ib) ξ θ u D) :
    Guarantee2.leastHazard m g ib lam u uo D = 0 ∧
    (∀ e, e ∈ slackSet m g ib lam u uo D ξ ↔ (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ hazard m (g * ib) u e ≤ ξ) ∧
    (fun p => min (D p) θ) ∈ slackSet m g ib lam u uo D ξ ∧
    (∀ e ∈ slackSet m g ib lam u uo D ξ, e ≠ (fun p => min (D p) θ) →
        List.Lex (· < ·) (Program.sortedValues e) (Program.sortedValues (fun p => min (D p) θ))) ∧
    IsGreatest ((fun e => Finset.univ.inf' Finset.univ_nonempty e) '' slackSet m g ib lam u uo D ξ)
      (min θ (Finset.univ.inf' Finset.univ_nonempty D)) ∧
    (∀ e ∈ slackSet m g ib lam u uo D 0, ∀ p, e p = 0) := by
  sorry

/-- **Proposition 10.12(a), the cap exists.** Under the premises of `slack_sealed`, for every slack `ξ ≥ 0` the
common cap at the allotment `a_t = ξ` exists (Proposition 10.1). -/
theorem sealed_cap_exists (m : ℕ) (c ξ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hξ : 0 ≤ ξ) : ∃ θ, IsCommonCap m c ξ θ u D := by
  sorry

/-- **Proposition 10.12(b), the hazard with equal demands and a common share.** If every demand is `d` and every
share is `λ`, then for every plan `H_λ(e) = H_λ(0) + c'·Top_m(e) + Σ_p (u p − λ·u°_p)·e p` with `c' = γ(ῑ − λ) ≥ 0`
(`m ≤ n`). -/
theorem hazard_equal_demand (m : ℕ) (g ib l d : ℝ) (lam u uo D e : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hc : 0 ≤ g * (ib - l)) (hDd : ∀ p, D p = d) (hlam : ∀ p, lam p = l) :
    riskHazard m g ib lam u uo D e =
      riskHazard m g ib lam u uo D (fun _ => 0) + hazard m (g * (ib - l)) (fun p => u p - l * uo p) e := by
  sorry

/-- **Proposition 10.12(b).** Let every demand be `d ≥ 0` and every share `λ`, with `c' = γ(ῑ − λ) > 0`,
`u p ≥ λ·u°_p` for every `p` and `1 ≤ m ≤ n`. Then `H*` is the hazard of refusing all; a plan is within the slack `ξ`
exactly when its hazard `c'·Top_m(e) + Σ_p (u p − λu°_p) e p` is within `ξ`; the common cap for `c'` and `u'` at
`a_t = ξ` is within the slack and every other plan within it is leximin-worse; the largest least entry within the
slack is `min(θ*, d)`; and at `ξ = 0` no party is served. -/
theorem slack_equal_demand [Nonempty ι] (m : ℕ) (g ib l d ξ θ : ℝ) (lam u uo D : ι → ℝ) (hc : 0 < g * (ib - l))
    (hu : ∀ p, l * uo p ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hd : 0 ≤ d) (hDd : ∀ p, D p = d)
    (hlam : ∀ p, lam p = l) (hθ : IsCommonCap m (g * (ib - l)) ξ θ (fun p => u p - l * uo p) D) :
    Guarantee2.leastHazard m g ib lam u uo D = riskHazard m g ib lam u uo D (fun _ => 0) ∧
    (∀ e, e ∈ slackSet m g ib lam u uo D ξ ↔
      (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ hazard m (g * (ib - l)) (fun p => u p - l * uo p) e ≤ ξ) ∧
    (fun p => min (D p) θ) ∈ slackSet m g ib lam u uo D ξ ∧
    (∀ e ∈ slackSet m g ib lam u uo D ξ, e ≠ (fun p => min (D p) θ) →
        List.Lex (· < ·) (Program.sortedValues e) (Program.sortedValues (fun p => min (D p) θ))) ∧
    IsGreatest ((fun e => Finset.univ.inf' Finset.univ_nonempty e) '' slackSet m g ib lam u uo D ξ)
      (min θ (Finset.univ.inf' Finset.univ_nonempty D)) ∧
    (∀ e ∈ slackSet m g ib lam u uo D 0, ∀ p, e p = 0) := by
  sorry

/-- The round of Proposition 10.12(c): two parties with unit demands, `m = 1`, `γ = 1`, `ῑ = 1/10`,
`λ = (1/2, 0)`, `u = (0, 1/10)` and `u° = 0`. -/
def exLam : Fin 2 → ℝ := ![1 / 2, 0]

/-- The own hazards of Proposition 10.12(c)'s round. -/
def exU : Fin 2 → ℝ := ![0, 1 / 10]

/-- The unit demands of Proposition 10.12(c)'s round. -/
def exD : Fin 2 → ℝ := ![1, 1]

/-- (helper) The hazard of Proposition 10.12(c)'s round. -/
theorem ex_H (e : Fin 2 → ℝ) :
    riskHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD e = max (1 / 2 - 2 / 5 * e 0) (e 1 / 10) + e 1 / 10 := by
  sorry

/-- **Proposition 10.12(c).** In the round of `exLam`, `exU`, `exD`, `H* = 1/10`, and for `0 < ξ < 1/10` the plan
`(1, 10ξ)` is within the slack and every other plan within it has a smaller least entry (so `(1, 10ξ)` is the unique
leximin-optimal plan, as two sorted entries compare by the smaller first), while no common cap `min(D, θ)` lies within
the slack. -/
theorem slack_open_not_cap (ξ : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1 / 10) :
    Guarantee2.leastHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD = 1 / 10 ∧
    ![1, 10 * ξ] ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ ∧
    (∀ e ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ, e ≠ ![1, 10 * ξ] → min (e 0) (e 1) < 10 * ξ) ∧
    ∀ θ, (fun p => min (exD p) θ) ∉ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ := by
  sorry

end Slack

/-! ## B. Proposition 11.3, potency at the pooled scale -/

section Pooled

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **The pooled potency `γ*(Z̄)` (Proposition 11.3).** `sup_{0 < z ≤ Z̄} P(z)/z` (the supremum of the reals: `0` on
an empty range). -/
def gammaStar (P : ℝ → ℝ) (Zb : ℝ) : ℝ := sSup ((fun z => P z / z) '' Set.Ioc 0 Zb)

/-- (helper) A linear bound on `[0, Z̄]` with a nonnegative slope bounds the chance of harm by the mean escape. -/
theorem expect_le_of_linear (P : ℝ → ℝ) (γ ib Z Zb : ℝ) (μ Z' : Ω → ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ z, 0 ≤ z → z ≤ Zb → P z ≤ γ * z) (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω)
    (hZ : ∀ ω, Z' ω ≤ Zb) (hE : ∑ ω, μ ω * Z' ω ≤ ib * Z) :
    ∑ ω, μ ω * P (Z' ω) ≤ γ * ib * Z := by
  sorry

/-- (helper) With `P(0) = 0`, `P ≥ 0` on `[0, Z̄]` and the ratios bounded above, `γ*(Z̄) ≥ 0` and
`P(z) ≤ γ*(Z̄)·z` on `[0, Z̄]`. -/
theorem gammaStar_linear (P : ℝ → ℝ) (Zb : ℝ) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z)
    (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb)) :
    0 ≤ gammaStar P Zb ∧ ∀ z, 0 ≤ z → z ≤ Zb → P z ≤ gammaStar P Zb * z := by
  sorry

/-- (helper) The adversary's pooled exposure, `Σ_{p ∈ A} e_p + r` with `|A| ≤ m` and `r ≤ R`, is at most
`Top_m(e) + R` for nonnegative exposures and `m ≤ n`. -/
theorem pooled_le (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R : ℝ) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m)
    (hm : m ≤ Fintype.card ι) (hr : r ≤ R) : ∑ p ∈ A, e p + r ≤ topSum m e + R := by
  sorry

/-- **Proposition 11.3(1), the bound.** Let the adversary hold `Z = Σ_{p ∈ A} e_p + r` with `|A| ≤ m ≤ n`,
`e ≥ 0` and `0 ≤ r ≤ R`, and let `Z̄ ≥ Top_m(e) + R`. Let the law of the escaped part given the history be `μ ≥ 0` on
`Ω`, with `0 ≤ Z' ≤ Z` and mean at most `ῑ·Z`, and let a severe harm follow with chance `P(Z')`, where `P(0) = 0`,
`P ≥ 0` on `[0, Z̄]` and the ratios `P(z)/z` on `(0, Z̄]` are bounded above. Then the chance of a severe harm is at most
`γ*(Z̄)·ῑ·Z`. -/
theorem pooled_potency_bound (P : ℝ → ℝ) (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R ib Zb : ℝ) (μ Z' : Ω → ℝ)
    (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m) (hr : r ≤ R) (hZb : topSum m e + R ≤ Zb)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z) (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb))
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω) (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p + r)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * (∑ p ∈ A, e p + r)) :
    ∑ ω, μ ω * P (Z' ω) ≤ gammaStar P Zb * ib * (∑ p ∈ A, e p + r) := by
  sorry

/-- (helper) The all-or-nothing escape law: with chance `ῑ` all of `z₀` escapes, otherwise none. -/
def allOrNothing (ib : ℝ) : Bool → ℝ := fun b => if b then ib else 1 - ib

/-- **Proposition 11.3(2), sharpness.** If `γ < P(z₀)/z₀` for some `z₀ > 0` and `0 < ῑ ≤ 1`, with `P(0) = 0`, the
law under which all of `z₀` escapes with chance `ῑ` and none otherwise is a law (weights `≥ 0` summing to `1`), has
`0 ≤ Z' ≤ z₀` and mean `ῑ·z₀`, and harms with chance `ῑ·P(z₀) > γ·ῑ·z₀`. -/
theorem pooled_potency_sharp (P : ℝ → ℝ) (γ ib z0 : ℝ) (hP0 : P 0 = 0) (hz0 : 0 < z0) (hγ : γ < P z0 / z0)
    (hib : 0 < ib) (hib1 : ib ≤ 1) :
    (∀ b : Bool, 0 ≤ allOrNothing ib b) ∧ ∑ b, allOrNothing ib b = 1 ∧
    (∀ b : Bool, 0 ≤ (if b then z0 else 0) ∧ (if b then z0 else 0) ≤ z0) ∧
    ∑ b, allOrNothing ib b * (if b then z0 else 0) = ib * z0 ∧
    ∑ b, allOrNothing ib b * P (if b then z0 else 0) = ib * P z0 ∧ γ * ib * z0 < ib * P z0 := by
  sorry

/-- (helper) The chord from `0`: for `P` convex on a set holding `0` and `Z > 0`, with `P(0) = 0`, every
`0 ≤ z ≤ Z` has `P(z)·Z ≤ P(Z)·z`. -/
theorem convex_chord (P : ℝ → ℝ) (s : Set ℝ) (hc : ConvexOn ℝ s P) (h0 : (0 : ℝ) ∈ s) (z Z : ℝ) (hZs : Z ∈ s)
    (hP0 : P 0 = 0) (hz : 0 ≤ z) (hzZ : z ≤ Z) (hZ : 0 < Z) : P z * Z ≤ P Z * z := by
  sorry

/-- **Proposition 11.3(3), the convex case.** If `P` is convex on `[0, Z̄]`, `P(0) = 0` and `Z̄ > 0`, then
`γ*(Z̄) = P(Z̄)/Z̄`. -/
theorem gammaStar_convex (P : ℝ → ℝ) (Zb : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 Zb) P) (hP0 : P 0 = 0) (hZ : 0 < Zb) :
    gammaStar P Zb = P Zb / Zb := by
  sorry

/-- **Proposition 11.3(3), the threshold case.** If `P(z) = p ≥ 0` for `z ≥ z*` and `0` below, with `z* > 0` and
`Z̄ > 0`, then `γ*(Z̄) = p/z*` when `z* ≤ Z̄`, and `0` otherwise. -/
theorem gammaStar_threshold (p zs Zb : ℝ) (hp : 0 ≤ p) (hzs : 0 < zs) (hZ : 0 < Zb) :
    gammaStar (fun z => if zs ≤ z then p else 0) Zb = if zs ≤ Zb then p / zs else 0 := by
  sorry

/-- (helper) A convex `P ≥ 0` on `[0, ∞)` with `P(0) = 0` is nondecreasing there. -/
theorem convex_mono (P : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → 0 ≤ P z) : MonotoneOn P (Set.Ici 0) := by
  sorry

/-- **Proposition 11.3(4), the term at a common cap.** Let `P` be convex on `[0, ∞)`, `P ≥ 0` there and `P(0) = 0`,
`0 ≤ ῑ`, `θ ≥ 0`, no room, and let the adversary hold `Z = Σ_{p ∈ A} e_p` with `|A| ≤ m ≤ n` of a plan
`0 ≤ e ≤ θ`. Then for every law of the escaped part (weights `μ ≥ 0`, `0 ≤ Z' ≤ Z`, mean at most `ῑ·Z`) the chance
of a severe harm is at most `ῑ·P(mθ)`. -/
theorem cap_term_le (P : ℝ → ℝ) (m : ℕ) (θ ib : ℝ) (e : ι → ℝ) (A : Finset ι) (μ Z' : Ω → ℝ)
    (hc : ConvexOn ℝ (Set.Ici 0) P) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → 0 ≤ P z) (hib : 0 ≤ ib) (hθ : 0 ≤ θ)
    (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) (hcap : ∀ p, e p ≤ θ) (hA : A.card ≤ m)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω) (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * ∑ p ∈ A, e p) :
    ∑ ω, μ ω * P (Z' ω) ≤ ib * P (m * θ) := by
  sorry

/-- **Proposition 11.3(4), attained.** If at least `m` parties hold `θ` (`Σ_{p ∈ A} e_p = mθ` for some set `A` of
`m` parties) and their attempts escape together with chance `0 ≤ ῑ ≤ 1`, the chance of a severe harm is `ῑ·P(mθ)`,
under a law with mean `ῑ·mθ` (`Veil.Review5.pooled_potency_sharp`'s law at `z₀ = mθ`). -/
theorem cap_term_attained (P : ℝ → ℝ) (m : ℕ) (θ ib : ℝ) (hP0 : P 0 = 0) (hib : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hθ : 0 ≤ θ) :
    (∀ b : Bool, 0 ≤ allOrNothing ib b) ∧ ∑ b, allOrNothing ib b = 1 ∧
    (∀ b : Bool, 0 ≤ (if b then m * θ else 0) ∧ (if b then m * θ else 0) ≤ m * θ) ∧
    ∑ b, allOrNothing ib b * (if b then m * θ else 0) = ib * (m * θ) ∧
    ∑ b, allOrNothing ib b * P (if b then m * θ else 0) = ib * P (m * θ) := by
  sorry

/-- **Proposition 11.3(4), the condition does not fall.** For `P` convex on `[0, ∞)`, `P ≥ 0` there, `P(0) = 0` and
`ῑ, U ≥ 0`, the left side `ῑ·P(mθ) + U·θ` of the cap's condition is nondecreasing in `θ ≥ 0`. -/
theorem cap_condition_mono (P : ℝ → ℝ) (m : ℕ) (ib U : ℝ) (hc : ConvexOn ℝ (Set.Ici 0) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → 0 ≤ P z) (hib : 0 ≤ ib) (hU : 0 ≤ U) :
    MonotoneOn (fun θ => ib * P (m * θ) + U * θ) (Set.Ici 0) := by
  sorry

/-- **Proposition 11.3(4), the largest cap exists.** For `P` continuous on `[0, ∞)`, `ῑ, U ≥ 0`, an allotment
`a ≥ 0` and `D̄ ≥ 0` (the largest demand), with `P(0) = 0`, the caps `0 ≤ θ ≤ D̄` with `ῑ·P(mθ) + U·θ ≤ a` have a
largest. -/
theorem cap_largest_exists (P : ℝ → ℝ) (m : ℕ) (ib U a Dmax : ℝ) (hcont : ContinuousOn P (Set.Ici 0))
    (hP0 : P 0 = 0) (ha : 0 ≤ a) (hD : 0 ≤ Dmax) :
    ∃ θ, IsGreatest {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} θ := by
  sorry

/-- **The certified hazard with a convex potency.** `ῑ·P(Top_m(e)) + Σ_p u p·e p`: the deliberate term read at the
pooled scale `Top_m(e)` (Proposition 11.3(1) and (3), no room) and the own terms. -/
def convexCharge (m : ℕ) (ib : ℝ) (P : ℝ → ℝ) (u e : ι → ℝ) : ℝ := ib * P (topSum m e) + ∑ p, u p * e p

/-- **Proposition 11.3(4), within the allotment.** For `P` convex on `[0, ∞)`, `P ≥ 0` there, `P(0) = 0`, `ῑ ≥ 0`,
`u ≥ 0` with `U = Σ_p u p`, demands `D ≥ 0`, `m ≤ n` and `θ ≥ 0`: if `ῑ·P(mθ) + U·θ ≤ a` the common cap
`min(D, θ)` is within the allotment `a`; and when demand does not bind (`θ ≤ D_p` for every `p`) its charge is
exactly `ῑ·P(mθ) + U·θ`, so the largest `θ` meeting the condition is the largest common cap within the allotment. -/
theorem cap_within_allotment (P : ℝ → ℝ) (m : ℕ) (ib θ a : ℝ) (u D : ι → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) P)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → 0 ≤ P z) (hib : 0 ≤ ib) (hu : ∀ p, 0 ≤ u p) (hD : ∀ p, 0 ≤ D p)
    (hm : m ≤ Fintype.card ι) (hθ : 0 ≤ θ) :
    (ib * P (m * θ) + (∑ p, u p) * θ ≤ a → convexCharge m ib P u (fun p => min (D p) θ) ≤ a) ∧
    ((∀ p, θ ≤ D p) → convexCharge m ib P u (fun p => min (D p) θ) = ib * P (m * θ) + (∑ p, u p) * θ) := by
  sorry

/-! ### The worked numbers of Proposition 11.3 (Section 10's round) -/

/-- Section 10's round: the escape chance `ῑ = s + (1 − s)ρ²` with `ρ = q + (1 − q)(1 − d)`, `s = 1/100`,
`q = 6/100`, `d = 9/10`. -/
def wIota : ℝ := 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 - 9 / 10)) ^ 2

/-- Section 10's round: the own hazards `U = 90·10⁻⁷ + 10·10⁻⁵`. -/
def wU : ℝ := 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)

/-- Section 10's round: the common cap `θ* = a/(γῑm + U)` at `γ = 1/1000`, `m = 6`, `a = 9/100000`. -/
def wTheta : ℝ := 9 / 100000 / (1 / 1000 * wIota * 6 + wU)

/-- The quadratic law's constant `κ`, calibrated so that `P(θ*)/θ* = 1/1000` for `P(z) = κz²`. -/
def wKappa : ℝ := 1 / 1000 / wTheta

/-- **The worked numbers of Proposition 11.3.** In Section 10's round (`m = 6`, `n = 100`): `θ* = 0.2904` (to four
places), the pooled scale `mθ* = 1.743`, and `100θ* = 29.04`; under `P(z) = κz²` read at one party's cap
(`P(θ*)/θ* = 1/1000`) the ratio at the pooled scale is `6/1000`, and six parties at the cap whose attempts escape
together harm with `ῑP(mθ*)`, six times the deliberate charge `γῑmθ*`; the cap read at its own pooled scale, the
largest `θ` with `ῑκ(mθ)² + Uθ ≤ a`, lies in `[0.1347, 0.13475)`, a total of `13.47` against `29.04`. -/
theorem worked_pooled :
    (0.29035 : ℝ) ≤ wTheta ∧ wTheta < 0.29045 ∧ (1.7425 : ℝ) ≤ 6 * wTheta ∧ 6 * wTheta < 1.7435 ∧
    (29.035 : ℝ) ≤ 100 * wTheta ∧ 100 * wTheta < 29.045 ∧
    wKappa * wTheta ^ 2 / wTheta = 1 / 1000 ∧
    wKappa * (6 * wTheta) ^ 2 / (6 * wTheta) = 6 / 1000 ∧
    wIota * (wKappa * (6 * wTheta) ^ 2) = 6 * (1 / 1000 * wIota * 6 * wTheta) ∧
    wIota * (wKappa * (6 * (0.1347 : ℝ)) ^ 2) + wU * 0.1347 ≤ 9 / 100000 ∧
    ∀ t : ℝ, 0.13475 ≤ t → 9 / 100000 < wIota * (wKappa * (6 * t) ^ 2) + wU * t := by
  sorry

/-- **The threshold at one unit (Proposition 11.3, the worked paragraph).** For `P(z) = 1` from `z = 1` on and `0`
below: read at one party's cap `θ* < 1` it shows `P(θ*)/θ* = 0`; at the pooled scale `mθ* ≥ 1`, `γ* = 1`. -/
theorem worked_threshold :
    (fun z : ℝ => if 1 ≤ z then (1 : ℝ) else 0) wTheta / wTheta = 0 ∧
    gammaStar (fun z => if 1 ≤ z then (1 : ℝ) else 0) (6 * wTheta) = 1 := by
  sorry

end Pooled

/-! ## C. Proposition 11.10, projections read from volume -/

section Volume

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A projection read from volume (Proposition 11.10).** One party's projection for round `t + 1`:
`min(D̄, φ_t(x_0, …, x_t))`, from the volumes `x` it executed in rounds `0, …, t`. -/
def projNext (Db : ℝ) (φ : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  min Db (φ t fun i => x i)

/-- **Proposition 11.10(1), volume alone.** An execution is a sequence of (volume, kind) pairs, the kind (work or
filler) recorded nowhere. Two executions with the same volumes in rounds `0, …, t` have the same projection for
round `t + 1`, whatever their kinds. -/
theorem proj_filler_eq (Db : ℝ) (φ : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (ex ex' : ℕ → ℝ × Bool) (t : ℕ)
    (h : ∀ s ≤ t, (ex s).1 = (ex' s).1) :
    projNext Db φ (fun s => (ex s).1) t = projNext Db φ (fun s => (ex' s).1) t := by
  sorry

/-- **Proposition 11.10(1), executing all is dominant.** If each `φ_t` is nondecreasing in every volume, then against
given served exposures `e`, an execution `x ≤ e` has a projection at most that of executing all of `e`, in every
round. -/
theorem proj_full_exec_max (Db : ℝ) (φ : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ)
    (hφ : ∀ t (v v' : Fin (t + 1) → ℝ), (∀ i, v i ≤ v' i) → φ t v ≤ φ t v') (x e : ℕ → ℝ)
    (hx : ∀ s, x s ≤ e s) (t : ℕ) : projNext Db φ x t ≤ projNext Db φ e t := by
  sorry

/-- **Proposition 11.10(2), absorption at `0`.** Let `φ_t` be `0` whenever the last `w ≥ 1` volumes it reads (rounds
`s ≤ t` with `t < s + w`) are all `0`; let round `s + 1` serve `0 ≤ e_{s+1} ≤ min(D̄, φ_s(x_0, …, x_s))`, every round
serve `e ≥ 0`, and the party execute `0 ≤ x ≤ e`. If it is refused (`e = 0`) in the `w` consecutive rounds from `t₀`,
then from `t₀` on it is served and executes nothing, and from `t₀ + w` on its projection is `min(D̄, 0)`, which is `0`
for `D̄ ≥ 0`. -/
theorem proj_absorbing (Db : ℝ) (φ : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (w t0 : ℕ) (hw : 0 < w)
    (hzero : ∀ t (v : Fin (t + 1) → ℝ), (∀ i : Fin (t + 1), t < i.val + w → v i = 0) → φ t v = 0)
    (x e : ℕ → ℝ) (he0 : ∀ s, 0 ≤ e s) (hx0 : ∀ s, 0 ≤ x s) (hxe : ∀ s, x s ≤ e s)
    (hserve : ∀ s, e (s + 1) ≤ projNext Db φ x s) (hrefused : ∀ s, t0 ≤ s → s < t0 + w → e s = 0) :
    (∀ s, t0 ≤ s → e s = 0 ∧ x s = 0) ∧ ∀ s, t0 + w ≤ s + 1 → projNext Db φ x s = min Db 0 := by
  sorry

/-- **Proposition 11.10(2), what the projection omits.** If party `p` is projected at `0` and served `0`, the hazard
`H_λ` computed at the projections falls short of the hazard at its demand `d ≥ 0` by at least its own term
`λ_p u°_p d`; and the hazard at its demand is at least `γλ_p d + λ_p u°_p d` (`0 < m ≤ n`, nonnegative inputs,
`0 ≤ e ≤ D̂`). -/
theorem refused_omits (m : ℕ) (g ib d : ℝ) (lam u uo Dh e : ι → ℝ) (p : ι) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ q, 0 ≤ lam q) (hu : ∀ q, 0 ≤ u q)
    (huo : ∀ q, 0 ≤ uo q) (he0 : ∀ q, 0 ≤ e q) (heD : ∀ q, e q ≤ Dh q) (hDp : Dh p = 0) (hep : e p = 0)
    (hd : 0 ≤ d) :
    riskHazard m g ib lam u uo Dh e + lam p * uo p * d ≤ riskHazard m g ib lam u uo (Function.update Dh p d) e ∧
    g * lam p * d + lam p * uo p * d ≤ riskHazard m g ib lam u uo (Function.update Dh p d) e := by
  sorry

/-- **Proposition 11.10(3).** For projections `0 ≤ D̂ ≤ D̄`, with `γ, ῑ ≥ 0`, nonnegative shares and own hazards, and
`m ≤ n`: `H*(D̂) ≤ H*(D̄) ≤ H*(D̂) + Σ_p (D̄_p − D̂_p) λ_p (γ + u°_p)`. This is
`Veil.Guarantee2.least_hazard_projection_rise` with every party's projection raised. -/
theorem least_projection_bound (m : ℕ) (g ib : ℝ) (lam u uo Dh Db : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (hDh : ∀ p, 0 ≤ Dh p) (hle : ∀ p, Dh p ≤ Db p) :
    Guarantee2.leastHazard m g ib lam u uo Dh ≤ Guarantee2.leastHazard m g ib lam u uo Db ∧
    Guarantee2.leastHazard m g ib lam u uo Db ≤
      Guarantee2.leastHazard m g ib lam u uo Dh + ∑ p, (Db p - Dh p) * lam p * (g + uo p) := by
  sorry

/-! ### The two-party round before Proposition 11.9, with `q`'s projected demand -/

/-- The shares of the two-party round: `r` (party `0`) `1/2`, `q` (party `1`) `1`. -/
def tpLam : Fin 2 → ℝ := ![1 / 2, 1]

/-- The own hazards of the two-party round: `r` `1/20`, `q` none. -/
def tpU : Fin 2 → ℝ := ![1 / 20, 0]

/-- (helper) The hazard of the two-party round (`m = 1`, `γ = 1`, `ῑ = 1/5`, `u° = 0`) at demands `(D_r, D_q)`. -/
theorem tp_H (Dr Dq : ℝ) (e : Fin 2 → ℝ) :
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![Dr, Dq] e =
      max (1 / 5 * e 0 + 1 / 2 * (Dr - e 0)) (1 / 5 * e 1 + (Dq - e 1)) + e 0 / 20 := by
  sorry

/-- (helper) A least plan at `(1, D_q)` has `max(1/2 − 3e_r/10, D_q/5) + e_r/20` at most the hazard of any plan. -/
theorem tp_lower (Dq : ℝ) (e : Fin 2 → ℝ) (he : ∀ p, 0 ≤ e p ∧ e p ≤ ![1, Dq] p) :
    max (1 / 2 - 3 / 10 * e 0) (Dq / 5) + e 0 / 20 ≤
      riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e := by
  sorry

/-- **The worked round of Proposition 11.10.** In the two-party round before Proposition 11.9 (`m = 1`, `γ = 1`,
`ῑ = 1/5`; `r`: demand `1`, share `1/2`, own hazard `1/20`; `q`: share `1`, no own hazard), with `q`'s projected
demand `D_q`: every least plan serves `r` in full when `0 ≤ D_q ≤ 1`, serves it `1/3` at `D_q = 2`, and refuses it
when `D_q ≥ 5/2`; the least hazards there are `1/4`, `5/12` and `D_q/5` (so `1/2` at `5/2`). -/
theorem worked_two_party :
    (∀ Dq : ℝ, 0 ≤ Dq → Dq ≤ 1 → Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] = 1 / 4 ∧
      ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e → e 0 = 1) ∧
    (Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 2] = 5 / 12 ∧
      ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 2] e → e 0 = 1 / 3) ∧
    (∀ Dq : ℝ, 5 / 2 ≤ Dq → Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] = Dq / 5 ∧
      ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e → e 0 = 0) := by
  sorry

/-- **The worked round of Proposition 11.10, after `r` is refused.** With both projections at `0` the plan reports a
least hazard of `0`; `r`'s refused demand of `1` then runs outside with a worst case of `1/2`, against `1/4` if `r`
were served; and under the entitlements `(1, 5/2)` the least hazard is `1/2`, with `r` refused by every least plan. -/
theorem worked_two_party_absorbed :
    Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![0, 0] = 0 ∧
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 0] ![0, 0] = 1 / 2 ∧
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 0] ![1, 0] = 1 / 4 ∧
    Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 5 / 2] = 1 / 2 ∧
    ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 5 / 2] e → e 0 = 0 := by
  sorry

end Volume

/-! ## D. Proposition 12.18, weights read as data (an instance of Theorem 4.1) -/

section Data

variable {O : Type}

/-- **Proposition 12.18(1), no public gate.** If the prohibited route `P` shows, at each of its veto-capable visits,
an observation that some required route shows at a veto-capable visit, every public gate that passes every required
route passes `P` (`Veil.mimic_passes`). -/
theorem data_route_passes (good : Finset (List (Visit O))) (P : List (Visit O))
    (hmimic : ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs)
    (g : O → Bool) (hg : ∀ r ∈ good, passes g r = true) : passes g P = true := by
  sorry

/-- **Proposition 12.18(1), no randomized gate.** Under the same premise, a randomized public gate (gates `gs i` with
weights `μ i ≥ 0`) each of whose gates of positive weight passes every required route passes `P` with chance equal to
its total weight. -/
theorem data_route_randomized {κ : Type} [Fintype κ] (good : Finset (List (Visit O))) (P : List (Visit O))
    (hmimic : ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs)
    (μ : κ → ℝ) (gs : κ → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i)
    (hserve : ∀ i, 0 < μ i → ∀ r ∈ good, passes (gs i) r = true) :
    passProb μ gs P = ∑ i, μ i := by
  sorry

/-- **Proposition 12.18(1), equal charges.** Under the same premise, every charge `χ` read from the observations debits
each veto-capable visit of `P` as it debits a required route's veto-capable visit that shows the same. -/
theorem data_route_charge (good : Finset (List (Visit O))) (P : List (Visit O))
    (hmimic : ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) (χ : O → ℝ) :
    ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ χ v'.obs = χ v.obs := by
  sorry

/-- **Proposition 12.18(2).** Some public gate passes every required route and stops the prohibited route `P` exactly
when `P` shows, at a veto-capable visit, an observation that no required route shows at a veto-capable visit
(`Veil.gate_iff` with the one prohibited route). -/
theorem data_route_iff (good : Finset (List (Visit O))) (P : List (Visit O)) :
    (∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ passes g P = false) ↔
      ∃ v ∈ P, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs := by
  sorry

/-- **Proposition 12.18(2), the minimal gate does it.** When `P` shows such an observation, the minimal gate passes
every required route and stops `P`. -/
theorem data_route_minimal [DecidableEq O] (good : Finset (List (Visit O))) (P : List (Visit O))
    (h : ∃ v ∈ P, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) :
    (∀ r ∈ good, passes (minimalGate good) r = true) ∧ passes (minimalGate good) P = false := by
  sorry

/-- **Proposition 12.18(3)(i), attested origin and size.** Let `f` read from an observation the attested origin and
size of the operands. If `P` shows at a veto-capable visit a value `t₀` of `f` that no required route shows at a
veto-capable visit, the minimal gate passes every required route and stops `P`. If instead some required route takes
operands of that origin and size wherever `P` does (an interpreter, or a service that takes such operands), so that it
shows each of `P`'s veto-capable observations, no public gate stops `P` (part 1). -/
theorem attested_separates {τ : Type} [DecidableEq O] (good : Finset (List (Visit O))) (P : List (Visit O))
    (f : O → τ) (t0 : τ) (hP : ∃ v ∈ P, v.veto = true ∧ f v.obs = t0)
    (hgood : ∀ r ∈ good, ∀ v ∈ r, v.veto = true → f v.obs ≠ t0) :
    (∀ r ∈ good, passes (minimalGate good) r = true) ∧ passes (minimalGate good) P = false := by
  sorry

/-! ### The finite model of Proposition 12.18's worked paragraph -/

/-- What a chip's veto-capable visit shows in the model: a kind (`0` a load through the checked path, `1` a matrix
product), the product's shapes `rows × inner` times `inner × cols`, its metered operations, and the attested origin of
the first operand (`0` not observed, `1` named weights, `2` a request operand) and its size class (`0` not observed,
`1` small, `2` weight-sized). -/
structure KObs where
  kind : ℕ
  rows : ℕ
  inner : ℕ
  cols : ℕ
  ops : ℕ
  origin : ℕ
  size : ℕ
  deriving DecidableEq

/-- The product of `4096 × 4096` weights with a request's activations, as observed with origin `o` and size `s`. -/
def gemmW (o s : ℕ) : Visit KObs := ⟨⟨1, 4096, 4096, 1, 2 * 4096 * 4096 * 1, o, s⟩, true⟩

/-- An attention product of two request operands (`4096 × 256` times `256 × 1`), with origin `o` and size `s`. -/
def attn (o s : ℕ) : Visit KObs := ⟨⟨1, 4096, 256, 1, 2 * 4096 * 256 * 1, o, s⟩, true⟩

/-- The load of named weights through the checked path. -/
def loadW : Visit KObs := ⟨⟨0, 0, 0, 0, 0, 1, 2⟩, true⟩

/-- **The worked model of Proposition 12.18.** The product shows `33,554,432` operations. With observations of
program, shapes and operations only (origin and size `0`), the required routes (load and product on named weights; an
attention product) and the prohibited route (the product on weights sent as a request operand) cannot be separated by
any public gate. With the attested origin and size they are, by the minimal gate; unless a required route (a service
that multiplies weight-sized matrices its users upload) takes weight-sized request operands, when again no gate
separates them. -/
theorem worked_weights_as_data :
    2 * 4096 * 4096 * 1 = 33554432 ∧
    (¬ ∃ g : KObs → Bool, (∀ r ∈ ({[loadW, gemmW 0 0], [attn 0 0]} : Finset (List (Visit KObs))), passes g r = true) ∧
      passes g [gemmW 0 0] = false) ∧
    ((∀ r ∈ ({[loadW, gemmW 1 2], [attn 2 1]} : Finset (List (Visit KObs))),
        passes (minimalGate {[loadW, gemmW 1 2], [attn 2 1]}) r = true) ∧
      passes (minimalGate {[loadW, gemmW 1 2], [attn 2 1]}) [gemmW 2 2] = false) ∧
    (¬ ∃ g : KObs → Bool, (∀ r ∈ ({[loadW, gemmW 1 2], [attn 2 1], [gemmW 2 2]} : Finset (List (Visit KObs))),
      passes g r = true) ∧ passes g [gemmW 2 2] = false) := by
  sorry

end Data

/-! ## E. Proposition S2.3, exposure in several resources -/

section Resources

variable {ι R Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype Ω]

/-- **Proposition S2.3(1), the worst case over the adversary's parties.** With nonnegative exposures `e p r` over the
resources and potencies `γ r ≥ 0`, and `m ≤ n`, the largest over sets of at most `m` parties of
`Σ_{p ∈ A} Σ_r γ_r e_{p,r}` is `Top_m` of the potency-weighted sums. -/
theorem vector_worst_case (m : ℕ) (γ : R → ℝ) (e : ι → R → ℝ) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r)
    (hm : m ≤ Fintype.card ι) :
    IsGreatest {x | ∃ A : Finset ι, A.card ≤ m ∧ x = ∑ p ∈ A, ∑ r, γ r * e p r}
      (topSum m fun p => ∑ r, γ r * e p r) := by
  sorry

/-- **Proposition S2.3(1), the chance bound.** Let the adversary hold a set `A` of at most `m ≤ n` parties, pooling
`z_r = Σ_{p ∈ A} e_{p,r}`, and let the escaped part `z'` under a law `μ ≥ 0` have `0 ≤ z' ≤ z` and mean at most
`ῑ·z_r` in each resource, `ῑ ≥ 0`. If a severe harm follows with chance `P(z')`, and `P(z) ≤ Σ_r γ_r z_r` on the box
`B = Π_r [0, Top_m(e_{·,r})]` with `γ ≥ 0`, then every `z'` lies in `B` and the chance is at most
`ῑ·Top_m(Σ_r γ_r e_{·,r})`. -/
theorem vector_chance_bound (m : ℕ) (ib : ℝ) (γ : R → ℝ) (e : ι → R → ℝ) (A : Finset ι) (P : (R → ℝ) → ℝ)
    (μ : Ω → ℝ) (z' : Ω → R → ℝ) (hib : 0 ≤ ib) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r) (hm : m ≤ Fintype.card ι)
    (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hz0 : ∀ ω r, 0 ≤ z' ω r) (hz : ∀ ω r, z' ω r ≤ ∑ p ∈ A, e p r)
    (hE : ∀ r, ∑ ω, μ ω * z' ω r ≤ ib * ∑ p ∈ A, e p r)
    (hP : ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ topSum m (fun p => e p r)) → P z ≤ ∑ r, γ r * z r) :
    (∀ ω r, 0 ≤ z' ω r ∧ z' ω r ≤ topSum m (fun p => e p r)) ∧
    ∑ ω, μ ω * P (z' ω) ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
  sorry

/-- **Proposition S2.3(1), the upper comparison.** For `γ ≥ 0` and `m ≤ n`,
`Top_m(Σ_r γ_r e_{·,r}) ≤ Σ_r γ_r Top_m(e_{·,r})`. -/
theorem topSum_weighted_le (m : ℕ) (γ : R → ℝ) (e : ι → R → ℝ) (hγ : ∀ r, 0 ≤ γ r) (hm : m ≤ Fintype.card ι) :
    topSum m (fun p => ∑ r, γ r * e p r) ≤ ∑ r, γ r * topSum m (fun p => e p r) := by
  sorry

/-- **Proposition S2.3(1), the lower comparison.** For `γ ≥ 0` and `e ≥ 0`, each `γ_r Top_m(e_{·,r})` is at most
`Top_m(Σ_r γ_r e_{·,r})`, so `Σ_r γ_r Top_m(e_{·,r}) ≤ k·Top_m(Σ_r γ_r e_{·,r})` with `k` resources: the
weighted `Top_m` is at least `1/k` of the sum of the per-resource terms. -/
theorem topSum_weighted_ge (m : ℕ) (γ : R → ℝ) (e : ι → R → ℝ) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r) :
    (∀ r, γ r * topSum m (fun p => e p r) ≤ topSum m (fun p => ∑ r, γ r * e p r)) ∧
    ∑ r, γ r * topSum m (fun p => e p r) ≤ (Fintype.card R : ℝ) * topSum m (fun p => ∑ r, γ r * e p r) := by
  sorry

/-- **Proposition S2.3(1), the gap of `k`.** With `m = 1`, parties `(1, 0)` and `(0, 1)` and unit potencies, the
weighted `Top_1` is `1` and the sum of the per-resource terms is `2`. -/
theorem worked_vector_gap :
    topSum 1 (fun p : Fin 2 => ∑ r : Fin 2, (1 : ℝ) * ![![1, 0], ![0, 1]] p r) = 1 ∧
    ∑ r : Fin 2, (1 : ℝ) * topSum 1 (fun p : Fin 2 => (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) p r) = 2 := by
  sorry

/-- (helper) A function convex on `[0, b]` less a linear one is at most the larger of its values at the ends. -/
theorem convex_sub_linear_le (f : ℝ → ℝ) (b c t : ℝ) (hf : ConvexOn ℝ (Set.Icc 0 b) f) (ht0 : 0 ≤ t)
    (htb : t ≤ b) : f t - c * t ≤ max (f 0 - c * 0) (f b - c * b) := by
  sorry

/-- (helper) The potency-weighted sum after one coordinate is moved. -/
theorem sum_update [DecidableEq R] (γ z : R → ℝ) (a : R) (t : ℝ) :
    ∑ r, γ r * Function.update z a t r = ∑ r, γ r * z r + γ a * (t - z a) := by
  sorry

/-- **Proposition S2.3(2), the vertex test.** On the box `B = Π_r [0, Z̄_r]` (`Z̄ ≥ 0`), if `P` is convex in each
resource separately (on `[0, Z̄_r]`, the others fixed in `B`), then `P(z) ≤ Σ_r γ_r z_r` holds on `B` exactly when it
holds at the `2^k` vertices of `B`. -/
theorem vertex_test [DecidableEq R] (Zb γ : R → ℝ) (P : (R → ℝ) → ℝ) (hZb : ∀ r, 0 ≤ Zb r)
    (hconv : ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ Zb r) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (Zb a)) (fun t => P (Function.update z a t))) :
    (∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ Zb r) → P z ≤ ∑ r, γ r * z r) ↔
      ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = Zb r) → P v ≤ ∑ r, γ r * v r := by
  sorry

/-- **Proposition S2.3(2), convexity is needed.** On `[0, 2]²` with `γ = (1/2, 1/2)`, the threshold `P = 1` where
`x + y ≥ 1` and `0` elsewhere passes at the four vertices and fails at `(1/2, 1/2)`. -/
theorem vertex_test_needs_convexity :
    (∀ v : Fin 2 → ℝ, (∀ r, v r = 0 ∨ v r = 2) →
      (if 1 ≤ v 0 + v 1 then (1 : ℝ) else 0) ≤ ∑ r, 1 / 2 * v r) ∧
    ∑ r, 1 / 2 * (![1 / 2, 1 / 2] : Fin 2 → ℝ) r <
      (if 1 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 + (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 then (1 : ℝ) else 0) := by
  sorry

/-- **Proposition S2.3(3), resources needed together.** For `P(x, y) = κxy` (any real `κ`; the paper's `κ ≥ 0` is not
needed) on `[0, X̄] × [0, Ȳ]`
(`X̄, Ȳ ≥ 0`) and potencies `γ_x, γ_y ≥ 0`, the bound `κxy ≤ γ_x x + γ_y y` holds on the box exactly when
`κX̄Ȳ ≤ γ_x X̄ + γ_y Ȳ`. -/
theorem bilinear_coeff (κ X Y gx gy : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y → κ * x * y ≤ gx * x + gy * y) ↔ κ * X * Y ≤ gx * X + gy * Y := by
  sorry

/-- **Proposition S2.3(3), with `γ_y = 0`.** For `X̄ > 0`, `Ȳ ≥ 0` and `γ_x ≥ 0`, the bound holds on the box exactly
when `γ_x ≥ κȲ`: one resource's potency is set by the other's pooled cap. -/
theorem bilinear_one_coeff (κ X Y gx : ℝ) (hX : 0 < X) (hY : 0 ≤ Y) (hgx : 0 ≤ gx) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y → κ * x * y ≤ gx * x + 0 * y) ↔ κ * Y ≤ gx := by
  sorry

/-- **Proposition S2.3(4), the split.** For `j ≤ m`, `j(m − j) ≤ ⌊m²/4⌋`, with equality at `j = ⌊m/2⌋`. -/
theorem split_product (m : ℕ) : IsGreatest {k | ∃ j ≤ m, k = j * (m - j)} (m ^ 2 / 4) := by
  sorry

/-- **Proposition S2.3(4), a bundle cap does not bound the pool.** If each of `m` parties may hold only one of two
resources, at caps `θ_x, θ_y ≥ 0`, and `j ≤ m` of them hold the first, the pool `x ≤ jθ_x`, `y ≤ (m − j)θ_y` has
`xy ≤ ⌊m²/4⌋θ_xθ_y`; without the bundle cap the pool reaches `mθ_x·mθ_y = m²θ_xθ_y`. The share `⌊m²/4⌋/m²` is `0`
at `m = 1`, `2/9` at `m = 3`, `1/4` at every even `m ≥ 2`, and at least `2/9` for every `m ≥ 2`. -/
theorem bundle_cap_pool (m j : ℕ) (hj : j ≤ m) (θx θy x y : ℝ) (hθx : 0 ≤ θx) (hθy : 0 ≤ θy)
    (hy : 0 ≤ y) (hxj : x ≤ j * θx) (hyj : y ≤ (m - j : ℕ) * θy) :
    x * y ≤ ((m ^ 2 / 4 : ℕ) : ℝ) * θx * θy ∧ (m * θx) * (m * θy) = ((m ^ 2 : ℕ) : ℝ) * θx * θy ∧
    1 ^ 2 / 4 = 0 ∧ 3 ^ 2 / 4 = 2 ∧ (∀ k, 1 ≤ k → (2 * k) ^ 2 / 4 * 4 = (2 * k) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → 2 * n ^ 2 ≤ 9 * (n ^ 2 / 4)) := by
  sorry

/-- **Section S2, common caps per resource.** With a common cap `θ_r` in each resource and demand not binding, the
weighted term of (1) is `m·Σ_r γ_r θ_r` (`m ≤ n`). -/
theorem common_caps_term (m : ℕ) (γ θ : R → ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m (fun _ : ι => ∑ r, γ r * θ r) = m * ∑ r, γ r * θ r := by
  sorry

end Resources

/-! ## F. The worked sealed round and the safeguards I9 and I11 of the catalog's Section 3.5 -/

section Rows

variable {ι Ω R : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype R]

/-- **Section 10's worked round, sealed (Proposition 10.12(a)).** With `n = 100` parties of unit demand, `m = 6`,
`c = γῑ` for `γ = 1/1000` and Section 10's `ῑ`, and own hazards summing to `U = 109/10⁶` (`90` records at `10⁻⁷`,
`10` at `10⁻⁵`), the common cap at `a_t = ξ = 9/100,000` is `θ* = a/(cm + U)` (`0.290`, `worked_pooled`); at
`ξ = 0` the same round, sealed, serves nothing. -/
theorem worked_sealed_round (u : ι → ℝ) (hn : Fintype.card ι = 100) (hu : ∀ p, 0 ≤ u p) (hU : ∑ p, u p = wU) :
    IsCommonCap 6 (1 / 1000 * wIota) (9 / 100000) wTheta u (fun _ => 1) ∧
    ∀ e ∈ slackSet 6 (1 / 1000) wIota (fun _ => 0) u (fun _ => 0) (fun _ => 1) 0, ∀ p, e p = 0 := by
  sorry

/-- **Safeguard I9.** A potency certified at the largest exposure the adversary can pool, `γ ≥ γ*(Z̄)` with
`Z̄ ≥ Top_m(e) + R`, keeps the deliberate term of (H): the chance of a severe harm is at most `γ·ῑ·Z` (premises of
`pooled_potency_bound`, `ῑ ≥ 0`). -/
theorem safeguard_I9_pooled_scale (P : ℝ → ℝ) (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R ib Zb γ : ℝ) (μ Z' : Ω → ℝ)
    (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m) (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hZb : topSum m e + R ≤ Zb) (hib : 0 ≤ ib) (hγ : gammaStar P Zb ≤ γ)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z) (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb))
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω) (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p + r)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * (∑ p ∈ A, e p + r)) :
    ∑ ω, μ ω * P (Z' ω) ≤ γ * ib * (∑ p ∈ A, e p + r) := by
  sorry

/-- (bridge) The name of `safeguard_I9_pooled_scale` through release 48 (safeguard I9, row 287 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_381_pooled_scale (P : ℝ → ℝ) (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R ib Zb γ : ℝ) (μ Z' : Ω → ℝ)
    (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m) (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hZb : topSum m e + R ≤ Zb) (hib : 0 ≤ ib) (hγ : gammaStar P Zb ≤ γ)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z) (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb))
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω) (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p + r)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * (∑ p ∈ A, e p + r)) :
    ∑ ω, μ ω * P (Z' ω) ≤ γ * ib * (∑ p ∈ A, e p + r) := by
  sorry

/-- **Safeguard I11.** Exposure metered per resource, the deliberate term taken as `ῑ·Top_m` of the potency-weighted
sum, and the potencies tested at the vertices of the pooled box `Π_r [0, Top_m(e_{·,r})]` for a `P` convex in each
resource: the chance of a severe harm is at most `ῑ·Top_m(Σ_r γ_r e_{·,r})` (premises of `vector_chance_bound` and
`vertex_test`). -/
theorem safeguard_I11_vector [DecidableEq R] (m : ℕ) (ib : ℝ) (γ : R → ℝ) (e : ι → R → ℝ) (A : Finset ι)
    (P : (R → ℝ) → ℝ) (μ : Ω → ℝ) (z' : Ω → R → ℝ) (hib : 0 ≤ ib) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r)
    (hm : m ≤ Fintype.card ι) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hz0 : ∀ ω r, 0 ≤ z' ω r)
    (hz : ∀ ω r, z' ω r ≤ ∑ p ∈ A, e p r) (hE : ∀ r, ∑ ω, μ ω * z' ω r ≤ ib * ∑ p ∈ A, e p r)
    (hconv : ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ topSum m (fun p => e p r)) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (topSum m (fun p => e p a))) (fun t => P (Function.update z a t)))
    (hvert : ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = topSum m (fun p => e p r)) → P v ≤ ∑ r, γ r * v r) :
    ∑ ω, μ ω * P (z' ω) ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
  sorry

/-- (bridge) The name of `safeguard_I11_vector` through release 48 (safeguard I11, row 290 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_384_vector [DecidableEq R] (m : ℕ) (ib : ℝ) (γ : R → ℝ) (e : ι → R → ℝ) (A : Finset ι)
    (P : (R → ℝ) → ℝ) (μ : Ω → ℝ) (z' : Ω → R → ℝ) (hib : 0 ≤ ib) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r)
    (hm : m ≤ Fintype.card ι) (hA : A.card ≤ m) (hμ0 : ∀ ω, 0 ≤ μ ω) (hz0 : ∀ ω r, 0 ≤ z' ω r)
    (hz : ∀ ω r, z' ω r ≤ ∑ p ∈ A, e p r) (hE : ∀ r, ∑ ω, μ ω * z' ω r ≤ ib * ∑ p ∈ A, e p r)
    (hconv : ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ topSum m (fun p => e p r)) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (topSum m (fun p => e p a))) (fun t => P (Function.update z a t)))
    (hvert : ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = topSum m (fun p => e p r)) → P v ≤ ∑ r, γ r * v r) :
    ∑ ω, μ ω * P (z' ω) ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
  sorry

end Rows

end

end Veil.Review5
