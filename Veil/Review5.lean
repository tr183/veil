/-
veil: the propositions of the fifth review (Sections 10, 11 and 12, supplement Section S2). PROOFS, 5 December 2026.
The statements are those of statements/Review5_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Proposition 10.12 (the slack once the outside is sealed), on `Veil.riskHazard` and `Veil.Guarantee2.leastHazard`,
with `Veil.Program.cap_leximin` (Proposition 10.1) for the leximin part. Proposition 11.3 (potency at the pooled
scale): the chance of a severe harm given the history is a finite law `μ` on outcomes `Ω` with escaped exposure
`Z' ω`. Proposition 11.10 (projections read from volume): one party's volumes `x t`, projections
`min D̄ (φ t (x 0, …, x t))`. Proposition 12.18 (weights read as data), on `Veil.gate_iff` (Theorem 4.1). Proposition
S2.3 (exposure in several resources). The worked numbers of each are certified exactly or by brackets.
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
  obtain ⟨B, hAB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA (by simpa using hm)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p).trans (le_topSum m e B hB)

/-- (helper) For nonnegative exposures and `0 < m ≤ n`, each party's exposure is at most `Top_m`. -/
theorem single_le_topSum (m : ℕ) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (p : ι) : e p ≤ topSum m e := by
  have h := sum_le_topSum_of_card_le m e {p} he (by rw [Finset.card_singleton]; exact hm0) hm
  simpa using h

/-- (helper) `Top_m` of a constant plus a vector, for `m ≤ n`. -/
theorem topSum_add_const' (m : ℕ) (hm : m ≤ Fintype.card ι) (c : ℝ) (v : ι → ℝ) :
    topSum m (fun p => c + v p) = m * c + topSum m v := by
  apply le_antisymm
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => c + v p) hm
    rw [← hAe, Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith [le_topSum m v A hA]
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m v hm
    have h := le_topSum m (fun p => c + v p) A hA
    rw [Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul] at h
    linarith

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
  unfold Guarantee2.leastHazard
  apply IsLeast.csInf_eq
  have h0 : hazard m c u' (fun _ => (0 : ℝ)) = 0 := by unfold hazard; rw [topSum_zero]; simp
  refine ⟨⟨fun _ => 0, ?_, ?_⟩, ?_⟩
  · rw [← Rule.box_eq_Icc]; exact fun p => ⟨le_rfl, hD p⟩
  · dsimp only
    rw [hH _ (fun p => ⟨le_rfl, hD p⟩), h0, add_zero]
  · rintro _ ⟨e, he, rfl⟩
    rw [← Rule.box_eq_Icc] at he
    dsimp only
    rw [hH e he]
    linarith [hazard_nonneg m c u' e hc hu' (fun p => (he p).1)]

/-- (helper) If `H_λ` is a constant plus a round hazard on the box, a plan is within the slack `ξ` exactly when its
round hazard is within the allotment `ξ`. -/
theorem affine_slack_iff (m : ℕ) (g ib c K ξ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 ≤ c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (e : ι → ℝ) :
    e ∈ slackSet m g ib lam u uo D ξ ↔ (∀ p, 0 ≤ e p ∧ e p ≤ D p) ∧ hazard m c u' e ≤ ξ := by
  have hK := affine_least m g ib c K lam u uo D u' hc hu' hD hH
  constructor
  · rintro ⟨hb, hle⟩
    rw [hH e hb, hK] at hle
    exact ⟨hb, by linarith⟩
  · rintro ⟨hb, hle⟩
    refine ⟨hb, ?_⟩
    rw [hH e hb, hK]
    linarith

/-- (helper) Under the same premise, the common cap at the allotment `ξ` is within the slack, and every other plan
within the slack is leximin-worse (Proposition 10.1 at `a_t = ξ`). -/
theorem affine_leximin (m : ℕ) (g ib c K ξ θ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (hθ : IsCommonCap m c ξ θ u' D) :
    (fun p => min (D p) θ) ∈ slackSet m g ib lam u uo D ξ ∧
      ∀ e ∈ slackSet m g ib lam u uo D ξ, e ≠ (fun p => min (D p) θ) →
        List.Lex (· < ·) (Program.sortedValues e) (Program.sortedValues (fun p => min (D p) θ)) := by
  obtain ⟨hθ0, hθa, htight⟩ := hθ
  refine ⟨(affine_slack_iff m g ib c K ξ lam u uo D u' hc.le hu' hD hH _).2
    ⟨fun p => ⟨le_min (hD p) hθ0, min_le_left _ _⟩, hθa⟩, fun e he hne => ?_⟩
  obtain ⟨hb, hle⟩ := (affine_slack_iff m g ib c K ξ lam u uo D u' hc.le hu' hD hH e).1 he
  exact Program.cap_leximin m c ξ θ u' D e hc hu' hm0 hm htight (fun p => (hb p).1) (fun p => (hb p).2) hle hne

/-- (helper) Under the same premise, the largest least entry within the slack is `min(θ, min_p D_p)`. -/
theorem affine_frontier [Nonempty ι] (m : ℕ) (g ib c K ξ θ : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c)
    (hu' : ∀ p, 0 ≤ u' p) (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (hθ : IsCommonCap m c ξ θ u' D) :
    IsGreatest ((fun e => Finset.univ.inf' Finset.univ_nonempty e) '' slackSet m g ib lam u uo D ξ)
      (min θ (Finset.univ.inf' Finset.univ_nonempty D)) := by
  have hin := (affine_leximin m g ib c K ξ θ lam u uo D u' hc hu' hD hm0 hm hH hθ).1
  obtain ⟨hθ0, hθa, htight⟩ := hθ
  refine ⟨⟨_, hin, ?_⟩, ?_⟩
  · dsimp only
    apply le_antisymm
    · obtain ⟨p0, -, hp0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) D
      refine le_min ?_ ?_
      · exact (Finset.inf'_le _ (Finset.mem_univ p0)).trans (min_le_right _ _)
      · rw [hp0]; exact (Finset.inf'_le _ (Finset.mem_univ p0)).trans (min_le_left _ _)
    · exact Finset.le_inf' _ _ fun p _ =>
        le_min ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ p))) (min_le_left _ _)
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨hb, hle⟩ := (affine_slack_iff m g ib c K ξ lam u uo D u' hc.le hu' hD hH e).1 he
    have hD' : Finset.univ.inf' Finset.univ_nonempty e ≤ Finset.univ.inf' Finset.univ_nonempty D :=
      Finset.le_inf' _ _ fun p _ => (Finset.inf'_le _ (Finset.mem_univ p)).trans (hb p).2
    refine le_min ?_ hD'
    by_cases hall : ∀ q, D q ≤ θ
    · obtain ⟨q⟩ := (inferInstance : Nonempty ι)
      exact hD'.trans ((Finset.inf'_le _ (Finset.mem_univ q)).trans (hall q))
    · push Not at hall
      have heq : hazard m c u' (fun p => min (D p) θ) = ξ := by
        rcases htight with h | h
        · obtain ⟨q, hq⟩ := hall; exact absurd (h q) (not_le.mpr hq)
        · exact h
      exact floor_le_cap m c ξ θ _ u' D e hc hu' hm0 hm hall heq
        (fun p => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ p))) hle

/-- (helper) Under the same premise with `c > 0` and `0 < m ≤ n`, the only plan within the slack `0` is to serve
nothing. -/
theorem affine_zero (m : ℕ) (g ib c K : ℝ) (lam u uo D u' : ι → ℝ) (hc : 0 < c) (hu' : ∀ p, 0 ≤ u' p)
    (hD : ∀ p, 0 ≤ D p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = K + hazard m c u' e)
    (e : ι → ℝ) (he : e ∈ slackSet m g ib lam u uo D 0) : ∀ p, e p = 0 := by
  obtain ⟨hb, hle⟩ := (affine_slack_iff m g ib c K 0 lam u uo D u' hc.le hu' hD hH e).1 he
  intro p
  have h1 := single_le_topSum m e (fun q => (hb q).1) hm0 hm p
  have h2 : 0 ≤ ∑ q, u' q * e q := Finset.sum_nonneg fun q _ => mul_nonneg (hu' q) (hb q).1
  have h3 : c * e p ≤ c * topSum m e := mul_le_mul_of_nonneg_left h1 hc.le
  unfold hazard at hle
  have h4 : c * e p ≤ 0 := by linarith
  have h5 : e p ≤ 0 := by
    by_contra h
    push Not at h
    linarith [mul_pos hc h]
  exact le_antisymm h5 (hb p).1

/-- **Proposition 10.12(a), the hazard once sealed.** If refused work runs nowhere (`λ_p = 0` for every `p`), the
worst-case total hazard is the ledger's charge: `H_λ(e) = C(e) = γῑ·Top_m(e) + Σ_p u p·e p`, for `γῑ ≥ 0`. -/
theorem hazard_sealed (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) (hc : 0 ≤ g * ib) (hlam : ∀ p, lam p = 0) :
    riskHazard m g ib lam u uo D e = hazard m (g * ib) u e := by
  unfold riskHazard hazard
  have h1 : (fun p => g * (ib * e p + lam p * (D p - e p))) = fun p => (g * ib) * e p := by
    funext p; rw [hlam p]; ring
  have h2 : ∑ p, (u p * e p + lam p * uo p * (D p - e p)) = ∑ p, u p * e p :=
    Finset.sum_congr rfl fun p _ => by rw [hlam p]; ring
  rw [h1, h2, topSum_smul m e _ hc]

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
  have hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e = 0 + hazard m (g * ib) u e :=
    fun e _ => by rw [zero_add]; exact hazard_sealed m g ib lam u uo D e hc.le hlam
  exact ⟨affine_least m g ib _ 0 lam u uo D u hc.le hu hD hH,
    fun e => affine_slack_iff m g ib _ 0 ξ lam u uo D u hc.le hu hD hH e,
    (affine_leximin m g ib _ 0 ξ θ lam u uo D u hc hu hD hm0 hm hH hθ).1,
    (affine_leximin m g ib _ 0 ξ θ lam u uo D u hc hu hD hm0 hm hH hθ).2,
    affine_frontier m g ib _ 0 ξ θ lam u uo D u hc hu hD hm0 hm hH hθ,
    affine_zero m g ib _ 0 lam u uo D u hc hu hD hm0 hm hH⟩

/-- **Proposition 10.12(a), the cap exists.** Under the premises of `slack_sealed`, for every slack `ξ ≥ 0` the
common cap at the allotment `a_t = ξ` exists (Proposition 10.1). -/
theorem sealed_cap_exists (m : ℕ) (c ξ : ℝ) (u D : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hξ : 0 ≤ ξ) : ∃ θ, IsCommonCap m c ξ θ u D := by
  obtain ⟨θ, h0, h1, h2, -⟩ := Program.cap_exists m c ξ u D hc hu hm0 hm hD hξ
  exact ⟨θ, h0, h1, h2⟩

/-- **Proposition 10.12(b), the hazard with equal demands and a common share.** If every demand is `d` and every
share is `λ`, then for every plan `H_λ(e) = H_λ(0) + c'·Top_m(e) + Σ_p (u p − λ·u°_p)·e p` with `c' = γ(ῑ − λ) ≥ 0`
(`m ≤ n`). -/
theorem hazard_equal_demand (m : ℕ) (g ib l d : ℝ) (lam u uo D e : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hc : 0 ≤ g * (ib - l)) (hDd : ∀ p, D p = d) (hlam : ∀ p, lam p = l) :
    riskHazard m g ib lam u uo D e =
      riskHazard m g ib lam u uo D (fun _ => 0) + hazard m (g * (ib - l)) (fun p => u p - l * uo p) e := by
  have key : ∀ x : ι → ℝ, riskHazard m g ib lam u uo D x =
      (m * (g * l * d) + (g * (ib - l)) * topSum m x) +
        (∑ p, (u p - l * uo p) * x p + ∑ p, l * uo p * d) := by
    intro x
    unfold riskHazard
    have h1 : (fun p => g * (ib * x p + lam p * (D p - x p))) = fun p => g * l * d + (g * (ib - l)) * x p := by
      funext p; rw [hlam p, hDd p]; ring
    have h2 : ∑ p, (u p * x p + lam p * uo p * (D p - x p)) = ∑ p, (u p - l * uo p) * x p + ∑ p, l * uo p * d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [hlam p, hDd p]; ring
    rw [h1, h2, topSum_add_const' m hm, topSum_smul m x _ hc]
  rw [key e, key (fun _ => 0), topSum_zero]
  unfold hazard
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  ring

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
  have hu' : ∀ p, 0 ≤ u p - l * uo p := fun p => sub_nonneg.mpr (hu p)
  have hD : ∀ p, 0 ≤ D p := fun p => by rw [hDd p]; exact hd
  have hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → riskHazard m g ib lam u uo D e =
      riskHazard m g ib lam u uo D (fun _ => 0) + hazard m (g * (ib - l)) (fun p => u p - l * uo p) e :=
    fun e _ => hazard_equal_demand m g ib l d lam u uo D e hm hc.le hDd hlam
  exact ⟨affine_least m g ib _ _ lam u uo D _ hc.le hu' hD hH,
    fun e => affine_slack_iff m g ib _ _ ξ lam u uo D _ hc.le hu' hD hH e,
    (affine_leximin m g ib _ _ ξ θ lam u uo D _ hc hu' hD hm0 hm hH hθ).1,
    (affine_leximin m g ib _ _ ξ θ lam u uo D _ hc hu' hD hm0 hm hH hθ).2,
    affine_frontier m g ib _ _ ξ θ lam u uo D _ hc hu' hD hm0 hm hH hθ,
    affine_zero m g ib _ _ lam u uo D _ hc hu' hD hm0 hm hH⟩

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
  rw [Rule.riskHazard_fin2]
  simp only [exLam, exU, exD, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 1 * (1 / 10 * e 0 + 1 / 2 * (1 - e 0)) = 1 / 2 - 2 / 5 * e 0 := by ring
  have h2 : 1 * (1 / 10 * e 1 + 0 * (1 - e 1)) = e 1 / 10 := by ring
  rw [h1, h2]
  ring

/-- **Proposition 10.12(c).** In the round of `exLam`, `exU`, `exD`, `H* = 1/10`, and for `0 < ξ < 1/10` the plan
`(1, 10ξ)` is within the slack and every other plan within it has a smaller least entry (so `(1, 10ξ)` is the unique
leximin-optimal plan, as two sorted entries compare by the smaller first), while no common cap `min(D, θ)` lies within
the slack. -/
theorem slack_open_not_cap (ξ : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1 / 10) :
    Guarantee2.leastHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD = 1 / 10 ∧
    ![1, 10 * ξ] ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ ∧
    (∀ e ∈ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ, e ≠ ![1, 10 * ξ] → min (e 0) (e 1) < 10 * ξ) ∧
    ∀ θ, (fun p => min (exD p) θ) ∉ slackSet 1 1 (1 / 10) exLam exU (fun _ => 0) exD ξ := by
  have hlow : ∀ e : Fin 2 → ℝ, e 0 ≤ 1 → 1 / 10 + e 1 / 10 ≤
      riskHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD e := by
    intro e he
    rw [ex_H]
    have := le_max_left (1 / 2 - 2 / 5 * e 0) (e 1 / 10)
    linarith
  have hleast : Guarantee2.leastHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD = 1 / 10 := by
    have hv : riskHazard 1 1 (1 / 10) exLam exU (fun _ => 0) exD ![1, 0] = 1 / 10 := by
      rw [ex_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hLP : Rule.LeastPlan 1 1 (1 / 10) exLam exU (fun _ => 0) exD ![1, 0] := by
      refine ⟨fun p => ?_, fun e' he' => ?_⟩
      · fin_cases p <;> simp [exD]
      · rw [hv]
        have h0' := (he' 0).2
        have h1' := (he' 1).1
        simp only [exD, Matrix.cons_val_zero] at h0'
        linarith [hlow e' h0']
    rw [Guarantee2.leastHazard_eq _ _ _ _ _ _ _ _ hLP, hv]
  have hbox : ∀ e : Fin 2 → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ exD p) ↔ (0 ≤ e 0 ∧ e 0 ≤ 1) ∧ (0 ≤ e 1 ∧ e 1 ≤ 1) := by
    intro e
    constructor
    · intro h; exact ⟨by simpa [exD] using h 0, by simpa [exD] using h 1⟩
    · rintro ⟨h0, h1⟩ p; fin_cases p <;> simpa [exD]
  refine ⟨hleast, ?_, ?_, ?_⟩
  · refine ⟨(hbox _).2 ⟨by simp, by simp; constructor <;> linarith⟩, ?_⟩
    rw [hleast, ex_H]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_left (by linarith)]
    linarith
  · rintro e ⟨hb, hle⟩ hne
    rw [hbox] at hb
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hb
    rw [hleast] at hle
    have hl := hlow e a1
    have he1 : e 1 ≤ 10 * ξ := by linarith
    by_contra hmin
    push Not at hmin
    have he1' : e 1 = 10 * ξ := le_antisymm he1 ((hmin.trans (min_le_right _ _)))
    have he0 : 10 * ξ ≤ e 0 := hmin.trans (min_le_left _ _)
    rw [ex_H, he1'] at hle
    have := le_max_left (1 / 2 - 2 / 5 * e 0) (10 * ξ / 10)
    have he0' : e 0 = 1 := by linarith
    apply hne
    funext p
    fin_cases p
    · simp [he0']
    · simp [he1']
  · intro θ ⟨hb, hle⟩
    rw [hleast, ex_H] at hle
    simp only [exD, Matrix.cons_val_zero, Matrix.cons_val_one] at hle hb
    have hb0 := (hb 0).1
    simp only [Matrix.cons_val_zero] at hb0
    have hm1 : min 1 θ ≤ 1 := min_le_left _ _
    have := le_max_left (1 / 2 - 2 / 5 * min 1 θ) (min 1 θ / 10)
    linarith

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
  calc ∑ ω, μ ω * P (Z' ω) ≤ ∑ ω, μ ω * (γ * Z' ω) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hγ _ (hZ0 ω) (hZ ω)) (hμ0 ω)
    _ = γ * ∑ ω, μ ω * Z' ω := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ γ * (ib * Z) := mul_le_mul_of_nonneg_left hE hγ0
    _ = γ * ib * Z := by ring

/-- (helper) With `P(0) = 0`, `P ≥ 0` on `[0, Z̄]` and the ratios bounded above, `γ*(Z̄) ≥ 0` and
`P(z) ≤ γ*(Z̄)·z` on `[0, Z̄]`. -/
theorem gammaStar_linear (P : ℝ → ℝ) (Zb : ℝ) (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z)
    (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb)) :
    0 ≤ gammaStar P Zb ∧ ∀ z, 0 ≤ z → z ≤ Zb → P z ≤ gammaStar P Zb * z := by
  have hle : ∀ z, 0 < z → z ≤ Zb → P z / z ≤ gammaStar P Zb := fun z hz hzb =>
    le_csSup hbdd ⟨z, ⟨hz, hzb⟩, rfl⟩
  refine ⟨?_, fun z hz hzb => ?_⟩
  · rcases lt_or_ge 0 Zb with h | h
    · exact (div_nonneg (hP Zb h.le le_rfl) h.le).trans (hle Zb h le_rfl)
    · have : Set.Ioc (0 : ℝ) Zb = ∅ := Set.Ioc_eq_empty (not_lt.mpr h)
      unfold gammaStar; rw [this, Set.image_empty, Real.sSup_empty]
  · rcases hz.lt_or_eq with h | h
    · have := hle z h hzb
      rwa [div_le_iff₀ h] at this
    · rw [← h, hP0, mul_zero]

/-- (helper) The adversary's pooled exposure, `Σ_{p ∈ A} e_p + r` with `|A| ≤ m` and `r ≤ R`, is at most
`Top_m(e) + R` for nonnegative exposures and `m ≤ n`. -/
theorem pooled_le (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R : ℝ) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m)
    (hm : m ≤ Fintype.card ι) (hr : r ≤ R) : ∑ p ∈ A, e p + r ≤ topSum m e + R := by
  linarith [sum_le_topSum_of_card_le m e A he hA hm]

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
  obtain ⟨hγ0, hγ⟩ := gammaStar_linear P Zb hP0 hP hbdd
  have hpool := pooled_le m e A r R he hA hm hr
  exact expect_le_of_linear P _ ib _ Zb μ Z' hγ0 hγ hμ0 hZ0 (fun ω => (hZ ω).trans (hpool.trans hZb)) hE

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
  have hγ' : γ * z0 < P z0 := by rwa [lt_div_iff₀ hz0] at hγ
  refine ⟨fun b => ?_, ?_, fun b => ?_, ?_, ?_, ?_⟩
  · cases b <;> simp [allOrNothing] <;> linarith
  · simp [allOrNothing]
  · cases b <;> simp [hz0.le]
  · simp [allOrNothing]
  · simp [allOrNothing, hP0]
  · nlinarith

/-- (helper) The chord from `0`: for `P` convex on a set holding `0` and `Z > 0`, with `P(0) = 0`, every
`0 ≤ z ≤ Z` has `P(z)·Z ≤ P(Z)·z`. -/
theorem convex_chord (P : ℝ → ℝ) (s : Set ℝ) (hc : ConvexOn ℝ s P) (h0 : (0 : ℝ) ∈ s) (z Z : ℝ) (hZs : Z ∈ s)
    (hP0 : P 0 = 0) (hz : 0 ≤ z) (hzZ : z ≤ Z) (hZ : 0 < Z) : P z * Z ≤ P Z * z := by
  have h : P ((z / Z) • Z + (1 - z / Z) • (0 : ℝ)) ≤ (z / Z) • P Z + (1 - z / Z) • P 0 :=
    hc.2 hZs h0 (div_nonneg hz hZ.le) (sub_nonneg.mpr ((div_le_one hZ).mpr hzZ)) (by ring)
  have e1 : (z / Z) • Z + (1 - z / Z) • (0 : ℝ) = z := by
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
  rw [e1, hP0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h
  calc P z * Z ≤ z / Z * P Z * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = P Z * z := by field_simp

/-- **Proposition 11.3(3), the convex case.** If `P` is convex on `[0, Z̄]`, `P(0) = 0` and `Z̄ > 0`, then
`γ*(Z̄) = P(Z̄)/Z̄`. -/
theorem gammaStar_convex (P : ℝ → ℝ) (Zb : ℝ) (hc : ConvexOn ℝ (Set.Icc 0 Zb) P) (hP0 : P 0 = 0) (hZ : 0 < Zb) :
    gammaStar P Zb = P Zb / Zb := by
  unfold gammaStar
  apply IsGreatest.csSup_eq
  refine ⟨⟨Zb, ⟨hZ, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
  dsimp only
  rw [div_le_div_iff₀ hz hZ]
  exact convex_chord P _ hc ⟨le_rfl, hZ.le⟩ z Zb ⟨hZ.le, le_rfl⟩ hP0 hz.le hzb hZ

/-- **Proposition 11.3(3), the threshold case.** If `P(z) = p ≥ 0` for `z ≥ z*` and `0` below, with `z* > 0` and
`Z̄ > 0`, then `γ*(Z̄) = p/z*` when `z* ≤ Z̄`, and `0` otherwise. -/
theorem gammaStar_threshold (p zs Zb : ℝ) (hp : 0 ≤ p) (hzs : 0 < zs) (hZ : 0 < Zb) :
    gammaStar (fun z => if zs ≤ z then p else 0) Zb = if zs ≤ Zb then p / zs else 0 := by
  unfold gammaStar
  apply IsGreatest.csSup_eq
  split_ifs with h
  · refine ⟨⟨zs, ⟨hzs, h⟩, by simp⟩, ?_⟩
    rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
    dsimp only
    split_ifs with h2
    · exact div_le_div_of_nonneg_left hp hzs h2
    · rw [zero_div]; exact div_nonneg hp hzs.le
  · push Not at h
    refine ⟨⟨Zb, ⟨hZ, le_rfl⟩, by simp [not_le.mpr h]⟩, ?_⟩
    rintro _ ⟨z, ⟨hz, hzb⟩, rfl⟩
    dsimp only
    have hn : ¬ zs ≤ z := not_le.mpr (lt_of_le_of_lt hzb h)
    simp [hn]

/-- (helper) A convex `P ≥ 0` on `[0, ∞)` with `P(0) = 0` is nondecreasing there. -/
theorem convex_mono (P : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → 0 ≤ P z) : MonotoneOn P (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  rcases hy'.lt_or_eq with hy0 | hy0
  · have h := convex_chord P _ hc (Set.mem_Ici.mpr le_rfl) x y hy hP0 hx' hxy hy0
    nlinarith [hP y hy', hP x hx']
  · have : x = 0 := le_antisymm (hy0 ▸ hxy) hx'
    rw [this, ← hy0]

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
  have hZm : ∑ p ∈ A, e p ≤ m * θ :=
    (sum_le_topSum_of_card_le m e A he hA hm).trans (topSum_le_of_cap m e θ hm hcap)
  have hZpos : 0 ≤ ∑ p ∈ A, e p := Finset.sum_nonneg fun p _ => he p
  rcases (mul_nonneg (Nat.cast_nonneg m) hθ : (0 : ℝ) ≤ m * θ).lt_or_eq with hM | hM
  · have hγ0 : 0 ≤ P (m * θ) / (m * θ) := div_nonneg (hP _ hM.le) hM.le
    have hlin : ∀ z, 0 ≤ z → z ≤ m * θ → P z ≤ P (m * θ) / (m * θ) * z := by
      intro z hz hzb
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      exact convex_chord P _ hc (Set.mem_Ici.mpr le_rfl) z _ (Set.mem_Ici.mpr hM.le) hP0 hz hzb hM
    have h := expect_le_of_linear P _ ib _ (m * θ) μ Z' hγ0 hlin hμ0 hZ0 (fun ω => (hZ ω).trans hZm) hE
    calc ∑ ω, μ ω * P (Z' ω) ≤ P (m * θ) / (m * θ) * ib * ∑ p ∈ A, e p := h
      _ ≤ P (m * θ) / (m * θ) * ib * (m * θ) := mul_le_mul_of_nonneg_left hZm (mul_nonneg hγ0 hib)
      _ = ib * P (m * θ) := by rw [mul_right_comm, div_mul_cancel₀ _ hM.ne']; ring
  · have hz : ∀ ω, Z' ω = 0 := fun ω => le_antisymm ((hZ ω).trans (hZm.trans hM.ge)) (hZ0 ω)
    simp [hz, hP0, ← hM]

/-- **Proposition 11.3(4), attained.** If at least `m` parties hold `θ` (`Σ_{p ∈ A} e_p = mθ` for some set `A` of
`m` parties) and their attempts escape together with chance `0 ≤ ῑ ≤ 1`, the chance of a severe harm is `ῑ·P(mθ)`,
under a law with mean `ῑ·mθ` (`Veil.Review5.pooled_potency_sharp`'s law at `z₀ = mθ`). -/
theorem cap_term_attained (P : ℝ → ℝ) (m : ℕ) (θ ib : ℝ) (hP0 : P 0 = 0) (hib : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hθ : 0 ≤ θ) :
    (∀ b : Bool, 0 ≤ allOrNothing ib b) ∧ ∑ b, allOrNothing ib b = 1 ∧
    (∀ b : Bool, 0 ≤ (if b then m * θ else 0) ∧ (if b then m * θ else 0) ≤ m * θ) ∧
    ∑ b, allOrNothing ib b * (if b then m * θ else 0) = ib * (m * θ) ∧
    ∑ b, allOrNothing ib b * P (if b then m * θ else 0) = ib * P (m * θ) := by
  have hM : (0 : ℝ) ≤ m * θ := mul_nonneg (Nat.cast_nonneg m) hθ
  refine ⟨fun b => ?_, ?_, fun b => ?_, ?_, ?_⟩
  · cases b <;> simp [allOrNothing] <;> linarith
  · simp [allOrNothing]
  · cases b <;> simp [hM]
  · simp [allOrNothing]
  · simp [allOrNothing, hP0]

/-- **Proposition 11.3(4), the condition does not fall.** For `P` convex on `[0, ∞)`, `P ≥ 0` there, `P(0) = 0` and
`ῑ, U ≥ 0`, the left side `ῑ·P(mθ) + U·θ` of the cap's condition is nondecreasing in `θ ≥ 0`. -/
theorem cap_condition_mono (P : ℝ → ℝ) (m : ℕ) (ib U : ℝ) (hc : ConvexOn ℝ (Set.Ici 0) P) (hP0 : P 0 = 0)
    (hP : ∀ z, 0 ≤ z → 0 ≤ P z) (hib : 0 ≤ ib) (hU : 0 ≤ U) :
    MonotoneOn (fun θ => ib * P (m * θ) + U * θ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have hP' := convex_mono P hc hP0 hP (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) hx'))
    (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) (hx'.trans hxy)))
    (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg m))
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left hP' hib]

/-- **Proposition 11.3(4), the largest cap exists.** For `P` continuous on `[0, ∞)`, `ῑ, U ≥ 0`, an allotment
`a ≥ 0` and `D̄ ≥ 0` (the largest demand), with `P(0) = 0`, the caps `0 ≤ θ ≤ D̄` with `ῑ·P(mθ) + U·θ ≤ a` have a
largest. -/
theorem cap_largest_exists (P : ℝ → ℝ) (m : ℕ) (ib U a Dmax : ℝ) (hcont : ContinuousOn P (Set.Ici 0))
    (hP0 : P 0 = 0) (ha : 0 ≤ a) (hD : 0 ≤ Dmax) :
    ∃ θ, IsGreatest {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} θ := by
  have hf : ContinuousOn (fun θ : ℝ => ib * P (m * θ) + U * θ) (Set.Icc 0 Dmax) := by
    have h1 : ContinuousOn (fun θ : ℝ => P (m * θ)) (Set.Icc 0 Dmax) :=
      hcont.comp (continuous_const.mul continuous_id).continuousOn
        fun θ hθ => Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) hθ.1)
    exact (continuousOn_const.mul h1).add (continuousOn_const.mul continuousOn_id)
  have hcl := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := a))
  have heq : {θ | 0 ≤ θ ∧ θ ≤ Dmax ∧ ib * P (m * θ) + U * θ ≤ a} =
      Set.Icc 0 Dmax ∩ (fun θ : ℝ => ib * P (m * θ) + U * θ) ⁻¹' Set.Iic a := by
    ext θ; simp [and_assoc]
  rw [heq]
  apply IsCompact.exists_isGreatest
  · exact isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  · exact ⟨0, ⟨le_rfl, hD⟩, by simp [hP0, ha]⟩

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
  have htop0 : 0 ≤ topSum m (fun p => min (D p) θ) := by
    have := topSum_mono m (fun _ => (0 : ℝ)) (fun p => min (D p) θ) fun p => le_min (hD p) hθ
    rwa [topSum_zero] at this
  refine ⟨fun h => ?_, fun hb => ?_⟩
  · have h1 : topSum m (fun p => min (D p) θ) ≤ m * θ := topSum_le_of_cap m _ θ hm fun p => min_le_right _ _
    have h2 := convex_mono P hc hP0 hP (Set.mem_Ici.mpr htop0)
      (Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg m) hθ)) h1
    have h3 : ∑ p, u p * min (D p) θ ≤ (∑ p, u p) * θ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hu p)
    unfold convexCharge
    nlinarith [mul_le_mul_of_nonneg_left h2 hib]
  · have he : (fun p => min (D p) θ) = fun _ => θ := funext fun p => min_eq_right (hb p)
    unfold convexCharge
    rw [he, topSum_const m θ hm, Finset.sum_mul]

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
  have hI : wIota = 836971 / 25000000 := by unfold wIota; norm_num
  have hU : wU = 109 / 1000000 := by unfold wU; norm_num
  have hT : wTheta = 1125000 / 3873413 := by unfold wTheta; rw [hI, hU]; norm_num
  have hK : wKappa = 3873413 / 1125000000 := by unfold wKappa; rw [hT]; norm_num
  rw [hI, hU, hK, hT]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun t ht => ?_⟩
  nlinarith [ht]

/-- **The threshold at one unit (Proposition 11.3, the worked paragraph).** For `P(z) = 1` from `z = 1` on and `0`
below: read at one party's cap `θ* < 1` it shows `P(θ*)/θ* = 0`; at the pooled scale `mθ* ≥ 1`, `γ* = 1`. -/
theorem worked_threshold :
    (fun z : ℝ => if 1 ≤ z then (1 : ℝ) else 0) wTheta / wTheta = 0 ∧
    gammaStar (fun z => if 1 ≤ z then (1 : ℝ) else 0) (6 * wTheta) = 1 := by
  have hI : wIota = 836971 / 25000000 := by unfold wIota; norm_num
  have hU : wU = 109 / 1000000 := by unfold wU; norm_num
  have hT : wTheta = 1125000 / 3873413 := by unfold wTheta; rw [hI, hU]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hT]; norm_num
  · rw [gammaStar_threshold 1 1 (6 * wTheta) zero_le_one one_pos (by rw [hT]; norm_num), hT]
    norm_num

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
  unfold projNext
  congr 2
  funext i
  exact h i (Nat.lt_succ_iff.mp i.isLt)

/-- **Proposition 11.10(1), executing all is dominant.** If each `φ_t` is nondecreasing in every volume, then against
given served exposures `e`, an execution `x ≤ e` has a projection at most that of executing all of `e`, in every
round. -/
theorem proj_full_exec_max (Db : ℝ) (φ : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ)
    (hφ : ∀ t (v v' : Fin (t + 1) → ℝ), (∀ i, v i ≤ v' i) → φ t v ≤ φ t v') (x e : ℕ → ℝ)
    (hx : ∀ s, x s ≤ e s) (t : ℕ) : projNext Db φ x t ≤ projNext Db φ e t := by
  unfold projNext
  exact min_le_min_left _ (hφ t _ _ fun i => hx i)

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
  have hx_of : ∀ s, e s = 0 → x s = 0 := fun s h => le_antisymm (h ▸ hxe s) (hx0 s)
  have main : ∀ n s, s < n → t0 ≤ s → e s = 0 := by
    intro n
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs hts
      by_cases hlt : s < t0 + w
      · exact hrefused s hts hlt
      · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        have hφ : φ t (fun i => x i) = 0 := hzero t _ fun i hi =>
          hx_of i (ih i (by have := i.isLt; omega) (by omega))
        have h1 := hserve t
        unfold projNext at h1
        rw [hφ] at h1
        exact le_antisymm (h1.trans (min_le_right _ _)) (he0 _)
  have hall : ∀ s, t0 ≤ s → e s = 0 := fun s hs => main (s + 1) s (Nat.lt_succ_self s) hs
  refine ⟨fun s hs => ⟨hall s hs, hx_of s (hall s hs)⟩, fun s hs => ?_⟩
  unfold projNext
  rw [hzero s _ fun i hi => hx_of i (hall i (by have := i.isLt; omega))]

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
  set D' := Function.update Dh p d
  have hent : ∀ q, g * (ib * e q + lam q * (Dh q - e q)) ≤ g * (ib * e q + lam q * (D' q - e q)) := by
    intro q
    by_cases hq : q = p
    · subst hq; simp only [D', Function.update_self, hDp, hep]; nlinarith [mul_nonneg hg (mul_nonneg (hlam q) hd)]
    · simp only [D', Function.update_of_ne hq, le_refl]
  have hown : ∑ q, (u q * e q + lam q * uo q * (D' q - e q)) =
      ∑ q, (u q * e q + lam q * uo q * (Dh q - e q)) + lam p * uo p * d := by
    have : ∀ q, u q * e q + lam q * uo q * (D' q - e q) =
        (u q * e q + lam q * uo q * (Dh q - e q)) + (if q = p then lam p * uo p * d else 0) := by
      intro q
      by_cases hq : q = p
      · subst hq; simp [D', hDp, hep]
      · simp [D', hq]
    rw [Finset.sum_congr rfl fun q _ => this q, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p]
    simp
  have hD'0 : ∀ q, e q ≤ D' q := fun q => by
    by_cases hq : q = p
    · subst hq; simp [D', hep, hd]
    · simp only [D', Function.update_of_ne hq]; exact heD q
  have hent0 : ∀ q, 0 ≤ g * (ib * e q + lam q * (D' q - e q)) := fun q =>
    mul_nonneg hg (add_nonneg (mul_nonneg hib (he0 q)) (mul_nonneg (hlam q) (sub_nonneg.mpr (hD'0 q))))
  have hown0 : 0 ≤ ∑ q, (u q * e q + lam q * uo q * (Dh q - e q)) := Finset.sum_nonneg fun q _ =>
    add_nonneg (mul_nonneg (hu q) (he0 q))
      (mul_nonneg (mul_nonneg (hlam q) (huo q)) (sub_nonneg.mpr (heD q)))
  have hsingle := single_le_topSum m (fun q => g * (ib * e q + lam q * (D' q - e q))) hent0 hm0 hm p
  have hpe : g * (ib * e p + lam p * (D' p - e p)) = g * lam p * d := by
    simp only [D', Function.update_self, hep]; ring
  unfold riskHazard
  rw [hown]
  refine ⟨by linarith [topSum_mono m _ _ hent], ?_⟩
  rw [hpe] at hsingle
  linarith

/-- **Proposition 11.10(3).** For projections `0 ≤ D̂ ≤ D̄`, with `γ, ῑ ≥ 0`, nonnegative shares and own hazards, and
`m ≤ n`: `H*(D̂) ≤ H*(D̄) ≤ H*(D̂) + Σ_p (D̄_p − D̂_p) λ_p (γ + u°_p)`. This is
`Veil.Guarantee2.least_hazard_projection_rise` with every party's projection raised. -/
theorem least_projection_bound (m : ℕ) (g ib : ℝ) (lam u uo Dh Db : ι → ℝ) (hm : m ≤ Fintype.card ι)
    (hg : 0 ≤ g) (hib : 0 ≤ ib) (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p)
    (hDh : ∀ p, 0 ≤ Dh p) (hle : ∀ p, Dh p ≤ Db p) :
    Guarantee2.leastHazard m g ib lam u uo Dh ≤ Guarantee2.leastHazard m g ib lam u uo Db ∧
    Guarantee2.leastHazard m g ib lam u uo Db ≤
      Guarantee2.leastHazard m g ib lam u uo Dh + ∑ p, (Db p - Dh p) * lam p * (g + uo p) := by
  have h := Guarantee2.least_hazard_projection_rise m g ib lam u uo Dh (fun p => Db p - Dh p) Finset.univ hm
    hg hib hlam hu huo hDh (fun p => sub_nonneg.mpr (hle p)) (fun p hp => absurd (Finset.mem_univ p) hp)
  have hD : (fun p => Dh p + (Db p - Dh p)) = Db := funext fun p => by ring
  rw [hD] at h
  exact h

/-! ### The two-party round before Proposition 11.9, with `q`'s projected demand -/

/-- The shares of the two-party round: `r` (party `0`) `1/2`, `q` (party `1`) `1`. -/
def tpLam : Fin 2 → ℝ := ![1 / 2, 1]

/-- The own hazards of the two-party round: `r` `1/20`, `q` none. -/
def tpU : Fin 2 → ℝ := ![1 / 20, 0]

/-- (helper) The hazard of the two-party round (`m = 1`, `γ = 1`, `ῑ = 1/5`, `u° = 0`) at demands `(D_r, D_q)`. -/
theorem tp_H (Dr Dq : ℝ) (e : Fin 2 → ℝ) :
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![Dr, Dq] e =
      max (1 / 5 * e 0 + 1 / 2 * (Dr - e 0)) (1 / 5 * e 1 + (Dq - e 1)) + e 0 / 20 := by
  rw [Rule.riskHazard_fin2]
  simp only [tpLam, tpU, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- (helper) A least plan at `(1, D_q)` has `max(1/2 − 3e_r/10, D_q/5) + e_r/20` at most the hazard of any plan. -/
theorem tp_lower (Dq : ℝ) (e : Fin 2 → ℝ) (he : ∀ p, 0 ≤ e p ∧ e p ≤ ![1, Dq] p) :
    max (1 / 2 - 3 / 10 * e 0) (Dq / 5) + e 0 / 20 ≤
      riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e := by
  rw [tp_H]
  have h1 := (he 1).2
  simp at h1
  have a1 := le_max_left (1 / 5 * e 0 + 1 / 2 * (1 - e 0)) (1 / 5 * e 1 + (Dq - e 1))
  have a2 := le_max_right (1 / 5 * e 0 + 1 / 2 * (1 - e 0)) (1 / 5 * e 1 + (Dq - e 1))
  have : max (1 / 2 - 3 / 10 * e 0) (Dq / 5) ≤ max (1 / 5 * e 0 + 1 / 2 * (1 - e 0)) (1 / 5 * e 1 + (Dq - e 1)) :=
    max_le (by linarith) (by linarith)
  linarith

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
  -- a candidate plan that is least gives the value; every least plan has the candidate's value
  have mk : ∀ (Dq v : ℝ) (c : Fin 2 → ℝ), 0 ≤ Dq → (∀ p, 0 ≤ c p ∧ c p ≤ ![1, Dq] p) →
      riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] c = v →
      (∀ e, (∀ p, 0 ≤ e p ∧ e p ≤ ![1, Dq] p) → v ≤ riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e) →
      Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] = v ∧
      ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e →
        riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] e ≤ v ∧ (∀ p, 0 ≤ e p ∧ e p ≤ ![1, Dq] p) := by
    intro Dq v c _ hc hcv hlow
    have hLP : Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] c :=
      ⟨hc, fun e he => hcv ▸ hlow e he⟩
    exact ⟨by rw [Guarantee2.leastHazard_eq _ _ _ _ _ _ _ _ hLP, hcv], fun e he => ⟨hcv ▸ he.2 c hc, he.1⟩⟩
  have box : ∀ (Dq a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ Dq → ∀ p, 0 ≤ ![a, b] p ∧ ![a, b] p ≤ ![(1 : ℝ), Dq] p := by
    intro Dq a b h1 h2 h3 h4 p; fin_cases p <;> simp [h1, h2, h3, h4]
  refine ⟨fun Dq h0 h1 => ?_, ?_, fun Dq h5 => ?_⟩
  · have hv : riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] ![1, Dq] = 1 / 4 := by
      rw [tp_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith)]; ring
    obtain ⟨hl, hall⟩ := mk Dq (1 / 4) ![1, Dq] h0 (box Dq 1 Dq zero_le_one le_rfl h0 le_rfl) hv fun e he => by
      have := tp_lower Dq e he
      have := le_max_left (1 / 2 - 3 / 10 * e 0) (Dq / 5)
      have := (he 0).2; simp only [Matrix.cons_val_zero] at this
      linarith
    refine ⟨hl, fun e he => ?_⟩
    obtain ⟨hle, hb⟩ := hall e he
    have := tp_lower Dq e hb
    have := le_max_left (1 / 2 - 3 / 10 * e 0) (Dq / 5)
    have h01 := (hb 0).2; simp only [Matrix.cons_val_zero] at h01
    linarith
  · have hv : riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 2] ![1 / 3, 2] = 5 / 12 := by
      rw [tp_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    obtain ⟨hl, hall⟩ := mk 2 (5 / 12) ![1 / 3, 2] (by norm_num) (box 2 _ _ (by norm_num) (by norm_num)
      (by norm_num) le_rfl) hv fun e he => by
      have := tp_lower 2 e he
      have := le_max_left (1 / 2 - 3 / 10 * e 0) (2 / 5 : ℝ)
      have := le_max_right (1 / 2 - 3 / 10 * e 0) (2 / 5 : ℝ)
      have := (he 0).1
      by_cases h : e 0 ≤ 1 / 3 <;> nlinarith
    refine ⟨hl, fun e he => ?_⟩
    obtain ⟨hle, hb⟩ := hall e he
    have := tp_lower 2 e hb
    have := le_max_left (1 / 2 - 3 / 10 * e 0) (2 / 5 : ℝ)
    have := le_max_right (1 / 2 - 3 / 10 * e 0) (2 / 5 : ℝ)
    linarith
  · have h0 : (0 : ℝ) ≤ Dq := by linarith
    have hv : riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, Dq] ![0, Dq] = Dq / 5 := by
      rw [tp_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith)]; ring
    obtain ⟨hl, hall⟩ := mk Dq (Dq / 5) ![0, Dq] h0 (box Dq 0 Dq le_rfl zero_le_one h0 le_rfl) hv fun e he => by
      have := tp_lower Dq e he
      have := le_max_right (1 / 2 - 3 / 10 * e 0) (Dq / 5)
      have := (he 0).1
      linarith
    refine ⟨hl, fun e he => ?_⟩
    obtain ⟨hle, hb⟩ := hall e he
    have := tp_lower Dq e hb
    have := le_max_right (1 / 2 - 3 / 10 * e 0) (Dq / 5)
    have := (hb 0).1
    linarith

/-- **The worked round of Proposition 11.10, after `r` is refused.** With both projections at `0` the plan reports a
least hazard of `0`; `r`'s refused demand of `1` then runs outside with a worst case of `1/2`, against `1/4` if `r`
were served; and under the entitlements `(1, 5/2)` the least hazard is `1/2`, with `r` refused by every least plan. -/
theorem worked_two_party_absorbed :
    Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![0, 0] = 0 ∧
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 0] ![0, 0] = 1 / 2 ∧
    riskHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 0] ![1, 0] = 1 / 4 ∧
    Guarantee2.leastHazard 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 5 / 2] = 1 / 2 ∧
    ∀ e, Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![1, 5 / 2] e → e 0 = 0 := by
  have h3 := worked_two_party.2.2 (5 / 2) le_rfl
  refine ⟨?_, ?_, ?_, by rw [h3.1]; norm_num, h3.2⟩
  · have hLP : Rule.LeastPlan 1 1 (1 / 5) tpLam tpU (fun _ => 0) ![0, 0] ![0, 0] := by
      refine ⟨fun p => by fin_cases p <;> simp, fun e he => ?_⟩
      have a := (he 0); have b := (he 1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b
      have ha : e 0 = 0 := le_antisymm a.2 a.1
      have hb : e 1 = 0 := le_antisymm b.2 b.1
      rw [show e = ![0, 0] from funext fun p => by fin_cases p <;> simp [ha, hb]]
    rw [Guarantee2.leastHazard_eq _ _ _ _ _ _ _ _ hLP, tp_H]
    simp
  · rw [tp_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [tp_H]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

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
  exact mimic_passes good g hg P hmimic

/-- **Proposition 12.18(1), no randomized gate.** Under the same premise, a randomized public gate (gates `gs i` with
weights `μ i ≥ 0`) each of whose gates of positive weight passes every required route passes `P` with chance equal to
its total weight. -/
theorem data_route_randomized {κ : Type} [Fintype κ] (good : Finset (List (Visit O))) (P : List (Visit O))
    (hmimic : ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs)
    (μ : κ → ℝ) (gs : κ → O → Bool) (hμ0 : ∀ i, 0 ≤ μ i)
    (hserve : ∀ i, 0 < μ i → ∀ r ∈ good, passes (gs i) r = true) :
    passProb μ gs P = ∑ i, μ i := by
  unfold passProb
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hμ0 i).lt_or_eq with h | h
  · simp [mimic_passes good (gs i) (hserve i h) P hmimic]
  · rw [← h, zero_mul]

/-- **Proposition 12.18(1), equal charges.** Under the same premise, every charge `χ` read from the observations debits
each veto-capable visit of `P` as it debits a required route's veto-capable visit that shows the same. -/
theorem data_route_charge (good : Finset (List (Visit O))) (P : List (Visit O))
    (hmimic : ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) (χ : O → ℝ) :
    ∀ v ∈ P, v.veto = true → ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ χ v'.obs = χ v.obs := by
  intro v hv hveto
  obtain ⟨r', hr', v', hv', hveto', hobs⟩ := hmimic v hv hveto
  exact ⟨r', hr', v', hv', hveto', by rw [hobs]⟩

/-- **Proposition 12.18(2).** Some public gate passes every required route and stops the prohibited route `P` exactly
when `P` shows, at a veto-capable visit, an observation that no required route shows at a veto-capable visit
(`Veil.gate_iff` with the one prohibited route). -/
theorem data_route_iff (good : Finset (List (Visit O))) (P : List (Visit O)) :
    (∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ passes g P = false) ↔
      ∃ v ∈ P, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs := by
  constructor
  · rintro ⟨g, hg, hP⟩
    exact (gate_iff good {P}).1 ⟨g, hg, fun r hr => by rw [Finset.mem_singleton.mp hr]; exact hP⟩ P
      (Finset.mem_singleton_self P)
  · intro h
    obtain ⟨g, hg, hb⟩ := (gate_iff good {P}).2 fun r hr => by rw [Finset.mem_singleton.mp hr]; exact h
    exact ⟨g, hg, hb P (Finset.mem_singleton_self P)⟩

/-- **Proposition 12.18(2), the minimal gate does it.** When `P` shows such an observation, the minimal gate passes
every required route and stops `P`. -/
theorem data_route_minimal [DecidableEq O] (good : Finset (List (Visit O))) (P : List (Visit O))
    (h : ∃ v ∈ P, v.veto = true ∧ ¬ ∃ r' ∈ good, ∃ v' ∈ r', v'.veto = true ∧ v'.obs = v.obs) :
    (∀ r ∈ good, passes (minimalGate good) r = true) ∧ passes (minimalGate good) P = false := by
  refine ⟨minimalGate_serves good, ?_⟩
  obtain ⟨v, hv, hveto, hnot⟩ := h
  refine (passes_eq_false_iff _ P).2 ⟨v, hv, hveto, ?_⟩
  cases hm : minimalGate good v.obs
  · rfl
  · exact absurd ((minimalGate_eq_true good v.obs).1 hm) hnot

/-- **Proposition 12.18(3)(i), attested origin and size.** Let `f` read from an observation the attested origin and
size of the operands. If `P` shows at a veto-capable visit a value `t₀` of `f` that no required route shows at a
veto-capable visit, the minimal gate passes every required route and stops `P`. If instead some required route takes
operands of that origin and size wherever `P` does (an interpreter, or a service that takes such operands), so that it
shows each of `P`'s veto-capable observations, no public gate stops `P` (part 1). -/
theorem attested_separates {τ : Type} [DecidableEq O] (good : Finset (List (Visit O))) (P : List (Visit O))
    (f : O → τ) (t0 : τ) (hP : ∃ v ∈ P, v.veto = true ∧ f v.obs = t0)
    (hgood : ∀ r ∈ good, ∀ v ∈ r, v.veto = true → f v.obs ≠ t0) :
    (∀ r ∈ good, passes (minimalGate good) r = true) ∧ passes (minimalGate good) P = false := by
  obtain ⟨v, hv, hveto, hf⟩ := hP
  refine data_route_minimal good P ⟨v, hv, hveto, ?_⟩
  rintro ⟨r', hr', v', hv', hveto', hobs⟩
  exact hgood r' hr' v' hv' hveto' (by rw [hobs, hf])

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
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rintro ⟨g, hg, hP⟩
    rw [data_route_passes _ _ (fun v hv _ => ⟨[loadW, gemmW 0 0], by simp, gemmW 0 0, by simp, rfl,
      by simp at hv; rw [hv]⟩) g hg] at hP
    exact Bool.noConfusion hP
  · refine data_route_minimal _ _ ⟨gemmW 2 2, by simp, rfl, ?_⟩
    rintro ⟨r', hr', v', hv', -, hobs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [loadW, gemmW] at hobs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      subst hv'; simp [attn, gemmW] at hobs
  · rintro ⟨g, hg, hP⟩
    rw [data_route_passes _ _ (fun v hv _ => ⟨[gemmW 2 2], by simp, gemmW 2 2, by simp, rfl,
      by simp at hv; rw [hv]⟩) g hg] at hP
    exact Bool.noConfusion hP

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
  have hw : ∀ p, 0 ≤ ∑ r, γ r * e p r := fun p => Finset.sum_nonneg fun r _ => mul_nonneg (hγ r) (he p r)
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => ∑ r, γ r * e p r) hm
    exact ⟨A, hA.le, hAe.symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact sum_le_topSum_of_card_le m _ A hw hA hm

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
  have hB : ∀ ω r, 0 ≤ z' ω r ∧ z' ω r ≤ topSum m (fun p => e p r) := fun ω r =>
    ⟨hz0 ω r, (hz ω r).trans (sum_le_topSum_of_card_le m _ A (fun p => he p r) hA hm)⟩
  refine ⟨hB, ?_⟩
  have hw : ∀ p, 0 ≤ ∑ r, γ r * e p r := fun p => Finset.sum_nonneg fun r _ => mul_nonneg (hγ r) (he p r)
  calc ∑ ω, μ ω * P (z' ω) ≤ ∑ ω, μ ω * ∑ r, γ r * z' ω r :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hP _ (hB ω)) (hμ0 ω)
    _ = ∑ r, γ r * ∑ ω, μ ω * z' ω r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ r, γ r * (ib * ∑ p ∈ A, e p r) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hE r) (hγ r)
    _ = ib * ∑ p ∈ A, ∑ r, γ r * e p r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ib * topSum m (fun p => ∑ r, γ r * e p r) := by
        exact mul_le_mul_of_nonneg_left (sum_le_topSum_of_card_le m _ A hw hA hm) hib

/-- **Proposition S2.3(1), the upper comparison.** For `γ ≥ 0` and `m ≤ n`,
`Top_m(Σ_r γ_r e_{·,r}) ≤ Σ_r γ_r Top_m(e_{·,r})`. -/
theorem topSum_weighted_le (m : ℕ) (γ : R → ℝ) (e : ι → R → ℝ) (hγ : ∀ r, 0 ≤ γ r) (hm : m ≤ Fintype.card ι) :
    topSum m (fun p => ∑ r, γ r * e p r) ≤ ∑ r, γ r * topSum m (fun p => e p r) := by
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m (fun p => ∑ r, γ r * e p r) hm
  rw [← hAe, Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_topSum m _ A hA) (hγ r)

/-- **Proposition S2.3(1), the lower comparison.** For `γ ≥ 0` and `e ≥ 0`, each `γ_r Top_m(e_{·,r})` is at most
`Top_m(Σ_r γ_r e_{·,r})`, so `Σ_r γ_r Top_m(e_{·,r}) ≤ k·Top_m(Σ_r γ_r e_{·,r})` with `k` resources: the
weighted `Top_m` is at least `1/k` of the sum of the per-resource terms. -/
theorem topSum_weighted_ge (m : ℕ) (γ : R → ℝ) (e : ι → R → ℝ) (hγ : ∀ r, 0 ≤ γ r) (he : ∀ p r, 0 ≤ e p r) :
    (∀ r, γ r * topSum m (fun p => e p r) ≤ topSum m (fun p => ∑ r, γ r * e p r)) ∧
    ∑ r, γ r * topSum m (fun p => e p r) ≤ (Fintype.card R : ℝ) * topSum m (fun p => ∑ r, γ r * e p r) := by
  have h1 : ∀ r, γ r * topSum m (fun p => e p r) ≤ topSum m (fun p => ∑ r, γ r * e p r) := by
    intro r
    rw [← topSum_smul m _ _ (hγ r)]
    exact topSum_mono m _ _ fun p => Finset.single_le_sum (f := fun r => γ r * e p r)
      (fun r _ => mul_nonneg (hγ r) (he p r)) (Finset.mem_univ r)
  refine ⟨h1, ?_⟩
  calc ∑ r, γ r * topSum m (fun p => e p r) ≤ ∑ _r : R, topSum m (fun p => ∑ r, γ r * e p r) :=
        Finset.sum_le_sum fun r _ => h1 r
    _ = (Fintype.card R : ℝ) * topSum m (fun p => ∑ r, γ r * e p r) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Proposition S2.3(1), the gap of `k`.** With `m = 1`, parties `(1, 0)` and `(0, 1)` and unit potencies, the
weighted `Top_1` is `1` and the sum of the per-resource terms is `2`. -/
theorem worked_vector_gap :
    topSum 1 (fun p : Fin 2 => ∑ r : Fin 2, (1 : ℝ) * ![![1, 0], ![0, 1]] p r) = 1 ∧
    ∑ r : Fin 2, (1 : ℝ) * topSum 1 (fun p : Fin 2 => (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) p r) = 2 := by
  constructor
  · rw [Rule.topSum_one_fin2]; simp [Fin.sum_univ_two]
  · simp only [Fin.sum_univ_two, Rule.topSum_one_fin2]; norm_num

/-- (helper) A function convex on `[0, b]` less a linear one is at most the larger of its values at the ends. -/
theorem convex_sub_linear_le (f : ℝ → ℝ) (b c t : ℝ) (hf : ConvexOn ℝ (Set.Icc 0 b) f) (ht0 : 0 ≤ t)
    (htb : t ≤ b) : f t - c * t ≤ max (f 0 - c * 0) (f b - c * b) := by
  rcases ht0.lt_or_eq with htp | ht
  · have hb : 0 < b := htp.trans_le htb
    have h : f ((t / b) • b + (1 - t / b) • (0 : ℝ)) ≤ (t / b) • f b + (1 - t / b) • f 0 :=
      hf.2 ⟨hb.le, le_rfl⟩ ⟨le_rfl, hb.le⟩ (div_nonneg ht0 hb.le) (sub_nonneg.mpr ((div_le_one hb).mpr htb))
        (by ring)
    have e1 : (t / b) • b + (1 - t / b) • (0 : ℝ) = t := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
    rw [e1, smul_eq_mul, smul_eq_mul] at h
    have hs0 : 0 ≤ t / b := div_nonneg ht0 hb.le
    have hs1 : t / b ≤ 1 := (div_le_one hb).mpr htb
    have hct : c * t = t / b * (c * b) := by field_simp
    have m1 := le_max_left (f 0 - c * 0) (f b - c * b)
    have m2 := le_max_right (f 0 - c * 0) (f b - c * b)
    nlinarith [mul_le_mul_of_nonneg_left m2 hs0, mul_le_mul_of_nonneg_left m1 (sub_nonneg.mpr hs1)]
  · rw [← ht]; exact le_max_left _ _

/-- (helper) The potency-weighted sum after one coordinate is moved. -/
theorem sum_update [DecidableEq R] (γ z : R → ℝ) (a : R) (t : ℝ) :
    ∑ r, γ r * Function.update z a t r = ∑ r, γ r * z r + γ a * (t - z a) := by
  have h : ∀ r, γ r * Function.update z a t r = γ r * z r + (if r = a then γ a * (t - z a) else 0) := by
    intro r
    by_cases hr : r = a
    · subst hr; simp; ring
    · simp [hr]
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
  simp

/-- **Proposition S2.3(2), the vertex test.** On the box `B = Π_r [0, Z̄_r]` (`Z̄ ≥ 0`), if `P` is convex in each
resource separately (on `[0, Z̄_r]`, the others fixed in `B`), then `P(z) ≤ Σ_r γ_r z_r` holds on `B` exactly when it
holds at the `2^k` vertices of `B`. -/
theorem vertex_test [DecidableEq R] (Zb γ : R → ℝ) (P : (R → ℝ) → ℝ) (hZb : ∀ r, 0 ≤ Zb r)
    (hconv : ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ Zb r) → ∀ a,
      ConvexOn ℝ (Set.Icc 0 (Zb a)) (fun t => P (Function.update z a t))) :
    (∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ Zb r) → P z ≤ ∑ r, γ r * z r) ↔
      ∀ v : R → ℝ, (∀ r, v r = 0 ∨ v r = Zb r) → P v ≤ ∑ r, γ r * v r := by
  constructor
  · intro h v hv
    exact h v fun r => by rcases hv r with h' | h' <;> simp [h', hZb r]
  · intro h
    have key : ∀ S : Finset R, ∀ z : R → ℝ, (∀ r, 0 ≤ z r ∧ z r ≤ Zb r) → (∀ r, r ∉ S → z r = 0 ∨ z r = Zb r) →
        P z - ∑ r, γ r * z r ≤ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro z _ hz; linarith [h z fun r => hz r (Finset.notMem_empty r)]
      | insert a S haS ih =>
        intro z hzB hz
        have hB : ∀ t, 0 ≤ t → t ≤ Zb a → ∀ r, 0 ≤ Function.update z a t r ∧ Function.update z a t r ≤ Zb r := by
          intro t ht0 htb r
          by_cases hr : r = a
          · subst hr; simp [ht0, htb]
          · simp [hr, hzB r]
        have hV : ∀ t, (t = 0 ∨ t = Zb a) → ∀ r, r ∉ S → Function.update z a t r = 0 ∨ Function.update z a t r = Zb r := by
          intro t ht r hr
          by_cases hra : r = a
          · subst hra; simpa using ht
          · simp only [Function.update_of_ne hra]; exact hz r fun hm => hr (by
              rcases Finset.mem_insert.mp hm with h1 | h1
              · exact absurd h1 hra
              · exact h1)
        have h0 := ih _ (hB 0 le_rfl (hZb a)) (hV 0 (Or.inl rfl))
        have h1 := ih _ (hB (Zb a) (hZb a) le_rfl) (hV (Zb a) (Or.inr rfl))
        have hc := convex_sub_linear_le (fun t => P (Function.update z a t)) (Zb a) (γ a) (z a)
          (hconv z hzB a) (hzB a).1 (hzB a).2
        simp only [Function.update_eq_self] at hc
        rw [sum_update γ z a 0] at h0
        rw [sum_update γ z a (Zb a)] at h1
        have m := max_le (show P (Function.update z a 0) - γ a * 0 ≤ ∑ r, γ r * z r - γ a * z a by linarith)
          (show P (Function.update z a (Zb a)) - γ a * Zb a ≤ ∑ r, γ r * z r - γ a * z a by linarith)
        linarith
    intro z hz
    linarith [key Finset.univ z hz fun r hr => absurd (Finset.mem_univ r) hr]

/-- **Proposition S2.3(2), convexity is needed.** On `[0, 2]²` with `γ = (1/2, 1/2)`, the threshold `P = 1` where
`x + y ≥ 1` and `0` elsewhere passes at the four vertices and fails at `(1/2, 1/2)`. -/
theorem vertex_test_needs_convexity :
    (∀ v : Fin 2 → ℝ, (∀ r, v r = 0 ∨ v r = 2) →
      (if 1 ≤ v 0 + v 1 then (1 : ℝ) else 0) ≤ ∑ r, 1 / 2 * v r) ∧
    ∑ r, 1 / 2 * (![1 / 2, 1 / 2] : Fin 2 → ℝ) r <
      (if 1 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 + (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 then (1 : ℝ) else 0) := by
  refine ⟨fun v hv => ?_, by simp [Fin.sum_univ_two]; norm_num⟩
  rw [Fin.sum_univ_two]
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num

/-- **Proposition S2.3(3), resources needed together.** For `P(x, y) = κxy` (any real `κ`; the paper's `κ ≥ 0` is not
needed) on `[0, X̄] × [0, Ȳ]`
(`X̄, Ȳ ≥ 0`) and potencies `γ_x, γ_y ≥ 0`, the bound `κxy ≤ γ_x x + γ_y y` holds on the box exactly when
`κX̄Ȳ ≤ γ_x X̄ + γ_y Ȳ`. -/
theorem bilinear_coeff (κ X Y gx gy : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y → κ * x * y ≤ gx * x + gy * y) ↔ κ * X * Y ≤ gx * X + gy * Y := by
  constructor
  · intro h; exact h X Y hX le_rfl hY le_rfl
  · intro hc x y hx hxX hy hyY
    rcases hX.lt_or_eq with hXp | hX0
    · rcases hY.lt_or_eq with hYp | hY0
      · have hXY : 0 < X * Y := mul_pos hXp hYp
        have key : X * Y * (κ * x * y) ≤ X * Y * (gx * x + gy * y) := by
          have h1 : κ * X * Y * (x * y) ≤ (gx * X + gy * Y) * (x * y) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg hx hy)
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hgx hXp.le) hx) (sub_nonneg.mpr hyY),
            mul_nonneg (mul_nonneg (mul_nonneg hgy hYp.le) hy) (sub_nonneg.mpr hxX)]
        exact le_of_mul_le_mul_left key hXY
      · have : y = 0 := le_antisymm (hY0 ▸ hyY) hy
        subst this; nlinarith [mul_nonneg hgx hx]
    · have : x = 0 := le_antisymm (hX0 ▸ hxX) hx
      subst this; nlinarith [mul_nonneg hgy hy]

/-- **Proposition S2.3(3), with `γ_y = 0`.** For `X̄ > 0`, `Ȳ ≥ 0` and `γ_x ≥ 0`, the bound holds on the box exactly
when `γ_x ≥ κȲ`: one resource's potency is set by the other's pooled cap. -/
theorem bilinear_one_coeff (κ X Y gx : ℝ) (hX : 0 < X) (hY : 0 ≤ Y) (hgx : 0 ≤ gx) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y → κ * x * y ≤ gx * x + 0 * y) ↔ κ * Y ≤ gx := by
  rw [bilinear_coeff κ X Y gx 0 hX.le hY hgx le_rfl]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Proposition S2.3(4), the split.** For `j ≤ m`, `j(m − j) ≤ ⌊m²/4⌋`, with equality at `j = ⌊m/2⌋`. -/
theorem split_product (m : ℕ) : IsGreatest {k | ∃ j ≤ m, k = j * (m - j)} (m ^ 2 / 4) := by
  refine ⟨⟨m / 2, Nat.div_le_self m 2, ?_⟩, ?_⟩
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      congr 1; omega
    · have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : 2 * k + 1 - k = k + 1 := by omega
      rw [h1, h2, h3]
      have h4 : (4 * (k * k + k) + 1) / 4 = k * k + k := by omega
      rw [h4]; ring
  · rintro _ ⟨j, hj, rfl⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    nlinarith [sq_nonneg ((j : ℤ) - t)]

/-- **Proposition S2.3(4), a bundle cap does not bound the pool.** If each of `m` parties may hold only one of two
resources, at caps `θ_x, θ_y ≥ 0`, and `j ≤ m` of them hold the first, the pool `x ≤ jθ_x`, `y ≤ (m − j)θ_y` has
`xy ≤ ⌊m²/4⌋θ_xθ_y`; without the bundle cap the pool reaches `mθ_x·mθ_y = m²θ_xθ_y`. The share `⌊m²/4⌋/m²` is `0`
at `m = 1`, `2/9` at `m = 3`, `1/4` at every even `m ≥ 2`, and at least `2/9` for every `m ≥ 2`. -/
theorem bundle_cap_pool (m j : ℕ) (hj : j ≤ m) (θx θy x y : ℝ) (hθx : 0 ≤ θx) (hθy : 0 ≤ θy)
    (hy : 0 ≤ y) (hxj : x ≤ j * θx) (hyj : y ≤ (m - j : ℕ) * θy) :
    x * y ≤ ((m ^ 2 / 4 : ℕ) : ℝ) * θx * θy ∧ (m * θx) * (m * θy) = ((m ^ 2 : ℕ) : ℝ) * θx * θy ∧
    1 ^ 2 / 4 = 0 ∧ 3 ^ 2 / 4 = 2 ∧ (∀ k, 1 ≤ k → (2 * k) ^ 2 / 4 * 4 = (2 * k) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → 2 * n ^ 2 ≤ 9 * (n ^ 2 / 4)) := by
  have hsplit := (split_product m).2 ⟨j, hj, rfl⟩
  have hcast : ((j * (m - j) : ℕ) : ℝ) ≤ ((m ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hsplit
  refine ⟨?_, by push_cast; ring, by norm_num, by norm_num, fun k _ => ?_, fun n hn => ?_⟩
  · have h1 : x * y ≤ (j * θx) * ((m - j : ℕ) * θy) :=
      mul_le_mul hxj hyj hy (mul_nonneg (Nat.cast_nonneg j) hθx)
    have h2 : (j * θx) * ((m - j : ℕ) * θy) = ((j * (m - j) : ℕ) : ℝ) * θx * θy := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hθx) hθy)
  · have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]; ring
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith
    · have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      have h4 : (4 * (k * k + k) + 1) / 4 = k * k + k := by omega
      rw [h1, h4]
      have hk : 1 ≤ k := by omega
      nlinarith

/-- **Section S2, common caps per resource.** With a common cap `θ_r` in each resource and demand not binding, the
weighted term of (1) is `m·Σ_r γ_r θ_r` (`m ≤ n`). -/
theorem common_caps_term (m : ℕ) (γ θ : R → ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m (fun _ : ι => ∑ r, γ r * θ r) = m * ∑ r, γ r * θ r := by
  exact topSum_const m _ hm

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
  have hI : wIota = 836971 / 25000000 := by unfold wIota; norm_num
  have hUv : wU = 109 / 1000000 := by unfold wU; norm_num
  have hT : wTheta = 1125000 / 3873413 := by unfold wTheta; rw [hI, hUv]; norm_num
  have hm : 6 ≤ Fintype.card ι := by omega
  have hc : (0 : ℝ) < 1 / 1000 * wIota := by rw [hI]; norm_num
  refine ⟨⟨by rw [hT]; norm_num, ?_, Or.inr ?_⟩, fun e he => ?_⟩
  · have h1 : (fun p : ι => min ((fun _ => (1 : ℝ)) p) wTheta) = fun _ => wTheta :=
      funext fun _ => min_eq_right (by rw [hT]; norm_num)
    rw [h1, hazard_const 6 _ _ u hm, hU, hI, hUv, hT]; norm_num
  · have h1 : (fun p : ι => min ((fun _ => (1 : ℝ)) p) wTheta) = fun _ => wTheta :=
      funext fun _ => min_eq_right (by rw [hT]; norm_num)
    rw [h1, hazard_const 6 _ _ u hm, hU, hI, hUv, hT]; norm_num
  · have hH : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ (fun _ => (1 : ℝ)) p) →
        riskHazard 6 (1 / 1000) wIota (fun _ => 0) u (fun _ => 0) (fun _ => 1) e =
          0 + hazard 6 (1 / 1000 * wIota) u e :=
      fun e _ => by rw [zero_add]; exact hazard_sealed 6 _ _ _ u _ _ e hc.le fun _ => rfl
    exact affine_zero 6 _ _ _ 0 _ u _ _ u hc hu (fun _ => zero_le_one) (by norm_num) hm hH e he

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
  have h := pooled_potency_bound P m e A r R ib Zb μ Z' hm he hA hr hZb hP0 hP hbdd hμ0 hZ0 hZ hE
  have hZpos : 0 ≤ ∑ p ∈ A, e p + r := add_nonneg (Finset.sum_nonneg fun p _ => he p) hr0
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hib) hZpos)

/-- (bridge) The name of `safeguard_I9_pooled_scale` through release 48 (safeguard I9, row 287 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_381_pooled_scale (P : ℝ → ℝ) (m : ℕ) (e : ι → ℝ) (A : Finset ι) (r R ib Zb γ : ℝ) (μ Z' : Ω → ℝ)
    (hm : m ≤ Fintype.card ι) (he : ∀ p, 0 ≤ e p) (hA : A.card ≤ m) (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hZb : topSum m e + R ≤ Zb) (hib : 0 ≤ ib) (hγ : gammaStar P Zb ≤ γ)
    (hP0 : P 0 = 0) (hP : ∀ z, 0 ≤ z → z ≤ Zb → 0 ≤ P z) (hbdd : BddAbove ((fun z => P z / z) '' Set.Ioc 0 Zb))
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hZ0 : ∀ ω, 0 ≤ Z' ω) (hZ : ∀ ω, Z' ω ≤ ∑ p ∈ A, e p + r)
    (hE : ∑ ω, μ ω * Z' ω ≤ ib * (∑ p ∈ A, e p + r)) :
    ∑ ω, μ ω * P (Z' ω) ≤ γ * ib * (∑ p ∈ A, e p + r) := by
  exact safeguard_I9_pooled_scale P m e A r R ib Zb γ μ Z' hm he hA hr0 hr hZb hib hγ hP0 hP hbdd hμ0 hZ0 hZ hE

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
  have hZb : ∀ r, 0 ≤ topSum m (fun p => e p r) := fun r => by
    have := topSum_mono m (fun _ => (0 : ℝ)) (fun p => e p r) fun p => he p r
    rwa [topSum_zero] at this
  exact (vector_chance_bound m ib γ e A P μ z' hib hγ he hm hA hμ0 hz0 hz hE
    ((vertex_test _ γ P hZb hconv).2 hvert)).2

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
  exact safeguard_I11_vector m ib γ e A P μ z' hib hγ he hm hA hμ0 hz0 hz hE hconv hvert

end Rows

end

end Veil.Review5
