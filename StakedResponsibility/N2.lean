/-
Staked Responsibility II: Proposition 36 (the keeper of forfeits), 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 f1ad8c342e641d0d…), §9,
"Two further consequences", Proposition 36. Derivations are kept with the papers' review records.

This module imports milestone 6's proof module `StakedResponsibility.M6a` and uses its model of a swarm unchanged:
`Joint`, `IsLaw`, `expect`, `tv`, `InBox`, `IsJointDeviation`, `coalitionSaving`, `payoff`, `pairs`, `pairS`,
`pairLaw`, `pairSaving`, `memberSpread` and `CoalitionProof` ((10)), with its header's reading of the paper
(members a finite type, finitely many actions and records, the laws known, payments valued at their expected
value, weak preference, one simultaneous choice). Nothing of M6a is restated or changed. It must not be imported
together with M5a, M5b or M6b, which declare the same names.

What this module adds.
* Outside parties are a finite type `R`. Party `r` receives s_r·F(z) plus an amount `k r` that does not depend on
  the record, F(z) = Σ_i (B_i − w_i(z)) being what the members forfeit (`forfeit`). Parties take no action.
* Which parties reach which coalitions is an input, a predicate `reach r S`. The paper's relation, side transfers
  with a member of S directly or through outside parties that make them with one another, is `ReachVia`; every
  statement but the last part of (c) holds for any predicate. s_S is the sum of the shares of the parties that
  reach S (`shareReaching`).
* A coalition is a nonempty set S of members with any set T of parties that reach S. It is deterred when, for every
  joint deviation of S, its total gain, members' payoffs and parties' payoffs summed, is at most 0
  (`DetersWithParties`). With T empty this is (10).
-/
import StakedResponsibility.M6a

open scoped BigOperators

namespace AfS

noncomputable section

section Keeper

variable {M Z R : Type} [Fintype M] [DecidableEq M] [Fintype Z] [Fintype R]
variable {Act : M → Type} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

/-- What the members forfeit on record `z`: F(z) = Σ_i (B_i − w_i(z)). -/
def forfeit (B : M → ℝ) (w : M → Z → ℝ) (z : Z) : ℝ := ∑ i, (B i - w i z)

/-- D_i(a) = E_{P_g} w_i − E_{P_a} w_i. -/
def payDrop (P : Joint Act → Z → ℝ) (g : Joint Act) (w : M → Z → ℝ) (i : M) (a : Joint Act) : ℝ :=
  expect (P g) (w i) - expect (P a) (w i)

/-- "A party reaches a coalition S of members if it can make side transfers with a member of S, directly or through
outside parties that can make them with one another." `direct r i`: party `r` can make side transfers with member
`i`; `among r r'`: parties `r` and `r'` can make them with one another. `among` is not assumed symmetric;
no statement depends on it. -/
def ReachVia (direct : R → M → Prop) (among : R → R → Prop) (r : R) (S : Finset M) : Prop :=
  ∃ r', Relation.ReflTransGen among r r' ∧ ∃ i ∈ S, direct r' i

/-- "Let s_S be the sum of the shares of the parties that reach S." -/
def shareReaching (reach : R → Finset M → Prop) (s : R → ℝ) (S : Finset M) : ℝ := by
  classical exact ∑ r ∈ Finset.univ.filter (fun r => reach r S), s r

/-- The gain of the coalition S with the parties `T` when the members go from g to a: the members' payoffs and the
parties' payoffs s_r·E F + k_r, at a less at g. -/
def keeperGain (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ)
    (s k : R → ℝ) (S : Finset M) (T : Finset R) (a : Joint Act) : ℝ :=
  ∑ i ∈ S, (payoff P c w i a - payoff P c w i g) +
    ∑ r ∈ T, ((s r * expect (P a) (forfeit B w) + k r) - (s r * expect (P g) (forfeit B w) + k r))

/-- **The rules deter every such coalition.** "A coalition is now S together with any parties that reach it": for
every nonempty S, every joint deviation a of S and every set T of parties each of which reaches S, the gain is at
most 0. -/
def DetersWithParties (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ) (s k : R → ℝ) : Prop :=
  ∀ (S : Finset M) (a : Joint Act) (T : Finset R), S.Nonempty → IsJointDeviation g S a →
    (∀ r ∈ T, reach r S) → keeperGain P c g B w s k S T a ≤ 0

/-- The coefficient of member `i` in the triple `d = (S_d, a_d, t_d)` of (b): 1[i ∈ S_d] − t_d, with t_d = s_{S_d}
when `d.2` is `true` and 0 otherwise. -/
def keeperCoef (reach : R → Finset M → Prop) (s : R → ℝ) (g : Joint Act) (d : pairs g × Bool) (i : M) : ℝ :=
  (if i ∈ pairS g d.1 then 1 else 0) - (if d.2 = true then shareReaching reach s (pairS g d.1) else 0)

/-- The condition of (b), for every law α on the triples. -/
def KeeperCondition (reach : R → Finset M → Prop) (s : R → ℝ) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) : Prop :=
  ∀ α : pairs g × Bool → ℝ, IsLaw α →
    ∑ d, α d * pairSaving c g d.1 ≤
      ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * keeperCoef reach s g d i * (P g z - pairLaw P g d.1 z)|) / 2)

/-! ### Helper lemmas for Proposition 36 (proofs only) -/

/-- (helper) Every amount that does not depend on the record cancels: E_{P_a}F − E_{P_g}F = Σ_i D_i(a). -/
theorem n2_forfeit_diff (P : Joint Act → Z → ℝ) (g a : Joint Act) (B : M → ℝ) (w : M → Z → ℝ)
    (hP : ∀ a, IsLaw (P a)) :
    expect (P a) (forfeit B w) - expect (P g) (forfeit B w) = ∑ i, payDrop P g w i a := by
  have h : ∀ b, expect (P b) (forfeit B w) = ∑ i, (B i - expect (P b) (w i)) := by
    intro b
    simp only [expect, forfeit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : ∑ z, P b z * (B i - w i z) = (∑ z, P b z) * B i - ∑ z, P b z * w i z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [e, (hP b).2, one_mul]
  rw [h a, h g, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold payDrop; ring)

/-- (helper) The gain of S with the parties T: Δ_S(a) − Σ_{i∈S} D_i(a) + (Σ_{r∈T} s_r)·Σ_i D_i(a). -/
theorem n2_gain_eq (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ) (g : Joint Act) (B : M → ℝ)
    (w : M → Z → ℝ) (s k : R → ℝ) (S : Finset M) (T : Finset R) (a : Joint Act) (hP : ∀ a, IsLaw (P a)) :
    keeperGain P c g B w s k S T a =
      coalitionSaving c g a S - ∑ i ∈ S, payDrop P g w i a + (∑ r ∈ T, s r) * ∑ i, payDrop P g w i a := by
  rw [← n2_forfeit_diff P g a B w hP]
  unfold keeperGain coalitionSaving payDrop payoff
  rw [Finset.sum_mul]
  have e1 : ∑ i ∈ S, ((expect (P a) (w i) - c i a) - (expect (P g) (w i) - c i g)) =
      ∑ i ∈ S, (c i g - c i a) - ∑ i ∈ S, (expect (P g) (w i) - expect (P a) (w i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ r ∈ T, ((s r * expect (P a) (forfeit B w) + k r) - (s r * expect (P g) (forfeit B w) + k r)) =
      ∑ r ∈ T, s r * (expect (P a) (forfeit B w) - expect (P g) (forfeit B w)) :=
    Finset.sum_congr rfl (fun r _ => by ring)
  rw [e1, e2]

/-- (helper) s_S is nonnegative. -/
theorem n2_share_nonneg (reach : R → Finset M → Prop) (s : R → ℝ) (hs : ∀ r, 0 ≤ s r) (S : Finset M) :
    0 ≤ shareReaching reach s S := by
  unfold shareReaching
  exact Finset.sum_nonneg (fun r _ => hs r)

/-- (helper) Any set of parties that reach S has at most the share s_S. -/
theorem n2_share_sub (reach : R → Finset M → Prop) (s : R → ℝ) (hs : ∀ r, 0 ≤ s r) (S : Finset M)
    (T : Finset R) (hT : ∀ r ∈ T, reach r S) : ∑ r ∈ T, s r ≤ shareReaching reach s S := by
  classical
  unfold shareReaching
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    exact Finset.mem_filter.2 ⟨Finset.mem_univ r, hT r hr⟩
  · intro r _ _
    exact hs r

/-- (helper) The parties that reach S together hold s_S. -/
theorem n2_share_attained (reach : R → Finset M → Prop) (s : R → ℝ) (S : Finset M) :
    ∃ T : Finset R, (∀ r ∈ T, reach r S) ∧ ∑ r ∈ T, s r = shareReaching reach s S := by
  classical
  unfold shareReaching
  exact ⟨Finset.univ.filter (fun r => reach r S), fun r hr => (Finset.mem_filter.1 hr).2, rfl⟩

/-- (helper) s_S ≤ Σ_r s_r. -/
theorem n2_share_le_total (reach : R → Finset M → Prop) (s : R → ℝ) (hs : ∀ r, 0 ≤ s r) (S : Finset M) :
    shareReaching reach s S ≤ ∑ r, s r := by
  classical
  unfold shareReaching
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ => hs r)

/-- (helper) For 0 ≤ t ≤ s, t·y ≤ s·max(0, y). -/
theorem n2_mul_max (t s y : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) : t * y ≤ s * max 0 y := by
  have h1 : t * y ≤ t * max 0 y := mul_le_mul_of_nonneg_left (le_max_right 0 y) ht
  have h2 : t * max 0 y ≤ s * max 0 y := mul_le_mul_of_nonneg_right hts (le_max_left 0 y)
  linarith

/-- (helper) For s ≥ 0, x − s·max(0, y) ≥ Δ exactly when x ≥ Δ and x − s·y ≥ Δ. -/
theorem n2_max_iff (x s y Δ : ℝ) (hs : 0 ≤ s) :
    Δ ≤ x - s * max 0 y ↔ (Δ ≤ x - 0 * y ∧ Δ ≤ x - s * y) := by
  constructor
  · intro h
    have h1 : 0 ≤ s * max 0 y := mul_nonneg hs (le_max_left 0 y)
    have h2 : s * y ≤ s * max 0 y := mul_le_mul_of_nonneg_left (le_max_right 0 y) hs
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy]
      exact h2
    · rw [max_eq_left hy]
      linarith

/-- (helper) Σ_i (1[i∈S] − t)·D_i = Σ_{i∈S} D_i − t·Σ_i D_i. -/
theorem n2_coef_sum (S : Finset M) (t : ℝ) (D : M → ℝ) :
    ∑ i, ((if i ∈ S then (1 : ℝ) else 0) - t) * D i = ∑ i ∈ S, D i - t * ∑ i, D i := by
  have e : ∀ i, ((if i ∈ S then (1 : ℝ) else 0) - t) * D i = (if i ∈ S then D i else 0) - t * D i := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← m6a_sum_mem]

/-- (helper) The coalition of a pair of the game is nonempty. -/
theorem n2_pairS_nonempty (g : Joint Act) (p : pairs g) : (pairS g p).Nonempty := by
  have hm := p.2
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm.1

section General

variable {D : Type} [Fintype D]

/-- (helper) Σ_d α_d Σ_i κ_{d,i}(E_{P_g} w_i − E_{P_d} w_i) = Σ_i Σ_z (Σ_d α_d κ_{d,i}(P_g(z) − P_d(z)))·w_i(z). -/
theorem n2_swap (Pg : Z → ℝ) (Pd : D → Z → ℝ) (κ : D → M → ℝ) (α : D → ℝ) (w : M → Z → ℝ) :
    ∑ d, α d * ∑ i, κ d i * (expect Pg (w i) - expect (Pd d) (w i)) =
      ∑ i, ∑ z, (∑ d, α d * κ d i * (Pg z - Pd d z)) * w i z := by
  simp only [m6a_expect_sub, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- (helper) One row of the system: Σ_i Σ_z κ_{d,i}(P_g(z) − P_d(z))·w_i(z) = Σ_i κ_{d,i}(E_{P_g} w_i − E_{P_d} w_i). -/
theorem n2_row (Pg Pd' : Z → ℝ) (κ' : M → ℝ) (w : M → Z → ℝ) :
    ∑ i, ∑ z, κ' i * (Pg z - Pd' z) * w i z = ∑ i, κ' i * (expect Pg (w i) - expect Pd' (w i)) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [m6a_expect_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => by ring)

/-- (helper) Proposition 10 with real coefficients κ_{d,i} in place of 1[i ∈ S_d]: rules in the intervals with
Δ_d ≤ Σ_i κ_{d,i}(E_{P_g} w_i − E_{P_d} w_i) for every d exist exactly when, for every law α on D,
Σ_d α_d Δ_d ≤ Σ_i (B_i + L_i)·½Σ_z |Σ_d α_d κ_{d,i}(P_g(z) − P_d(z))|. The necessary half is the bound of the best
rule; the sufficient half is Farkas' lemma, as in M6a's `m6a_p10_backward`, with the coefficients changed. -/
theorem n2_general (Pg : Z → ℝ) (Pd : D → Z → ℝ) (κ : D → M → ℝ) (Δ : D → ℝ) (B L : M → ℝ)
    (hBL : ∀ i, -L i ≤ B i) (hg : ∑ z, Pg z = 1) (hd : ∀ d, ∑ z, Pd d z = 1) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ ∀ d, Δ d ≤ ∑ i, κ d i * (expect Pg (w i) - expect (Pd d) (w i))) ↔
      ∀ α : D → ℝ, IsLaw α →
        ∑ d, α d * Δ d ≤ ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * κ d i * (Pg z - Pd d z)|) / 2) := by
  have hmu : ∀ (α : D → ℝ) (i : M), ∑ z, ∑ d, α d * κ d i * (Pg z - Pd d z) = 0 := by
    intro α i
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hg, hd d, sub_self, mul_zero]
  constructor
  · rintro ⟨w, hw, hdet⟩ α hα
    calc ∑ d, α d * Δ d ≤ ∑ d, α d * ∑ i, κ d i * (expect Pg (w i) - expect (Pd d) (w i)) :=
          Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hdet d) (hα.1 d))
      _ = ∑ i, ∑ z, (∑ d, α d * κ d i * (Pg z - Pd d z)) * w i z := n2_swap Pg Pd κ α w
      _ ≤ ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * κ d i * (Pg z - Pd d z)|) / 2) := by
          apply Finset.sum_le_sum
          intro i _
          exact m6a_signed_le _ (w i) (B i) (L i) (hmu α i) (fun z => hw i z)
  · intro H
    classical
    by_contra hno
    obtain ⟨y, hy0, hcol, hobj⟩ := m6a_farkas_ineq
      (Sum.elim (fun (d : D) (p : M × Z) => κ d p.1 * (Pg p.2 - Pd d p.2))
        (Sum.elim (fun (q p : M × Z) => if p = q then (1 : ℝ) else 0)
          (fun (q p : M × Z) => -(if p = q then (1 : ℝ) else 0))))
      (Sum.elim Δ (Sum.elim (fun q : M × Z => -L q.1) (fun q : M × Z => -B q.1))) (by
        rintro ⟨w, hw⟩
        apply hno
        refine ⟨fun i z => w (i, z), ?_, ?_⟩
        · intro i z
          constructor
          · have := hw (Sum.inr (Sum.inl (i, z)))
            simpa using this
          · have := hw (Sum.inr (Sum.inr (i, z)))
            simp at this
            linarith
        · intro d
          have := hw (Sum.inl d)
          simp only [Sum.elim_inl, Fintype.sum_prod_type] at this
          exact this.trans_eq (n2_row Pg (Pd d) (κ d) (fun i z => w (i, z))))
    obtain ⟨e, he⟩ : ∃ e : M → Z → ℝ, ∀ i z,
        e i z = ∑ d, y (Sum.inl d) * (κ d i * (Pg z - Pd d z)) :=
      ⟨_, fun _ _ => rfl⟩
    have hcol' : ∀ i z, y (Sum.inr (Sum.inr (i, z))) - y (Sum.inr (Sum.inl (i, z))) = e i z := by
      intro i z
      have := hcol (i, z)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, mul_ite, mul_one, mul_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
      rw [he]
      linarith
    have he_sum : ∀ i, ∑ z, e i z = 0 := by
      intro i
      simp only [he]
      have := hmu (fun d => y (Sum.inl d)) i
      rw [← this]
      exact Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun d _ => by ring))
    have hsum : ∑ q : M × Z, (y (Sum.inr (Sum.inl q)) * -L q.1 + y (Sum.inr (Sum.inr q)) * -B q.1)
        ≤ ∑ q : M × Z, (-((B q.1 + L q.1) / 2 * |e q.1 q.2|) - (B q.1 - L q.1) / 2 * e q.1 q.2) := by
      apply Finset.sum_le_sum
      rintro ⟨i, z⟩ _
      have hm := hy0 (Sum.inr (Sum.inl (i, z)))
      have hn := hy0 (Sum.inr (Sum.inr (i, z)))
      have hc := hcol' i z
      have hV : 0 ≤ B i + L i := by linarith [hBL i]
      dsimp only
      rcases le_or_gt 0 (e i z) with hez | hez
      · rw [abs_of_nonneg hez, ← hc]
        nlinarith [mul_nonneg hV hm]
      · rw [abs_of_neg hez, ← hc]
        nlinarith [mul_nonneg hV hn]
    have hsum2 : ∑ q : M × Z, (-((B q.1 + L q.1) / 2 * |e q.1 q.2|) - (B q.1 - L q.1) / 2 * e q.1 q.2)
        = -∑ i, (B i + L i) / 2 * ∑ z, |e i z| := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he_sum i]
      ring
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hobj
    simp only [Sum.elim_inl, Sum.elim_inr] at hobj
    rw [Finset.sum_add_distrib] at hsum
    have hmain : ∑ i, (B i + L i) / 2 * ∑ z, |e i z| < ∑ d, y (Sum.inl d) * Δ d := by
      linarith
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ d, y (Sum.inl d) := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by
      rw [hY]
      exact Finset.sum_nonneg (fun d _ => hy0 _)
    have hrhs0 : 0 ≤ ∑ i, (B i + L i) / 2 * ∑ z, |e i z| :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [hBL i])
        (Finset.sum_nonneg (fun z _ => abs_nonneg _)))
    rcases hY0.lt_or_eq with hYp | hYz
    · obtain ⟨α, hα_def⟩ : ∃ α : D → ℝ, ∀ d, α d = y (Sum.inl d) / Y := ⟨_, fun _ => rfl⟩
      have hYne : Y ≠ 0 := ne_of_gt hYp
      have hα : IsLaw α := by
        refine ⟨fun d => by rw [hα_def]; exact div_nonneg (hy0 _) hYp.le, ?_⟩
        simp only [hα_def]
        rw [← Finset.sum_div, ← hY, div_self hYne]
      have hms : ∀ i, Y * ((∑ z, |∑ d, α d * κ d i * (Pg z - Pd d z)|) / 2) = (∑ z, |e i z|) / 2 := by
        intro i
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hz : Y * ∑ d, α d * κ d i * (Pg z - Pd d z) = e i z := by
          rw [he, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [hα_def]
          field_simp
        rw [← hz, abs_mul, abs_of_pos hYp]
      have h2 := mul_le_mul_of_nonneg_left (H α hα) hYp.le
      have h3 : Y * ∑ d, α d * Δ d = ∑ d, y (Sum.inl d) * Δ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [hα_def]
        field_simp
      have h4 : Y * ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * κ d i * (Pg z - Pd d z)|) / 2) =
          ∑ i, (B i + L i) / 2 * ∑ z, |e i z| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_left_comm, hms i]
        ring
      rw [h3, h4] at h2
      linarith
    · have hz : ∀ d, y (Sum.inl d) = 0 := by
        intro d
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hy0 (Sum.inl d))).1 (by rw [← hY, hYz])
        exact this d (Finset.mem_univ _)
      simp only [hz, zero_mul, Finset.sum_const_zero] at hmain
      linarith

end General

/-- **Proposition 36(a).** "The rules deter every such coalition if and only if, for every coalition S of members
and every joint deviation a of S, Σ_{i∈S} D_i(a) − s_S·max(0, Σ_{i=1}^{k} D_i(a)) ≥ Δ_S(a)." The shares are
nonnegative; their sum is not used here. -/
theorem proposition36a (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r) :
    DetersWithParties reach P c g B w s k ↔
      ∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
        coalitionSaving c g a S ≤
          ∑ i ∈ S, payDrop P g w i a - shareReaching reach s S * max 0 (∑ i, payDrop P g w i a) := by
  constructor
  · intro h S a hne hdev
    obtain ⟨T, hT, hsum⟩ := n2_share_attained reach s S
    by_cases hY : 0 < ∑ i, payDrop P g w i a
    · have h1 := h S a T hne hdev hT
      rw [n2_gain_eq P c g B w s k S T a hP, hsum] at h1
      rw [max_eq_right hY.le]
      linarith
    · have h1 := h S a ∅ hne hdev (by simp)
      rw [n2_gain_eq P c g B w s k S ∅ a hP] at h1
      simp only [Finset.sum_empty, zero_mul, add_zero] at h1
      rw [max_eq_left (not_lt.1 hY)]
      linarith
  · intro h S a T hne hdev hT
    rw [n2_gain_eq P c g B w s k S T a hP]
    have h1 := h S a hne hdev
    have h2 := n2_mul_max (∑ r ∈ T, s r) (shareReaching reach s S) (∑ i, payDrop P g w i a)
      (Finset.sum_nonneg (fun r _ => hs r)) (n2_share_sub reach s hs S T hT)
    linarith

/-- (helper) A rule deters every coalition with parties exactly when it meets every inequality of the triples. -/
theorem n2_triples (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B : M → ℝ) (w : M → Z → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r) :
    DetersWithParties reach P c g B w s k ↔
      ∀ d : pairs g × Bool, pairSaving c g d.1 ≤
        ∑ i, keeperCoef reach s g d i * (expect (P g) (w i) - expect (pairLaw P g d.1) (w i)) := by
  rw [proposition36a reach P c g B w s k hP hs]
  have hsum : ∀ (S : Finset M) (a : Joint Act) (b : Bool),
      ∑ i, ((if i ∈ S then (1 : ℝ) else 0) - (if b = true then shareReaching reach s S else 0)) *
        (expect (P g) (w i) - expect (P a) (w i)) =
      ∑ i ∈ S, payDrop P g w i a - (if b = true then shareReaching reach s S else 0) * ∑ i, payDrop P g w i a :=
    fun S a b => n2_coef_sum S _ _
  constructor
  · rintro h ⟨⟨⟨S, a⟩, hmem⟩, b⟩
    have hm := hmem
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have h1 := (n2_max_iff _ _ _ _ (n2_share_nonneg reach s hs S)).1 (h S a hm.1 ⟨hm.2.1, hm.2.2⟩)
    show coalitionSaving c g a S ≤ ∑ i, ((if i ∈ S then (1 : ℝ) else 0) -
      (if b = true then shareReaching reach s S else 0)) * (expect (P g) (w i) - expect (P a) (w i))
    rw [hsum S a b]
    cases b
    · simpa using h1.1
    · simpa using h1.2
  · intro h S a hne hdev
    have hmem : (S, a) ∈ pairs g := by
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hdev.1, hdev.2⟩
    have h0 := h (⟨(S, a), hmem⟩, false)
    have h1 := h (⟨(S, a), hmem⟩, true)
    change coalitionSaving c g a S ≤ ∑ i, ((if i ∈ S then (1 : ℝ) else 0) -
      (if false = true then shareReaching reach s S else 0)) * (expect (P g) (w i) - expect (P a) (w i)) at h0
    change coalitionSaving c g a S ≤ ∑ i, ((if i ∈ S then (1 : ℝ) else 0) -
      (if true = true then shareReaching reach s S else 0)) * (expect (P g) (w i) - expect (P a) (w i)) at h1
    rw [hsum] at h0 h1
    refine (n2_max_iff _ _ _ _ (n2_share_nonneg reach s hs S)).2 ⟨?_, ?_⟩
    · simpa using h0
    · simpa using h1

/-- (helper) With every s_S zero, the coefficients of a triple are 1[i ∈ S_d], and a law on the triples acts
through its marginal on the pairs. -/
theorem n2_marg (reach : R → Finset M → Prop) (s : R → ℝ) (g : Joint Act)
    (hzero : ∀ S : Finset M, S.Nonempty → shareReaching reach s S = 0) (α : pairs g × Bool → ℝ) (i : M)
    (X : pairs g → ℝ) :
    ∑ d, α d * keeperCoef reach s g d i * X d.1 =
      ∑ p ∈ Finset.univ.filter (fun p => i ∈ pairS g p), (α (p, true) + α (p, false)) * X p := by
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_bool]
  have hS := hzero _ (n2_pairS_nonempty g p)
  simp only [keeperCoef, hS, ite_self, sub_zero]
  split_ifs <;> ring

/-- (helper) The same for the savings. -/
theorem n2_marg_saving (c : M → Joint Act → ℝ) (g : Joint Act) (α : pairs g × Bool → ℝ) :
    ∑ d, α d * pairSaving c g d.1 = ∑ p, (α (p, true) + α (p, false)) * pairSaving c g p := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_bool]
  ring

/-- **Proposition 36(b).** "Rules with w_i in [−L_i, B_i] that do so exist if and only if, for every law α on the
triples d = (S_d, a_d, t_d) of a coalition, one of its joint deviations and t_d equal to 0 or to s_{S_d},
Σ_{i=1}^{k} (B_i + L_i)·½Σ_z|Σ_d α_d(1[i∈S_d] − t_d)(P_g(z) − P_{a_d}(z))| ≥ Σ_d α_d Δ_{S_d}(a_d)." A triple is a pair
of the game with a flag saying whether t_d is s_{S_d}. -/
theorem proposition36b (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hBL : ∀ i, -L i ≤ B i) (hP : ∀ a, IsLaw (P a))
    (hs : ∀ r, 0 ≤ s r) :
    (∃ w : M → Z → ℝ, InBox B L w ∧ DetersWithParties reach P c g B w s k) ↔
      KeeperCondition reach s P c g B L := by
  have e : (∃ w : M → Z → ℝ, InBox B L w ∧ DetersWithParties reach P c g B w s k) ↔
      ∃ w : M → Z → ℝ, InBox B L w ∧ ∀ d : pairs g × Bool, pairSaving c g d.1 ≤
        ∑ i, keeperCoef reach s g d i * (expect (P g) (w i) - expect (pairLaw P g d.1) (w i)) :=
    exists_congr (fun w => and_congr_right (fun _ => n2_triples reach P c g B w s k hP hs))
  rw [e]
  unfold KeeperCondition
  have h := n2_general (P g) (fun d : pairs g × Bool => pairLaw P g d.1) (keeperCoef reach s g)
    (fun d => pairSaving c g d.1) B L hBL (hP g).2 (fun d => (hP d.1.1.2).2)
  simpa only using h

/-- **Proposition 36(c).** "So each coalition S and joint deviation a need
((1 − s_S)Σ_{i∈S}(B_i + L_i) + s_S Σ_{i∉S}(B_i + L_i))·TV(P_g, P_a) ≥ Δ_S(a). For S the whole swarm this is
(1 − s_S)(V_1 + … + V_k)·TV(P_g, P_a) ≥ Δ_S(a), s_S being the share that reaches any member." Both as necessary
conditions for a rule in the intervals that deters every coalition with parties. Here Σ_r s_r ≤ 1 is used. -/
theorem proposition36c (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r)
    (hs1 : ∑ r, s r ≤ 1) (w : M → Z → ℝ) (hw : InBox B L w) (hdet : DetersWithParties reach P c g B w s k) :
    (∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
      coalitionSaving c g a S ≤
        ((1 - shareReaching reach s S) * ∑ i ∈ S, (B i + L i) +
          shareReaching reach s S * ∑ i ∈ Finset.univ \ S, (B i + L i)) * tv (P g) (P a)) ∧
    ∀ a : Joint Act, a ≠ g →
      coalitionSaving c g a Finset.univ ≤
        (1 - shareReaching reach s Finset.univ) * (∑ i, (B i + L i)) * tv (P g) (P a) := by
  have hpart : ∀ (S : Finset M) (a : Joint Act), S.Nonempty → IsJointDeviation g S a →
      coalitionSaving c g a S ≤
        ((1 - shareReaching reach s S) * ∑ i ∈ S, (B i + L i) +
          shareReaching reach s S * ∑ i ∈ Finset.univ \ S, (B i + L i)) * tv (P g) (P a) := by
    intro S a hne hdev
    have h1 := ((proposition36a reach P c g B w s k hP hs).1 hdet) S a hne hdev
    set sS := shareReaching reach s S with hsS
    have hs0 : 0 ≤ sS := n2_share_nonneg reach s hs S
    have hs1' : sS ≤ 1 := (n2_share_le_total reach s hs S).trans hs1
    have hmax : sS * ∑ i, payDrop P g w i a ≤ sS * max 0 (∑ i, payDrop P g w i a) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hs0
    have hsplit : ∑ i, payDrop P g w i a = ∑ i ∈ S, payDrop P g w i a + ∑ i ∈ Finset.univ \ S, payDrop P g w i a := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have htv : ∀ i, payDrop P g w i a ≤ (B i + L i) * tv (P g) (P a) := fun i =>
      m6a_adv_le (P g) (P a) (w i) (B i) (L i) ((hP g).2.trans (hP a).2.symm) (fun z => hw i z)
    have htv' : ∀ i, -payDrop P g w i a ≤ (B i + L i) * tv (P g) (P a) := by
      intro i
      have h := m6a_adv_le (P a) (P g) (w i) (B i) (L i) ((hP a).2.trans (hP g).2.symm) (fun z => hw i z)
      have hsym : tv (P a) (P g) = tv (P g) (P a) := by
        unfold tv
        congr 1
        exact Finset.sum_congr rfl (fun z _ => abs_sub_comm _ _)
      rw [hsym] at h
      unfold payDrop
      linarith
    have hA : ∑ i ∈ S, payDrop P g w i a ≤ (∑ i ∈ S, (B i + L i)) * tv (P g) (P a) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => htv i)
    have hB : -∑ i ∈ Finset.univ \ S, payDrop P g w i a ≤ (∑ i ∈ Finset.univ \ S, (B i + L i)) * tv (P g) (P a) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun i _ => htv' i)
    have hA' := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hs1')
    have hB' := mul_le_mul_of_nonneg_left hB hs0
    nlinarith
  refine ⟨hpart, fun a ha => ?_⟩
  obtain ⟨j, _⟩ := Function.ne_iff.1 ha
  have h := hpart Finset.univ a ⟨j, Finset.mem_univ j⟩ ⟨ha, fun i hi => absurd (Finset.mem_univ i) hi⟩
  simp only [Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero] at h
  exact h

/-- **Proposition 36(c), last sentence.** "If one party keeps everything forfeited and can make side transfers with
a member, that share is 1, and no rule meets (a) when any joint action saves the members together anything, whatever
the ranges." Reach is the paper's (`ReachVia`); the shares are nonnegative and add to at most 1. No rule at all,
in any intervals, deters every coalition with parties. -/
theorem proposition36c_keeper (direct : R → M → Prop) (among : R → R → Prop) (P : Joint Act → Z → ℝ)
    (c : M → Joint Act → ℝ) (g : Joint Act) (B : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a))
    (hs : ∀ r, 0 ≤ s r) (hs1 : ∑ r, s r ≤ 1) (r₀ : R) (hr₀ : s r₀ = 1) (i₀ : M) (hi₀ : direct r₀ i₀)
    (a : Joint Act) (ha : a ≠ g) (hsave : 0 < coalitionSaving c g a Finset.univ) (w : M → Z → ℝ) :
    ¬ DetersWithParties (ReachVia direct among) P c g B w s k := by
  intro hdet
  obtain ⟨j, _⟩ := Function.ne_iff.1 ha
  have h1 := ((proposition36a (ReachVia direct among) P c g B w s k hP hs).1 hdet) Finset.univ a
    ⟨j, Finset.mem_univ j⟩ ⟨ha, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hreach : ReachVia direct among r₀ Finset.univ := ⟨r₀, Relation.ReflTransGen.refl, i₀, Finset.mem_univ i₀, hi₀⟩
  have hge : 1 ≤ shareReaching (ReachVia direct among) s Finset.univ := by
    have := n2_share_sub (ReachVia direct among) s hs Finset.univ {r₀} (by simpa using hreach)
    simpa [hr₀] using this
  have hle := (n2_share_le_total (ReachVia direct among) s hs Finset.univ).trans hs1
  have hone : shareReaching (ReachVia direct among) s Finset.univ = 1 := le_antisymm hle hge
  rw [hone, one_mul] at h1
  have := le_max_right 0 (∑ i, payDrop P g w i a)
  linarith

/-- **Proposition 36(d).** "If every s_S is 0, (a) is (10) and (b) is (11)." For every nonempty S, s_S = 0. Then a
rule deters every coalition with parties exactly when it meets (10) (`CoalitionProof`), and the condition of (b) is
the condition (11) of Proposition 10 for the pairs of the game. -/
theorem proposition36d (reach : R → Finset M → Prop) (P : Joint Act → Z → ℝ) (c : M → Joint Act → ℝ)
    (g : Joint Act) (B L : M → ℝ) (s k : R → ℝ) (hP : ∀ a, IsLaw (P a)) (hs : ∀ r, 0 ≤ s r)
    (hzero : ∀ S : Finset M, S.Nonempty → shareReaching reach s S = 0) :
    (∀ w : M → Z → ℝ, DetersWithParties reach P c g B w s k ↔ CoalitionProof P c g w) ∧
    (KeeperCondition reach s P c g B L ↔
      ∀ α : pairs g → ℝ, IsLaw α →
        ∑ d, α d * pairSaving c g d ≤ ∑ i, (B i + L i) * memberSpread (P g) (pairLaw P g) (pairS g) α i) := by
  constructor
  · intro w
    rw [proposition36a reach P c g B w s k hP hs]
    constructor
    · intro h S a _ hne hdev
      have h1 := h S a hne hdev
      rw [hzero S hne, zero_mul, sub_zero] at h1
      exact h1
    · intro h S a hne hdev
      rw [hzero S hne, zero_mul, sub_zero]
      exact h S a trivial hne hdev
  · have key : ∀ α : pairs g × Bool → ℝ, (∑ d, α d * pairSaving c g d.1 ≤
          ∑ i, (B i + L i) * ((∑ z, |∑ d, α d * keeperCoef reach s g d i * (P g z - pairLaw P g d.1 z)|) / 2)) ↔
        (∑ p, (α (p, true) + α (p, false)) * pairSaving c g p ≤
          ∑ i, (B i + L i) * memberSpread (P g) (pairLaw P g) (pairS g) (fun p => α (p, true) + α (p, false)) i) := by
      intro α
      rw [n2_marg_saving]
      have hi : ∀ i, (∑ z, |∑ d, α d * keeperCoef reach s g d i * (P g z - pairLaw P g d.1 z)|) / 2 =
          memberSpread (P g) (pairLaw P g) (pairS g) (fun p => α (p, true) + α (p, false)) i := by
        intro i
        unfold memberSpread
        congr 1
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [n2_marg reach s g hzero α i (fun p => P g z - pairLaw P g p z)]
      simp only [hi]
    constructor
    · intro H β hβ
      have hα : IsLaw (fun d : pairs g × Bool => if d.2 = true then β d.1 else 0) := by
        refine ⟨fun d => ?_, ?_⟩
        · dsimp only
          split_ifs
          · exact hβ.1 _
          · exact le_refl _
        · rw [Fintype.sum_prod_type]
          simpa [Fintype.sum_bool] using hβ.2
      have h := (key _).1 (H _ hα)
      simpa using h
    · intro H α hα
      apply (key α).2
      apply H
      refine ⟨fun p => add_nonneg (hα.1 _) (hα.1 _), ?_⟩
      have := hα.2
      rw [Fintype.sum_prod_type] at this
      simpa [Fintype.sum_bool, add_comm] using this

end Keeper

end

end AfS
