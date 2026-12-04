/-
veil: Propositions 10.9 to 10.11 and the installation text of Section 10. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Install_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
It imports Mathlib only: `topSum` repeats the definition of `Veil.topSum` (`Veil.TopSum`) and `riskHazard` that of
`Veil.riskHazard` (`Veil.Risk`), so that the file stands alone; `botSum` and `riskHazard2` are new.
The model (Section 10, Propositions 10.7 and 10.9). Parties `p : ι`, demands `D p`, the adversary holds `m` of them. A
plan `0 ≤ e ≤ D` has worst-case total hazard `riskHazard m g ib lam u uo D e`: potency `g`, escape chance `ib`, share
`lam p` of refused work that runs elsewhere unchecked, own hazards `u p` inside and `uo p` elsewhere. With separate
shares, `riskHazard2` puts the adversary's share `lamA` in the first term and the honest share `lamH` in the second. An
installation changes the inputs; each design then takes its own least plan. Serve all: `A = H(D)`. Refuse all:
`R = H(0)`.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace Veil.Install

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of the `m` largest entries (as `Veil.topSum`). -/
noncomputable def topSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p)
  else 0

/-- The sum of the `m` smallest entries. -/
noncomputable def botSum (m : ℕ) (e : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset ι).powersetCard m).Nonempty then
    ((Finset.univ : Finset ι).powersetCard m).inf' h (fun A => ∑ p ∈ A, e p)
  else 0

/-- Proposition 10.7's worst-case total hazard (as `Veil.riskHazard`). -/
noncomputable def riskHazard (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) + ∑ p, (u p * e p + lam p * uo p * (D p - e p))

/-- The worst-case total hazard with separate outside shares (Section 10, "Which installation"): the adversary's
share `lamA` in the first term, the honest share `lamH` in the second. -/
noncomputable def riskHazard2 (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : ι → ℝ) : ℝ :=
  topSum m (fun p => g * (ib * e p + lamA p * (D p - e p))) + ∑ p, (u p * e p + lamH p * uo p * (D p - e p))

/-! ## Helper facts about the top and bottom sums -/

omit [DecidableEq ι] in
/-- (helper) From `Veil.TopSum`: Sets of `m` parties exist when `m ≤ n`. -/
theorem blind_powersetCard_univ_nonempty {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ((Finset.univ : Finset ι).powersetCard m).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using hm)

omit [DecidableEq ι] in
/-- (helper) From `Veil.TopSum`: When sets of `m` parties exist, `topSum` is their largest sum. -/
theorem blind_topSum_eq_sup' {m : ℕ} (e : ι → ℝ) (h : ((Finset.univ : Finset ι).powersetCard m).Nonempty) :
    topSum m e = ((Finset.univ : Finset ι).powersetCard m).sup' h (fun A => ∑ p ∈ A, e p) := by
  rw [topSum, dite_eq_left h]

omit [DecidableEq ι] in
/-- (helper) From `Veil.TopSum`: For `m > n`, `topSum` is `0`. -/
theorem blind_topSum_of_lt {m : ℕ} (e : ι → ℝ) (hm : Fintype.card ι < m) : topSum m e = 0 := by
  have h : ¬ ((Finset.univ : Finset ι).powersetCard m).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hm
  rw [topSum, dite_eq_right h]

omit [Fintype ι] in
/-- (helper) From `Veil.TopSum`: Averaging inside a finset: if `m ≤ S.card`, some `A ⊆ S` with `m` elements has
`m · Σ_S e ≤ S.card · Σ_A e`. -/
theorem blind_exists_subset_avg' (e : ι → ℝ) (m : ℕ) : ∀ (k : ℕ) (S : Finset ι), S.card = k → m ≤ k →
    ∃ A ⊆ S, A.card = m ∧ (m : ℝ) * ∑ p ∈ S, e p ≤ (S.card : ℝ) * ∑ p ∈ A, e p := by
  intro k
  induction k with
  | zero =>
    intro S hS hm
    have hm0 : m = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, by simp [hm0], by simp [hm0]⟩
  | succ k ih =>
    intro S hS hm
    rcases Nat.lt_or_ge k m with hlt | hge
    · have hmk : m = S.card := by omega
      exact ⟨S, Finset.Subset.refl _, hmk.symm, by rw [hmk]⟩
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S e hne
      have hcard : (S.erase p).card = k := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨A, hAS, hAc, hAv⟩ := ih (S.erase p) hcard hge
      refine ⟨A, hAS.trans (Finset.erase_subset p S), hAc, ?_⟩
      have hsum : ∑ q ∈ S, e q = e p + ∑ q ∈ S.erase p, e q := (Finset.add_sum_erase S e hp).symm
      have hA_ge : (m : ℝ) * e p ≤ ∑ q ∈ A, e q := by
        have h1 : ∑ _q ∈ A, e p ≤ ∑ q ∈ A, e q :=
          Finset.sum_le_sum fun q hq => hmin q (Finset.mem_of_mem_erase (hAS hq))
        simpa [Finset.sum_const, hAc, nsmul_eq_mul] using h1
      rw [hcard] at hAv
      have hSc : (S.card : ℝ) = (k : ℝ) + 1 := by rw [hS]; push_cast; ring
      rw [hsum, hSc]
      nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) From `Veil.TopSum`: `e ≤ θ` on `A` gives `Σ_A e ≤ A.card · θ`. -/
theorem blind_sum_le_card_mul' (e : ι → ℝ) (θ : ℝ) (A : Finset ι) (h : ∀ p ∈ A, e p ≤ θ) :
    ∑ p ∈ A, e p ≤ (A.card : ℝ) * θ := by
  calc ∑ p ∈ A, e p ≤ ∑ _p ∈ A, θ := Finset.sum_le_sum h
    _ = (A.card : ℝ) * θ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- (helper) From `Veil.TopSum`: Every set of `m` parties is within the top sum. -/
theorem blind_le_topSum (m : ℕ) (e : ι → ℝ) (A : Finset ι) (hA : A.card = m) :
    ∑ p ∈ A, e p ≤ topSum m e := by
  have hA' : A ∈ (Finset.univ : Finset ι).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩
  rw [blind_topSum_eq_sup' e ⟨A, hA'⟩]
  exact Finset.le_sup' (fun A => ∑ p ∈ A, e p) hA'

/-- (helper) From `Veil.TopSum`: For `m ≤ n`, some set of exactly `m` parties holds the top sum. -/
theorem blind_exists_topSum_eq (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card = m ∧ ∑ p ∈ A, e p = topSum m e := by
  have h := blind_powersetCard_univ_nonempty (ι := ι) hm
  obtain ⟨A, hA, hAe⟩ := Finset.exists_mem_eq_sup' h (fun A => ∑ p ∈ A, e p)
  exact ⟨A, (Finset.mem_powersetCard.mp hA).2, by rw [blind_topSum_eq_sup' e h, hAe]⟩

/-- (helper) From `Veil.TopSum`: The LP form of the top sum, upper bound. -/
theorem blind_topSum_le_lp (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m e ≤ m * θ + ∑ p, max (e p - θ) 0 := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m e hm
  rw [← hAe]
  have h1 : ∑ p ∈ A, e p ≤ ∑ p ∈ A, (θ + max (e p - θ) 0) :=
    Finset.sum_le_sum fun p _ => by have := le_max_left (e p - θ) 0; linarith
  have h2 : ∑ p ∈ A, (θ + max (e p - θ) 0) = (m : ℝ) * θ + ∑ p ∈ A, max (e p - θ) 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul]
  have h3 : ∑ p ∈ A, max (e p - θ) 0 ≤ ∑ p, max (e p - θ) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => le_max_right _ _
  linarith

/-- (helper) From `Veil.TopSum`: The LP form of the top sum, attained. -/
theorem blind_topSum_eq_lp (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    ∃ θ : ℝ, topSum m e = m * θ + ∑ p, max (e p - θ) 0 := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m e hm
  have hex : ∀ p ∉ A, ∀ q ∈ A, e p ≤ e q := by
    intro p hp q hq
    have hpq : p ∉ A.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcard : (insert p (A.erase q)).card = m := by
      rw [Finset.card_insert_of_notMem hpq, Finset.card_erase_of_mem hq]
      omega
    have h1 := blind_le_topSum m e _ hcard
    have h2 := Finset.sum_erase_add A e hq
    rw [Finset.sum_insert hpq] at h1
    linarith
  rcases A.eq_empty_or_nonempty with h0 | hne
  · refine ⟨∑ p, |e p|, ?_⟩
    have hm0 : m = 0 := by rw [← hA, h0, Finset.card_empty]
    have hz : ∀ p, max (e p - ∑ q, |e q|) 0 = 0 := by
      intro p
      have h1 : e p ≤ |e p| := le_abs_self _
      have h2 : |e p| ≤ ∑ q, |e q| :=
        Finset.single_le_sum (f := fun q => |e q|) (fun q _ => abs_nonneg _) (Finset.mem_univ p)
      exact max_eq_right (by linarith)
    have hsum0 : ∑ p, max (e p - ∑ q, |e q|) 0 = 0 := Finset.sum_eq_zero fun p _ => hz p
    have hT : topSum m e = 0 := by rw [← hAe, h0, Finset.sum_empty]
    rw [hsum0, hT, hm0]
    simp
  · obtain ⟨q₀, hq₀, hq₀e⟩ := Finset.exists_mem_eq_inf' hne e
    refine ⟨e q₀, ?_⟩
    have hin : ∀ p ∈ A, e q₀ ≤ e p := fun p hp => by rw [← hq₀e]; exact Finset.inf'_le e hp
    have hout : ∀ p ∉ A, e p ≤ e q₀ := fun p hp => hex p hp q₀ hq₀
    have hsplit : ∑ p ∈ A, max (e p - e q₀) 0 + ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = ∑ p, max (e p - e q₀) 0 :=
      Finset.sum_add_sum_compl A _
    have hAin : ∑ p ∈ A, max (e p - e q₀) 0 = ∑ p ∈ A, (e p - e q₀) :=
      Finset.sum_congr rfl fun p hp => max_eq_left (by linarith [hin p hp])
    have hAout : ∑ p ∈ Aᶜ, max (e p - e q₀) 0 = 0 :=
      Finset.sum_eq_zero fun p hp => max_eq_right (by linarith [hout p (Finset.mem_compl.mp hp)])
    have hc : ∑ p ∈ A, (e p - e q₀) = ∑ p ∈ A, e p - (m : ℝ) * e q₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith

/-- (helper) From `Veil.TopSum`: The top sum is positively homogeneous. -/
theorem blind_topSum_smul (m : ℕ) (e : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    topSum m (fun p => c * e p) = c * topSum m e := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · apply le_antisymm
    · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m (fun p => c * e p) hm
      rw [← hAe, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (blind_le_topSum m e A hA) hc
    · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m e hm
      rw [← hAe, Finset.mul_sum]
      exact blind_le_topSum m (fun p => c * e p) A hA
  · simp [blind_topSum_of_lt, hm]

/-- (helper) From `Veil.TopSum`: The top sum is monotone. -/
theorem blind_topSum_mono (m : ℕ) (e e' : ι → ℝ) (h : ∀ p, e p ≤ e' p) : topSum m e ≤ topSum m e' := by
  rcases le_or_gt m (Fintype.card ι) with hm | hm
  · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m e hm
    rw [← hAe]
    exact (Finset.sum_le_sum fun p _ => h p).trans (blind_le_topSum m e' A hA)
  · simp [blind_topSum_of_lt, hm]

/-- (helper) From `Veil.TopSum`: For `m ≤ n`, `m · Σ e ≤ n · topSum m e`. -/
theorem blind_topSum_ge_avg (m : ℕ) (e : ι → ℝ) (hm : m ≤ Fintype.card ι) :
    (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * topSum m e := by
  obtain ⟨A, _, hAc, hAv⟩ := blind_exists_subset_avg' e m _ Finset.univ rfl (by simpa using hm)
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  calc (m : ℝ) * ∑ p, e p ≤ (Fintype.card ι : ℝ) * ∑ p ∈ A, e p := by simpa using hAv
    _ ≤ (Fintype.card ι : ℝ) * topSum m e := mul_le_mul_of_nonneg_left (blind_le_topSum m e A hAc) hn

/-- (helper) From `Veil.TopSum`: A cap bounds the top sum. -/
theorem blind_topSum_le_of_cap (m : ℕ) (e : ι → ℝ) (θ : ℝ) (hm : m ≤ Fintype.card ι) (hcap : ∀ p, e p ≤ θ) :
    topSum m e ≤ m * θ := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m e hm
  rw [← hAe]
  have h := blind_sum_le_card_mul' e θ A fun p _ => hcap p
  rw [hA] at h
  exact h

/-- (helper) From `Veil.TopSum`: The top sum of a constant vector. -/
theorem blind_topSum_const (m : ℕ) (θ : ℝ) (hm : m ≤ Fintype.card ι) :
    topSum m (fun _ : ι => θ) = m * θ := by
  apply le_antisymm (blind_topSum_le_of_cap m _ θ hm fun _ => le_rfl)
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hm)
  have h := blind_le_topSum m (fun _ : ι => θ) A hAc
  simpa [Finset.sum_const, hAc, nsmul_eq_mul] using h

omit [DecidableEq ι] in
/-- (helper) A sum of affine terms. -/
theorem sum_affine (c d : ℝ) (e : ι → ℝ) :
    ∑ p, (c * e p + d) = c * ∑ p, e p + (Fintype.card ι : ℝ) * d := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Adding a constant to every entry adds `m` times it to the top sum. -/
theorem topSum_add_const (m : ℕ) (hm : m ≤ Fintype.card ι) (c : ℝ) (v : ι → ℝ) :
    topSum m (fun p => c + v p) = m * c + topSum m v := by
  apply le_antisymm
  · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m (fun p => c + v p) hm
    rw [← hAe, Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul]
    linarith [blind_le_topSum m v A hA]
  · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m v hm
    have h := blind_le_topSum m (fun p => c + v p) A hA
    rw [Finset.sum_add_distrib, Finset.sum_const, hA, nsmul_eq_mul] at h
    linarith

/-- The top sum of the negated entries is minus the bottom sum. -/
theorem topSum_neg (m : ℕ) (v : ι → ℝ) : topSum m (fun p => -v p) = -botSum m v := by
  unfold topSum botSum
  split_ifs with h
  · apply le_antisymm
    · refine Finset.sup'_le h _ (fun A hA => ?_)
      show ∑ p ∈ A, -v p ≤ _
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      exact Finset.inf'_le _ hA
    · obtain ⟨A, hA, hAe⟩ := Finset.exists_mem_eq_inf' h (fun A => ∑ p ∈ A, v p)
      rw [hAe]
      have h2 := Finset.le_sup' (fun A => ∑ p ∈ A, -v p) hA
      rw [Finset.sum_neg_distrib] at h2
      exact h2
  · simp

/-- The `m` largest entries average at least the mean: `m · Σ v ≤ n · topSum m v`. -/
theorem card_mul_topSum_ge (m : ℕ) (hm : m ≤ Fintype.card ι) (v : ι → ℝ) :
    (m : ℝ) * ∑ p, v p ≤ (Fintype.card ι : ℝ) * topSum m v := by
  exact blind_topSum_ge_avg m v hm

/-- The `m` smallest entries average at most the mean: `n · botSum m v ≤ m · Σ v`. -/
theorem card_mul_botSum_le (m : ℕ) (hm : m ≤ Fintype.card ι) (v : ι → ℝ) :
    (Fintype.card ι : ℝ) * botSum m v ≤ (m : ℝ) * ∑ p, v p := by
  have h1 := blind_topSum_ge_avg m (fun p => -v p) hm
  rw [topSum_neg, Finset.sum_neg_distrib] at h1
  linarith

/-- The bottom sum as a largest value over a level `θ`: `botSum m x = max_θ (m θ − Σ (θ − x p)⁺)`. -/
theorem botSum_eq_sup_theta (m : ℕ) (hm : m ≤ Fintype.card ι) (x : ι → ℝ) :
    (∀ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 ≤ botSum m x) ∧
    ∃ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 = botSum m x := by
  have hb : botSum m x = -topSum m (fun p => -x p) := by rw [topSum_neg, neg_neg]
  have hs : ∀ θ : ℝ, ∑ p, max (-x p - -θ) 0 = ∑ p, max (θ - x p) 0 := fun θ =>
    Finset.sum_congr rfl fun p _ => by congr 1; ring
  refine ⟨fun θ => ?_, ?_⟩
  · have h := blind_topSum_le_lp m (fun p => -x p) (-θ) hm
    rw [hs θ] at h
    rw [hb]
    linarith
  · obtain ⟨θ, hθ⟩ := blind_topSum_eq_lp m (fun p => -x p) hm
    refine ⟨-θ, ?_⟩
    have h2 : ∑ p, max (-x p - θ) 0 = ∑ p, max (-θ - x p) 0 :=
      Finset.sum_congr rfl fun p _ => by congr 1; ring
    rw [hb, hθ, h2]
    ring

/-! ## Proposition 10.9: the least hazard with unit demands and common outside shares -/

/-- **Proposition 10.9(a) (`λ_A ≤ ib`).** With unit demands and common shares, `λ_A` at most the escape chance, the
hazard is `m g λ_A` plus Proposition 10.6's total hazard with deliberate charge `g (ib − λ_A)` and outside hazard
`λ_H uo p`, that is `λ_H Σ uo + g (ib − λ_A) Top_m(e) + Σ (u p − λ_H uo p) e p`: the least plan has that
proposition's three tiers. -/
theorem riskHazard_unit_tight (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo e : ι → ℝ)
    (hg : 0 ≤ g) (hle : lamA ≤ ib) :
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
      m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  have hc : 0 ≤ g * (ib - lamA) := mul_nonneg hg (by linarith)
  have h1 : (fun p => g * (ib * e p + lamA * (1 - e p))) = fun p => g * lamA + g * (ib - lamA) * e p := by
    funext p; ring
  show topSum m (fun p => g * (ib * e p + lamA * (1 - e p))) + ∑ p, (u p * e p + lamH * uo p * (1 - e p)) = _
  rw [h1, topSum_add_const m hm, blind_topSum_smul m e _ hc]
  have h2 : ∑ p, (u p * e p + lamH * uo p * (1 - e p)) = lamH * ∑ p, uo p + ∑ p, (u p - lamH * uo p) * e p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h2]
  ring

/-- **Proposition 10.9(b), first step (`ib < λ_A`).** With unit demands and common shares, the adversary's term
becomes `m g λ_A − g (λ_A − ib) · botSum m e`: the adversary sits among the parties served least. -/
theorem riskHazard_unit_leaky (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo e : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lamA) :
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
      m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  have hc : 0 ≤ g * (lamA - ib) := mul_nonneg hg (by linarith)
  have h1 : (fun p => g * (ib * e p + lamA * (1 - e p))) = fun p => g * lamA + g * (lamA - ib) * -e p := by
    funext p; ring
  show topSum m (fun p => g * (ib * e p + lamA * (1 - e p))) + ∑ p, (u p * e p + lamH * uo p * (1 - e p)) = _
  rw [h1, topSum_add_const m hm, blind_topSum_smul m (fun p => -e p) _ hc, topSum_neg]
  have h2 : ∑ p, (u p * e p + lamH * uo p * (1 - e p)) = lamH * ∑ p, uo p + ∑ p, (u p - lamH * uo p) * e p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h2]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) One party's share of the dual bound behind Proposition 10.9(b): for `θ, e ∈ [0, 1]` and `gg ≥ 0`, the
party's own term plus `gg (θ − e)⁺` is at least `a`, `θ a` or `gg θ` in the three classes `a ≤ 0`, `0 < a < gg`,
`a ≥ gg`. -/
theorem party_bound (a gg θ e : ℝ) (hgg : 0 ≤ gg) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (if a ≤ 0 then a else 0) + θ * (if 0 < a ∧ a < gg then a else 0) + gg * θ * (if gg ≤ a then 1 else 0) ≤
      a * e + gg * max (θ - e) 0 := by
  have hm0 : 0 ≤ gg * max (θ - e) 0 := mul_nonneg hgg (le_max_right _ _)
  have hm1 : gg * (θ - e) ≤ gg * max (θ - e) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hgg
  rcases le_or_gt a 0 with ha | ha
  · have hmid : ¬ (0 < a ∧ a < gg) := fun h => by linarith [h.1]
    rw [if_pos ha, if_neg hmid]
    have hbad : gg * θ * (if gg ≤ a then (1 : ℝ) else 0) = 0 := by
      split_ifs with hb
      · have : gg = 0 := by linarith
        rw [this]; ring
      · ring
    rw [hbad]
    nlinarith
  · rcases lt_or_ge a gg with hb | hb
    · rw [if_neg (not_le.mpr ha), if_pos ⟨ha, hb⟩, if_neg (not_le.mpr hb)]
      rcases le_total θ e with h | h
      · nlinarith
      · nlinarith
    · rw [if_neg (not_le.mpr ha), if_neg (fun h => absurd h.2 (not_lt.mpr hb)), if_pos hb]
      rcases le_total θ e with h | h
      · nlinarith
      · nlinarith

open Classical in
/-- (helper) Proposition 10.9(b), closed form with separate shares: the statement of `least_unit_leaky2`, proved
here so that `least_unit_leaky` (one share) and `least_unit_leaky2` can both use it. -/
theorem least_leaky (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lamA) :
    let a : ι → ℝ := fun p => u p - lamH * uo p
    let gg : ℝ := g * (lamA - ib)
    let bad : Finset ι := Finset.univ.filter (fun p => gg ≤ a p)
    let mid : Finset ι := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
    let neg : Finset ι := Finset.univ.filter (fun p => a p ≤ 0)
    let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
    let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
        val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
        (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val := by
  intro a gg bad mid neg S val
  have hgg : 0 ≤ gg := mul_nonneg hg (by linarith)
  have hH : ∀ e : ι → ℝ, riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
      m * g * lamA + lamH * ∑ p, uo p - gg * botSum m e + ∑ p, a p * e p :=
    fun e => riskHazard_unit_leaky m hm g ib lamA lamH u uo e hg hlt
  have hval : val = m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S := rfl
  have hSdef : S = gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p := rfl
  have hneg : ∑ p ∈ neg, a p = ∑ p, (if a p ≤ 0 then a p else 0) := Finset.sum_filter _ _
  have hmid : ∑ p ∈ mid, a p = ∑ p, (if 0 < a p ∧ a p < gg then a p else 0) := Finset.sum_filter _ _
  have hbad : (bad.card : ℝ) = ∑ p, (if gg ≤ a p then (1 : ℝ) else 0) := Finset.natCast_card_filter _ _
  have hmR : (m : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hlow : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
      val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e := by
    intro e he0 he1
    rw [hH e, hval]
    obtain ⟨θ, hθ⟩ := (botSum_eq_sup_theta m hm e).2
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∑ p ∈ neg, a p - max 0 S ≤
        ∑ p, a p * e p + gg * ∑ p, max (t - e p) 0 - gg * m * t := by
      intro t ht0 ht1
      have h1 : ∑ p ∈ neg, a p + t * ∑ p ∈ mid, a p + gg * t * (bad.card : ℝ) ≤
          ∑ p, (a p * e p + gg * max (t - e p) 0) := by
        rw [hneg, hmid, hbad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ => party_bound (a p) gg t (e p) hgg ht0 ht1 (he0 p) (he1 p)
      have h2 : ∑ p, (a p * e p + gg * max (t - e p) 0) = ∑ p, a p * e p + gg * ∑ p, max (t - e p) 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have h3 : t * S ≤ max 0 S := by
        rcases le_total 0 S with hS | hS
        · rw [max_eq_right hS]; nlinarith
        · rw [max_eq_left hS]; nlinarith
      have h4 : t * S = t * (gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p) := by rw [hSdef]
      linarith
    rw [← hθ]
    rcases lt_or_ge θ 0 with hθ0 | hθ0
    · have hz : ∀ t : ℝ, t ≤ 0 → ∑ p, max (t - e p) 0 = 0 := fun t ht =>
        Finset.sum_eq_zero fun p _ => max_eq_right (by linarith [he0 p])
      have h0 := key 0 le_rfl zero_le_one
      rw [hz 0 le_rfl] at h0
      rw [hz θ hθ0.le]
      have h5 : gg * m * θ ≤ 0 := by
        have := mul_nonneg hgg (Nat.cast_nonneg (α := ℝ) m)
        nlinarith
      linarith
    · rcases le_or_gt θ 1 with hθ1 | hθ1
      · have h := key θ hθ0 hθ1
        linarith
      · have h1s : ∑ p, max (θ - e p) 0 = ∑ p, max (1 - e p) 0 + (Fintype.card ι : ℝ) * (θ - 1) := by
          have hq : ∀ p, max (θ - e p) 0 = max (1 - e p) 0 + (θ - 1) := fun p => by
            rw [max_eq_left (by linarith [he1 p]), max_eq_left (by linarith [he1 p])]
            ring
          rw [Finset.sum_congr rfl fun p _ => hq p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
        have h := key 1 zero_le_one le_rfl
        rw [h1s]
        have hp : 0 ≤ gg * ((Fintype.card ι : ℝ) - m) * (θ - 1) :=
          mul_nonneg (mul_nonneg hgg (by linarith)) (by linarith)
        linarith
  have hup : ∀ E : ι → ℝ, (∀ p, E p = if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) E ≤ val := by
    intro E hE
    rw [hH E, hval]
    have hE0 : ∀ p, 0 ≤ E p := fun p => by rw [hE p]; split_ifs <;> norm_num
    rcases lt_or_ge 0 S with hS | hS
    · have hb := (botSum_eq_sup_theta m hm E).1 1
      have hq : ∀ p, max (1 - E p) 0 ≤ (if gg ≤ a p then (1 : ℝ) else 0) := by
        intro p
        rw [hE p]
        rcases le_or_gt (a p) 0 with ha | ha
        · have hc : (0 < S ∧ a p < gg) ∨ a p ≤ 0 := Or.inr ha
          rw [if_pos hc]
          split_ifs <;> norm_num
        · rcases lt_or_ge (a p) gg with hb' | hb'
          · have hc : (0 < S ∧ a p < gg) ∨ a p ≤ 0 := Or.inl ⟨hS, hb'⟩
            rw [if_pos hc]
            split_ifs <;> norm_num
          · have hc : ¬ ((0 < S ∧ a p < gg) ∨ a p ≤ 0) := fun h =>
              h.elim (fun h' => absurd h'.2 (not_lt.mpr hb')) (fun h' => absurd h' (not_le.mpr ha))
            rw [if_neg hc, if_pos hb']
            norm_num
      have hr : ∀ p, a p * E p = (if a p ≤ 0 then a p else 0) + (if 0 < a p ∧ a p < gg then a p else 0) := by
        intro p
        rw [hE p]
        rcases le_or_gt (a p) 0 with ha | ha
        · have hc : (0 < S ∧ a p < gg) ∨ a p ≤ 0 := Or.inr ha
          have hm' : ¬ (0 < a p ∧ a p < gg) := fun h => absurd h.1 (not_lt.mpr ha)
          rw [if_pos hc, if_pos ha, if_neg hm']
          ring
        · rcases lt_or_ge (a p) gg with hb' | hb'
          · have hc : (0 < S ∧ a p < gg) ∨ a p ≤ 0 := Or.inl ⟨hS, hb'⟩
            rw [if_pos hc, if_neg (not_le.mpr ha), if_pos ⟨ha, hb'⟩]
            ring
          · have hc : ¬ ((0 < S ∧ a p < gg) ∨ a p ≤ 0) := fun h =>
              h.elim (fun h' => absurd h'.2 (not_lt.mpr hb')) (fun h' => absurd h' (not_le.mpr ha))
            have hm' : ¬ (0 < a p ∧ a p < gg) := fun h => absurd h.2 (not_lt.mpr hb')
            rw [if_neg hc, if_neg (not_le.mpr ha), if_neg hm']
            ring
      have hsum : ∑ p, a p * E p = ∑ p ∈ neg, a p + ∑ p ∈ mid, a p := by
        rw [Finset.sum_congr rfl fun p _ => hr p, Finset.sum_add_distrib, ← hneg, ← hmid]
      have hq2 : ∑ p, max (1 - E p) 0 ≤ (bad.card : ℝ) := by
        rw [hbad]
        exact Finset.sum_le_sum fun p _ => hq p
      have hgb : gg * ((m : ℝ) - bad.card) ≤ gg * botSum m E :=
        mul_le_mul_of_nonneg_left (by linarith) hgg
      have hmax : max 0 S = S := max_eq_right hS.le
      linarith
    · have hb := (botSum_eq_sup_theta m hm E).1 0
      have hz : ∑ p, max (0 - E p) 0 = 0 := Finset.sum_eq_zero fun p _ => max_eq_right (by linarith [hE0 p])
      have hr : ∀ p, a p * E p = if a p ≤ 0 then a p else 0 := by
        intro p
        rw [hE p]
        rcases le_or_gt (a p) 0 with ha | ha
        · have hc : (0 < S ∧ a p < gg) ∨ a p ≤ 0 := Or.inr ha
          rw [if_pos hc, if_pos ha]
          ring
        · have hc : ¬ ((0 < S ∧ a p < gg) ∨ a p ≤ 0) := fun h =>
            h.elim (fun h' => absurd h'.1 (not_lt.mpr hS)) (fun h' => absurd h' (not_le.mpr ha))
          rw [if_neg hc, if_neg (not_le.mpr ha)]
          ring
      have hsum : ∑ p, a p * E p = ∑ p ∈ neg, a p := by
        rw [Finset.sum_congr rfl fun p _ => hr p, ← hneg]
      have hgb : 0 ≤ gg * botSum m E := mul_nonneg hgg (by linarith)
      have hmax : max 0 S = 0 := max_eq_left hS
      linarith
  refine ⟨hlow, le_antisymm (hup _ fun p => rfl) (hlow _ (fun p => ?_) (fun p => ?_))⟩
  · show 0 ≤ (if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · show (if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num

open Classical in
/-- **Proposition 10.9(b), closed form, one share.** Unit demands, a common `lam > ib` (`λ_A = λ_H = lam`). Write `a p = u p − lam·uo p` (a party's
own net hazard inside), `gg = g (lam − ib)` (what serving one adversarial unit saves), `bad` the parties with
`a p ≥ gg`, and `S = gg (m − |bad|) − Σ_{0 < a p < gg} a p`. The least hazard is
`m g lam + lam Σ uo + Σ_{a p ≤ 0} a p − max 0 S`, attained by serving in full every party with `a p ≤ 0` and, when
`S > 0`, every party with `a p < gg`, and refusing the rest. -/
theorem least_unit_leaky (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lam : ℝ) (u uo : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lam) :
    let a : ι → ℝ := fun p => u p - lam * uo p
    let gg : ℝ := g * (lam - ib)
    let bad : Finset ι := Finset.univ.filter (fun p => gg ≤ a p)
    let mid : Finset ι := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
    let neg : Finset ι := Finset.univ.filter (fun p => a p ≤ 0)
    let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
    let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
        val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
    riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
        (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val := by
  exact least_leaky m hm g ib lam lam u uo hg hlt

/-- **Proposition 10.9(c), the averaging bound.** Equal records `u0`, `uo0`, unit demands and common shares: for
every plan (no bounds on `e` are needed), `n · H(e) ≥ (n − E) R + E A`, with `E = Σ e`, `A = m g ib + n u0` (serve
all) and `R = m g λ_A + λ_H n uo0` (refuse all). -/
theorem riskHazard_avg (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH u0 uo0 : ℝ) (hg : 0 ≤ g) (e : ι → ℝ) :
    ((Fintype.card ι : ℝ) - ∑ p, e p) * (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) +
        (∑ p, e p) * (m * g * ib + (Fintype.card ι : ℝ) * u0) ≤
      (Fintype.card ι : ℝ) *
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  have h1 := card_mul_topSum_ge m hm (fun p => g * (ib * e p + lamA * (1 - e p)))
  have h2 : ∑ p, g * (ib * e p + lamA * (1 - e p)) =
      g * (ib - lamA) * ∑ p, e p + (Fintype.card ι : ℝ) * (g * lamA) := by
    rw [← sum_affine]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h3 : ∑ p, (u0 * e p + lamH * uo0 * (1 - e p)) =
      (u0 - lamH * uo0) * ∑ p, e p + (Fintype.card ι : ℝ) * (lamH * uo0) := by
    rw [← sum_affine]
    exact Finset.sum_congr rfl fun p _ => by ring
  show _ ≤ (Fintype.card ι : ℝ) * (topSum m (fun p => g * (ib * e p + lamA * (1 - e p))) +
    ∑ p, (u0 * e p + lamH * uo0 * (1 - e p)))
  rw [h3]
  rw [h2] at h1
  linarith

/-- **Proposition 10.9(c), equality on constant plans.** Serving every party the same share `x` has hazard
`(1 − x) R + x A`, with `R = m g λ_A + λ_H n uo0` and `A = m g ib + n u0`; at `x = 1` and `x = 0` the bound of
`least_sym2` is attained. -/
theorem riskHazard_const (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH u0 uo0 x : ℝ) :
    riskHazard2 (ι := ι) m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1)
        (fun _ => x) =
      (1 - x) * (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) +
        x * (m * g * ib + (Fintype.card ι : ℝ) * u0) := by
  show topSum m (fun _ => g * (ib * x + lamA * (1 - x))) + ∑ _p : ι, (u0 * x + lamH * uo0 * (1 - x)) = _
  rw [blind_topSum_const m _ hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- (helper) Proposition 10.9(c) with separate shares: the statement of `least_sym2`, proved here so that
`least_sym` (one share) and `least_sym2` can both use it. -/
theorem blind_least_sym2 (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lamA lamH u0 uo0 : ℝ)
    (hg : 0 ≤ g) (e : ι → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) ≤
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  have h := riskHazard_avg m hm g ib lamA lamH u0 uo0 hg e
  have hE0 : 0 ≤ ∑ p, e p := Finset.sum_nonneg fun p _ => he0 p
  have hE1 : ∑ p, e p ≤ (Fintype.card ι : ℝ) := by
    calc ∑ p, e p ≤ ∑ _p : ι, (1 : ℝ) := Finset.sum_le_sum fun p _ => he1 p
      _ = (Fintype.card ι : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (m * g * ib + (Fintype.card ι : ℝ) * u0)
    (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0))) (sub_nonneg.mpr hE1)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (m * g * ib + (Fintype.card ι : ℝ) * u0)
    (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0))) hE0
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- **Proposition 10.9(c), one share: the least hazard is at least `min A R`** (attainment is `riskHazard_const`). With
at least one party, no plan with `0 ≤ e ≤ 1` does better than the better of serving all and refusing all. -/
theorem least_sym (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lam u0 uo0 : ℝ) (hg : 0 ≤ g)
    (e : ι → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0) (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) ≤
      riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  have h := blind_least_sym2 m hm hn g ib lam lam u0 uo0 hg e he0 he1
  have hR : lam * (m * g + (Fintype.card ι : ℝ) * uo0) = m * g * lam + lam * ((Fintype.card ι : ℝ) * uo0) := by
    ring
  rw [hR]
  exact h

/-! ## Proposition 10.10: coverage or checks -/

/-- **Proposition 10.10(a), the order of two designs.** Design V bought the coverage (`RV ≤ RC`), design C more checks
(`AC ≤ AV`); each takes its least plan, `min A R`. V is strictly safer exactly when its refusal beats both of C's plans,
and C exactly when its service beats both of V's. -/
theorem install_order (AV AC RV RC : ℝ) (hA : AC ≤ AV) (hR : RV ≤ RC) :
    (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  constructor
  · constructor
    · intro h
      rcases le_total AV RV with h1 | h1
      · rw [min_eq_left h1] at h
        exact absurd (lt_of_lt_of_le h (min_le_left AC RC)) (not_lt.mpr hA)
      · rw [min_eq_right h1] at h
        exact ⟨lt_of_lt_of_le h (min_le_left _ _), lt_of_lt_of_le h (min_le_right _ _)⟩
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_lt (min_le_right _ _) (lt_min h1 h2)
  · constructor
    · intro h
      rcases le_total AC RC with h1 | h1
      · rw [min_eq_left h1] at h
        exact ⟨lt_of_lt_of_le h (min_le_right _ _), lt_of_lt_of_le h (min_le_left _ _)⟩
      · rw [min_eq_right h1] at h
        exact absurd (lt_of_lt_of_le h (min_le_right AV RV)) (not_lt.mpr hR)
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_lt (min_le_left _ _) (lt_min h2 h1)

/-- **Proposition 10.10(a), the switch.** With `m g + n uo > 0`, the coverage's refusal beats the checks' service
exactly when the outside share after the coverage is below Proposition 10.7(d)'s switch evaluated at the escape chance
the checks reach. -/
theorem coverage_switch_iff (mg nu nuo lamV ibC : ℝ) (hpos : 0 < mg + nuo) :
    lamV * (mg + nuo) < mg * ibC + nu ↔ lamV < (mg * ibC + nu) / (mg + nuo) := by
  rw [lt_div_iff₀ hpos]

/-- **Proposition 10.10(b), no split.** If the serve hazard `A` rises with the escape chance and the refuse hazard `R`
with the outside share, then over any set of achievable pairs the better pure corner (least `ib`, least `lam`) is at
least as safe as every pair. With equal records the paper concludes that spending the whole budget on one channel is
optimal; that pure-end step is the paper's, and `Veil.InstallControls.no_split_attained` states it with the pure designs
as witnesses. -/
theorem no_split (A R : ℝ → ℝ) (hA : Monotone A) (hR : Monotone R) (S : Set (ℝ × ℝ)) (i0 l0 : ℝ)
    (hi : ∀ x ∈ S, i0 ≤ x.1) (hl : ∀ x ∈ S, l0 ≤ x.2) :
    ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  intro x hx
  exact min_le_min (hA (hi x hx)) (hR (hl x hx))

/-- **Proposition 10.10(c), coverage that beats every number of authorizers.** If the coverage's refusal is safer than
serving at the common-cause floor `s`, it is safer than serving at every escape chance `ib ≥ s`, which is every escape
chance any number of authorizers reaches (Proposition 7.1). -/
theorem veto_beats_every_check (mg nu nuo lamV s ib : ℝ) (hmg : 0 ≤ mg) (hs : s ≤ ib)
    (hV : lamV * (mg + nuo) < mg * s + nu) :
    lamV * (mg + nuo) < mg * ib + nu := by
  have h := mul_le_mul_of_nonneg_left hs hmg
  linarith

/-- **Proposition 10.10(c), the coverage's equivalent escape chance.** With `m g > 0`, the coverage's refusal beats
serving at `ib` exactly when `ib` is above `ιV = lamV + (lamV·Uo − U)/(m g)`. -/
theorem veto_equiv_iota (mg U Uo lamV ib : ℝ) (hmg : 0 < mg) :
    lamV * (mg + Uo) < mg * ib + U ↔ lamV + (lamV * Uo - U) / mg < ib := by
  have e1 : lamV + (lamV * Uo - U) / mg < ib ↔ (lamV * Uo - U) / mg < ib - lamV := by
    constructor <;> intro h <;> linarith
  rw [e1, div_lt_iff₀ hmg]
  constructor <;> intro h <;> linarith

/-- **Proposition 10.10(c), the coverage's worth in authorizers.** With `ib_k = s + (1 − s) ρ^k` (Section 7), the escape
chance of `k` authorizers is above `ιV ∈ (s, 1)` exactly when `k < log((ιV − s)/(1 − s)) / log ρ`: the coverage is worth
the number of authorizers Proposition 7.1 asks for to reach the target `ιV`. -/
theorem veto_worth_authorizers (s ρ ιV : ℝ) (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hι0 : s < ιV) (hι1 : ιV < 1) :
    ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ := by
  have h1s : 0 < 1 - s := by linarith
  have hq : 0 < (ιV - s) / (1 - s) := div_pos (by linarith) h1s
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hpk : 0 < ρ ^ k := pow_pos hρ0 k
  rw [lt_div_iff_of_neg hlog, ← Real.log_pow, Real.log_lt_log_iff hq hpk, div_lt_iff₀ h1s]
  constructor <;> intro h <;> linarith

/-! ## Partial coverage (Section 10, after Proposition 10.10) -/

/-- **Partial coverage leaves the deliberate floor.** If the routes of an `m`-set `T` of parties stay at the outside
share `lam0`, every plan's deliberate term is at least `g · min(ib, lam0) · Σ_{p ∈ T} D p`. With unit demands and
`lam0 ≥ ib` that is `m g ib`, the floor with no coverage at all: coverage that leaves `m` parties uncovered does not
lower the adversary's worst case, and only the covered parties' own terms gain. -/
theorem partial_veto_floor (m : ℕ) (g ib lam0 : ℝ) (lam D e : ι → ℝ) (T : Finset ι) (hT : T.card = m)
    (hg : 0 ≤ g) (hlam : ∀ p ∈ T, lam p = lam0) (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) :
    g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  calc g * min ib lam0 * ∑ p ∈ T, D p = ∑ p ∈ T, g * min ib lam0 * D p := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ T, g * (ib * e p + lam p * (D p - e p)) := Finset.sum_le_sum fun p hp => by
        rw [hlam p hp]
        have h1 := min_le_left ib lam0
        have h2 := min_le_right ib lam0
        have h3 := he0 p
        have h4 : 0 ≤ D p - e p := sub_nonneg.mpr (heD p)
        have h5 : min ib lam0 * D p ≤ ib * e p + lam0 * (D p - e p) := by nlinarith
        have h6 := mul_le_mul_of_nonneg_left h5 hg
        linarith
    _ ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := blind_le_topSum m _ T hT

/-! ## No floor on service (Section 10): what a hard service floor would change -/

/-- **A service floor, the bound.** Any plan that serves every party at least the share `φ` of its demand has hazard at least `φ` times
the hazard of serving all: under a service floor the serve channel's hazard cannot be refused away. -/
theorem service_floor_ge (m : ℕ) (g ib φ : ℝ) (lam u uo D e : ι → ℝ) (hg : 0 ≤ g) (hib : 0 ≤ ib) (hφ : 0 ≤ φ)
    (hlam : ∀ p, 0 ≤ lam p) (hu : ∀ p, 0 ≤ u p) (huo : ∀ p, 0 ≤ uo p) (hD : ∀ p, 0 ≤ D p)
    (hlo : ∀ p, φ * D p ≤ e p) (hhi : ∀ p, e p ≤ D p) :
    φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  unfold riskHazard
  rw [mul_add, ← blind_topSum_smul m _ φ hφ, Finset.mul_sum]
  apply add_le_add
  · apply blind_topSum_mono
    intro p
    have h1 : 0 ≤ g * ib := mul_nonneg hg hib
    have h2 : 0 ≤ g * lam p * (D p - e p) := mul_nonneg (mul_nonneg hg (hlam p)) (sub_nonneg.mpr (hhi p))
    have h3 := mul_le_mul_of_nonneg_left (hlo p) h1
    nlinarith
  · apply Finset.sum_le_sum
    intro p _
    have h2 : 0 ≤ lam p * uo p * (D p - e p) := mul_nonneg (mul_nonneg (hlam p) (huo p)) (sub_nonneg.mpr (hhi p))
    have h3 := mul_le_mul_of_nonneg_left (hlo p) (hu p)
    nlinarith

/-- **A service floor, the least.** Equal records and unit demands: under a floor `φ ∈ [0, 1]` the least hazard is
`min(A, (1 − φ) R + φ A)`. -/
theorem least_sym_floor (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lam u0 uo0 φ : ℝ)
    (hg : 0 ≤ g) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (e : ι → ℝ) (hlo : ∀ p, φ ≤ e p) (hhi : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0)
        ((1 - φ) * (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) + φ * (m * g * ib + (Fintype.card ι : ℝ) * u0)) ≤
      riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  have h : ((Fintype.card ι : ℝ) - ∑ p, e p) * (m * g * lam + lam * ((Fintype.card ι : ℝ) * uo0)) +
      (∑ p, e p) * (m * g * ib + (Fintype.card ι : ℝ) * u0) ≤
      (Fintype.card ι : ℝ) * riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e :=
    riskHazard_avg m hm g ib lam lam u0 uo0 hg e
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hE0 : (Fintype.card ι : ℝ) * φ ≤ ∑ p, e p := by
    calc (Fintype.card ι : ℝ) * φ = ∑ _p : ι, φ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ p, e p := Finset.sum_le_sum fun p _ => hlo p
  have hE1 : ∑ p, e p ≤ (Fintype.card ι : ℝ) := by
    calc ∑ p, e p ≤ ∑ _p : ι, (1 : ℝ) := Finset.sum_le_sum fun p _ => hhi p
      _ = (Fintype.card ι : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hM1 := mul_le_mul_of_nonneg_left (min_le_left (m * g * ib + (Fintype.card ι : ℝ) * u0)
    ((1 - φ) * (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) + φ * (m * g * ib + (Fintype.card ι : ℝ) * u0))) hn'.le
  have hM2 := mul_le_mul_of_nonneg_left (min_le_right (m * g * ib + (Fintype.card ι : ℝ) * u0)
    ((1 - φ) * (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) + φ * (m * g * ib + (Fintype.card ι : ℝ) * u0))) hn'.le
  refine le_of_mul_le_mul_left ?_ hn'
  rcases le_total (lam * (m * g + (Fintype.card ι : ℝ) * uo0)) (m * g * ib + (Fintype.card ι : ℝ) * u0) with hRA | hRA
  · have hp : 0 ≤ (∑ p, e p - (Fintype.card ι : ℝ) * φ) *
        (m * g * ib + (Fintype.card ι : ℝ) * u0 - lam * (m * g + (Fintype.card ι : ℝ) * uo0)) :=
      mul_nonneg (sub_nonneg.mpr hE0) (sub_nonneg.mpr hRA)
    linarith
  · have hp : 0 ≤ ((Fintype.card ι : ℝ) - ∑ p, e p) *
        (lam * (m * g + (Fintype.card ι : ℝ) * uo0) - (m * g * ib + (Fintype.card ι : ℝ) * u0)) :=
      mul_nonneg (sub_nonneg.mpr hE1) (sub_nonneg.mpr hRA)
    linarith

/-- **A service floor, the threshold at which it changes the build.** If design C serves all and the coverage design's
refusal is safer than its own service (`RV < AV`), the coverage design is strictly safer under the floor `φ` exactly
when `φ < (AC − RV)/(AV − RV)`. -/
theorem service_threshold (AV AC RV φ : ℝ) (h : RV < AV) :
    (1 - φ) * RV + φ * AV < AC ↔ φ < (AC - RV) / (AV - RV) := by
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h' <;> linarith

/-! ## The stakes (Section 10, "Risk aversion"), and which positions change the build -/

/-- **The stakes threshold (Section 10, "Risk aversion"; exact form of `Veil.stakes_bound`).** A plan with chance `P` and work `B` is worth
strictly more than one with `P'` and `B'`, valued at `(1 − P)(V + B)`, exactly when `(1 − P)(B' − B) < (P' − P)(V + B')`. -/
theorem stakes_threshold_iff (V B B' P P' : ℝ) :
    (1 - P') * (V + B') < (1 - P) * (V + B) ↔ (1 - P) * (B' - B) < (P' - P) * (V + B') := by
  constructor <;> intro h <;> linarith

/-- **Positions 2 and 3 decide only ties (Section 10, "No floor on service").** Under a lexicographic order whose first key is the least hazard,
a second key (the floor, the weight `ϖ`, the wrongful-finding rate, total work) changes which of two designs is
preferred only if their least hazards are equal. -/
theorem lex_second_key_only_ties {X : Type} (h k₁ k₂ : X → ℝ) (x y : X) (hxy : h x < h y) :
    toLex (h x, k₁ x) < toLex (h y, k₁ y) ∧ toLex (h x, k₂ x) < toLex (h y, k₂ y) := by
  exact ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxy), Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxy)⟩

/-! ## An unbounded horizon: Proposition 10.8's paragraph, Proposition 8.3(a) and Proposition 10.11 -/

/-- **The least of two channels (Section 10, after Proposition 10.8).** If either channel's hazard is summable,
the least of the two is. -/
theorem summable_min (A R : ℕ → ℝ) (hA : ∀ t, 0 ≤ A t) (hR : ∀ t, 0 ≤ R t) (h : Summable A ∨ Summable R) :
    Summable (fun t => min (A t) (R t)) := by
  rcases h with h | h
  · exact Summable.of_nonneg_of_le (fun t => le_min (hA t) (hR t)) (fun t => min_le_left _ _) h
  · exact Summable.of_nonneg_of_le (fun t => le_min (hA t) (hR t)) (fun t => min_le_right _ _) h

/-- **A service floor shuts the coverage out (Section 10, "No floor on service").** If every round's hazard is at least
`φ > 0` times the serve channel's and the serve channel's hazard is not summable, the hazard is not summable: no
coverage honors the contract under a permanent service floor. -/
theorem floor_needs_serve_channel (H A : ℕ → ℝ) (φ : ℝ) (hφ : 0 < φ) (hA : ∀ t, 0 ≤ A t)
    (hH : ∀ t, φ * A t ≤ H t) (hnot : ¬ Summable A) : ¬ Summable H := by
  intro hs
  apply hnot
  refine Summable.of_nonneg_of_le hA (fun t => ?_) (hs.div_const φ)
  show A t ≤ H t / φ
  rw [le_div_iff₀ hφ]
  linarith [hH t]

/-- **Proposition 8.3(a), the least valid bound from a clean record.** For `0 < d < 1` and exposure `E > 0`, if a reported bound
`b` must cover every rate `u ∈ [0, 1)` under which a clean record of `E` units is likelier than `d`, then
`b ≥ 1 − d^(1/E)`. -/
theorem valid_bound_ge (d E b : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hE : 0 < E)
    (hvalid : ∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) :
    1 - d ^ (1 / E) ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  have hc0 : 0 < d ^ (1 / E) := Real.rpow_pos_of_pos hd0 _
  have hc1 : d ^ (1 / E) < 1 := Real.rpow_lt_one hd0.le hd1 (one_div_pos.mpr hE)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = max 0 ((b + (1 - d ^ (1 / E))) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact le_max_left _ _
  have hub : b < u := by rw [hu]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have huc : u < 1 - d ^ (1 / E) := by rw [hu]; exact max_lt (by linarith) (by linarith)
  have hpow : d < (1 - u) ^ E := by
    have h2 := Real.rpow_lt_rpow hc0.le (show d ^ (1 / E) < 1 - u by linarith) hE
    rwa [one_div, Real.rpow_inv_rpow hd0.le hE.ne'] at h2
  linarith [hvalid u hu0 (by linarith) hpow]

/-- **Proposition 8.3(a), its size.** `1 − d^(1/E) ≥ log(1/d) / (E + log(1/d))`. -/
theorem clean_record_bound (d E : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hE : 0 < E) :
    Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  have hL : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd0).mpr hd1)
  have hd' : d ^ (1 / E) = (Real.exp (Real.log (1 / d) / E))⁻¹ := by
    rw [Real.rpow_def_of_pos hd0, ← Real.exp_neg, one_div d, Real.log_inv]
    congr 1
    ring
  have h1 := Real.add_one_le_exp (Real.log (1 / d) / E)
  have h2 := inv_anti₀ (by have := div_pos hL hE; linarith : 0 < Real.log (1 / d) / E + 1) h1
  have h3 : (Real.log (1 / d) / E + 1)⁻¹ = E / (E + Real.log (1 / d)) := by
    rw [div_add_one hE.ne', inv_div, add_comm]
  have hne : E + Real.log (1 / d) ≠ 0 := by linarith
  have h4 : Real.log (1 / d) / (E + Real.log (1 / d)) = 1 - E / (E + Real.log (1 / d)) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]
    ring
  rw [hd', h4]
  linarith

/-- **Abel–Dini (the proof of Proposition 10.11(a)).** For nonnegative uses `a t` whose partial sums have no bound and any `c > 0`, the series
`Σ a t / (c + a 0 + … + a t)` diverges. -/
theorem abel_dini (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ t, 0 ≤ a t)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), a i) :
    ¬ Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  intro hs
  have hpos : ∀ n : ℕ, 0 < c + ∑ i ∈ Finset.range n, a i := fun n =>
    add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun i _ => ha i)
  have hf0 : ∀ t, 0 ≤ a t / (c + ∑ i ∈ Finset.range (t + 1), a i) := fun t => div_nonneg (ha t) (hpos (t + 1)).le
  have hmono : ∀ n n' : ℕ, n ≤ n' → ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n', a i := fun n n' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => ha i
  obtain ⟨s, hs2⟩ := ((tendsto_sum_nat_add fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨t, ht⟩ := hunb (c + 2 * ∑ i ∈ Finset.range s, a i)
  have hs0 : 0 ≤ ∑ i ∈ Finset.range s, a i := Finset.sum_nonneg fun i _ => ha i
  have hst : s ≤ t + 1 := by
    by_contra h
    have h1 := hmono (t + 1) s (by omega)
    linarith
  obtain ⟨N, hN⟩ : ∃ N, t + 1 = s + N := ⟨t + 1 - s, by omega⟩
  rw [hN] at ht
  have hsplit : ∑ i ∈ Finset.range (s + N), a i - ∑ i ∈ Finset.range s, a i = ∑ k ∈ Finset.range N, a (k + s) := by
    rw [Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
  have hlow : (∑ i ∈ Finset.range (s + N), a i - ∑ i ∈ Finset.range s, a i) / (c + ∑ i ∈ Finset.range (s + N), a i) ≤
      ∑ k ∈ Finset.range N, a (k + s) / (c + ∑ i ∈ Finset.range (k + s + 1), a i) := by
    rw [hsplit, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_left (ha _) (hpos _) ?_
    have := hmono (k + s + 1) (s + N) (by have := Finset.mem_range.mp hk; omega)
    linarith
  have hup := Summable.sum_le_tsum (Finset.range N) (fun k _ => hf0 (k + s)) ((summable_nat_add_iff s).mpr hs)
  have hhalf : 1 / 2 < (∑ i ∈ Finset.range (s + N), a i - ∑ i ∈ Finset.range s, a i) /
      (c + ∑ i ∈ Finset.range (s + N), a i) := by
    rw [lt_div_iff₀ (hpos (s + N))]
    linarith
  linarith

/-- **Abel–Dini, the converse.** If the total use is bounded, the series converges. -/
theorem summable_of_bounded_use (a : ℕ → ℝ) (c B : ℝ) (hc : 0 < c) (ha : ∀ t, 0 ≤ a t)
    (hB : ∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) :
    Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  have hsa : Summable a := by
    refine summable_of_sum_range_le ha (c := B) fun n => ?_
    cases n with
    | zero =>
      have h0 := hB 0
      have h1 : 0 ≤ ∑ i ∈ Finset.range (0 + 1), a i := Finset.sum_nonneg fun i _ => ha i
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith
    | succ n => exact hB n
  refine Summable.of_nonneg_of_le (fun t => div_nonneg (ha t)
    (add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun i _ => ha i)).le) (fun t => ?_) (hsa.div_const c)
  exact div_le_div_of_nonneg_left (ha t) hc (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ha i))

/-- **Proposition 10.11(a), evidence must outgrow use.** A quantity charged `e t` units of exposure in round `t` at a
certified rate `ubar t`, where the rate is at least `min(u0, L/(L + E0 + K·S_t))` with `S_t` the exposure so far and
`L = ln(1/δ_c)` (by Proposition 8.3(a), a lower bound on the least that a clean record of `E0 + K·S_t` units of
evidence allows), accrues a certified total whose sum diverges whenever
its total exposure does. So a certificate summable over an unbounded horizon needs evidence that is not `O(use)`:
plants for the blind-round floor (Section 10, "The confidence level"), planted situations for records (Appendix D),
and, for the honest outside share, evidence other than the refusals it is charged on. -/
theorem evidence_must_outgrow_use (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ) (hu0 : 0 < u0) (hL : 0 < L) (hE0 : 0 ≤ E0)
    (hK : 0 < K) (he : ∀ t, 0 ≤ e t)
    (hbound : ∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t)
    (hunb : ∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) :
    ¬ Summable (fun t => e t * ubar t) := by
  intro hs
  have hκ : 0 < min u0 1 := lt_min hu0 one_pos
  apply abel_dini e ((L + E0) / K) (div_pos (by linarith) hK) he hunb
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (hs.mul_left (K / (min u0 1 * L)))
  · exact div_nonneg (he t) (add_nonneg (div_nonneg (by linarith) hK.le) (Finset.sum_nonneg fun i _ => he i))
  · have hS0 : 0 ≤ ∑ i ∈ Finset.range (t + 1), e i := Finset.sum_nonneg fun i _ => he i
    have hKS := mul_nonneg hK.le hS0
    have hD : 0 < L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i := by linarith
    have hx0 : 0 ≤ L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i) := (div_pos hL hD).le
    have hx1 : L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i) ≤ 1 := by
      rw [div_le_one hD]
      linarith
    have hκx : min u0 1 * (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t := by
      refine le_trans ?_ (hbound t)
      rcases le_total u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) with h | h
      · rw [min_eq_left h]
        have h1 := min_le_left u0 1
        nlinarith
      · rw [min_eq_right h]
        have h1 := min_le_right u0 1
        nlinarith
    have hcs : (L + E0) / K + ∑ i ∈ Finset.range (t + 1), e i =
        (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i) / K := by
      rw [eq_div_iff hK.ne', add_mul, div_mul_cancel₀ _ hK.ne']
      ring
    have hκne : min u0 1 ≠ 0 := hκ.ne'
    have hLne : L ≠ 0 := hL.ne'
    have hDne : L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i ≠ 0 := hD.ne'
    have hKne : K ≠ 0 := hK.ne'
    show e t / ((L + E0) / K + ∑ i ∈ Finset.range (t + 1), e i) ≤ K / (min u0 1 * L) * (e t * ubar t)
    rw [hcs, div_div_eq_mul_div]
    calc e t * K / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)
        = K / (min u0 1 * L) * (e t * (min u0 1 * (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)))) := by
          field_simp
      _ ≤ K / (min u0 1 * L) * (e t * ubar t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκx (he t)) (div_nonneg hK.le (mul_pos hκ hL).le)

/-- **Proposition 10.11(a), the other half.** If the total exposure is finite and the certified rate is at most the
no-record value `u0`, the certified total is finite, at most `u0` times the total exposure. -/
theorem certified_total_summable (e ubar : ℕ → ℝ) (u0 : ℝ) (he : ∀ t, 0 ≤ e t) (hu : ∀ t, 0 ≤ ubar t)
    (hle : ∀ t, ubar t ≤ u0) (hsum : Summable e) :
    Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  have hs : Summable (fun t => e t * ubar t) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (he t) (hu t)) (fun t => mul_le_mul_of_nonneg_left (hle t) (he t))
      (hsum.mul_right u0)
  refine ⟨hs, ?_⟩
  calc ∑' t, e t * ubar t ≤ ∑' t, e t * u0 :=
        Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hle t) (he t)) hs (hsum.mul_right u0)
    _ = u0 * ∑' t, e t := by rw [tsum_mul_right, mul_comm]

/-- **Proposition 10.11(b), evidence that outgrows use suffices.** If round `t` charges `xs t ∈ [0, x]` units at a
rate at most `L/(n0 (t + 1)^2)` (plants or audits growing quadratically), the certified total is at most
`x L ζ(2)/n0`. -/
theorem quadratic_evidence_summable (x L n0 : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hn0 : 0 < n0) (xs r : ℕ → ℝ)
    (hxs0 : ∀ t, 0 ≤ xs t) (hxs : ∀ t, xs t ≤ x)
    (hr0 : ∀ t, 0 ≤ r t) (hr : ∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) :
    Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  have hz : HasSum (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    convert h using 1
    · funext t
      simp
    · simp
  have hb : ∀ t : ℕ, xs t * r t ≤ x * L / n0 * (1 / ((t : ℝ) + 1) ^ 2) := by
    intro t
    have h1 : xs t * r t ≤ x * (L / (n0 * ((t : ℝ) + 1) ^ 2)) := mul_le_mul (hxs t) (hr t) (hr0 t) hx
    have h2 : x * (L / (n0 * ((t : ℝ) + 1) ^ 2)) = x * L / n0 * (1 / ((t : ℝ) + 1) ^ 2) := by
      rw [div_mul_div_comm, mul_one, mul_div_assoc]
    linarith
  have hsum2 : Summable (fun t : ℕ => x * L / n0 * (1 / ((t : ℝ) + 1) ^ 2)) := hz.summable.mul_left _
  have hs : Summable (fun t => xs t * r t) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (hxs0 t) (hr0 t)) hb hsum2
  refine ⟨hs, ?_⟩
  calc ∑' t, xs t * r t ≤ ∑' t : ℕ, x * L / n0 * (1 / ((t : ℝ) + 1) ^ 2) := Summable.tsum_le_tsum hb hs hsum2
    _ = x * L * (Real.pi ^ 2 / 6) / n0 := by
        rw [tsum_mul_left, hz.tsum_eq]
        ring

/-- **Negative control.** Without the hypothesis that use is unbounded, `abel_dini` fails: a single unit of use gives a
finite sum. -/
theorem abel_dini_needs_unbounded :
    Summable (fun t : ℕ => (if t = 0 then (1 : ℝ) else 0) /
      (1 + ∑ i ∈ Finset.range (t + 1), (if i = 0 then (1 : ℝ) else 0))) := by
  apply HasSum.summable
  apply hasSum_single 0
  intro t ht
  simp [ht]

/-! ## Separate outside shares (`λ_A` and `λ_H`)

The paper (Section 10, "Who runs refused work, and on what", and "Which installation") separates the adversary's
share `λ_A`, a capability, from the honest parties' `λ_H`, a behavior. `riskHazard2` (above) puts `lamA` in the
adversary's term and `lamH` in the own term; with `lamA = lamH` it is `riskHazard`. Proposition 10.9(a), (b) and (c)
are stated with separate shares (`riskHazard_unit_tight`, `riskHazard_unit_leaky`, `riskHazard_avg`,
`riskHazard_const`, and `least_sym2`, `least_unit_leaky2` below); `least_sym` and `least_unit_leaky` are their
one-share forms. -/

theorem riskHazard2_same (m : ℕ) (g ib : ℝ) (lam u uo D e : ι → ℝ) :
    riskHazard2 m g ib lam lam u uo D e = riskHazard m g ib lam u uo D e := by
  rfl

/-- **Proposition 10.9(c): the least hazard is at least `min A R`** (attainment is `riskHazard_const`). Equal records
and unit demands: no plan in the box does better than `min(m g ib + n u0, m g λ_A + λ_H n uo0)`. -/
theorem least_sym2 (m : ℕ) (hm : m ≤ Fintype.card ι) (hn : 0 < Fintype.card ι) (g ib lamA lamH u0 uo0 : ℝ)
    (hg : 0 ≤ g) (e : ι → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    min (m * g * ib + (Fintype.card ι : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card ι : ℝ) * uo0)) ≤
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  exact blind_least_sym2 m hm hn g ib lamA lamH u0 uo0 hg e he0 he1

open Classical in
/-- **Proposition 10.9(b), closed form.** As `least_unit_leaky`, with `a p = u p − λ_H uo p`, `gg = g (λ_A − ib)`. -/
theorem least_unit_leaky2 (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib lamA lamH : ℝ) (u uo : ι → ℝ)
    (hg : 0 ≤ g) (hlt : ib < lamA) :
    let a : ι → ℝ := fun p => u p - lamH * uo p
    let gg : ℝ := g * (lamA - ib)
    let bad : Finset ι := Finset.univ.filter (fun p => gg ≤ a p)
    let mid : Finset ι := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
    let neg : Finset ι := Finset.univ.filter (fun p => a p ≤ 0)
    let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
    let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
    (∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
        val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
    riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
        (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val := by
  exact least_leaky m hm g ib lamA lamH u uo hg hlt

/-- **Proposition 10.10(d): the coverage's threshold is exact.** If a design's least hazard `f λ` rises with the outside
share and is continuous, and lies below the rival's `c` at `λ = 0` but not everywhere, there is one threshold `t > 0`
with `f λ < c` exactly when `λ < t` (for `λ ≥ 0`). That the least of `H_λ` is monotone and continuous in the share is a
premise here, not proved. -/
theorem veto_threshold_exact (f : ℝ → ℝ) (hf : Monotone f) (hc : Continuous f) (c : ℝ) (h0 : f 0 < c)
    (h1 : ∃ x, c ≤ f x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  obtain ⟨x1, hx1⟩ := h1
  have hT : IsClosed {x : ℝ | c ≤ f x} := isClosed_le continuous_const hc
  have hne : ({x : ℝ | c ≤ f x}).Nonempty := ⟨x1, hx1⟩
  have hbdd : BddBelow {x : ℝ | c ≤ f x} := ⟨0, fun x hx => by
    have hx' : c ≤ f x := hx
    by_contra h
    have := hf (le_of_lt (not_le.mp h))
    linarith⟩
  have hm' : c ≤ f (sInf {x : ℝ | c ≤ f x}) := hT.csInf_mem hne hbdd
  refine ⟨sInf {x : ℝ | c ≤ f x}, ?_, fun x hx => ⟨fun hfx => ?_, fun hxt => ?_⟩⟩
  · by_contra h
    have := hf (not_lt.mp h)
    linarith
  · by_contra h
    have := hf (not_lt.mp h)
    linarith
  · by_contra h
    have := csInf_le hbdd (show x ∈ {x : ℝ | c ≤ f x} from not_lt.mp h)
    linarith

/-- **Helper for Proposition 10.9(d).** The top sum falls by at most the total of the entries' falls:
`topSum m y − Σ (y p − x p)⁺ ≤ topSum m x`. -/
theorem topSum_sub_le (m : ℕ) (hm : m ≤ Fintype.card ι) (x y : ι → ℝ) :
    topSum m y - ∑ p, max (y p - x p) 0 ≤ topSum m x := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq m y hm
  have h1 := blind_le_topSum m x A hA
  have h2 : ∑ p ∈ A, (y p - x p) ≤ ∑ p ∈ A, max (y p - x p) 0 := Finset.sum_le_sum fun p _ => le_max_left _ _
  have h3 : ∑ p ∈ A, max (y p - x p) 0 ≤ ∑ p, max (y p - x p) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun p _ _ => le_max_right _ _
  rw [Finset.sum_sub_distrib] at h2
  linarith

/-- **Proposition 10.9(d), custody alone does not change the build.** If every party's own margin outside covers what
refusing it can save in the adversary's term, `γ (ib − λ_A p)⁺ ≤ λ_H p · uo p − u p`, serving all minimizes the hazard,
for any demands and records. (Not stated here: at `f_out = 1`, `uo = u + γ`, and `λ_H = 1` the premise holds for every
`λ_A ≥ 0` when `ib ≤ 1`.) -/
theorem serve_all_least_of_margin (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib : ℝ) (lamA lamH u uo D e : ι → ℝ)
    (hg : 0 ≤ g) (he : ∀ p, e p ≤ D p)
    (hmargin : ∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) :
    riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  show topSum m (fun p => g * (ib * D p + lamA p * (D p - D p))) + ∑ p, (u p * D p + lamH p * uo p * (D p - D p)) ≤
    topSum m (fun p => g * (ib * e p + lamA p * (D p - e p))) + ∑ p, (u p * e p + lamH p * uo p * (D p - e p))
  have h1 := topSum_sub_le m hm (fun p => g * (ib * e p + lamA p * (D p - e p)))
    (fun p => g * (ib * D p + lamA p * (D p - D p)))
  have h2 : ∑ p, max (g * (ib * D p + lamA p * (D p - D p)) - g * (ib * e p + lamA p * (D p - e p))) 0 ≤
      ∑ p, ((u p * e p + lamH p * uo p * (D p - e p)) - (u p * D p + lamH p * uo p * (D p - D p))) := by
    apply Finset.sum_le_sum
    intro p _
    have hDe : 0 ≤ D p - e p := sub_nonneg.mpr (he p)
    have hm1 := hmargin p
    have hk1 : g * (ib - lamA p) ≤ g * max (ib - lamA p) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hg
    have hk2 : 0 ≤ g * max (ib - lamA p) 0 := mul_nonneg hg (le_max_right _ _)
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_right hm1 hDe, mul_le_mul_of_nonneg_right hk1 hDe]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ lamH p * uo p - u p) hDe]
  rw [Finset.sum_sub_distrib] at h2
  linarith

end Veil.Install
