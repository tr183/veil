/-
veil: Section 7's newer propositions, Sections 12 and 13's relief, fallbacks and attacks (wave 2, package W10).
PROOFS, 5 December 2026.
The definitions and statements are those of statements/Panels3_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
What is here: Propositions 7.6 (seats drawn by weight, one for a unit), 7.13 (authorizers who know the panel),
7.11 (a seat that fears loss), 7.4 (plants passed on command: certificates on `π⁰`, the anytime-valid bound, the
closing test, the doubled share), 7.7 (a panel that acts on `k − r` of `k`), 7.8 (a seat's rate on planted legitimate
requests), 7.9 (a pool after suspensions), Proposition 7.5's main claim for every panel size, the hold's feasibility
condition; Propositions 12.2, 12.3 and 12.12 to 12.15 (relief owed by a date, a fallback chosen on what the outage shows, reviewer
slots matched to deadlines); Propositions 13.9, 13.12 and 13.3, 13.13 and 13.15 to 13.17; Group K's count of double signers and
Group J's Appendix D slack; and the worked numbers that follow each.
Model. Panels as in `Veil.Panels` (any joint law of the seats' answers in each round state, finitely many states);
streams of plants, requests and members as processes of `Veil.Ledger` (histories newest first, laws given the past),
on which Ville's inequality is `Veil.Guarantee.ville_first_crossing`; one result (Proposition 13.13) on a probability
measure. Chances are real numbers; numbers needing exp, log or real powers are pinned by interval bounds.
-/
import Veil.Panels
import Veil.Guarantee
import Veil.Levers
import Veil.Defenses
import Veil.Bottleneck
import Veil.Round

open scoped BigOperators

/-! ## Part P719 -/

namespace Veil.Panels3

open Veil.Panels (plantPass plantMoment attemptPass qbarK weight_le count_subsets)

/-! ## Propositions 7.4 and 7.9: certificates on what conduct on plants cannot move -/

/-- (definition) The chance that every seat of the set `S` is honest (outside `Adv`) and passes a planted item whose
answers have the law `Q`: the per-state quantity behind `π⁰_j` of Proposition 7.4. -/
noncomputable def plantPass0 {N : ℕ} (Q : (Fin N → Bool) → ℝ) (Adv S : Finset (Fin N)) : ℝ :=
  if Disjoint S Adv then plantPass Q S else 0

/-- (definition) The moment `π⁰_j` of Proposition 7.4: the chance that `j` distinct seats, drawn uniformly without
replacement from the `N` seats, are all honest and all pass a planted item, averaged over the round states. -/
noncomputable def plantMoment0 {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass0 (Q ω) (Adv ω) S) /
    (N.choose j : ℝ))

/-- (definition) The envelope `V_j(x) = Σ_{i ≤ j} C(j, i)·q̄^(j − i)·x_i` of Proposition 7.4. -/
noncomputable def envV (qb : ℝ) (j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * qb ^ (j - i) * x i

/-- (definition) The moment `π_j` on a sub-pool `R` of the seats (Proposition 7.9): the chance that `j` distinct
seats drawn uniformly without replacement from `R` all pass a planted item, averaged over the round states. -/
noncomputable def poolMoment {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard j, plantPass (Q ω) S) / (R.card.choose j : ℝ))

/-- (definition) The moment `π⁰_j` on a sub-pool `R`: `j` distinct seats of `R`, all honest and all passing. -/
noncomputable def poolMoment0 {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (j : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard j, plantPass0 (Q ω) (Adv ω) S) / (R.card.choose j : ℝ))

/-- (definition) The chance that a deliberate attempt passes a panel of `k` distinct seats drawn uniformly without
replacement from the sub-pool `R`, as `Veil.Panels.attemptPass` for the whole pool. -/
noncomputable def poolAttempt {Ω : Type*} [Fintype Ω] {N : ℕ} (R : Finset (Fin N)) (k : ℕ) (w : Ω → ℝ)
    (Q : Ω → (Fin N → Bool) → ℝ) (Adv : Ω → Finset (Fin N)) : ℝ :=
  ∑ ω, w ω * ((∑ S ∈ R.powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (R.card.choose k : ℝ))

/-- (helper) Grouping the panels `S ⊆ R` of `k` seats by their part outside `B`: for `F ≥ 0`,
`Σ_S F(S \ B) ≤ Σ_{j ≤ k} C(|B ∩ R|, k − j)·Σ_{T ⊆ R, |T| = j} F T`. -/
theorem p719_sum_sdiff_le_on {N : ℕ} (R : Finset (Fin N)) (F : Finset (Fin N) → ℝ) (hF : ∀ T, 0 ≤ F T)
    (B : Finset (Fin N)) (k : ℕ) :
    ∑ S ∈ R.powersetCard k, F (S \ B) ≤
      ∑ j ∈ Finset.range (k + 1), ((B ∩ R).card.choose (k - j) : ℝ) * ∑ T ∈ R.powersetCard j, F T := by
  have hA : ∀ S ∈ R.powersetCard k, (S \ B).card ∈ Finset.range (k + 1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_range]
    have := Finset.card_sdiff_add_card_inter S B
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply Finset.sum_le_sum
  intro j _
  have hB : ∀ S ∈ (R.powersetCard k).filter (fun S => (S \ B).card = j), S \ B ∈ R.powersetCard j := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset.trans hS.1.1, hS.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  refine le_trans (Finset.sum_le_sum (g := fun _ => F T) fun S hS => le_of_eq ?_) ?_
  · rw [(Finset.mem_filter.1 hS).2]
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hF T)
    rw [← Finset.card_powersetCard]
    norm_cast
    apply Finset.card_le_card_of_injOn (fun S => S ∩ B)
    · intro S hS
      have hS' := Finset.mem_coe.1 hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      dsimp only
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [Finset.mem_inter] at hi ⊢
        exact ⟨hi.2, hS'.1.1.1 hi.1⟩
      · have := Finset.card_sdiff_add_card_inter S B
        omega
    · intro S₁ h₁ S₂ h₂ he
      have h₁' := Finset.mem_coe.1 h₁
      have h₂' := Finset.mem_coe.1 h₂
      rw [Finset.mem_filter] at h₁' h₂'
      have he' : S₁ ∩ B = S₂ ∩ B := he
      calc S₁ = S₁ \ B ∪ S₁ ∩ B := (Finset.sdiff_union_inter S₁ B).symm
        _ = S₂ \ B ∪ S₂ ∩ B := by rw [h₁'.2, h₂'.2, he']
        _ = S₂ := Finset.sdiff_union_inter S₂ B

/-- (helper) The averaged form on a sub-pool `R` of `M = |R|` seats, at most `A` of them in `B`: for `F ≥ 0` and
`k ≤ M`, `avg_{|S| = k} F(S \ B) ≤ Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·avg_{|T| = j} F T` with `q̄_k = A/(M − k + 1)`. -/
theorem p719_avg_sdiff_le {N : ℕ} (R : Finset (Fin N)) (A k : ℕ) (F : Finset (Fin N) → ℝ) (hF : ∀ T, 0 ≤ F T)
    (B : Finset (Fin N)) (hB : (B ∩ R).card ≤ A) (hk : k ≤ R.card) :
    (∑ S ∈ R.powersetCard k, F (S \ B)) / (R.card.choose k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) *
        ((∑ T ∈ R.powersetCard j, F T) / (R.card.choose j : ℝ)) := by
  have hCk : (0 : ℝ) < (R.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h1 := p719_sum_sdiff_le_on R F hF B k
  refine le_trans (div_le_div_of_nonneg_right h1 hCk.le) ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hCj : (0 : ℝ) < (R.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
  have hG : 0 ≤ ∑ T ∈ R.powersetCard j, F T := Finset.sum_nonneg fun T _ => hF T
  have hwt := weight_le R.card A k j (B ∩ R).card hB hjk hk
  have hr : ((B ∩ R).card.choose (k - j) : ℝ) / (R.card.choose k : ℝ) ≤
      (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) / (R.card.choose j : ℝ) := by
    rw [div_le_div_iff₀ hCk hCj]
    exact hwt
  calc ((B ∩ R).card.choose (k - j) : ℝ) * (∑ T ∈ R.powersetCard j, F T) / (R.card.choose k : ℝ)
      = ((B ∩ R).card.choose (k - j) : ℝ) / (R.card.choose k : ℝ) * ∑ T ∈ R.powersetCard j, F T := by ring
    _ ≤ (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) / (R.card.choose j : ℝ) * ∑ T ∈ R.powersetCard j, F T :=
        mul_le_mul_of_nonneg_right hr hG
    _ = (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) * ((∑ T ∈ R.powersetCard j, F T) / (R.card.choose j : ℝ)) := by
        ring

/-- (helper) A per-state bound by a combination of per-state terms averages to the same combination of the averages. -/
theorem p719_average {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (c : ℕ → ℝ)
    (Y : ℕ → Ω → ℝ) (k : ℕ) (h : ∀ ω, X ω ≤ ∑ j ∈ Finset.range (k + 1), c j * Y j ω) :
    ∑ ω, w ω * X ω ≤ ∑ j ∈ Finset.range (k + 1), c j * ∑ ω, w ω * Y j ω := by
  calc ∑ ω, w ω * X ω ≤ ∑ ω, w ω * ∑ j ∈ Finset.range (k + 1), c j * Y j ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
    _ = ∑ j ∈ Finset.range (k + 1), c j * ∑ ω, w ω * Y j ω := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring

/-- (helper) `plantPass` is nonnegative. -/
theorem p719_plantPass_nonneg {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) (S : Finset (Fin N)) :
    0 ≤ plantPass Q S :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hQ σ) (by split_ifs <;> norm_num)

/-- (helper) `plantPass0` is nonnegative. -/
theorem p719_plantPass0_nonneg {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) (Adv S : Finset (Fin N)) :
    0 ≤ plantPass0 Q Adv S := by
  unfold plantPass0
  split_ifs
  · exact p719_plantPass_nonneg Q hQ S
  · exact le_refl 0

/-- (helper) More seats that must pass can only lower the chance that all pass. -/
theorem p719_plantPass_anti {N : ℕ} (Q : (Fin N → Bool) → ℝ) (hQ : ∀ σ, 0 ≤ Q σ) (S T : Finset (Fin N))
    (hTS : T ⊆ S) : plantPass Q S ≤ plantPass Q T := by
  unfold plantPass
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ (hQ σ)
  split_ifs with h1 h2 <;> first | exact absurd (fun i hi => h1 i (hTS hi)) h2 | norm_num

/-- (helper) A panel's attempt condition is the plant condition on its honest part: the seats of `S` outside `Adv`
all pass exactly when `S \ Adv` all pass, and `S \ Adv` is honest, so its `plantPass` is its `plantPass0`. -/
theorem p719_attempt_eq {N : ℕ} (Q : (Fin N → Bool) → ℝ) (Adv S : Finset (Fin N)) :
    ∑ σ, Q σ * (if ∀ i ∈ S, i ∉ Adv → σ i = true then 1 else 0) = plantPass0 Q Adv (S \ Adv) := by
  unfold plantPass0
  simp only [Finset.sdiff_disjoint, ↓reduceIte]
  unfold plantPass
  apply Finset.sum_congr rfl
  intro σ _
  have hiff : (∀ i ∈ S, i ∉ Adv → σ i = true) ↔ ∀ i ∈ S \ Adv, σ i = true := by
    simp only [Finset.mem_sdiff, and_imp]
  rw [if_congr hiff rfl rfl]

/-- **Proposition 7.4(a), first inequality.** Seats that are all honest and all pass all pass: `π⁰_j ≤ π_j`, whatever
the adversarial seats answer on plants (their answers are coordinates of the arbitrary law `Q`). -/
theorem p719_pi0_le_pi {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) :
    plantMoment0 N j w Q Adv ≤ plantMoment N j w Q := by
  unfold plantMoment0 plantMoment
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro S _
  unfold plantPass0
  split_ifs
  · exact le_refl _
  · exact p719_plantPass_nonneg _ (hQ ω) S

/-- **Proposition 7.4(a), second inequality.** Under the premises of Proposition 7.3 (`Veil.Panels.draws_le`: any
joint law of the seats' answers in each state, at most `A` adversarial seats, `j ≤ N`), and whatever the adversarial
seats do on plants, `π_j ≤ V_j(π⁰) = Σ_{i ≤ j} C(j, i)·q̄_j^(j − i)·π⁰_i` with `q̄_j = A/(N − j + 1)`. -/
theorem p719_pi_le_env {Ω : Type*} [Fintype Ω] (N A j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A)
    (hj : j ≤ N) :
    plantMoment N j w Q ≤ envV (qbarK N A j) j (fun i => plantMoment0 N i w Q Adv) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
  have hstate : ∀ ω, (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) S) / (N.choose j : ℝ) ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * qbarK N A j ^ (j - i) *
        ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard i, plantPass0 (Q ω) (Adv ω) T) /
          (N.choose i : ℝ)) := by
    intro ω
    have hle : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) S ≤
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass0 (Q ω) (Adv ω) (S \ Adv ω) := by
      apply Finset.sum_le_sum
      intro S _
      rw [← p719_attempt_eq]
      calc plantPass (Q ω) S ≤ plantPass (Q ω) (S \ Adv ω) :=
            p719_plantPass_anti _ (hQ ω) S _ Finset.sdiff_subset
        _ = _ := by
            unfold plantPass
            apply Finset.sum_congr rfl
            intro σ _
            have hiff : (∀ i ∈ S \ Adv ω, σ i = true) ↔ ∀ i ∈ S, i ∉ Adv ω → σ i = true := by
              simp only [Finset.mem_sdiff, and_imp]
            rw [if_congr hiff rfl rfl]
    have hB : (Adv ω ∩ Finset.univ).card ≤ A := by rw [Finset.inter_univ]; exact hA ω
    have h2 := p719_avg_sdiff_le Finset.univ A j (plantPass0 (Q ω) (Adv ω))
      (p719_plantPass0_nonneg _ (hQ ω) _) (Adv ω) hB (by rw [hcard]; exact hj)
    rw [hcard] at h2
    exact le_trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)) h2
  unfold plantMoment envV plantMoment0
  exact p719_average w hw _ (fun i => (j.choose i : ℝ) * qbarK N A j ^ (j - i)) _ j hstate

/-- **Proposition 7.4(a), the bound of Proposition 7.3(a) with `π⁰_j`.** Under the premises of
`Veil.Panels.draws_le`, all `k` seats of the panel pass a deliberate attempt with chance at most
`Σ_{j ≤ k} C(k, j)·q̄_k^(k − j)·π⁰_j`, whatever the adversarial seats do on plants. -/
theorem p719_attempt_le_pi0 {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hA : ∀ ω, (Adv ω).card ≤ A)
    (hk : k ≤ N) :
    attemptPass N k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * plantMoment0 N j w Q Adv := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
  have hstate : ∀ ω, (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (N.choose k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) *
        ((∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass0 (Q ω) (Adv ω) T) /
          (N.choose j : ℝ)) := by
    intro ω
    rw [Finset.sum_congr rfl (fun S _ => p719_attempt_eq (Q ω) (Adv ω) S)]
    have hB : (Adv ω ∩ Finset.univ).card ≤ A := by rw [Finset.inter_univ]; exact hA ω
    have h2 := p719_avg_sdiff_le Finset.univ A k (plantPass0 (Q ω) (Adv ω))
      (p719_plantPass0_nonneg _ (hQ ω) _) (Adv ω) hB (by rw [hcard]; exact hk)
    rw [hcard] at h2
    exact h2
  unfold attemptPass plantMoment0
  exact p719_average w hw _ (fun j => (k.choose j : ℝ) * qbarK N A k ^ (k - j)) _ k hstate

/-- **Proposition 7.4, what no conduct on plants moves.** `π⁰_j` depends only on the honest seats' answers: two laws
that give every set of honest seats the same chance of all passing (however the adversarial seats answer) have the
same `π⁰_j`. -/
theorem p719_pi0_conduct_free {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q Q' : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N))
    (h : ∀ ω (S : Finset (Fin N)), Disjoint S (Adv ω) → plantPass (Q ω) S = plantPass (Q' ω) S) :
    plantMoment0 N j w Q Adv = plantMoment0 N j w Q' Adv := by
  unfold plantMoment0
  apply Finset.sum_congr rfl
  intro ω _
  congr 2
  apply Finset.sum_congr rfl
  intro S _
  unfold plantPass0
  split_ifs with hd
  · exact h ω S hd
  · rfl

/-- (helper) `q̄_j ≤ q̄_k` for `j ≤ k ≤ N`. -/
theorem p719_qbarK_mono (N A j k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) : qbarK N A j ≤ qbarK N A k := by
  unfold qbarK
  have h1 : (0 : ℝ) < (N : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have h2 : (N : ℝ) - k + 1 ≤ (N : ℝ) - j + 1 := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h1 h2

/-- (helper) `V_j` rises with the share, for `x ≥ 0`. -/
theorem p719_envV_mono_q (j : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    envV a j x ≤ envV b j x := by
  unfold envV
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (hx i)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (Nat.cast_nonneg _)

/-- **Proposition 7.4(c), the step "since `V_j` has nonnegative coefficients".** `V_j` rises with each `x_i`: valid
bounds `U ≥ π⁰` give `V_j(π⁰) ≤ V_j(U)`. -/
theorem p719_envV_mono_x (qb : ℝ) (hq : 0 ≤ qb) (j : ℕ) (x x' : ℕ → ℝ) (h : ∀ i, x i ≤ x' i) :
    envV qb j x ≤ envV qb j x' := by
  unfold envV
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))

/-- (helper) `Σ_{j=i}^{k} C(k, j)·C(j, i)·a^(k − j)·a^(j − i) = C(k, i)·(2a)^(k − i)`. -/
theorem p719_inner (k i : ℕ) (hi : i ≤ k) (a : ℝ) :
    ∑ j ∈ Finset.Ico i (k + 1), (k.choose j : ℝ) * ((j.choose i : ℝ) * a ^ (k - j) * a ^ (j - i)) =
      (k.choose i : ℝ) * (2 * a) ^ (k - i) := by
  have hterm : ∀ j ∈ Finset.Ico i (k + 1), (k.choose j : ℝ) * ((j.choose i : ℝ) * a ^ (k - j) * a ^ (j - i)) =
      (k.choose i : ℝ) * a ^ (k - i) * ((k - i).choose (j - i) : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 hj.2
    have hc : (k.choose j : ℝ) * (j.choose i : ℝ) = (k.choose i : ℝ) * ((k - i).choose (j - i) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := k) hj.1
    have hp : a ^ (k - j) * a ^ (j - i) = a ^ (k - i) := by
      rw [← pow_add]
      congr 1
      omega
    calc (k.choose j : ℝ) * ((j.choose i : ℝ) * a ^ (k - j) * a ^ (j - i))
        = ((k.choose j : ℝ) * (j.choose i : ℝ)) * (a ^ (k - j) * a ^ (j - i)) := by ring
      _ = _ := by rw [hc, hp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have hs : ∑ l ∈ Finset.range (k + 1 - i), (((k - i).choose (i + l - i) : ℕ) : ℝ) = 2 ^ (k - i) := by
    have h1 : k + 1 - i = (k - i) + 1 := by omega
    rw [h1]
    have h2 : ∀ l ∈ Finset.range (k - i + 1), (((k - i).choose (i + l - i) : ℕ) : ℝ) =
        (((k - i).choose l : ℕ) : ℝ) := by
      intro l _
      rw [Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl h2]
    exact_mod_cast Nat.sum_range_choose (k - i)
  rw [hs, mul_pow]
  ring

/-- **Proposition 7.4(d), the identity.** `Σ_{j ≤ k} C(k, j)·a^(k − j)·V_j^a(x) = Σ_{i ≤ k} C(k, i)·(2a)^(k − i)·x_i`,
`V^a` the envelope at the share `a`. -/
theorem p719_env_identity (k : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ (k - j) * envV a j x =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * a) ^ (k - i) * x i := by
  unfold envV
  have hL : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ (k - j) *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a ^ (j - i) * x i =
      ∑ j ∈ Finset.Ico 0 (k + 1), ∑ i ∈ Finset.Ico 0 (j + 1),
        (k.choose j : ℝ) * ((j.choose i : ℝ) * a ^ (k - j) * a ^ (j - i)) * x i := by
    rw [← Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.range_eq_Ico, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, ← Finset.sum_Ico_Ico_comm, ← Finset.range_eq_Ico]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.sum_mul, p719_inner k i hik a]

/-- **Proposition 7.4(d).** For `x ≥ 0` and shares `q_j` with `0 ≤ q_j ≤ b` for `j ≤ k` (in the paper
`q_j = q̄_j ≤ q̄_k = b`, `p719_qbarK_mono`):
`Σ_{j ≤ k} C(k, j)·b^(k − j)·V_j(x) ≤ Σ_{i ≤ k} C(k, i)·(2b)^(k − i)·x_i`, `V_j` taken at `q_j`. -/
theorem p719_env_double (k : ℕ) (q : ℕ → ℝ) (b : ℝ) (hq0 : ∀ j ≤ k, 0 ≤ q j) (hqb : ∀ j ≤ k, q j ≤ b)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * b ^ (k - j) * envV (q j) j x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * b) ^ (k - i) * x i := by
  have hb : 0 ≤ b := (hq0 0 (Nat.zero_le k)).trans (hqb 0 (Nat.zero_le k))
  rw [← p719_env_identity k b x]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact mul_le_mul_of_nonneg_left (p719_envV_mono_q j (q j) b (hq0 j hjk) (hqb j hjk) x hx)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _))

/-- **Proposition 7.4(d), at the paper's shares.** With `q̄_j = A/(N − j + 1)` and `k ≤ N`, the class charged at
`Σ_i C(k, i)·(2q̄_k)^(k − i)·U_i` covers `Σ_j C(k, j)·q̄_k^(k − j)·V_j(U)` for `U ≥ 0`. -/
theorem p719_env_double_qbar (N A k : ℕ) (hk : k ≤ N) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK N A k ^ (k - j) * envV (qbarK N A j) j x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * qbarK N A k) ^ (k - i) * x i := by
  apply p719_env_double k (fun j => qbarK N A j) (qbarK N A k) _ _ x hx
  · intro j hj
    unfold qbarK
    apply div_nonneg (Nat.cast_nonneg _)
    have : (j : ℝ) ≤ N := by exact_mod_cast hj.trans hk
    linarith
  · intro j hj
    exact p719_qbarK_mono N A j k hj hk

/-! ### Proposition 7.4(b) and (c): the anytime-valid bound and the closing test, on the tree of `Veil.Ledger` -/

section Bet

variable {α : Type}

/-- (definition) The betting process of Proposition 7.4(b): `M_n(x) = Π_{i ≤ n} (1 + λ_i·(x − Y_i))` along a history
(newest plant first), the score `Y h y` of the plant that extends `h` by `y`, and `λ h` chosen on the past `h`. -/
noncomputable def betM (Y : List α → α → ℝ) (lam : List α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 1
  | y :: h => betM Y lam x h * (1 + lam h * (x - Y h y))

/-- (definition) The bound `U_n = min(1, inf{x : M_i(x) ≥ 1/δ for some i ≤ n})` of Proposition 7.4(b), the infimum
taken over `x ∈ [0, 1]` and over the prefixes in time (suffixes of the list) of the history; the `1` stands for the
infimum of the empty set. -/
noncomputable def betU (Y : List α → α → ℝ) (lam : List α → ℝ) (δ : ℝ) (h : List α) : ℝ :=
  sInf ({1} ∪ {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ ∃ h', h' <:+ h ∧ 1 / δ ≤ betM Y lam x h'})

/-- (helper) For scores in `[0, 1]` and `λ ∈ [0, 1]`, `M(x)` is nonnegative and rises with `x ≥ 0`. -/
theorem p719_betM_mono (Y : List α → α → ℝ) (lam : List α → ℝ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1)
    (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (x x' : ℝ) (hx : 0 ≤ x) (hxx : x ≤ x') :
    ∀ h, 0 ≤ betM Y lam x h ∧ betM Y lam x h ≤ betM Y lam x' h := by
  intro h
  induction h with
  | nil => simp [betM]
  | cons y h ih =>
    simp only [betM]
    have hf0 : 0 ≤ 1 + lam h * (x - Y h y) := by
      have := hY h y; have := hlam h; nlinarith
    have hf : 1 + lam h * (x - Y h y) ≤ 1 + lam h * (x' - Y h y) := by
      have := hlam h; nlinarith
    exact ⟨mul_nonneg ih.1 hf0, mul_le_mul ih.2 hf hf0 (ih.1.trans ih.2)⟩

/-- **Proposition 7.4(b), Ville's inequality.** Let each plant's score `Y ∈ [0, 1]` have, given the past, mean at
least `π⁰ ∈ [0, 1]` (the chance that `j` distinct seats among those drawn all pass is at least the chance that they are
all honest and all pass, which is `π⁰_j` under the premise of (b)), and let each `λ ∈ [0, 1]` be chosen on the past.
Then `M_n(π⁰)` reaches `1/δ` within any number of plants with chance at most `δ`. -/
theorem p719_bet_ville [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam : List α → ℝ) (p0 δ : ℝ)
    (hδ : 0 < δ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1) (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (hp0 : 0 ≤ p0)
    (hmean : ∀ h, Veil.Reach P h → p0 ≤ ∑ y, P.law h y * Y h y) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (1 / δ ≤ betM Y lam p0 (y :: h))) n [] ≤ δ := by
  have hc : (0 : ℝ) < 1 / δ := by positivity
  have h1 := Veil.Guarantee.ville_first_crossing P (betM Y lam p0) (1 / δ) hc
    (fun h _ => (p719_betM_mono Y lam hY hlam p0 p0 hp0 le_rfl h).1) ?_ n [] trivial
  · simpa [betM] using h1
  · intro h hr
    simp only [betM]
    have hM := (p719_betM_mono Y lam hY hlam p0 p0 hp0 le_rfl h).1
    have e : ∀ y, P.law h y * (betM Y lam p0 h * (1 + lam h * (p0 - Y h y))) =
        betM Y lam p0 h * (1 + lam h * p0) * P.law h y - betM Y lam p0 h * lam h * (P.law h y * Y h y) :=
      fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total]
    have hm := hmean h hr
    have hl := hlam h
    nlinarith [mul_nonneg hM hl.1]

/-- **Proposition 7.4(b), the deterministic part: off the event.** If `M_i(π⁰) < 1/δ` at every prefix of the history,
`U ≥ π⁰`: every value rejected exceeds `π⁰`, since `M(x)` rises with `x`. -/
theorem p719_betU_ge (Y : List α → α → ℝ) (lam : List α → ℝ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1)
    (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (δ p0 : ℝ) (hp1 : p0 ≤ 1) (h : List α)
    (hclean : ∀ h', h' <:+ h → betM Y lam p0 h' < 1 / δ) :
    p0 ≤ betU Y lam δ h := by
  unfold betU
  apply le_csInf ⟨1, Or.inl rfl⟩
  intro b hb
  rcases hb with hb | ⟨hb0, _, h', hsuf, hcross⟩
  · rw [Set.mem_singleton_iff] at hb; rw [hb]; exact hp1
  · by_contra hlt
    rw [not_le] at hlt
    have := (p719_betM_mono Y lam hY hlam b p0 hb0 hlt.le h').2
    linarith [hclean h' hsuf]

/-- **Proposition 7.4(b), the deterministic part: `U_n` never rises.** The values rejected only accumulate along the
history. -/
theorem p719_betU_anti (Y : List α → α → ℝ) (lam : List α → ℝ) (δ : ℝ) (h h₂ : List α) (hsuf : h <:+ h₂) :
    betU Y lam δ h₂ ≤ betU Y lam δ h := by
  unfold betU
  apply csInf_le_csInf
  · refine ⟨0, fun b hb => ?_⟩
    rcases hb with hb | ⟨hb0, _⟩
    · rw [Set.mem_singleton_iff] at hb; rw [hb]; norm_num
    · exact hb0
  · exact ⟨1, Or.inl rfl⟩
  · intro b hb
    rcases hb with hb | ⟨hb0, hb1, h', hs, hc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨hb0, hb1, h', hs.trans hsuf, hc⟩

/-- (helper) A chance of harm within `n` rounds is at most one. -/
theorem p719_harmWithin_le_one [Fintype α] (P : Veil.Process α) (harm : List α → α → Bool) :
    ∀ n h, Veil.harmWithin P harm n h ≤ 1 := by
  intro n
  induction n with
  | zero => intro h; simp [Veil.harmWithin]
  | succ n ih =>
    intro h
    simp only [Veil.harmWithin]
    calc ∑ x, P.law h x * (if harm h x = true then 1 else Veil.harmWithin P harm n (x :: h))
        ≤ ∑ x, P.law h x * 1 := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by split_ifs; exact le_rfl; exact ih _) (P.nonneg h x)
      _ = 1 := by simp [P.total]

/-- (helper) An event each of whose occurrences follows a crossing of `c` by `M` at some nonempty prefix has, from a
history with no crossing yet, at most the chance of a crossing. -/
theorem p719_harm_le_cross [Fintype α] (P : Veil.Process α) (M : List α → ℝ) (c : ℝ)
    (harm : List α → α → Bool)
    (himp : ∀ h y, harm h y = true → ∃ h', h' <:+ (y :: h) ∧ h' ≠ [] ∧ c ≤ M h') :
    ∀ n h, (∀ h', h' <:+ h → h' ≠ [] → M h' < c) →
      Veil.harmWithin P harm n h ≤ Veil.harmWithin P (fun h y => decide (c ≤ M (y :: h))) n h := by
  intro n
  induction n with
  | zero => intro h _; simp [Veil.harmWithin]
  | succ n ih =>
    intro h hclean
    simp only [Veil.harmWithin]
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg h y)
    by_cases hc : c ≤ M (y :: h)
    · have : decide (c ≤ M (y :: h)) = true := decide_eq_true hc
      simp only [this, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact p719_harmWithin_le_one P harm n _
    · have hclean' : ∀ h', h' <:+ (y :: h) → h' ≠ [] → M h' < c := by
        intro h' hs hne
        rcases List.suffix_cons_iff.1 hs with he | hs'
        · rw [he]; exact lt_of_not_ge hc
        · exact hclean h' hs' hne
      have hh : harm h y = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        obtain ⟨h', hs, hne', hc'⟩ := himp h y hne
        exact absurd hc' (not_le.2 (hclean' h' hs hne'))
      have : decide (c ≤ M (y :: h)) = false := decide_eq_false hc
      simp only [this, hh, Bool.false_eq_true, ↓reduceIte]
      exact ih (y :: h) hclean'

/-- **Proposition 7.4(b).** Under the premises of `p719_bet_ville`, with `0 < δ`, the bound `U_n` falls below `π⁰` at
some plant within any horizon with chance at most `δ`: `U_n ≥ π⁰` for every `n` except with chance at most `δ`. -/
theorem p719_cert_valid [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam : List α → ℝ) (p0 δ : ℝ)
    (hδ : 0 < δ) (hY : ∀ h y, 0 ≤ Y h y ∧ Y h y ≤ 1) (hlam : ∀ h, 0 ≤ lam h ∧ lam h ≤ 1) (hp0 : 0 ≤ p0)
    (hp1 : p0 ≤ 1) (hmean : ∀ h, Veil.Reach P h → p0 ≤ ∑ y, P.law h y * Y h y) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (betU Y lam δ (y :: h) < p0)) n [] ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (p719_harmWithin_le_one P _ n []).trans hδ1
  rw [not_le] at hδ1
  refine le_trans (p719_harm_le_cross P (betM Y lam p0) (1 / δ) _ ?_ n [] ?_)
    (p719_bet_ville P Y lam p0 δ hδ hY hlam hp0 hmean n)
  · intro h y hlt
    rw [decide_eq_true_iff] at hlt
    by_contra hno
    have hclean : ∀ h', h' <:+ (y :: h) → betM Y lam p0 h' < 1 / δ := by
      intro h' hs
      by_cases hne : h' = []
      · rw [hne]; simp only [betM]; rw [lt_div_iff₀ hδ]; linarith
      · by_contra hge
        exact hno ⟨h', hs, hne, not_lt.1 hge⟩
    exact absurd (p719_betU_ge Y lam hY hlam δ p0 hp1 (y :: h) hclean) (not_le.2 hlt)
  · intro h' hs hne
    exact absurd (List.suffix_nil.1 hs) hne

/-- (definition) The closing test of Proposition 7.4(c): `Π_i (1 + λ'_i·(Y_i − v_i))`, `v_i = V_j(U)` before plant
`i`, stopped (factor `1`) from the first plant before which the held bounds are not valid (`valid h = false`). -/
noncomputable def closeM (Y : List α → α → ℝ) (lam v : List α → ℝ) (valid : List α → Bool) : List α → ℝ
  | [] => 1
  | y :: h => closeM Y lam v valid h * (if valid h then 1 + lam h * (Y h y - v h) else 1)

/-- **Proposition 7.4(c).** Let scores `Y ≥ 0`, values `v` and `λ'` with `λ' ≥ 0` and `λ'·v ≤ 1` (`λ' ∈ [0, 1/v]`) be chosen on the past, and let each
plant's mean score be at most `v` whenever the bounds held before it are valid (by (a) and
`p719_envV_mono_x`, its chance is at most `V_j(π⁰) ≤ V_j(U)`). Then the test reaches `1/α` while the bounds hold, within
any number of plants, with chance at most `α`. -/
theorem p719_close_ville [Fintype α] (P : Veil.Process α) (Y : List α → α → ℝ) (lam v : List α → ℝ)
    (valid : List α → Bool) (al : ℝ) (hal : 0 < al) (hY : ∀ h y, 0 ≤ Y h y)
    (hlam : ∀ h, 0 ≤ lam h ∧ lam h * v h ≤ 1)
    (hmean : ∀ h, Veil.Reach P h → valid h = true → ∑ y, P.law h y * Y h y ≤ v h) (n : ℕ) :
    Veil.harmWithin P (fun h y => decide (1 / al ≤ closeM Y lam v valid (y :: h))) n [] ≤ al := by
  have hc : (0 : ℝ) < 1 / al := by positivity
  have hM0 : ∀ h, 0 ≤ closeM Y lam v valid h := by
    intro h
    induction h with
    | nil => simp [closeM]
    | cons y h ih =>
      simp only [closeM]
      apply mul_nonneg ih
      split_ifs
      · have := hlam h; have := hY h y; nlinarith
      · norm_num
  have h1 := Veil.Guarantee.ville_first_crossing P (closeM Y lam v valid) (1 / al) hc (fun h _ => hM0 h) ?_ n []
    trivial
  · simpa [closeM] using h1
  · intro h hr
    simp only [closeM]
    by_cases hval : valid h = true
    · simp only [hval, ↓reduceIte]
      have e : ∀ y, P.law h y * (closeM Y lam v valid h * (1 + lam h * (Y h y - v h))) =
          closeM Y lam v valid h * (1 - lam h * v h) * P.law h y +
            closeM Y lam v valid h * lam h * (P.law h y * Y h y) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        P.total]
      have hm := hmean h hr hval
      have hl := hlam h
      nlinarith [mul_nonneg (hM0 h) hl.1]
    · have hf : valid h = false := by simpa using hval
      simp only [hf]
      simp [← Finset.sum_mul, P.total]

end Bet

/-- (helper) The score of Proposition 7.4(b): with `y` of the `n` seats drawn to see a plant passing,
`C(y, j)/C(n, j)` is the share of the `j`-sets of those seats that all pass. -/
theorem p719_score_eq {n : ℕ} (σ : Fin n → Bool) (j : ℕ) :
    (((Finset.univ.filter fun i => σ i = true).card.choose j : ℕ) : ℝ) / (n.choose j : ℝ) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (if ∀ i ∈ S, σ i = true then (1 : ℝ) else 0)) /
        (n.choose j : ℝ) := by
  rw [count_subsets]

/-! ### Proposition 7.9: a pool after suspensions -/

/-- **Proposition 7.9, the moments.** For seats `R` left after suspensions (any set, fixed before the round's state
is drawn, so that the state's law `w` is the one the plants were certified under), the chance that `j` distinct seats
of `R` all pass a plant is at most `π_j·C(N, j)/C(|R|, j)`. -/
theorem p722_pool_le {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hj : j ≤ R.card) :
    poolMoment R j w Q ≤ plantMoment N j w Q * ((N.choose j : ℝ) / (R.card.choose j : ℝ)) := by
  have hCR : (0 : ℝ) < (R.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hRN : R.card ≤ N := by simpa using Finset.card_le_univ R
  have hCN : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hj.trans hRN)
  unfold poolMoment plantMoment
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  have hsub : ∑ S ∈ R.powersetCard j, plantPass (Q ω) S ≤
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass (Q ω) S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.subset_univ R))
      (fun S _ _ => p719_plantPass_nonneg _ (hQ ω) S)
  rw [div_mul_div_comm, mul_comm (N.choose j : ℝ), ← div_mul_div_comm, div_self hCN.ne', mul_one]
  exact div_le_div_of_nonneg_right hsub hCR.le

/-- **Proposition 7.9, the moments with `π⁰`.** The same with `π⁰_j` of Proposition 7.4. -/
theorem p722_pool0_le {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hj : j ≤ R.card) :
    poolMoment0 R j w Q Adv ≤ plantMoment0 N j w Q Adv * ((N.choose j : ℝ) / (R.card.choose j : ℝ)) := by
  have hCR : (0 : ℝ) < (R.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hRN : R.card ≤ N := by simpa using Finset.card_le_univ R
  have hCN : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (hj.trans hRN)
  unfold poolMoment0 plantMoment0
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  have hsub : ∑ S ∈ R.powersetCard j, plantPass0 (Q ω) (Adv ω) S ≤
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, plantPass0 (Q ω) (Adv ω) S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.subset_univ R))
      (fun S _ _ => p719_plantPass0_nonneg _ (hQ ω) _ S)
  rw [div_mul_div_comm, mul_comm (N.choose j : ℝ), ← div_mul_div_comm, div_self hCN.ne', mul_one]
  exact div_le_div_of_nonneg_right hsub hCR.le

/-- (helper) A moment of a law is at most one. -/
theorem p722_pool_le_one {Ω : Type*} [Fintype Ω] (N j : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hQ : ∀ ω σ, 0 ≤ Q ω σ)
    (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hj : j ≤ R.card) : poolMoment R j w Q ≤ 1 := by
  have hCR : (0 : ℝ) < (R.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  unfold poolMoment
  calc ∑ ω, w ω * ((∑ S ∈ R.powersetCard j, plantPass (Q ω) S) / (R.card.choose j : ℝ))
      ≤ ∑ ω, w ω * 1 := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (hw ω)
        rw [div_le_one hCR]
        calc ∑ S ∈ R.powersetCard j, plantPass (Q ω) S ≤ ∑ S ∈ R.powersetCard j, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro S _
              unfold plantPass
              calc ∑ σ, Q ω σ * (if ∀ i ∈ S, σ i = true then (1 : ℝ) else 0) ≤ ∑ σ, Q ω σ :=
                    Finset.sum_le_sum fun σ _ => by
                      have := hQ ω σ
                      split_ifs <;> nlinarith
                _ = 1 := hQ1 ω
          _ = (R.card.choose j : ℝ) := by simp [Finset.card_powersetCard]
    _ = 1 := by simp [hw1]

/-- **Proposition 7.9, the escape bound.** Under the premises of Proposition 7.3, with the weights and each state's law
summing to one, at most `A` adversarial seats, panels of `k ≤ |R|` drawn from the seats `R` left after suspensions:
an attempt passes with chance at most
`Σ_{j ≤ k} C(k, j)·q̄'_k^(k − j)·min(1, π_j·C(N, j)/C(|R|, j))`, `q̄'_k = A/(|R| − k + 1)`. -/
theorem p722_escape_le {Ω : Type*} [Fintype Ω] (N A k : ℕ) (w : Ω → ℝ) (Q : Ω → (Fin N → Bool) → ℝ)
    (Adv : Ω → Finset (Fin N)) (R : Finset (Fin N)) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hQ : ∀ ω σ, 0 ≤ Q ω σ) (hQ1 : ∀ ω, ∑ σ, Q ω σ = 1) (hA : ∀ ω, (Adv ω).card ≤ A) (hk : k ≤ R.card) :
    poolAttempt R k w Q Adv ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) *
        min 1 (plantMoment N j w Q * ((N.choose j : ℝ) / (R.card.choose j : ℝ))) := by
  have hstate : ∀ ω, (∑ S ∈ R.powersetCard k,
      ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) / (R.card.choose k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) *
        ((∑ T ∈ R.powersetCard j, plantPass (Q ω) T) / (R.card.choose j : ℝ)) := by
    intro ω
    have hle : ∀ S ∈ R.powersetCard k,
        ∑ σ, Q ω σ * (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0) = plantPass (Q ω) (S \ Adv ω) := by
      intro S _
      rw [p719_attempt_eq]
      unfold plantPass0
      simp only [Finset.sdiff_disjoint, ↓reduceIte]
    rw [Finset.sum_congr rfl hle]
    have hB : (Adv ω ∩ R).card ≤ A := (Finset.card_le_card Finset.inter_subset_left).trans (hA ω)
    exact p719_avg_sdiff_le R A k (plantPass (Q ω)) (p719_plantPass_nonneg _ (hQ ω)) (Adv ω) hB hk
  have h1 : poolAttempt R k w Q Adv ≤ ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * qbarK R.card A k ^ (k - j) * poolMoment R j w Q := by
    unfold poolAttempt poolMoment
    exact p719_average w hw _ (fun j => (k.choose j : ℝ) * qbarK R.card A k ^ (k - j)) _ k hstate
  refine h1.trans (Finset.sum_le_sum fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hq : 0 ≤ qbarK R.card A k := by
    unfold qbarK
    apply div_nonneg (Nat.cast_nonneg _)
    have : (k : ℝ) ≤ R.card := by exact_mod_cast hk
    linarith
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
  exact le_min (p722_pool_le_one N j w Q R hw hw1 hQ hQ1 (hjk.trans hk))
    (p722_pool_le N j w Q R hw hQ (hjk.trans hk))

/-! ### Proposition 7.6: seats drawn by weight, one for a unit -/

/-- **Proposition 7.6(a), the seats left.** If the units already drawn (`D`) each hold at most `c` seats, at least
`N' − |D|·c` seats belong to units not yet on the panel. -/
theorem p716_remaining_card {N' : ℕ} {ι : Type*} [DecidableEq ι] (unit : Fin N' → ι) (c : ℕ) (D : Finset ι)
    (hc : ∀ u ∈ D, (Finset.univ.filter (fun i => unit i = u)).card ≤ c) :
    N' - D.card * c ≤ (Finset.univ.filter (fun i => unit i ∉ D)).card := by
  have hU : (Finset.univ.filter (fun i => unit i ∈ D)) =
      D.biUnion (fun u => Finset.univ.filter (fun i => unit i = u)) := by
    ext i
    simp
  have h1 : (Finset.univ.filter (fun i => unit i ∈ D)).card ≤ D.card * c := by
    rw [hU]
    exact Finset.card_biUnion_le_card_mul _ _ _ hc
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N')))
    (fun i => unit i ∈ D)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  obtain ⟨m, hm⟩ : ∃ m, m = D.card * c := ⟨_, rfl⟩
  rw [← hm] at h1 ⊢
  omega

/-- **Proposition 7.6(a).** Let the pool hold `N'` seats in units of at most `c` seats, at most `A` of the seats the
adversary's, and let `j − 1 = |D|` units be on the panel with `(j − 1)·c < N'`. A seat drawn uniformly among the seats of
units not yet on the panel, whatever was drawn or decided before, is the adversary's with chance at most
`q_j = min(1, A/(N' − (j − 1)·c))`. -/
theorem p716_member_share {N' : ℕ} {ι : Type*} [DecidableEq ι] (unit : Fin N' → ι) (c A : ℕ) (D : Finset ι)
    (Adv : Finset (Fin N')) (hc : ∀ u ∈ D, (Finset.univ.filter (fun i => unit i = u)).card ≤ c)
    (hA : Adv.card ≤ A) (hD : D.card * c < N') :
    (((Finset.univ.filter (fun i => unit i ∉ D)) ∩ Adv).card : ℝ) /
        ((Finset.univ.filter (fun i => unit i ∉ D)).card : ℝ) ≤
      min 1 ((A : ℝ) / ((N' : ℝ) - D.card * c)) := by
  set Rem := Finset.univ.filter (fun i => unit i ∉ D)
  have hR := p716_remaining_card unit c D hc
  have hRpos : (0 : ℝ) < (Rem.card : ℝ) := by
    have : 0 < Rem.card := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hD) hR
    exact_mod_cast this
  have hden : ((N' : ℝ) - D.card * c) ≤ (Rem.card : ℝ) := by
    have : ((N' - D.card * c : ℕ) : ℝ) ≤ (Rem.card : ℝ) := by exact_mod_cast hR
    rw [Nat.cast_sub hD.le, Nat.cast_mul] at this
    exact this
  have hdpos : (0 : ℝ) < (N' : ℝ) - D.card * c := by
    have : ((D.card * c : ℕ) : ℝ) < (N' : ℝ) := by exact_mod_cast hD
    push_cast at this
    linarith
  apply le_min
  · rw [div_le_one hRpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  · have hnum : (((Rem ∩ Adv).card : ℕ) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hA
    rw [div_le_div_iff₀ hRpos hdpos]
    calc (((Rem ∩ Adv).card : ℕ) : ℝ) * ((N' : ℝ) - D.card * c) ≤ (A : ℝ) * ((N' : ℝ) - D.card * c) :=
          mul_le_mul_of_nonneg_right hnum hdpos.le
      _ ≤ (A : ℝ) * (Rem.card : ℝ) := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)

section Seq

variable {α : Type}

/-- (definition) The chance, from history `h`, that each of the next `n` members passes: the panel's members drawn
one at a time, `pass h x` the verdict of the member that extends `h` by `x`. -/
noncomputable def allPass [Fintype α] (P : Veil.Process α) (pass : List α → α → Bool) : ℕ → List α → ℝ
  | 0, _ => 1
  | n + 1, h => ∑ x, P.law h x * (if pass h x then allPass P pass n (x :: h) else 0)

/-- (helper) The chance that all pass is nonnegative. -/
theorem p716_allPass_nonneg [Fintype α] (P : Veil.Process α) (pass : List α → α → Bool) :
    ∀ n h, 0 ≤ allPass P pass n h := by
  intro n
  induction n with
  | zero => intro h; simp [allPass]
  | succ n ih =>
    intro h
    simp only [allPass]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs; exact ih _; exact le_rfl)

/-- **Proposition 7.6(b), multiplying the conditional chances.** If, given every history of `j` members, the next
member passes with chance at most `b_j ≥ 0`, all `n` pass with chance at most the product. -/
theorem p716_allPass_le [Fintype α] (P : Veil.Process α) (pass : List α → α → Bool) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hstep : ∀ h, ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ b h.length) :
    ∀ n h, allPass P pass n h ≤ ∏ i ∈ Finset.range n, b (h.length + i) := by
  intro n
  induction n with
  | zero => intro h; simp [allPass]
  | succ n ih =>
    intro h
    simp only [allPass]
    have hprod : 0 ≤ ∏ i ∈ Finset.range n, b (h.length + 1 + i) := Finset.prod_nonneg fun i _ => hb _
    calc ∑ x, P.law h x * (if pass h x then allPass P pass n (x :: h) else 0)
        ≤ ∑ x, P.law h x * (if pass h x then 1 else 0) * ∏ i ∈ Finset.range n, b (h.length + 1 + i) := by
          apply Finset.sum_le_sum
          intro x _
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (P.nonneg h x)
          split_ifs
          · have := ih (x :: h)
            simp only [List.length_cons] at this
            linarith
          · simp
      _ = (∑ x, P.law h x * (if pass h x then 1 else 0)) * ∏ i ∈ Finset.range n, b (h.length + 1 + i) := by
          rw [Finset.sum_mul]
      _ ≤ b h.length * ∏ i ∈ Finset.range n, b (h.length + 1 + i) := mul_le_mul_of_nonneg_right (hstep h) hprod
      _ = ∏ i ∈ Finset.range (n + 1), b (h.length + i) := by
          rw [Finset.prod_range_succ', add_zero, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]

/-- **Proposition 7.6(b), one member.** If a member is the adversary's with chance at most `q` given the past, and an
honest one passes with chance at most `t ≤ 1` given the past (and given that it is honest), the member passes with
chance at most `q + (1 − q)·t`. -/
theorem p716_step_le [Fintype α] (P : Veil.Process α) (adv pass : List α → α → Bool) (h : List α) (q t : ℝ)
    (ht1 : t ≤ 1) (hadv : ∑ x, P.law h x * (if adv h x then 1 else 0) ≤ q)
    (hhon : ∑ x, P.law h x * (if pass h x && !adv h x then 1 else 0) ≤
      t * ∑ x, P.law h x * (if adv h x then 0 else 1)) :
    ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ q + (1 - q) * t := by
  have hsplit : ∑ x, P.law h x * (if pass h x then 1 else 0) ≤
      ∑ x, P.law h x * (if adv h x then 1 else 0) + ∑ x, P.law h x * (if pass h x && !adv h x then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have := P.nonneg h x
    cases pass h x <;> cases adv h x <;> simp [this]
  have hcomp : ∑ x, P.law h x * (if adv h x then 0 else 1) = 1 - ∑ x, P.law h x * (if adv h x then 1 else 0) := by
    have hs : ∑ x, P.law h x * (if adv h x then 0 else 1) + ∑ x, P.law h x * (if adv h x then 1 else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x, (P.law h x * (if adv h x then 0 else 1) + P.law h x * (if adv h x then 1 else 0))
          = ∑ x, P.law h x := Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = 1 := P.total h
    linarith
  rw [hcomp] at hhon
  set a := ∑ x, P.law h x * (if adv h x then 1 else 0)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg h x) (by split_ifs <;> norm_num)
  have ht0 : 0 ≤ t ∨ t < 0 := le_or_gt 0 t
  nlinarith [hsplit, hhon, hadv]

end Seq

/-- (definition) The bound of Proposition 7.6(b) without blind rounds: `Π_{j=1}^{k} (q_j + (1 − q_j)·t)` with
`q_j = min(1, A/(N' − (j − 1)·c))`. -/
noncomputable def p716Bound (N' A c : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (min 1 ((A : ℝ) / ((N' : ℝ) - j * c)) + (1 - min 1 ((A : ℝ) / ((N' : ℝ) - j * c))) * t)

/-- **Proposition 7.6(b).** Let a panel of `k` members be drawn one at a time (a `Veil.Process` whose outcomes are the
member drawn and its verdict), with `q_j` of (a) bounding, given the past, the chance that the `j`-th member is the
adversary's (as `p716_member_share` gives for the draw by weight with units of at most `c` seats), adversarial units
passing every attempt, and honest units passing with chance at most `t ∈ [0, 1]` given the past. With blind rounds of
chance `s ≤ 1` passing every member, and `(k − 1)·c < N'`, all `k` pass with chance at most
`s + (1 − s)·Π_{j=1}^{k} [q_j + (1 − q_j)·t]`. -/
theorem p716_escape_le {α : Type} [Fintype α] (P : Veil.Process α) (adv pass : List α → α → Bool) (N' A c k : ℕ)
    (s t : ℝ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hkc : (k - 1) * c < N')
    (hadv : ∀ h, ∑ x, P.law h x * (if adv h x then 1 else 0) ≤ min 1 ((A : ℝ) / ((N' : ℝ) - h.length * c)))
    (hhon : ∀ h, ∑ x, P.law h x * (if pass h x && !adv h x then 1 else 0) ≤
      t * ∑ x, P.law h x * (if adv h x then 0 else 1)) :
    s + (1 - s) * allPass P pass k [] ≤ s + (1 - s) * p716Bound N' A c t k := by
  set b : ℕ → ℝ := fun i => if i < k then min 1 ((A : ℝ) / ((N' : ℝ) - i * c)) +
    (1 - min 1 ((A : ℝ) / ((N' : ℝ) - i * c))) * t else 1 with hbdef
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    simp only [hbdef]
    split_ifs with hi
    · have hpos : (0 : ℝ) < (N' : ℝ) - i * c := by
        have h1 : i * c < N' := lt_of_le_of_lt (Nat.mul_le_mul_right c (by omega)) hkc
        have h2 : ((i * c : ℕ) : ℝ) < (N' : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have hq0 : 0 ≤ min 1 ((A : ℝ) / ((N' : ℝ) - i * c)) :=
        le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hpos.le)
      have hq1 : min 1 ((A : ℝ) / ((N' : ℝ) - i * c)) ≤ 1 := min_le_left _ _
      nlinarith
    · exact zero_le_one
  have hstep : ∀ h, ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ b h.length := by
    intro h
    simp only [hbdef]
    split_ifs
    · exact p716_step_le P adv pass h _ t ht1 (hadv h) (hhon h)
    · calc ∑ x, P.law h x * (if pass h x then 1 else 0) ≤ ∑ x, P.law h x :=
            Finset.sum_le_sum fun x _ => by have := P.nonneg h x; split_ifs <;> nlinarith
        _ = 1 := P.total h
  have hall := p716_allPass_le P pass b hb hstep k []
  simp only [List.length_nil, zero_add] at hall
  have heq : ∏ i ∈ Finset.range k, b i = p716Bound N' A c t k := by
    unfold p716Bound
    exact Finset.prod_congr rfl fun i hi => by simp only [hbdef, Finset.mem_range.1 hi, ↓reduceIte]
  rw [heq] at hall
  nlinarith

/-! ### The hold's feasibility condition (Section 7, after Proposition 7.17) -/

/-- (definition) The chance that a batch of `P` plants, each passing its panel of `k_P` seats independently with chance
`x^(k_P)`, halts: `1 − (1 − x^(k_P))^P`. -/
noncomputable def haltChance (x : ℝ) (kP P : ℕ) : ℝ := 1 - (1 - x ^ kP) ^ P

/-- **The hold's halts, the bound.** If, given the round's state, the plants of a batch pass their panels
independently, each with chance at most `r ≤ 1` (`r = ρ_A^(k_P)` when the adversarial seats pass plants), the batch
halts with chance at most `1 − (1 − r)^P`. -/
theorem p719_halt_le (P : ℕ) (p : Fin P → ℝ) (r : ℝ) (hp : ∀ i, p i ≤ r) (hr1 : r ≤ 1) :
    1 - ∏ i, (1 - p i) ≤ 1 - (1 - r) ^ P := by
  have : (1 - r) ^ P ≤ ∏ i, (1 - p i) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => by linarith) (fun i _ => by linarith [hp i])
  linarith

/-- **The hold's feasibility condition: more plants, more halts.** `1 − (1 − x)^P` rises with `P` for `x ∈ [0, 1]`, so
the plants a batch can carry within a halt rate `h̄` are the `P` up to the first that exceeds it. -/
theorem p719_halt_mono (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (P P' : ℕ) (h : P ≤ P') :
    1 - (1 - x) ^ P ≤ 1 - (1 - x) ^ P' := by
  have := pow_le_pow_of_le_one (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith) h
  linarith

/-! ### Worked numbers -/

/-- **Proposition 7.4, the switch attains the envelope (independent draws, Proposition 7.2).** With blind rounds of
chance `s` in which honest seats pass, a share `q` of adversarial seats and honest seats passing with chance `θ`
otherwise, `π⁰_i = s(1 − q)^i + (1 − s)((1 − q)θ)^i`; adversarial seats that pass every plant make
`π_j = s + (1 − s)(q + (1 − q)θ)^j`, which is exactly `V_j(π⁰)` at the share `q`, for every `j`. -/
theorem p719_switch_attains (s q θ : ℝ) (j : ℕ) :
    envV q j (fun i => s * (1 - q) ^ i + (1 - s) * ((1 - q) * θ) ^ i) =
      s + (1 - s) * (q + (1 - q) * θ) ^ j := by
  unfold envV
  have key : ∀ r : ℝ, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * r ^ i = (r + q) ^ j := by
    intro r
    rw [add_pow]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * q ^ (j - i) *
      (s * (1 - q) ^ i + (1 - s) * ((1 - q) * θ) ^ i) =
      s * ((j.choose i : ℝ) * q ^ (j - i) * (1 - q) ^ i) +
        (1 - s) * ((j.choose i : ℝ) * q ^ (j - i) * ((1 - q) * θ) ^ i) := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, key, key]
  have : (1 - q + q) = 1 := by ring
  rw [this, one_pow, mul_one]
  ring_nf

/-- **Proposition 7.4, the worked numbers** (`examples/plants_on_command.py`; `s = 1/100`, `q = 6/100`, honest seats
passing `1/10` outside blind rounds, independent draws): `π_2 = 0.0176` while the adversarial seats catch every plant
and `0.0335 = V_2` once they pass every plant; the bound from `π⁰` meets `0.015` at three authorizers (`0.013616`) and
not at two; at twice the share it meets it at four (`0.0147`) and not at three. -/
theorem p719_worked :
    (0.01755 : ℝ) ≤ 1 / 100 * (1 - 6 / 100) ^ 2 + (1 - 1 / 100) * ((1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    1 / 100 * (1 - 6 / 100) ^ 2 + (1 - 1 / 100) * ((1 - 6 / 100) * (1 / 10)) ^ 2 < (0.01765 : ℝ) ∧
    (0.03345 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 < (0.03355 : ℝ) ∧
    (0.0136155 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 ∧
    1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 < (0.0136165 : ℝ) ∧
    (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 ∧
    (0.01465 : ℝ) ≤ 1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 4 +
        (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 4 ∧
    1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 4 + (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 4 <
      (0.01475 : ℝ) ∧
    (15 / 1000 : ℝ) < 1 / 100 * (2 * (6 / 100) + (1 - 6 / 100)) ^ 3 +
        (1 - 1 / 100) * (2 * (6 / 100) + (1 - 6 / 100) * (1 / 10)) ^ 3 := by
  norm_num

/-- (helper) A binomial coefficient as a ratio of a falling factorial and a factorial, for evaluation. -/
theorem p719_choose_real (n k : ℕ) : (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div (Nat.factorial_dvd_descFactorial n k)
    (by exact_mod_cast (Nat.factorial_pos k).ne')]

/-- (definition) The bound of Proposition 7.9 in Section 12's model of `examples/seat_tests.py`: `π_j` of the pool of
`N` seats, `A` adversarial, honest seats passing `1/10` outside blind rounds of chance `1/100`, is
`C(N − A, j)/C(N, j)·(s + (1 − s)t^j)`; after `x` suspensions the bound is
`Σ_j C(k, j)·(A/(N − x − k + 1))^(k − j)·min(1, π_j·C(N, j)/C(N − x, j))`. -/
noncomputable def p722Worked (N A k x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((A : ℝ) / ((N : ℝ) - x - k + 1)) ^ (k - j) *
    min 1 (((N - A).choose j : ℝ) / (N.choose j : ℝ) * (1 / 100 + (1 - 1 / 100) * (1 / 10) ^ j) *
      ((N.choose j : ℝ) / ((N - x).choose j : ℝ)))

/-- **Proposition 7.9, the worked numbers** (`examples/seat_tests.py`). At seven seats in Section 12's pool
(`32` of `95` adversarial) the bound is `0.0137` before suspensions, `0.01475` after one (printed `0.0148`: it is
`0.014747`, which rounds to `0.0147`) and `0.0220` after six; with `6` of `100` adversarial and panels of three,
`0.0137` before and `0.0166` after six. -/
theorem p722_worked :
    ((0.01365 : ℝ) ≤ p722Worked 95 32 7 0 ∧ p722Worked 95 32 7 0 < 0.01375) ∧
    ((0.01474 : ℝ) ≤ p722Worked 95 32 7 1 ∧ p722Worked 95 32 7 1 < 0.01475) ∧
    ((0.02195 : ℝ) ≤ p722Worked 95 32 7 6 ∧ p722Worked 95 32 7 6 < 0.02205) ∧
    ((0.01365 : ℝ) ≤ p722Worked 100 6 3 0 ∧ p722Worked 100 6 3 0 < 0.01375) ∧
    ((0.01655 : ℝ) ≤ p722Worked 100 6 3 6 ∧ p722Worked 100 6 3 6 < 0.01665) := by
  simp only [p722Worked, Finset.sum_range_succ, Finset.sum_range_zero, p719_choose_real]
  norm_num [Nat.descFactorial, Nat.factorial, min_def]

/-- **Proposition 7.6, the worked numbers** (`examples/weighted_units.py`). Section 12's caps (`100` seats, `32` the
adversary's, units of at most `5`, honest units passing `1/10`, `s = 0`): the bound (b) is `0.0133` at five members,
below the target `0.015`, and above it at four. Eleven honest units of `7476` seats and `89` adversarial units of `176`
(`N' = 97900`, `A = 15664`, `c = 7476`), `t = 2/5`, `k = 10`: independent draws at the share `0.16` give `9.0×10⁻⁴`,
below `10⁻³`, and the bound (b) gives `3.2×10⁻³`. -/
theorem p716_worked :
    ((0.01325 : ℝ) ≤ p716Bound 100 32 5 (1 / 10) 5 ∧ p716Bound 100 32 5 (1 / 10) 5 < 0.01335) ∧
    p716Bound 100 32 5 (1 / 10) 5 < 15 / 1000 ∧ (15 / 1000 : ℝ) < p716Bound 100 32 5 (1 / 10) 4 ∧
    ((0.000895 : ℝ) ≤ (16 / 100 + (1 - 16 / 100) * (2 / 5)) ^ 10 ∧
      (16 / 100 + (1 - 16 / 100) * (2 / 5) : ℝ) ^ 10 < 0.000905) ∧
    (16 / 100 + (1 - 16 / 100) * (2 / 5) : ℝ) ^ 10 < 1 / 1000 ∧
    ((15664 : ℝ) / 97900 = 16 / 100) ∧
    ((0.00315 : ℝ) ≤ p716Bound 97900 15664 7476 (2 / 5) 10 ∧ p716Bound 97900 15664 7476 (2 / 5) 10 < 0.00325) := by
  simp only [p716Bound, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [min_def]

/-- **The hold's feasibility condition, the worked numbers** (`examples/hold_griefing.py`, `examples/hold_rival.py`).
In the worked round (`q̄ = 6/100`, honest seats passing `1/10`, `ρ_A = 77/500`): three plants on panels of two halt a
batch through honest seats with chance `0.026`, and through adversarial seats that pass plants with chance up to
`0.069`; `126` plants on panels of three keep honest halts below one in ten, and adversarial seats can raise them to
`0.37`. In Section 12's pool (`ρ_A = 383/950 = 0.4032`, `32` of `95` adversarial): `126` plants on panels of three let
the adversary halt all but `2×10⁻⁴` of batches; at `h̄ = 1/10` panels of three carry one plant and panels of six carry
`24`, and a blind round then gives itself away with chance `0.29` and `0.88`; with plant panels drawn without
replacement, adversarial seats alone halt `0.99` of batches of `126` at panels of three and `0.76` at four. -/
theorem p719_hold_worked :
    ((0.0255 : ℝ) ≤ haltChance ((1 - 6 / 100) * (1 / 10)) 2 3 ∧ haltChance ((1 - 6 / 100) * (1 / 10)) 2 3 < 0.0265) ∧
    ((0.0685 : ℝ) ≤ haltChance (77 / 500) 2 3 ∧ haltChance (77 / 500) 2 3 < 0.0695) ∧
    haltChance ((1 - 6 / 100) * (1 / 10)) 3 126 < 1 / 10 ∧
    ((0.365 : ℝ) ≤ haltChance (77 / 500) 3 126 ∧ haltChance (77 / 500) 3 126 < 0.375) ∧
    ((32 : ℝ) / 95 + (1 - 32 / 95) * (1 / 10) = 383 / 950) ∧
    ((0.00015 : ℝ) ≤ 1 - haltChance (383 / 950) 3 126 ∧ 1 - haltChance (383 / 950) 3 126 < 0.00025) ∧
    (haltChance (383 / 950) 3 1 ≤ 1 / 10 ∧ 1 / 10 < haltChance (383 / 950) 3 2) ∧
    (haltChance (383 / 950) 6 24 ≤ 1 / 10 ∧ 1 / 10 < haltChance (383 / 950) 6 25) ∧
    ((0.285 : ℝ) ≤ haltChance (63 / 95) 3 1 ∧ haltChance (63 / 95) 3 1 < 0.295) ∧
    ((0.875 : ℝ) ≤ haltChance (63 / 95) 6 24 ∧ haltChance (63 / 95) 6 24 < 0.885) ∧
    ((0.985 : ℝ) ≤ 1 - (1 - (32 * 31 * 30 : ℝ) / (95 * 94 * 93)) ^ 126 ∧
      1 - (1 - (32 * 31 * 30 : ℝ) / (95 * 94 * 93)) ^ 126 < 0.995) ∧
    ((0.755 : ℝ) ≤ 1 - (1 - (32 * 31 * 30 * 29 : ℝ) / (95 * 94 * 93 * 92)) ^ 126 ∧
      1 - (1 - (32 * 31 * 30 * 29 : ℝ) / (95 * 94 * 93 * 92)) ^ 126 < 0.765) := by
  unfold haltChance
  norm_num

end Veil.Panels3

/-! ## Part P74 -/

namespace Veil.Panels3
open Finset

/-! ## Proposition 7.5 for every panel size: distinct units against seats

Seats are `Fin U × Fin c`: `U` units of `c` seats each (the premise of equal units, as in
`Veil.PanelsII.unit_pair_le_seat_pair`, whose statement this generalizes from `k = 2` to every `k ≤ U`). -/

/-- (helper) The units met by a set of seats. -/
def unitkUnits {U c : ℕ} (X : Finset (Fin U × Fin c)) : Finset (Fin U) := X.image Prod.fst

/-- (helper) The number of seats of the set `X` that belong to unit `u` (its multiplicity on the panel). -/
def unitkMult {U c : ℕ} (X : Finset (Fin U × Fin c)) (u : Fin U) : ℕ := (X.filter (fun x => x.1 = u)).card

/-- (helper) The weight `1/C(U − j, k − j)` of a seat panel meeting `j` units: one over the number of `k`-sets of
units that contain the units it meets. -/
noncomputable def unitkW (U k j : ℕ) : ℝ := 1 / (((U - j).choose (k - j) : ℕ) : ℝ)

/-- (helper) The `k`-sets of units containing a set `T` of at most `k` units number `C(U − |T|, k − |T|)`. -/
theorem unitk_supersets_card {U : ℕ} (k : ℕ) (T : Finset (Fin U)) (hT : T.card ≤ k) :
    (((univ : Finset (Fin U)).powersetCard k).filter (fun S => T ⊆ S)).card =
      (U - T.card).choose (k - T.card) := by
  have hc : (Tᶜ).card = U - T.card := by rw [card_compl, Fintype.card_fin]
  rw [← hc, ← card_powersetCard]
  apply card_nbij' (fun S => S \ T) (fun V => V ∪ T)
  · intro S hS
    have hS' := mem_filter.1 (mem_coe.1 hS)
    have hcard := (mem_powersetCard.1 hS'.1).2
    rw [mem_coe, mem_powersetCard]
    refine ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
    rw [card_sdiff_of_subset hS'.2]
    omega
  · intro V hV
    have hV' := mem_powersetCard.1 (mem_coe.1 hV)
    have hdisj : Disjoint V T := by
      rw [disjoint_left]
      intro x hx hxT
      exact (mem_compl.1 (hV'.1 hx)) hxT
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdisj, hV'.2]
    omega
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.1 (mem_coe.1 hS)).2
  · intro V hV
    have hV' := mem_powersetCard.1 (mem_coe.1 hV)
    have hdisj : Disjoint V T := by
      rw [disjoint_left]
      intro x hx hxT
      exact (mem_compl.1 (hV'.1 hx)) hxT
    exact union_sdiff_cancel_right hdisj

/-- (helper) A panel of `k` seats meets at most `k` units. -/
theorem unitk_units_le {U c k : ℕ} (X : Finset (Fin U × Fin c)) (hX : X.card = k) :
    (unitkUnits X).card ≤ k := hX ▸ card_image_le

/-- (helper) For `k ≤ U` the weight of a panel of `k` seats is positive and makes the weights of the `k`-sets of
units containing its units sum to one. -/
theorem unitk_weight_sum {U c k : ℕ} (hk : k ≤ U) (X : Finset (Fin U × Fin c)) (hX : X.card = k) :
    ∑ _S ∈ ((univ : Finset (Fin U)).powersetCard k).filter (fun S => unitkUnits X ⊆ S),
      unitkW U k (unitkUnits X).card = 1 := by
  have hj := unitk_units_le X hX
  rw [sum_const, unitk_supersets_card k _ hj, nsmul_eq_mul, unitkW]
  have hpos : (0 : ℝ) < (((U - (unitkUnits X).card).choose (k - (unitkUnits X).card) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  field_simp

/-- (helper) Grouping the panels of `k` seats by the `k`-sets of units that contain their units, with the weights
`unitkW`: for every `F`, `Σ_X F X = Σ_S Σ_{X ⊆ S × seats, |X| = k} w(X)·F X`. -/
theorem unitk_regroup {U c k : ℕ} (hk : k ≤ U) (F : Finset (Fin U × Fin c) → ℝ) :
    ∑ X ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, F X =
      ∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k,
        unitkW U k (unitkUnits X).card * F X := by
  have h1 : ∀ X ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, F X =
      ∑ S ∈ ((univ : Finset (Fin U)).powersetCard k).filter (fun S => unitkUnits X ⊆ S),
        unitkW U k (unitkUnits X).card * F X := by
    intro X hX
    rw [← sum_mul, unitk_weight_sum hk X (mem_powersetCard.1 hX).2, one_mul]
  rw [sum_congr rfl h1]
  apply sum_comm'
  intro X S
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, unitkUnits, image_subset_iff]
  constructor
  · rintro ⟨hX, hS, hsub⟩
    refine ⟨⟨fun x hx => mem_product.2 ⟨hsub x hx, mem_univ _⟩, hX⟩, hS⟩
  · rintro ⟨⟨hsub, hX⟩, hS⟩
    exact ⟨hX, hS, fun x hx => (mem_product.1 (hsub hx)).1⟩

/-- (helper) On a panel whose seats lie in the units `S`, the product over seats of their unit's chance is the
product over units of the chance raised to the unit's multiplicity: `Π_{x ∈ X} t x.1 = Π_{u ∈ S} t_u^{r_u}`. -/
theorem unitk_prod_eq {U c : ℕ} (t : Fin U → ℝ) (S : Finset (Fin U)) (X : Finset (Fin U × Fin c))
    (hX : X ⊆ S ×ˢ (univ : Finset (Fin c))) : ∏ x ∈ X, t x.1 = ∏ u ∈ S, t u ^ unitkMult X u := by
  rw [← prod_fiberwise_of_maps_to (g := Prod.fst) (t := S) (fun x hx => (mem_product.1 (hX hx)).1)]
  refine prod_congr rfl fun u _ => ?_
  rw [prod_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), prod_const]
  rfl

/-- (helper) The multiplicities on a panel whose seats lie in the units `S` sum to its size. -/
theorem unitk_mult_sum {U c : ℕ} (S : Finset (Fin U)) (X : Finset (Fin U × Fin c))
    (hX : X ⊆ S ×ˢ (univ : Finset (Fin c))) : ∑ u ∈ S, unitkMult X u = X.card :=
  (card_eq_sum_card_fiberwise (fun _x hx => (mem_product.1 (hX hx)).1)).symm

/-- (helper) Every `k`-set of units carries the same total weight: the panels of `k` seats within it correspond,
through an order embedding `Fin k ↪ S`, to the panels of `k` seats of `Fin k × Fin c`, meeting as many units. -/
theorem unitk_weight_const {U c k : ℕ} (S : Finset (Fin U)) (hS : S.card = k) :
    ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k, unitkW U k (unitkUnits X).card =
      ∑ Y ∈ (univ : Finset (Fin k × Fin c)).powersetCard k, unitkW U k (Y.image Prod.fst).card := by
  set e : Fin k ↪ Fin U := (S.orderEmbOfFin hS).toEmbedding with he
  set φ : Fin k × Fin c ↪ Fin U × Fin c := e.prodMap (Function.Embedding.refl (Fin c)) with hφ
  have hmap : (univ : Finset (Fin k × Fin c)).map φ = S ×ˢ (univ : Finset (Fin c)) := by
    ext ⟨u, i⟩
    simp only [mem_map, mem_univ, true_and, mem_product, and_true]
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩
      have h1 : e a = u := congrArg Prod.fst hab
      rw [← h1, he]
      exact S.orderEmbOfFin_mem hS a
    · intro hu
      have : u ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hu
      obtain ⟨a, ha⟩ := this
      exact ⟨(a, i), by simp [hφ, he, ha]⟩
  rw [← hmap, powersetCard_map, sum_map]
  refine sum_congr rfl fun Y _ => ?_
  have hY : (unitkUnits ((mapEmbedding φ).toEmbedding Y)).card = (Y.image Prod.fst).card := by
    show ((Y.map φ).image Prod.fst).card = _
    rw [map_eq_image, image_image]
    have : (Prod.fst ∘ (φ : Fin k × Fin c → Fin U × Fin c)) = e ∘ Prod.fst := by
      funext x; simp [hφ]
    rw [this, ← image_image, card_image_of_injective _ e.injective]
  rw [hY]

/-- (helper) The swap of two units of `S` acting on seats. -/
def unitkSwap {U c : ℕ} (u u' : Fin U) : Fin U × Fin c ↪ Fin U × Fin c :=
  (Equiv.swap u u').toEmbedding.prodMap (Function.Embedding.refl (Fin c))

/-- (helper) Two units of `S` carry the same weighted multiplicity: swapping them maps the panels within `S` onto
themselves, keeps the number of units met, and exchanges the two multiplicities. -/
theorem unitk_mult_symm {U c k : ℕ} (S : Finset (Fin U)) (u u' : Fin U) (hu : u ∈ S) (hu' : u' ∈ S) :
    ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k, unitkW U k (unitkUnits X).card * (unitkMult X u : ℝ) =
      ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k,
        unitkW U k (unitkUnits X).card * (unitkMult X u' : ℝ) := by
  have hSS : ∀ a ∈ S, Equiv.swap u u' a ∈ S := by
    intro a ha
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hinv : ∀ X : Finset (Fin U × Fin c), (X.map (unitkSwap u u')).map (unitkSwap u u') = X := by
    intro X
    rw [map_map]
    ext ⟨a, i⟩
    simp [unitkSwap]
  have hmem : ∀ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k,
      X.map (unitkSwap u u') ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k := by
    intro X hX
    rw [mem_powersetCard] at hX ⊢
    refine ⟨?_, by rw [card_map]; exact hX.2⟩
    intro y hy
    rw [mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx1 := (mem_product.1 (hX.1 hx)).1
    exact mem_product.2 ⟨hSS _ hx1, mem_univ _⟩
  apply sum_nbij' (fun X => X.map (unitkSwap u u')) (fun X => X.map (unitkSwap u u'))
  · intro X hX; exact hmem X hX
  · intro X hX; exact hmem X hX
  · intro X _; exact hinv X
  · intro X _; exact hinv X
  · intro X _
    have hunits : (unitkUnits (X.map (unitkSwap u u'))).card = (unitkUnits X).card := by
      simp only [unitkUnits]
      rw [map_eq_image, image_image]
      have : (Prod.fst ∘ (unitkSwap u u' : Fin U × Fin c → Fin U × Fin c)) =
          (Equiv.swap u u') ∘ Prod.fst := by
        funext x; simp [unitkSwap]
      rw [this, ← image_image, card_image_of_injective _ (Equiv.swap u u').injective]
    have hmult : unitkMult (X.map (unitkSwap u u')) u' = unitkMult X u := by
      simp only [unitkMult]
      rw [filter_map, card_map]
      congr 1
      apply filter_congr
      intro x _
      show (Equiv.swap u u') x.1 = u' ↔ x.1 = u
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [hunits, hmult]

/-- (helper) Weighted AM–GM within one `k`-set `S` of units: the weighted average over the panels of `k` seats
within `S` of `Π_{x} t x.1` is at least `Π_{u ∈ S} t u`, since each unit of `S` has weighted average multiplicity
one (Jensen's inequality for `exp(−Σ r_u a_u)`, with `a_u = −ln t_u`). -/
theorem unitk_amgm {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ) (ht : ∀ u, 0 ≤ t u)
    (S : Finset (Fin U)) (hS : S.card = k) :
    (∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k, unitkW U k (unitkUnits X).card) * ∏ u ∈ S, t u ≤
      ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k,
        unitkW U k (unitkUnits X).card * ∏ x ∈ X, t x.1 := by
  set 𝒳 := (S ×ˢ (univ : Finset (Fin c))).powersetCard k with h𝒳
  set w : Finset (Fin U × Fin c) → ℝ := fun X => unitkW U k (unitkUnits X).card with hw
  have hwpos : ∀ X ∈ 𝒳, 0 < w X := by
    intro X hX
    have hj := unitk_units_le X (mem_powersetCard.1 hX).2
    simp only [hw, unitkW]
    have : (0 : ℝ) < (((U - (unitkUnits X).card).choose (k - (unitkUnits X).card) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hne : 𝒳.Nonempty := by
    rw [h𝒳, powersetCard_nonempty, card_product, hS, card_univ, Fintype.card_fin]
    nlinarith
  set W := ∑ X ∈ 𝒳, w X with hW
  have hWpos : 0 < W := sum_pos hwpos hne
  -- each unit of `S` has weighted multiplicity `W`
  have hA : ∀ u ∈ S, ∑ X ∈ 𝒳, w X * (unitkMult X u : ℝ) = W := by
    intro u hu
    have hsum : ∑ u' ∈ S, ∑ X ∈ 𝒳, w X * (unitkMult X u' : ℝ) = k * W := by
      rw [sum_comm, hW, mul_sum]
      refine sum_congr rfl fun X hX => ?_
      rw [← mul_sum]
      have h := unitk_mult_sum S X (mem_powersetCard.1 hX).1
      rw [(mem_powersetCard.1 hX).2] at h
      have h' : ∑ u' ∈ S, (unitkMult X u' : ℝ) = k := by exact_mod_cast h
      rw [h']; ring
    have hconst : ∑ u' ∈ S, ∑ X ∈ 𝒳, w X * (unitkMult X u' : ℝ) =
        k * ∑ X ∈ 𝒳, w X * (unitkMult X u : ℝ) := by
      rw [sum_congr rfl (fun u' hu' => (unitk_mult_symm S u u' hu hu').symm), sum_const, hS, nsmul_eq_mul]
    have hk0 : (0 : ℝ) < k := by
      have : 0 < S.card := card_pos.2 ⟨u, hu⟩
      rw [hS] at this; exact_mod_cast this
    have := hconst.symm.trans hsum
    exact mul_left_cancel₀ hk0.ne' this
  -- weighted AM–GM
  have hz : ∀ X ∈ 𝒳, 0 ≤ ∏ x ∈ X, t x.1 := fun X _ => prod_nonneg fun x _ => ht x.1
  have hamgm := Real.geom_mean_le_arith_mean_weighted 𝒳 (fun X => w X / W) (fun X => ∏ x ∈ X, t x.1)
    (fun X hX => (div_pos (hwpos X hX) hWpos).le)
    (by rw [← sum_div, div_self hWpos.ne']) hz
  have hlhs : ∏ X ∈ 𝒳, (∏ x ∈ X, t x.1) ^ (w X / W) = ∏ u ∈ S, t u := by
    have h1 : ∀ X ∈ 𝒳, (∏ x ∈ X, t x.1) ^ (w X / W) =
        ∏ u ∈ S, t u ^ ((unitkMult X u : ℝ) * (w X / W)) := by
      intro X hX
      rw [unitk_prod_eq t S X (mem_powersetCard.1 hX).1,
        ← Real.finsetProd_rpow S _ (fun u _ => pow_nonneg (ht u) _)]
      refine prod_congr rfl fun u _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ht u)]
    rw [prod_congr rfl h1, prod_comm]
    refine prod_congr rfl fun u hu => ?_
    rw [← Real.rpow_sum_of_nonneg (ht u)
      (fun X hX => mul_nonneg (Nat.cast_nonneg _) (div_pos (hwpos X hX) hWpos).le)]
    have : ∑ X ∈ 𝒳, (unitkMult X u : ℝ) * (w X / W) = 1 := by
      rw [show (∑ X ∈ 𝒳, (unitkMult X u : ℝ) * (w X / W)) = (∑ X ∈ 𝒳, w X * (unitkMult X u : ℝ)) / W by
        rw [sum_div]; exact sum_congr rfl fun X _ => by ring, hA u hu, div_self hWpos.ne']
    rw [this, Real.rpow_one]
  rw [hlhs] at hamgm
  have hrhs : ∑ X ∈ 𝒳, w X / W * ∏ x ∈ X, t x.1 = (∑ X ∈ 𝒳, w X * ∏ x ∈ X, t x.1) / W := by
    rw [sum_div]; exact sum_congr rfl fun X _ => by ring
  rw [hrhs, le_div_iff₀ hWpos] at hamgm
  linarith

/-- **Proposition 7.5, the main claim, for every panel size `k ≤ U` (Section 7).** Let each of `U` units hold
`c ≥ 1` seats (`Fin U × Fin c`), and let honest unit `u` miss an attempt with chance `t u ≥ 0`, independently of other
units, so that a panel of distinct units `S` lets the attempt escape (outside blind rounds) with chance
`Π_{u ∈ S} t u`, while on a panel of seats `S` the seats of one unit all miss with chance at least `t_u^r` when `r` of
them sit: the panel of seats lets it escape with chance `esc S ≥ Π_{s ∈ S} t (s.1)`. Then a panel of `k` distinct units
drawn uniformly lets the attempt escape with chance at most that of `k` seats drawn uniformly without replacement.
(Adversarial units are those with `t u = 1`; the generalization of `Veil.PanelsII.unit_pair_le_seat_pair` from
`k = 2`.) -/
theorem unitk_le_seat {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ) (ht : ∀ u, 0 ≤ t u)
    (esc : Finset (Fin U × Fin c) → ℝ) (hesc : ∀ S, ∏ s ∈ S, t s.1 ≤ esc S) :
    (∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∏ u ∈ S, t u) / (U.choose k : ℝ) ≤
      (∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, esc S) / ((U * c).choose k : ℝ) := by
  set W0 := ∑ Y ∈ (univ : Finset (Fin k × Fin c)).powersetCard k, unitkW U k (Y.image Prod.fst).card with hW0
  have hconst : ∀ S ∈ (univ : Finset (Fin U)).powersetCard k,
      ∑ X ∈ (S ×ˢ (univ : Finset (Fin c))).powersetCard k, unitkW U k (unitkUnits X).card = W0 :=
    fun S hS => unitk_weight_const S (mem_powersetCard.1 hS).2
  -- the count of seat panels
  have hcount : ((U * c).choose k : ℝ) = (U.choose k : ℝ) * W0 := by
    have h := unitk_regroup (c := c) hk (fun _ => (1 : ℝ))
    simp only [mul_one, sum_const, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [h, sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the product sum
  have hprod : W0 * ∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∏ u ∈ S, t u ≤
      ∑ X ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, ∏ x ∈ X, t x.1 := by
    rw [unitk_regroup hk, mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [← hconst S hS]
    exact unitk_amgm hk hc t ht S (mem_powersetCard.1 hS).2
  have hle : ∑ X ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, ∏ x ∈ X, t x.1 ≤
      ∑ X ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, esc X := sum_le_sum fun X _ => hesc X
  have hU : (0 : ℝ) < (U.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hUc : (0 : ℝ) < ((U * c).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (hk.trans (Nat.le_mul_of_pos_right U hc))
  have hW0 : 0 < W0 := by
    rw [hcount] at hUc
    exact pos_of_mul_pos_right hUc hU.le
  rw [div_le_div_iff₀ hU hUc, hcount]
  nlinarith [mul_le_mul_of_nonneg_left (hprod.trans hle) hU.le]

/-- **Proposition 7.5 with blind rounds (Section 7).** With blind rounds of chance `s ≤ 1` passing both panels, the
unit panel's escape chance `s + (1 − s)·(average over unit panels)` is at most the seat panel's
`s + (1 − s)·(average over seat panels)`. -/
theorem unitk_escape_le {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (t : Fin U → ℝ) (ht : ∀ u, 0 ≤ t u)
    (esc : Finset (Fin U × Fin c) → ℝ) (hesc : ∀ S, ∏ s ∈ S, t s.1 ≤ esc S) (s : ℝ) (hs : s ≤ 1) :
    s + (1 - s) * ((∑ S ∈ (univ : Finset (Fin U)).powersetCard k, ∏ u ∈ S, t u) / (U.choose k : ℝ)) ≤
      s + (1 - s) * ((∑ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard k, esc S) / ((U * c).choose k : ℝ)) := by
  have := unitk_le_seat hk hc t ht esc hesc
  have h1 : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this h1]

end Veil.Panels3

/-! ## Part P720 -/

namespace Veil.Panels3

open Veil.Panels (indepLaw)

/-! ## Proposition 7.7 (a panel that acts on `k − r` of `k`) -/

/-- (definition) The number of draws that succeed in the pattern `ω`, as an integer. -/
def thrCount {n : ℕ} (ω : Fin n → Bool) : ℤ := ∑ i, if ω i = true then 1 else 0

/-- (definition) The chance that at least `x` of `n` independent trials succeed, trial `i` with chance `p i`:
defined by conditioning on the first trial (`thrTail_eq_indep` shows it is the chance under `indepLaw p`). -/
noncomputable def thrTail : (n : ℕ) → (Fin n → ℝ) → ℤ → ℝ
  | 0, _, x => if x ≤ 0 then 1 else 0
  | n + 1, p, x => p 0 * thrTail n (Fin.tail p) (x - 1) + (1 - p 0) * thrTail n (Fin.tail p) x

/-- (definition) `B_n(t, x)`: the chance that at least `x` of `n` independent trials succeed, each with chance `t`;
it is `1` for `x ≤ 0`. -/
noncomputable def binTail (n : ℕ) (t : ℝ) (x : ℤ) : ℝ := thrTail n (fun _ => t) x

/-- (helper) The law of independent draws, split at the first draw. -/
theorem thr_indepLaw_cons {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Bool) (ω : Fin n → Bool) :
    indepLaw p (Fin.cons b ω) = (if b = true then p 0 else 1 - p 0) * indepLaw (Fin.tail p) ω := by
  unfold indepLaw
  rw [Fin.prod_univ_succ]
  simp [Fin.tail]

/-- (helper) The count of a pattern, split at the first draw. -/
theorem thrCount_cons {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    thrCount (Fin.cons b ω : Fin (n + 1) → Bool) = (if b = true then 1 else 0) + thrCount ω := by
  unfold thrCount
  rw [Fin.sum_univ_succ]
  simp

/-- (helper) The recursion behind `thrTail_eq_indep`. -/
theorem thrTail_eq_indep_aux : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ),
    thrTail n p x = ∑ ω, indepLaw p ω * (if x ≤ thrCount ω then 1 else 0)
  | 0, p, x => by
    simp [thrTail, indepLaw, thrCount]
  | n + 1, p, x => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, thr_indepLaw_cons, thrCount_cons]
    simp only [thrTail, thrTail_eq_indep_aux n (Fin.tail p), Finset.mul_sum]
    simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro ω _
      rw [if_congr (show x - 1 ≤ thrCount ω ↔ x ≤ 1 + thrCount ω by omega) rfl rfl]
      ring
    · apply Finset.sum_congr rfl
      intro ω _
      ring

/-- **`B` is a chance (Proposition 7.7, the definition of `B_n(p, x)`).** `thrTail n p x` is the chance, under the law
`indepLaw p` of `n` independent draws, that at least `x` of them succeed. -/
theorem thrTail_eq_indep : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ),
    thrTail n p x = ∑ ω, indepLaw p ω * (if x ≤ thrCount ω then 1 else 0) := by
  exact thrTail_eq_indep_aux

/-- (helper) Every tail is `0` past the number of trials. -/
theorem thrTail_eq_zero : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ), (n : ℤ) < x → thrTail n p x = 0
  | 0, p, x, h => by simp [thrTail]; omega
  | n + 1, p, x, h => by
    simp only [thrTail]
    rw [thrTail_eq_zero n _ (x - 1) (by push_cast at h; omega), thrTail_eq_zero n _ x (by push_cast at h; omega)]
    ring

/-- (helper) Tails with chances in `[0, 1]` lie in `[0, 1]`. -/
theorem thrTail_mem : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    0 ≤ thrTail n p x ∧ thrTail n p x ≤ 1
  | 0, p, x, _ => by simp only [thrTail]; split_ifs <;> norm_num
  | n + 1, p, x, hp => by
    simp only [thrTail]
    have h1 := thrTail_mem n (Fin.tail p) (x - 1) (fun i => hp i.succ)
    have h2 := thrTail_mem n (Fin.tail p) x (fun i => hp i.succ)
    obtain ⟨a0, a1⟩ := hp 0
    constructor <;> nlinarith [mul_nonneg a0 h1.1, mul_nonneg (sub_nonneg.2 a1) h2.1,
      mul_nonneg a0 (sub_nonneg.2 h1.2), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 h2.2)]

/-- (helper) Asking one success more cannot raise the chance. -/
theorem thrTail_succ_le : ∀ (n : ℕ) (p : Fin n → ℝ) (x : ℤ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    thrTail n p (x + 1) ≤ thrTail n p x
  | 0, p, x, _ => by simp only [thrTail]; split_ifs <;> first | (exfalso; omega) | norm_num
  | n + 1, p, x, hp => by
    simp only [thrTail]
    have h1 := thrTail_succ_le n (Fin.tail p) (x - 1) (fun i => hp i.succ)
    have h2 := thrTail_succ_le n (Fin.tail p) x (fun i => hp i.succ)
    rw [sub_add_cancel] at h1
    rw [show x + 1 - 1 = x by ring]
    obtain ⟨a0, a1⟩ := hp 0
    nlinarith [mul_le_mul_of_nonneg_left h1 a0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a1)]

/-- (helper) Asking more successes cannot raise the chance. -/
theorem thrTail_antitone (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : ℤ) :
    ∀ d : ℕ, thrTail n p (x + d) ≤ thrTail n p x
  | 0 => by simp
  | d + 1 => by
    have := thrTail_succ_le n p (x + d) hp
    have ih := thrTail_antitone n p hp x d
    push_cast
    rw [← add_assoc]
    linarith

/-- (helper) The recursion behind `thrTail_mono`. -/
theorem thrTail_mono_aux : ∀ (n : ℕ) (p p' : Fin n → ℝ) (x : ℤ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p' i) →
    (∀ i, p' i ≤ 1) → thrTail n p x ≤ thrTail n p' x
  | 0, p, p', x, _, _, _ => le_rfl
  | n + 1, p, p', x, h0, hle, h1 => by
    simp only [thrTail]
    have hpi : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => ⟨h0 i, (hle i).trans (h1 i)⟩
    have A1 := thrTail_mono_aux n (Fin.tail p) (Fin.tail p') (x - 1) (fun i => h0 i.succ) (fun i => hle i.succ)
      (fun i => h1 i.succ)
    have A0 := thrTail_mono_aux n (Fin.tail p) (Fin.tail p') x (fun i => h0 i.succ) (fun i => hle i.succ)
      (fun i => h1 i.succ)
    have D := thrTail_succ_le n (Fin.tail p) (x - 1) (fun i => hpi i.succ)
    rw [sub_add_cancel] at D
    have a0 := h0 0
    have ab := hle 0
    have b1 := h1 0
    nlinarith [mul_nonneg (a0.trans ab) (sub_nonneg.2 A1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 A0),
      mul_nonneg (sub_nonneg.2 ab) (sub_nonneg.2 D)]

/-- **Raising any one chance cannot lower the chance that at least a given number succeed (Proposition 7.7, proof
of (a)).** For chances `p ≤ p'` in `[0, 1]`, `thrTail n p x ≤ thrTail n p' x`. -/
theorem thrTail_mono : ∀ (n : ℕ) (p p' : Fin n → ℝ) (x : ℤ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p' i) →
    (∀ i, p' i ≤ 1) → thrTail n p x ≤ thrTail n p' x := by
  exact thrTail_mono_aux

/-- (helper) Chances at most `t` give a tail at most `B_n(t, x)`. -/
theorem thrTail_le_binTail (n : ℕ) (p : Fin n → ℝ) (t : ℝ) (x : ℤ) (h0 : ∀ i, 0 ≤ p i) (ht : ∀ i, p i ≤ t)
    (t1 : t ≤ 1) : thrTail n p x ≤ binTail n t x :=
  thrTail_mono n p (fun _ => t) x h0 ht (fun _ => t1)

/-- (helper) `B_n(t, x) ∈ [0, 1]`. -/
theorem binTail_mem (n : ℕ) (t : ℝ) (x : ℤ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ binTail n t x ∧ binTail n t x ≤ 1 :=
  thrTail_mem n _ x (fun _ => ⟨t0, t1⟩)

/-- **A binomial count of `n + 1` trials is at most one more than a count of `n` (Proposition 7.7, proof of (a)).**
`B_{n+1}(t, x + 1) ≤ B_n(t, x)` for `t ∈ [0, 1]`. -/
theorem binTail_step (n : ℕ) (t : ℝ) (x : ℤ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    binTail (n + 1) t (x + 1) ≤ binTail n t x := by
  unfold binTail
  simp only [thrTail]
  have h := thrTail_succ_le n (fun _ => t) x (fun _ => ⟨t0, t1⟩)
  have e : (Fin.tail fun _ : Fin (n + 1) => t) = fun _ => t := rfl
  rw [e, show x + 1 - 1 = x by ring]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 t1)]

/-- (helper) The recursion behind `binTail_self`. -/
theorem binTail_self_aux (t : ℝ) : ∀ n : ℕ, binTail n t n = t ^ n
  | 0 => by simp [binTail, thrTail]
  | n + 1 => by
    have ih := binTail_self_aux t n
    unfold binTail at ih ⊢
    simp only [thrTail]
    have e : (Fin.tail fun _ : Fin (n + 1) => t) = fun _ => t := rfl
    rw [e, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih,
      thrTail_eq_zero n _ _ (by push_cast; omega)]
    ring

/-- **(c)'s identity: `B_n(t, n) = t^n`.** -/
theorem binTail_self (t : ℝ) : ∀ n : ℕ, binTail n t n = t ^ n := by
  exact binTail_self_aux t

/-- **The bound per panel rises with the adversary's seats on it (Proposition 7.7, proof of (a): `g(a) ≤ g(a+1)`).**
For `t ∈ [0, 1]` and any integer `m`, `a ↦ B_{k − a}(t, m − a)` does not fall on `a ≤ k`. -/
theorem binTail_shift_mono (k : ℕ) (t : ℝ) (m : ℤ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → b ≤ k → binTail (k - a) t (m - a) ≤ binTail (k - b) t (m - b) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ b hab ih =>
    intro hb
    refine (ih (by omega)).trans ?_
    have h := binTail_step (k - (b + 1)) t (m - ((b + 1 : ℕ) : ℤ)) t0 t1
    rw [show k - (b + 1) + 1 = k - b by omega, show m - ((b + 1 : ℕ) : ℤ) + 1 = m - (b : ℤ) by push_cast; ring] at h
    exact h

/-- (definition) `h(a)`, the chance that a panel of `k` drawn uniformly without replacement from `N` seats holds `a`
of the adversary's seats when exactly `A` of the `N` are: `C(A, a)·C(N − A, k − a)/C(N, k)`
(`thr_card_inter_eq` shows it is the share of the `k`-sets of seats meeting a set of `A` seats in `a`). -/
noncomputable def hyp (N A k a : ℕ) : ℝ := ((A.choose a : ℝ) * ((N - A).choose (k - a) : ℝ)) / (N.choose k : ℝ)

/-- (helper) The `k`-sets of `N` seats that meet a set `B` in exactly `a ≤ k` seats number `C(|B|, a)·C(N − |B|, k − a)`. -/
theorem thr_card_inter_eq {N : ℕ} (B : Finset (Fin N)) (k a : ℕ) (hak : a ≤ k) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => (S ∩ B).card = a)).card =
      B.card.choose a * (N - B.card).choose (k - a) := by
  have hc : ((Finset.univ : Finset (Fin N)) \ B).card = N - B.card := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
  rw [← hc, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  apply Finset.card_nbij' (fun S => (S ∩ B, S \ B)) (fun XY => XY.1 ∪ XY.2)
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
    have := Finset.card_sdiff_add_card_inter S B
    refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, by omega⟩⟩
  · intro XY hXY
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hXY
    obtain ⟨⟨hX, hXc⟩, ⟨hY, hYc⟩⟩ := hXY
    have hdis : Disjoint XY.1 XY.2 := by
      rw [Finset.disjoint_left]
      intro i hi hi2
      have := hY hi2
      simp only [Finset.mem_sdiff] at this
      exact this.2 (hX hi)
    have hint : (XY.1 ∪ XY.2) ∩ B = XY.1 := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact h
        · have := hY h; simp only [Finset.mem_sdiff] at this; exact absurd hb this.2
      · intro h; exact ⟨Or.inl h, hX h⟩
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hint]; exact hXc⟩
    rw [Finset.card_union_of_disjoint hdis]
    omega
  · intro S _
    show S ∩ B ∪ S \ B = S
    rw [Finset.union_comm]
    exact Finset.sdiff_union_inter S B
  · intro XY hXY
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hXY
    obtain ⟨⟨hX, _⟩, ⟨hY, _⟩⟩ := hXY
    have hYB : ∀ i ∈ XY.2, i ∉ B := fun i hi => (Finset.mem_sdiff.1 (hY hi)).2
    ext i
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact h
        · exact absurd hb (hYB i h)
      · intro h; exact ⟨Or.inl h, hX h⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact absurd (hX h) hb
        · exact h
      · intro h; exact ⟨Or.inr h, hYB i h⟩

/-- **The panel's adversarial count is hypergeometric (Proposition 7.7, `h(a)`).** Averaged over the `k`-sets of
`N` seats drawn uniformly, a function `G` of the number of seats of `B` on the panel has mean
`Σ_{a ≤ k} h(a)·G(a)`, with `h` taken at `A = |B|`. -/
theorem thr_avg_eq {N : ℕ} (B : Finset (Fin N)) (k : ℕ) (hk : k ≤ N) (G : ℕ → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, G (S ∩ B).card) / (N.choose k : ℝ) =
      ∑ a ∈ Finset.range (k + 1), hyp N B.card k a * G a := by
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hmap : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (S ∩ B).card ∈ Finset.range (k + 1) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := B))
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.1 hS).2]), Finset.sum_const, nsmul_eq_mul,
    thr_card_inter_eq B k a hak, hyp]
  push_cast
  field_simp

/-- **Relabelling raises the count (Proposition 7.7, proof of (a)).** With `A' ≤ A` adversarial seats in the pool,
the mean over the uniform draw of a function `G` of the adversarial count, `G` not falling on `[0, k]`, is at most
its mean `Σ_a h(a)·G(a)` when exactly `A` of the `N` seats are the adversary's. -/
theorem thr_avg_le {N : ℕ} (Adv : Finset (Fin N)) (A k : ℕ) (hA : Adv.card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (G : ℕ → ℝ) (hG : ∀ a b, a ≤ b → b ≤ k → G a ≤ G b) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, G (S ∩ Adv).card) / (N.choose k : ℝ) ≤
      ∑ a ∈ Finset.range (k + 1), hyp N A k a * G a := by
  obtain ⟨B, hAB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Adv) hA
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hAN)
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [← hB, ← thr_avg_eq B k hk G]
  apply div_le_div_of_nonneg_right _ hCk.le
  apply Finset.sum_le_sum
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  apply hG
  · exact Finset.card_le_card (Finset.inter_subset_inter_left hAB)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans hS.2.le

/-- (definition) The chance that a panel `S` acts on an attempt outside a blind round when it acts on `k − r` passes:
its adversarial seats `S ∩ Adv` all pass, and its honest seats `S \ Adv` pass independently, the `i`-th with chance
`p i`, so at least `k − r − |S ∩ Adv|` of them must pass (`thrTail_eq_indep`: the chance under `indepLaw`). -/
noncomputable def thrPanelPass {N : ℕ} (k r : ℕ) (Adv S : Finset (Fin N)) (p : Fin N → ℝ) : ℝ :=
  thrTail (S \ Adv).card (fun i => p ((S \ Adv).equivFin.symm i)) ((k : ℤ) - r - (S ∩ Adv).card)

/-- (definition) The chance that an attempt passes a panel of `k` drawn uniformly without replacement that acts on
`k − r` passes: round states `ω` with weights `w ω`, a blind round passing every attempt, and otherwise the panel
`S` acting with chance `thrPanelPass`, honest seats passing with chances `p ω S` given the state and the panel. -/
noncomputable def thrEscape {Ω : Type*} [Fintype Ω] (N k r : ℕ) (w : Ω → ℝ) (blind : Ω → Bool)
    (Adv : Ω → Finset (Fin N)) (p : Ω → Finset (Fin N) → Fin N → ℝ) : ℝ :=
  ∑ ω, w ω * (if blind ω = true then 1 else
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, thrPanelPass k r (Adv ω) S (p ω S)) / (N.choose k : ℝ))

/-- (helper) Per state: the mean over panels of `thrPanelPass` is at most `Σ_a h(a)·B_{k − a}(t, k − r − a)`. -/
theorem thr_state_le {N : ℕ} (A k r : ℕ) (Adv : Finset (Fin N)) (p : Finset (Fin N) → Fin N → ℝ) (t : ℝ)
    (hA : Adv.card ≤ A) (hAN : A ≤ N) (hk : k ≤ N) (hp0 : ∀ S i, 0 ≤ p S i) (hpt : ∀ S i, p S i ≤ t)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, thrPanelPass k r Adv S (p S)) / (N.choose k : ℝ) ≤
      ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a) := by
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun S hS => ?_) hCk.le)
    (thr_avg_le Adv A k hA hAN hk (fun a => binTail (k - a) t ((k : ℤ) - r - a))
      (fun a b hab hbk => binTail_shift_mono k t ((k : ℤ) - r) t0 t1 a b hab hbk))
  rw [Finset.mem_powersetCard] at hS
  have hcard : (S \ Adv).card = k - (S ∩ Adv).card := by
    have := Finset.card_sdiff_add_card_inter S Adv
    omega
  unfold thrPanelPass
  rw [← hcard]
  exact thrTail_le_binTail _ _ t _ (fun i => hp0 S _) (fun i => hpt S _) t1

/-- **Proposition 7.7(a) (a panel that acts on `k − r` of `k`).** Let a panel of `k ≤ N` seats be drawn uniformly
without replacement from `N` eligible seats, independently of the request, at most `A ≤ N` of them the adversary's in
every round state, and let it act when at least `k − r` of its seats pass. Adversarial seats pass every attempt of
their side; a round is blind (every seat passes) with chance at most `s`; outside blind rounds, given the state and
the panel, honest seats pass independently, each with chance at most `t ≤ 1`. Then an attempt passes with chance at
most `s + (1 − s)·Σ_{a ≤ k} h(a)·B_{k − a}(t, k − r − a)`. -/
theorem thr_escape_le {Ω : Type*} [Fintype Ω] (N A k r : ℕ) (w : Ω → ℝ) (blind : Ω → Bool)
    (Adv : Ω → Finset (Fin N)) (p : Ω → Finset (Fin N) → Fin N → ℝ) (s t : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hs : ∑ ω, w ω * (if blind ω = true then 1 else 0) ≤ s)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (hp0 : ∀ ω S i, 0 ≤ p ω S i) (hpt : ∀ ω S i, p ω S i ≤ t) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    thrEscape N k r w blind Adv p ≤
      s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a) := by
  set G := ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a) with hGdef
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hG1 : G ≤ 1 := by
    obtain ⟨B, -, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset (Finset.univ : Finset (Fin N)))
      (Nat.zero_le A) (by rw [Finset.card_univ, Fintype.card_fin]; exact hAN)
    rw [hGdef, ← hB, ← thr_avg_eq B k hk (fun a => binTail (k - a) t ((k : ℤ) - r - a)), div_le_one hCk]
    calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, binTail (k - (S ∩ B).card) t ((k : ℤ) - r - (S ∩ B).card)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (1 : ℝ) :=
          Finset.sum_le_sum fun S _ => (binTail_mem _ t _ t0 t1).2
      _ = (N.choose k : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hterm : ∀ ω, w ω * (if blind ω = true then 1 else
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, thrPanelPass k r (Adv ω) S (p ω S)) /
        (N.choose k : ℝ)) ≤ w ω * (if blind ω = true then 1 else 0) * (1 - G) + w ω * G := by
    intro ω
    by_cases hb : blind ω = true
    · simp only [hb, ↓reduceIte]; ring_nf; exact le_rfl
    · simp only [hb, ↓reduceIte, Bool.false_eq_true]
      have := thr_state_le A k r (Adv ω) (p ω) t (hA ω) hAN hk (hp0 ω) (hpt ω) t0 t1
      nlinarith [mul_le_mul_of_nonneg_left this (hw ω)]
  unfold thrEscape
  refine (Finset.sum_le_sum fun ω _ => hterm ω).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1]
  nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hG1)]

/-- (definition) The chance that a panel `S` refuses an honest request when it acts on `k − r` passes: its honest seats
`S \ Adv` refuse independently, the `i`-th with chance `q i`, and its adversarial seats refuse as they choose, `adv ω`
of them when the honest refusals are `ω` (any rule, even one that sees the honest votes); the request is refused when
at least `r + 1` seats refuse. -/
noncomputable def thrPanelRefuse {N : ℕ} (r : ℕ) (Adv S : Finset (Fin N)) (q : Fin N → ℝ)
    (adv : (Fin (S \ Adv).card → Bool) → ℕ) : ℝ :=
  ∑ ω, indepLaw (fun i => q ((S \ Adv).equivFin.symm i)) ω *
    (if (r : ℤ) + 1 ≤ thrCount ω + (adv ω : ℤ) then 1 else 0)

/-- (helper) The law of independent draws is nonnegative when every chance lies in `[0, 1]`. -/
theorem thr_indepLaw_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin n → Bool) :
    0 ≤ indepLaw p ω :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hp i]

/-- **Proposition 7.7(b), first bound.** Under the premises of (a), with honest seats refusing an honest request
independently, each with chance at most `f ≤ 1`, and adversarial seats refusing as they choose (at most all of
them), an honest request is refused with chance at most `Σ_{a ≤ k} h(a)·B_{k − a}(f, r + 1 − a)`. -/
theorem thr_refusal_le {Ω : Type*} [Fintype Ω] (N A k r : ℕ) (w : Ω → ℝ) (Adv : Ω → Finset (Fin N))
    (q : Ω → Finset (Fin N) → Fin N → ℝ)
    (adv : ∀ (ω : Ω) (S : Finset (Fin N)), (Fin (S \ Adv ω).card → Bool) → ℕ) (f : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hA : ∀ ω, (Adv ω).card ≤ A) (hAN : A ≤ N) (hk : k ≤ N)
    (hq0 : ∀ ω S i, 0 ≤ q ω S i) (hqf : ∀ ω S i, q ω S i ≤ f) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (hadv : ∀ ω S v, adv ω S v ≤ (S ∩ Adv ω).card) :
    ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        thrPanelRefuse r (Adv ω) S (q ω S) (adv ω S)) / (N.choose k : ℝ)) ≤
      ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) f ((r : ℤ) + 1 - a) := by
  set G := ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) f ((r : ℤ) + 1 - a)
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hstate : ∀ ω, (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      thrPanelRefuse r (Adv ω) S (q ω S) (adv ω S)) / (N.choose k : ℝ) ≤ G := by
    intro ω
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun S hS => ?_) hCk.le)
      (thr_avg_le (Adv ω) A k (hA ω) hAN hk (fun a => binTail (k - a) f ((r : ℤ) + 1 - a))
        (fun a b hab hbk => binTail_shift_mono k f ((r : ℤ) + 1) f0 f1 a b hab hbk))
    rw [Finset.mem_powersetCard] at hS
    have hcard : (S \ Adv ω).card = k - (S ∩ Adv ω).card := by
      have := Finset.card_sdiff_add_card_inter S (Adv ω)
      omega
    show _ ≤ binTail (k - (S ∩ Adv ω).card) f ((r : ℤ) + 1 - (S ∩ Adv ω).card)
    rw [← hcard]
    refine le_trans ?_ (thrTail_le_binTail _ (fun i => q ω S ((S \ Adv ω).equivFin.symm i)) f _
      (fun i => hq0 ω S _) (fun i => hqf ω S _) f1)
    rw [thrTail_eq_indep]
    unfold thrPanelRefuse
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (thr_indepLaw_nonneg _ (fun i => ⟨hq0 ω S _, (hqf ω S _).trans f1⟩) v)
    have := hadv ω S v
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  calc ∑ ω, w ω * ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        thrPanelRefuse r (Adv ω) S (q ω S) (adv ω S)) / (N.choose k : ℝ))
      ≤ ∑ ω, w ω * G := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstate ω) (hw ω)
    _ = G := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Proposition 7.7(c).** At `r = 0` the bound of (a) is `s + (1 − s)·Σ_{a ≤ k} h(a)·t^(k − a)`, the chance for a
unanimous panel under the same premise: `B_{k − a}(t, k − a) = t^(k − a)`. -/
theorem thr_unanimous (N A k : ℕ) (s t : ℝ) :
    s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - ((0 : ℕ) : ℤ) - a) =
      s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * t ^ (k - a) := by
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [show (k : ℤ) - ((0 : ℕ) : ℤ) - a = ((k - a : ℕ) : ℤ) by push_cast [hak]; ring, binTail_self]

/-- (helper) The `k`-sets of `N` seats that hold a given seat number `C(N − 1, k − 1)`, for `k ≥ 1`. -/
theorem thr_card_mem {N : ℕ} (i : Fin N) (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => i ∈ S)).card = (N - 1).choose (k - 1) := by
  have hc : ((Finset.univ : Finset (Fin N)).erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun S => S.erase i) (fun T => insert i T)
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i (Finset.subset_univ S), ?_⟩
    rw [Finset.card_erase_of_mem hS.2, hS.1.2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hiT : i ∉ T := fun h => by simpa using hT.1 h
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i T⟩
    rw [Finset.card_insert_of_notMem hiT, hT.2]
    omega
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
    exact Finset.insert_erase hS.2
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hiT : i ∉ T := fun h => by simpa using hT.1 h
    exact Finset.erase_insert hiT

/-- (helper) Summed over the `k`-sets of `N` seats, the number of seats of a set `R` on the panel is
`C(N − 1, k − 1)·|R|`. -/
theorem thr_sum_card_inter {N : ℕ} (R : Finset (Fin N)) (k : ℕ) (hk : 1 ≤ k) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ((S ∩ R).card : ℝ) =
      ((N - 1).choose (k - 1) : ℝ) * (R.card : ℝ) := by
  have h1 : ∀ S : Finset (Fin N), ((S ∩ R).card : ℝ) = ∑ i ∈ R, (if i ∈ S then 1 else 0) := by
    intro S
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones R, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_boole, thr_card_mem i k hk]
  simp

/-- **Proposition 7.7(b), Markov's bound.** Let the refusals of all `N` seats on an honest request have any joint
law `μ` (no independence), each seat outside `Adv` refusing with chance at most `f ≤ 1` and the seats of `Adv`, at most
`A ≤ N` of them, as they choose, and let a panel of `1 ≤ k ≤ N` seats be drawn uniformly without replacement,
independently of the refusals. Then the panel has at least `r + 1` refusals with chance at most `k·f_A/(r + 1)`,
`f_A = A/N + (1 − A/N)·f`. -/
theorem thr_refusal_markov (N A k r : ℕ) (Adv : Finset (Fin N)) (μ : (Fin N → Bool) → ℝ) (f : ℝ)
    (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hf : ∀ i ∉ Adv, ∑ σ, μ σ * (if σ i = true then 1 else 0) ≤ f) (f1 : f ≤ 1)
    (hA : Adv.card ≤ A) (hAN : A ≤ N) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, μ σ *
        (if r + 1 ≤ (S.filter (fun i => σ i = true)).card then 1 else 0)) / (N.choose k : ℝ) ≤
      (k : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) / (r + 1) := by
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set R : (Fin N → Bool) → Finset (Fin N) := fun σ => Finset.univ.filter (fun i => σ i = true)
  have hfil : ∀ S σ, S.filter (fun i => σ i = true) = S ∩ R σ := by
    intro S σ; ext i; simp only [Finset.mem_filter, Finset.mem_inter, R, Finset.mem_univ, true_and]
  -- Markov per panel and pattern
  have hmk : ∀ S σ, μ σ * (if r + 1 ≤ (S.filter (fun i => σ i = true)).card then (1 : ℝ) else 0) ≤
      μ σ * (((S ∩ R σ).card : ℝ) / ((r : ℝ) + 1)) := by
    intro S σ
    apply mul_le_mul_of_nonneg_left _ (hμ σ)
    rw [hfil]
    split_ifs with h
    · rw [le_div_iff₀ hr, one_mul]; exact_mod_cast h
    · exact div_nonneg (Nat.cast_nonneg _) hr.le
  -- each seat's chance
  set ρ : Fin N → ℝ := fun i => ∑ σ, μ σ * (if σ i = true then 1 else 0)
  have hρ1 : ∀ i, ρ i ≤ 1 := by
    intro i
    rw [← hμ1]
    exact Finset.sum_le_sum fun σ _ => by
      split_ifs <;> nlinarith [hμ σ]
  have hcount : ∀ σ, ((R σ).card : ℝ) = ∑ i, (if σ i = true then (1 : ℝ) else 0) := by
    intro σ; rw [Finset.sum_boole]
  have hsumρ : ∑ σ, μ σ * ((R σ).card : ℝ) = ∑ i, ρ i := by
    simp_rw [hcount, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hρle : ∑ i, ρ i ≤ (Adv.card : ℝ) + ((N : ℝ) - Adv.card) * f := by
    rw [← Finset.sum_add_sum_compl Adv]
    have h1 : ∑ i ∈ Adv, ρ i ≤ Adv.card := by
      calc ∑ i ∈ Adv, ρ i ≤ ∑ i ∈ Adv, (1 : ℝ) := Finset.sum_le_sum fun i _ => hρ1 i
        _ = Adv.card := by simp
    have h2 : ∑ i ∈ Advᶜ, ρ i ≤ ((N : ℝ) - Adv.card) * f := by
      calc ∑ i ∈ Advᶜ, ρ i ≤ ∑ i ∈ Advᶜ, f :=
            Finset.sum_le_sum fun i hi => hf i (Finset.mem_compl.1 hi)
        _ = ((N : ℝ) - Adv.card) * f := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
              Nat.cast_sub (by simpa using Adv.card_le_univ)]
    linarith
  -- the ratio C(N − 1, k − 1)/C(N, k) = k/N
  have hratio : ((N - 1).choose (k - 1) : ℝ) * N = (N.choose k : ℝ) * k := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq n j
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]
    exact_mod_cast this
  have hnum : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, μ σ *
        (if r + 1 ≤ (S.filter (fun i => σ i = true)).card then (1 : ℝ) else 0) ≤
      ((N - 1).choose (k - 1) : ℝ) * ((Adv.card : ℝ) + ((N : ℝ) - Adv.card) * f) / ((r : ℝ) + 1) := by
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ σ, μ σ * (((S ∩ R σ).card : ℝ) / ((r : ℝ) + 1)) :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun σ _ => hmk S σ
      _ = (∑ σ, μ σ * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ((S ∩ R σ).card : ℝ)) / ((r : ℝ) + 1) := by
          rw [Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro S _
          ring
      _ = ((N - 1).choose (k - 1) : ℝ) * (∑ σ, μ σ * ((R σ).card : ℝ)) / ((r : ℝ) + 1) := by
          simp_rw [thr_sum_card_inter _ k hk1]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro σ _; ring
      _ ≤ _ := by
          rw [hsumρ]
          apply div_le_div_of_nonneg_right _ hr.le
          exact mul_le_mul_of_nonneg_left hρle (Nat.cast_nonneg _)
  rw [div_le_iff₀ hCk]
  refine hnum.trans ?_
  have hAr : (Adv.card : ℝ) ≤ A := by exact_mod_cast hA
  have hkey : ((Adv.card : ℝ) + ((N : ℝ) - Adv.card) * f) ≤ (N : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) := by
    have e : (N : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) = A + (N - A) * f := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hAr (sub_nonneg.2 f1)]
  have hC1 : (0 : ℝ) ≤ ((N - 1).choose (k - 1) : ℝ) := Nat.cast_nonneg _
  calc ((N - 1).choose (k - 1) : ℝ) * ((Adv.card : ℝ) + ((N : ℝ) - Adv.card) * f) / ((r : ℝ) + 1)
      ≤ ((N - 1).choose (k - 1) : ℝ) * ((N : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f)) / ((r : ℝ) + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hC1) hr.le
    _ = (k : ℝ) * ((A : ℝ) / N + (1 - (A : ℝ) / N) * f) / (r + 1) * (N.choose k : ℝ) := by
        rw [← mul_assoc, hratio]
        field_simp

/-! ### Closed forms and the worked numbers of Section 12's pool -/

/-- (definition) The binomial point chance `C(n, j)·t^j·(1 − t)^(n − j)`. -/
noncomputable def binPt (n : ℕ) (t : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)

/-- (helper) Pascal's rule for the point chances. -/
theorem binPt_succ_succ (n j : ℕ) (t : ℝ) :
    binPt (n + 1) t (j + 1) = t * binPt n t j + (1 - t) * binPt n t (j + 1) := by
  unfold binPt
  rcases lt_trichotomy j n with h | h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + m + 1 + 1 - (j + 1) = m + 1 by omega, show j + m + 1 - j = m + 1 by omega,
      show j + m + 1 - (j + 1) = m by omega, Nat.choose_succ_succ]
    push_cast
    ring
  · subst h
    rw [Nat.choose_succ_succ, Nat.choose_succ_self, Nat.choose_self]
    simp
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1), Nat.choose_eq_zero_of_lt h,
      Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    simp

/-- (helper) The point chance at `0`. -/
theorem binPt_zero_succ (n : ℕ) (t : ℝ) : binPt (n + 1) t 0 = (1 - t) * binPt n t 0 := by
  simp [binPt, pow_succ]
  ring

/-- (helper) No point chance past `n`. -/
theorem binPt_eq_zero (n : ℕ) (t : ℝ) (j : ℕ) (h : n < j) : binPt n t j = 0 := by
  simp [binPt, Nat.choose_eq_zero_of_lt h]

/-- (definition) The closed form `Σ_{x ≤ j ≤ n} C(n, j)·t^j·(1 − t)^(n − j)`. -/
noncomputable def btC (n : ℕ) (t : ℝ) (x : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if x ≤ (j : ℤ) then binPt n t j else 0

/-- (helper) The closed form obeys the recursion of `thrTail`. -/
theorem btC_succ (n : ℕ) (t : ℝ) (x : ℤ) : btC (n + 1) t x = t * btC n t (x - 1) + (1 - t) * btC n t x := by
  have hext : btC n t x = ∑ j ∈ Finset.range (n + 2), (if x ≤ (j : ℤ) then binPt n t j else 0) := by
    unfold btC
    rw [Finset.sum_range_succ _ (n + 1), binPt_eq_zero n t (n + 1) (by omega)]
    simp
  rw [hext]
  unfold btC
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' (fun j => if x ≤ (j : ℤ) then binPt n t j else 0) (n + 1)]
  have hterm : ∀ j : ℕ, (if x ≤ ((j + 1 : ℕ) : ℤ) then binPt (n + 1) t (j + 1) else 0) =
      t * (if x - 1 ≤ (j : ℤ) then binPt n t j else 0) +
        (1 - t) * (if x ≤ ((j + 1 : ℕ) : ℤ) then binPt n t (j + 1) else 0) := by
    intro j
    rw [binPt_succ_succ]
    push_cast
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, binPt_zero_succ, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [Nat.cast_zero]
  split_ifs <;> ring

/-- (helper) The recursion behind `binTail_eq_btC`. -/
theorem binTail_eq_btC_aux (t : ℝ) : ∀ (n : ℕ) (x : ℤ), binTail n t x = btC n t x
  | 0, x => by simp [binTail, thrTail, btC, binPt]
  | n + 1, x => by
    rw [btC_succ, ← binTail_eq_btC_aux t n, ← binTail_eq_btC_aux t n]
    rfl

/-- **The closed form of `B_n(t, x)`.** `B_n(t, x) = Σ_{x ≤ j ≤ n} C(n, j)·t^j·(1 − t)^(n − j)`. -/
theorem binTail_eq_btC (t : ℝ) : ∀ (n : ℕ) (x : ℤ), binTail n t x = btC n t x := by
  exact binTail_eq_btC_aux t

/-- (definition) The numerator, in whole numbers, of `Σ_{a ≤ k} h(a)·B_{k − a}(1/d, m(a))` over
`C(N, k)·d^k`. -/
def thrNum (N A k d : ℕ) (m : ℕ → ℤ) : ℕ :=
  ∑ a ∈ Finset.range (k + 1), A.choose a * (N - A).choose (k - a) * d ^ a *
    ∑ j ∈ Finset.range (k - a + 1), if m a ≤ (j : ℤ) then (k - a).choose j * (d - 1) ^ (k - a - j) else 0

/-- (helper) One term of the closed form over the common denominator `C(N, k)·d^k`. -/
theorem thr_term (N A k a j d : ℕ) (hd : 1 ≤ d) (hk : k ≤ N) (hak : a ≤ k) :
    hyp N A k a * binPt (k - a) (1 / (d : ℝ)) j =
      ((A.choose a * (N - A).choose (k - a) * d ^ a * ((k - a).choose j * (d - 1) ^ (k - a - j)) : ℕ) : ℝ) /
        ((N.choose k * d ^ k : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hCk : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rcases le_or_gt j (k - a) with hj | hj
  · have hpow : (d : ℝ) ^ k = (d : ℝ) ^ a * ((d : ℝ) ^ j * (d : ℝ) ^ (k - a - j)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    unfold hyp binPt
    push_cast [Nat.cast_sub hd]
    rw [hpow, one_div, inv_pow, sub_eq_add_neg (1 : ℝ), show (1 : ℝ) + -(d : ℝ)⁻¹ = ((d : ℝ) - 1) / d by
      field_simp; ring, div_pow]
    field_simp
  · unfold binPt
    rw [Nat.choose_eq_zero_of_lt hj]
    simp

/-- (helper) The sum `Σ_{a ≤ k} h(a)·B_{k − a}(1/d, m(a))` is `thrNum/(C(N, k)·d^k)`. -/
theorem thr_num_eq (N A k d : ℕ) (hd : 1 ≤ d) (hk : k ≤ N) (m : ℕ → ℤ) :
    ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) (1 / (d : ℝ)) (m a) =
      (thrNum N A k d m : ℝ) / ((N.choose k * d ^ k : ℕ) : ℝ) := by
  unfold thrNum
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [binTail_eq_btC, btC, Finset.mul_sum, Finset.mul_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · exact thr_term N A k a j d hd hk hak
  · simp

/-- (definition) The bound of Proposition 7.7(a): `s + (1 − s)·Σ_{a ≤ k} h(a)·B_{k − a}(t, k − r − a)`. -/
noncomputable def thrBound (N A k r : ℕ) (s t : ℝ) : ℝ :=
  s + (1 - s) * ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) t ((k : ℤ) - r - a)

/-- (definition) The first bound of Proposition 7.7(b): `Σ_{a ≤ k} h(a)·B_{k − a}(f, r + 1 − a)`. -/
noncomputable def thrRefBound (N A k r : ℕ) (f : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), hyp N A k a * binTail (k - a) f ((r : ℤ) + 1 - a)

/-- (helper) A sum over `0, …, n − 1` by plain recursion, for evaluation in the kernel. -/
def thrSumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => thrSumTo f n + f n

/-- (helper) `thrSumTo` is the sum over `Finset.range`. -/
theorem thrSumTo_eq (f : ℕ → ℕ) : ∀ n, thrSumTo f n = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [thrSumTo, thrSumTo_eq f n, Finset.sum_range_succ]

/-- (helper) `C(n, k)` as `n(n − 1)⋯(n − k + 1)/k!`, for evaluation in the kernel. -/
def thrChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- (helper) `thrChoose` is `Nat.choose`. -/
theorem thrChoose_eq (n k : ℕ) : thrChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- (helper) `thrNum` written for evaluation in the kernel. -/
def thrNumC (N A k d : ℕ) (m : ℕ → ℤ) : ℕ :=
  thrSumTo (fun a => thrChoose A a * thrChoose (N - A) (k - a) * d ^ a *
    thrSumTo (fun j => if m a ≤ (j : ℤ) then thrChoose (k - a) j * (d - 1) ^ (k - a - j) else 0) (k - a + 1))
    (k + 1)

/-- (helper) `thrNumC = thrNum`. -/
theorem thrNumC_eq (N A k d : ℕ) (m : ℕ → ℤ) : thrNumC N A k d m = thrNum N A k d m := by
  unfold thrNumC thrNum
  simp only [thrSumTo_eq, thrChoose_eq]

/-- (helper) Reading a lower bound off whole numbers. -/
theorem thr_ratio_ge (X Y c e : ℕ) (hY : 0 < Y) (he : 0 < e) (h : c * Y ≤ e * X) : (c : ℝ) / e ≤ (X : ℝ) / Y := by
  rw [div_le_div_iff₀ (by exact_mod_cast he) (by exact_mod_cast hY)]
  exact_mod_cast (by linarith : c * Y ≤ X * e)

/-- (helper) Reading an upper bound off whole numbers. -/
theorem thr_ratio_lt (X Y c e : ℕ) (hY : 0 < Y) (he : 0 < e) (h : e * X < c * Y) : (X : ℝ) / Y < (c : ℝ) / e := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hY) (by exact_mod_cast he)]
  exact_mod_cast (by linarith : X * e < c * Y)

/-- (helper) The bound of (a) with `t = 1/10`, `s = 1/100`, in whole numbers. -/
theorem thrBound_eq (N A k r : ℕ) (hk : k ≤ N) :
    thrBound N A k r (1 / 100) (1 / 10) = 1 / 100 + 99 / 100 *
      ((thrNumC N A k 10 (fun a => (k : ℤ) - r - a) : ℝ) / ((thrChoose N k * 10 ^ k : ℕ) : ℝ)) := by
  rw [thrNumC_eq, thrChoose_eq, ← thr_num_eq N A k 10 (by norm_num) hk, thrBound]
  norm_num

/-- (helper) The first bound of (b) with `f = 1/100`, in whole numbers. -/
theorem thrRefBound_eq (N A k r : ℕ) (hk : k ≤ N) :
    thrRefBound N A k r (1 / 100) =
      (thrNumC N A k 100 (fun a => (r : ℤ) + 1 - a) : ℝ) / ((thrChoose N k * 100 ^ k : ℕ) : ℝ) := by
  rw [thrNumC_eq, thrChoose_eq, ← thr_num_eq N A k 100 (by norm_num) hk, thrRefBound]
  norm_num

/-- **Worked numbers after Proposition 7.7, a panel of `50` acting when `28` pass (escape, from below).** In Section
12's pool (`32` of `95` seats the adversary's, `t = 1/10`, `s = 1/100`), the bound of (a) at `k = 50`, `r = 22` is at
least `0.01355`. -/
theorem worked_thr_fifty_escape_ge : (1355 / 100000 : ℝ) ≤ thrBound 95 32 50 22 (1 / 100) (1 / 10) := by
  have hY : 0 < thrChoose 95 50 * 10 ^ 50 := by decide +kernel
  have h := thr_ratio_ge (thrNumC 95 32 50 10 (fun a => ((50 : ℕ) : ℤ) - ((22 : ℕ) : ℤ) - a)) _ 355 99000 hY
    (by norm_num) (by decide +kernel)
  rw [thrBound_eq 95 32 50 22 (by norm_num)]
  simp only [Nat.cast_ofNat] at h
  linarith

set_option maxRecDepth 100000 in
/-- **The same, from above: below `0.01365`** (the paper prints `0.0136`; the value is `0.013628…`). -/
theorem worked_thr_fifty_escape_lt : thrBound 95 32 50 22 (1 / 100) (1 / 10) < 1365 / 100000 := by
  have hY : 0 < thrChoose 95 50 * 10 ^ 50 := by decide +kernel
  have h := thr_ratio_lt (thrNumC 95 32 50 10 (fun a => ((50 : ℕ) : ℤ) - ((22 : ℕ) : ℤ) - a)) _ 365 99000 hY
    (by norm_num) (by decide +kernel)
  rw [thrBound_eq 95 32 50 22 (by norm_num)]
  simp only [Nat.cast_ofNat] at h
  linarith

/-- **The panel of `50` acting when `28` pass refuses about `1.1%` (Proposition 7.7(b), first bound):** with
`f = 1/100`, the bound lies in `[0.0105, 0.0115)` (the value is `0.011443…`). -/
theorem worked_thr_fifty_refusal : (105 / 10000 : ℝ) ≤ thrRefBound 95 32 50 22 (1 / 100) ∧
    thrRefBound 95 32 50 22 (1 / 100) < 115 / 10000 := by
  constructor
  · have hY : 0 < thrChoose 95 50 * 100 ^ 50 := by decide +kernel
    have h := thr_ratio_ge (thrNumC 95 32 50 100 (fun a => ((22 : ℕ) : ℤ) + 1 - a)) _ 105 10000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 50 22 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hY : 0 < thrChoose 95 50 * 100 ^ 50 := by decide +kernel
    have h := thr_ratio_lt (thrNumC 95 32 50 100 (fun a => ((22 : ℕ) : ℤ) + 1 - a)) _ 115 10000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 50 22 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith

/-- **A panel of `60` acting when `32` pass (escape):** the bound of (a) at `k = 60`, `r = 28` lies in
`[0.01455, 0.01465)` (printed `0.0146`; the value is `0.014585…`). -/
theorem worked_thr_sixty_escape : (1455 / 100000 : ℝ) ≤ thrBound 95 32 60 28 (1 / 100) (1 / 10) ∧
    thrBound 95 32 60 28 (1 / 100) (1 / 10) < 1465 / 100000 := by
  constructor
  · have hY : 0 < thrChoose 95 60 * 10 ^ 60 := by decide +kernel
    have h := thr_ratio_ge (thrNumC 95 32 60 10 (fun a => ((60 : ℕ) : ℤ) - ((28 : ℕ) : ℤ) - a)) _ 455 99000 hY
      (by norm_num) (by decide +kernel)
    rw [thrBound_eq 95 32 60 28 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hY : 0 < thrChoose 95 60 * 10 ^ 60 := by decide +kernel
    have h := thr_ratio_lt (thrNumC 95 32 60 10 (fun a => ((60 : ℕ) : ℤ) - ((28 : ℕ) : ℤ) - a)) _ 465 99000 hY
      (by norm_num) (by decide +kernel)
    rw [thrBound_eq 95 32 60 28 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith

/-- **A panel of `60` acting when `32` pass refuses about `0.02%`:** the first bound of (b) lies in
`[0.00015, 0.00025)` (the value is `0.000214…`). -/
theorem worked_thr_sixty_refusal : (15 / 100000 : ℝ) ≤ thrRefBound 95 32 60 28 (1 / 100) ∧
    thrRefBound 95 32 60 28 (1 / 100) < 25 / 100000 := by
  constructor
  · have hY : 0 < thrChoose 95 60 * 100 ^ 60 := by decide +kernel
    have h := thr_ratio_ge (thrNumC 95 32 60 100 (fun a => ((28 : ℕ) : ℤ) + 1 - a)) _ 15 100000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 60 28 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hY : 0 < thrChoose 95 60 * 100 ^ 60 := by decide +kernel
    have h := thr_ratio_lt (thrNumC 95 32 60 100 (fun a => ((28 : ℕ) : ℤ) + 1 - a)) _ 25 100000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 60 28 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith

/-- **The unanimous panel needs six seats (Proposition 7.7(c) in Section 12's pool):** at `r = 0` the bound is below
the target `0.015` at `k = 6` and above it at every `k` from `1` to `5`. -/
theorem worked_thr_unanimous_six : thrBound 95 32 6 0 (1 / 100) (1 / 10) < 15 / 1000 ∧
    (∀ k ∈ Finset.Icc 1 5, (15 / 1000 : ℝ) < thrBound 95 32 k 0 (1 / 100) (1 / 10)) := by
  constructor
  · have hY : 0 < thrChoose 95 6 * 10 ^ 6 := by decide +kernel
    have h := thr_ratio_lt (thrNumC 95 32 6 10 (fun a => ((6 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 500 99000 hY
      (by norm_num) (by decide +kernel)
    rw [thrBound_eq 95 32 6 0 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith
  · intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨h1, h5⟩ := hk
    interval_cases k
    · have hY : 0 < thrChoose 95 1 * 10 ^ 1 := by decide +kernel
      have h := thr_ratio_ge (thrNumC 95 32 1 10 (fun a => ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 600 99000 hY
        (by norm_num) (by decide +kernel)
      rw [thrBound_eq 95 32 1 0 (by norm_num)]
      simp only [Nat.cast_ofNat] at h
      linarith
    · have hY : 0 < thrChoose 95 2 * 10 ^ 2 := by decide +kernel
      have h := thr_ratio_ge (thrNumC 95 32 2 10 (fun a => ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 600 99000 hY
        (by norm_num) (by decide +kernel)
      rw [thrBound_eq 95 32 2 0 (by norm_num)]
      simp only [Nat.cast_ofNat] at h
      linarith
    · have hY : 0 < thrChoose 95 3 * 10 ^ 3 := by decide +kernel
      have h := thr_ratio_ge (thrNumC 95 32 3 10 (fun a => ((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 600 99000 hY
        (by norm_num) (by decide +kernel)
      rw [thrBound_eq 95 32 3 0 (by norm_num)]
      simp only [Nat.cast_ofNat] at h
      linarith
    · have hY : 0 < thrChoose 95 4 * 10 ^ 4 := by decide +kernel
      have h := thr_ratio_ge (thrNumC 95 32 4 10 (fun a => ((4 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 600 99000 hY
        (by norm_num) (by decide +kernel)
      rw [thrBound_eq 95 32 4 0 (by norm_num)]
      simp only [Nat.cast_ofNat] at h
      linarith
    · have hY : 0 < thrChoose 95 5 * 10 ^ 5 := by decide +kernel
      have h := thr_ratio_ge (thrNumC 95 32 5 10 (fun a => ((5 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - a)) _ 600 99000 hY
        (by norm_num) (by decide +kernel)
      rw [thrBound_eq 95 32 5 0 (by norm_num)]
      simp only [Nat.cast_ofNat] at h
      linarith

/-- **The unanimous panel of six refuses `92.6%` of honest requests (Proposition 7.7(b) at `r = 0`):** the bound
lies in `[0.9255, 0.9265)` (the value is `0.926397…`). -/
theorem worked_thr_unanimous_refusal : (9255 / 10000 : ℝ) ≤ thrRefBound 95 32 6 0 (1 / 100) ∧
    thrRefBound 95 32 6 0 (1 / 100) < 9265 / 10000 := by
  constructor
  · have hY : 0 < thrChoose 95 6 * 100 ^ 6 := by decide +kernel
    have h := thr_ratio_ge (thrNumC 95 32 6 100 (fun a => ((0 : ℕ) : ℤ) + 1 - a)) _ 9255 10000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 6 0 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hY : 0 < thrChoose 95 6 * 100 ^ 6 := by decide +kernel
    have h := thr_ratio_lt (thrNumC 95 32 6 100 (fun a => ((0 : ℕ) : ℤ) + 1 - a)) _ 9265 10000 hY
      (by norm_num) (by decide +kernel)
    rw [thrRefBound_eq 95 32 6 0 (by norm_num)]
    simp only [Nat.cast_ofNat] at h
    linarith

/-- **Markov's bound at the panel of `50` (Proposition 7.7(b), second bound):** `k·f_A/(r + 1)` with `k = 50`,
`r = 22`, `f_A = 32/95 + (1 − 32/95)/100` lies in `[0.745, 0.755)` (printed `0.75`). -/
theorem worked_thr_markov_fifty :
    (745 / 1000 : ℝ) ≤ (50 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (22 + 1) ∧
      (50 : ℝ) * ((32 : ℝ) / 95 + (1 - (32 : ℝ) / 95) * (1 / 100)) / (22 + 1) < 755 / 1000 := by
  constructor <;> norm_num

/-- **The blind part of the simple moment bound (after Proposition 7.7).** For `r ≤ k`,
`Σ_{a ≤ k − r} C(k, a)·q^a·C(k − a, r)·(1 − q)^(k − r − a) = C(k, r)`: with `π_m ≥ s(1 − q)^m` the moment bound
`C(h, m)·θ_m` charges blind rounds `s·C(k, r)`. -/
theorem thr_blind_identity (k r : ℕ) (q : ℝ) (hr : r ≤ k) :
    ∑ a ∈ Finset.range (k - r + 1), (k.choose a : ℝ) * q ^ a * ((k - a).choose r : ℝ) * (1 - q) ^ (k - r - a) =
      (k.choose r : ℝ) := by
  have hterm : ∀ a ∈ Finset.range (k - r + 1), (k.choose a : ℝ) * q ^ a * ((k - a).choose r : ℝ) *
      (1 - q) ^ (k - r - a) = (k.choose r : ℝ) * (q ^ a * (1 - q) ^ (k - r - a) * ((k - r).choose a : ℝ)) := by
    intro a ha
    have har : a + r ≤ k := by have := Finset.mem_range.1 ha; omega
    have e1 := Nat.choose_mul (n := k) (k := a + r) (s := a) (Nat.le_add_right a r)
    have e2 := Nat.choose_mul (n := k) (k := a + r) (s := r) (Nat.le_add_left r a)
    rw [Nat.choose_symm_add] at e1
    rw [show a + r - a = r by omega] at e1
    rw [show a + r - r = a by omega] at e2
    have e : k.choose a * (k - a).choose r = k.choose r * (k - r).choose a := by rw [← e1, e2]
    have e' : (k.choose a : ℝ) * ((k - a).choose r : ℝ) = (k.choose r : ℝ) * ((k - r).choose a : ℝ) := by
      exact_mod_cast e
    calc (k.choose a : ℝ) * q ^ a * ((k - a).choose r : ℝ) * (1 - q) ^ (k - r - a)
        = ((k.choose a : ℝ) * ((k - a).choose r : ℝ)) * (q ^ a * (1 - q) ^ (k - r - a)) := by ring
      _ = _ := by rw [e']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- **No `k − r` of `k` panel is certified by the simple moment bound at `s = 1/100` (after Proposition 7.7).**
For `1 ≤ r < k`, `C(k, r) ≥ 2`, so the blind part `s·C(k, r) ≥ 2/100` exceeds the target `15/1000`. -/
theorem thr_blind_part_above (k r : ℕ) (h1 : 1 ≤ r) (hrk : r < k) :
    (15 / 1000 : ℝ) < (1 / 100) * (k.choose r : ℝ) := by
  have h2 : 2 ≤ k.choose r := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    have := Nat.choose_pos (show r' ≤ k' by omega)
    have := Nat.choose_pos (show r'.succ ≤ k' by omega)
    omega
  have : (2 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast h2
  linarith

end Veil.Panels3

/-! ## Part P721 -/

namespace Veil.Panels3

open Veil

/-! ### Proposition 7.8 (a seat's rate on planted legitimate requests)

Model. A seat sees a stream of requests, a process `P : Process α` of `Veil.Ledger` on a finite alphabet of outcomes,
a history listing the outcomes newest first. `plant h x` says that the request extending `h` by `x` is a planted
legitimate request; `refuse h x` that the seat refuses it. The test process `seatM` moves only on plants, by the factor
`1 + λ(X − f̄)` with `X = 1` for a refusal. In part (c) the outcome is a pair `(z, o)`: `z` whether the request is a
plant, `o` everything the seat observes before it decides, and the seat's decision `W h o` reads only the past and `o`. -/

section Seat

variable {α : Type}

/-- (definition) The seat's test process along a history (newest outcome first): it starts at `1` and is multiplied,
at each plant, by `1 + λ(X − f̄)`, with `X = 1` if the seat refuses the plant and `0` otherwise; a request that is not a
plant leaves it unchanged. -/
noncomputable def seatM (lam fbar : ℝ) (plant refuse : List α → α → Bool) : List α → ℝ
  | [] => 1
  | x :: h => seatM lam fbar plant refuse h *
      (if plant h x then 1 + lam * ((if refuse h x then 1 else 0) - fbar) else 1)

/-- (definition) The number of plants along a history. -/
def seatPlants (plant : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatPlants plant h + (if plant h x then 1 else 0)

/-- (definition) The number of plants the seat refused along a history. -/
def seatPlantsRefused (plant refuse : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatPlantsRefused plant refuse h + (if plant h x && refuse h x then 1 else 0)

/-- (definition) The number of requests, plants or not, the seat refused along a history. -/
def seatRefused (refuse : List α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: h => seatRefused refuse h + (if refuse h x then 1 else 0)

/-- (definition) `ℓ₀ = −ln(1 − λf̄)`. -/
noncomputable def seatL0 (lam fbar : ℝ) : ℝ := -Real.log (1 - lam * fbar)

/-- (definition) `ℓ₁ = ln((1 + λ(1 − f̄))/(1 − λf̄))`. -/
noncomputable def seatL1 (lam fbar : ℝ) : ℝ := Real.log ((1 + lam * (1 - fbar)) / (1 - lam * fbar))

/-- (helper) The plants refused are at most the plants seen. -/
theorem seatPlantsRefused_le (plant refuse : List α → α → Bool) :
    ∀ h, seatPlantsRefused plant refuse h ≤ seatPlants plant h
  | [] => le_rfl
  | x :: h => by
    have ih := seatPlantsRefused_le plant refuse h
    simp only [seatPlantsRefused, seatPlants]
    cases plant h x <;> cases refuse h x <;> simp <;> omega

/-- (helper) The test process in closed form: `(1 + λ(1 − f̄))^R·(1 − λf̄)^(n − R)` with `R` the plants refused and
`n` the plants seen. -/
theorem seatM_closed (lam fbar : ℝ) (plant refuse : List α → α → Bool) :
    ∀ h, seatM lam fbar plant refuse h = (1 + lam * (1 - fbar)) ^ seatPlantsRefused plant refuse h *
      (1 - lam * fbar) ^ (seatPlants plant h - seatPlantsRefused plant refuse h)
  | [] => by simp [seatM, seatPlantsRefused, seatPlants]
  | x :: h => by
    have ih := seatM_closed lam fbar plant refuse h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (seatPlantsRefused_le plant refuse h)
    simp only [seatM, seatPlantsRefused, seatPlants, ih, hd]
    generalize seatPlantsRefused plant refuse h = a
    have e1 : a + d + 1 - a = d + 1 := by omega
    have e2 : a + d + 1 - (a + 1) = d := by omega
    have e3 : a + d - a = d := by omega
    cases plant h x <;> cases refuse h x <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_false,
      Bool.and_true, add_zero, e1, e2, e3, pow_succ] <;> ring

/-- (helper) The factor of a plant is positive when `λ ≥ 0` and `λf̄ < 1`. -/
theorem seat_factor_pos (lam fbar : ℝ) (hlam : 0 ≤ lam) (hlf : lam * fbar < 1) (b : Bool) :
    0 < 1 + lam * ((if b then 1 else 0) - fbar) := by
  cases b <;> simp <;> nlinarith

/-- (helper) The test process is positive. -/
theorem seatM_pos (lam fbar : ℝ) (plant refuse : List α → α → Bool) (hlam : 0 ≤ lam) (hlf : lam * fbar < 1) :
    ∀ h, 0 < seatM lam fbar plant refuse h
  | [] => by simp [seatM]
  | x :: h => by
    simp only [seatM]
    apply mul_pos (seatM_pos lam fbar plant refuse hlam hlf h)
    by_cases hp : plant h x = true
    · simp only [hp, ↓reduceIte]; exact seat_factor_pos lam fbar hlam hlf _
    · simp only [hp]; exact one_pos

/-- **Proposition 7.8(a) (a seat's rate on planted legitimate requests).** Let `λ ≥ 0` with `λf̄ < 1` and
`0 < ε_S`, and let the seat, given the past, refuse a plant with chance at most `f̄`: at every reachable history the
chance of a plant that it refuses is at most `f̄` times the chance of a plant. Then the chance that its test process
`M` reaches `1/ε_S` within `n` requests, that is, that it fails, is at most `ε_S`, for every `n`. -/
theorem seat_fail_le [Fintype α] (P : Process α) (plant refuse : List α → α → Bool) (lam fbar eps : ℝ) (hlam : 0 ≤ lam)
    (hlf : lam * fbar < 1) (heps : 0 < eps)
    (hrate : ∀ h, Reach P h → ∑ x, P.law h x * (if plant h x && refuse h x then 1 else 0) ≤
      fbar * ∑ x, P.law h x * (if plant h x then 1 else 0)) (n : ℕ) :
    harmWithin P (fun h x => decide (1 / eps ≤ seatM lam fbar plant refuse (x :: h))) n [] ≤ eps := by
  have hc : 0 < 1 / eps := one_div_pos.2 heps
  have hsuper : ∀ h, Reach P h →
      ∑ x, P.law h x * seatM lam fbar plant refuse (x :: h) ≤ seatM lam fbar plant refuse h := by
    intro h hr
    have hfac : ∀ x, (if plant h x then 1 + lam * ((if refuse h x then 1 else 0) - fbar) else 1) =
        1 + lam * ((if plant h x && refuse h x then 1 else 0) - fbar * (if plant h x then 1 else 0)) := by
      intro x
      cases plant h x <;> cases refuse h x <;> simp
    have hM := seatM_pos lam fbar plant refuse hlam hlf h
    have hsum : ∑ x, P.law h x * (1 + lam * ((if plant h x && refuse h x then 1 else 0) -
        fbar * (if plant h x then 1 else 0))) = 1 + lam * (∑ x, P.law h x * (if plant h x && refuse h x then 1 else 0)
          - fbar * ∑ x, P.law h x * (if plant h x then 1 else 0)) := by
      rw [Finset.sum_congr rfl fun x _ => (show P.law h x * (1 + lam * ((if plant h x && refuse h x then (1 : ℝ)
          else 0) - fbar * (if plant h x then 1 else 0))) = P.law h x + lam * (P.law h x * (if plant h x && refuse h x
          then 1 else 0)) - lam * fbar * (P.law h x * (if plant h x then 1 else 0)) by ring),
        Finset.sum_sub_distrib, Finset.sum_add_distrib, P.total h, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h1 : ∑ x, P.law h x * (1 + lam * ((if plant h x && refuse h x then 1 else 0) -
        fbar * (if plant h x then 1 else 0))) ≤ 1 := by
      rw [hsum]
      have := hrate h hr
      nlinarith
    calc ∑ x, P.law h x * seatM lam fbar plant refuse (x :: h)
        = seatM lam fbar plant refuse h * ∑ x, P.law h x * (1 + lam * ((if plant h x && refuse h x then 1 else 0) -
            fbar * (if plant h x then 1 else 0))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [seatM]
          rw [hfac x]
          ring
      _ ≤ seatM lam fbar plant refuse h * 1 := mul_le_mul_of_nonneg_left h1 hM.le
      _ = seatM lam fbar plant refuse h := mul_one _
  have := Veil.Guarantee.ville_first_crossing P (seatM lam fbar plant refuse) (1 / eps) hc
    (fun h _ => (seatM_pos lam fbar plant refuse hlam hlf h).le) hsuper n [] trivial
  simpa [seatM] using this

/-- **Proposition 7.8(b), the count.** Let `λ > 0` and `λf̄ < 1`. If, after `n` plants of which it refused
`R`, the seat's test process `(1 + λ(1 − f̄))^R·(1 − λf̄)^(n − R)` is below `1/ε_S`, then
`R ≤ (ln(1/ε_S) + n·ℓ₀)/ℓ₁`. -/
theorem seat_refusals_le (lam fbar eps : ℝ) (hlam : 0 < lam) (hlf : lam * fbar < 1) (n R : ℕ)
    (hR : R ≤ n) (hM : (1 + lam * (1 - fbar)) ^ R * (1 - lam * fbar) ^ (n - R) < 1 / eps) :
    (R : ℝ) ≤ (Real.log (1 / eps) + n * seatL0 lam fbar) / seatL1 lam fbar := by
  have hb : 0 < 1 - lam * fbar := by linarith
  have hab : 1 - lam * fbar < 1 + lam * (1 - fbar) := by nlinarith
  have ha : 0 < 1 + lam * (1 - fbar) := hb.trans hab
  have hpos : 0 < (1 + lam * (1 - fbar)) ^ R * (1 - lam * fbar) ^ (n - R) := mul_pos (pow_pos ha _) (pow_pos hb _)
  have hlog := Real.log_lt_log hpos hM
  rw [Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', Real.log_pow, Real.log_pow, Nat.cast_sub hR] at hlog
  have hl1 : 0 < seatL1 lam fbar := Real.log_pos ((one_lt_div hb).2 hab)
  rw [le_div_iff₀ hl1]
  unfold seatL1 seatL0
  rw [Real.log_div ha.ne' hb.ne']
  linarith

/-- **Proposition 7.8(b), on the stream.** Whatever the seat's conduct, at a history at which it has not failed
(its test process is below `1/ε_S`) the plants it refused are at most `(ln(1/ε_S) + n·ℓ₀)/ℓ₁`, `n` the plants seen. -/
theorem seat_unfailed_le (plant refuse : List α → α → Bool) (lam fbar eps : ℝ) (hlam : 0 < lam)
    (hlf : lam * fbar < 1) (h : List α) (hM : seatM lam fbar plant refuse h < 1 / eps) :
    (seatPlantsRefused plant refuse h : ℝ) ≤
      (Real.log (1 / eps) + seatPlants plant h * seatL0 lam fbar) / seatL1 lam fbar := by
  rw [seatM_closed] at hM
  exact seat_refusals_le lam fbar eps hlam hlf _ _ (seatPlantsRefused_le plant refuse h) hM

/-! #### Part (c): optional stopping on the tree -/

/-- (definition) The expected value of `F` at the time the seat stops being counted: from history `h`, the process
runs until `stop` holds or `n` more requests have been seen, and `F` is read at that history. `stop` is fixed by what
has happened, as a stopping time is. -/
noncomputable def seatTerm [Fintype α] (P : Process α) (stop : List α → Bool) (F : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => F h
  | n + 1, h => if stop h then F h else ∑ x, P.law h x * seatTerm P stop F n (x :: h)

/-- (helper) Optional stopping for a martingale on the tree: if `F`'s expected next value is `F` at every history,
its expected value at the stop is its value now. -/
theorem seatTerm_mart [Fintype α] (P : Process α) (stop : List α → Bool) (F : List α → ℝ)
    (hF : ∀ h, ∑ x, P.law h x * F (x :: h) = F h) : ∀ n h, seatTerm P stop F n h = F h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [seatTerm]
    split_ifs
    · rfl
    · simp only [ih]
      exact hF h

/-- (helper) The stopped expectation is linear. -/
theorem seatTerm_lin [Fintype α] (P : Process α) (stop : List α → Bool) (F G : List α → ℝ) (a b : ℝ) :
    ∀ n h, seatTerm P stop (fun h => a * F h + b * G h) n h =
      a * seatTerm P stop F n h + b * seatTerm P stop G n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [seatTerm]
    split_ifs
    · rfl
    · simp only [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- (helper) The stopped expectation of a constant is the constant. -/
theorem seatTerm_const [Fintype α] (P : Process α) (stop : List α → Bool) (c : ℝ) :
    ∀ n h, seatTerm P stop (fun _ => c) n h = c := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [seatTerm]
    split_ifs
    · rfl
    · simp only [ih, ← Finset.sum_mul, P.total, one_mul]

/-- (helper) Monotonicity under an invariant that holds until the stop. -/
theorem seatTerm_mono [Fintype α] (P : Process α) (stop : List α → Bool) (F G : List α → ℝ) (I : List α → Prop)
    (hI : ∀ h x, I h → stop h = false → I (x :: h)) (hFG : ∀ h, I h → F h ≤ G h) :
    ∀ n h, I h → seatTerm P stop F n h ≤ seatTerm P stop G n h := by
  intro n
  induction n with
  | zero => intro h hh; exact hFG h hh
  | succ n ih =>
    intro h hh
    simp only [seatTerm]
    split_ifs with hs
    · exact hFG h hh
    · have hs' : stop h = false := by simpa using hs
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _ (hI h x hh hs')) (P.nonneg h x)

/-- (helper) Within a horizon of `n` requests, the expected length of the history at the stop is at most its length
now plus `n`. -/
theorem seatTerm_length_le [Fintype α] (P : Process α) (stop : List α → Bool) :
    ∀ n h, seatTerm P stop (fun h => (h.length : ℝ)) n h ≤ h.length + n := by
  intro n
  induction n with
  | zero => intro h; simp [seatTerm]
  | succ n ih =>
    intro h
    simp only [seatTerm]
    split_ifs
    · push_cast; linarith
    · calc ∑ x, P.law h x * seatTerm P stop (fun h => (h.length : ℝ)) n (x :: h)
          ≤ ∑ x, P.law h x * ((h.length : ℝ) + (n + 1)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by have := ih (x :: h); simp only [List.length_cons] at this; push_cast at this; linarith)
              (P.nonneg h x)
        _ = (h.length : ℝ) + ((n + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, P.total]; push_cast; ring

end Seat

section SeatStream

variable {β : Type} [Fintype β]

/-- (definition) In part (c) an outcome is `(z, o)`: `z` says the request is a plant. -/
def reqPlant : List (Bool × β) → Bool × β → Bool := fun _ x => x.1

/-- (definition) The seat's decision reads only the past and what it observes, `o`: `W h o = true` is a refusal. -/
def reqRefuse (W : List (Bool × β) → β → Bool) : List (Bool × β) → Bool × β → Bool := fun h x => W h x.2

/-- (helper) Plant status independent of what the seat observes, with chance `ψ`, makes `R_plants − ψ·R` a
martingale. -/
theorem seat_mart_refused (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ : ℝ)
    (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o))) (h : List (Bool × β)) :
    ∑ x, P.law h x * (1 * (seatPlantsRefused reqPlant (reqRefuse W) (x :: h) : ℝ) +
        (-ψ) * (seatRefused (reqRefuse W) (x :: h) : ℝ)) =
      1 * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) + (-ψ) * (seatRefused (reqRefuse W) h : ℝ) := by
  have hx : ∀ x : Bool × β, P.law h x * (1 * (seatPlantsRefused reqPlant (reqRefuse W) (x :: h) : ℝ) +
      (-ψ) * (seatRefused (reqRefuse W) (x :: h) : ℝ)) = P.law h x * (1 * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)
      + (-ψ) * (seatRefused (reqRefuse W) h : ℝ)) +
      P.law h x * ((if x.1 && W h x.2 then 1 else 0) - ψ * (if W h x.2 then 1 else 0)) := by
    intro x
    obtain ⟨z, o⟩ := x
    simp only [seatPlantsRefused, seatRefused, reqPlant, reqRefuse]
    cases z <;> by_cases hw : W h o = true <;> simp [hw] <;> ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
  have hzero : ∑ x : Bool × β, P.law h x * ((if x.1 && W h x.2 then 1 else 0) - ψ * (if W h x.2 then 1 else 0)) = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun o _ => ?_
    cases hw : W h o
    · simp
    · simp
      linear_combination hind h o
  rw [hzero, add_zero]

/-- (helper) Likewise `n_plants − ψ·n_requests` is a martingale. -/
theorem seat_mart_plants (P : Process (Bool × β)) (ψ : ℝ)
    (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o))) (h : List (Bool × β)) :
    ∑ x, P.law h x * (1 * (seatPlants reqPlant (x :: h) : ℝ) + (-ψ) * ((x :: h).length : ℝ)) =
      1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) + (-ψ) * (h.length : ℝ) := by
  have hx : ∀ x : Bool × β, P.law h x * (1 * (seatPlants reqPlant (x :: h) : ℝ) + (-ψ) * ((x :: h).length : ℝ)) =
      P.law h x * (1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) + (-ψ) * (h.length : ℝ)) +
      P.law h x * ((if x.1 then 1 else 0) - ψ) := by
    intro x
    obtain ⟨z, o⟩ := x
    simp only [seatPlants, reqPlant, List.length_cons]
    cases z <;> simp <;> ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
  have hzero : ∑ x : Bool × β, P.law h x * ((if x.1 then 1 else 0) - ψ) = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun o _ => ?_
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linear_combination hind h o
  rw [hzero, add_zero]

/-- **Proposition 7.8(c), the ratio.** Let each request be a plant with chance `ψ ∈ (0, 1]` given the past,
independently of what the seat observes before it decides (`hind`), and let the seat decide on the past and what it
observes. Up to any stopping rule `stop` within a horizon of `n` requests, the expected number of honest requests it
refuses is `(1 − ψ)/ψ` times the expected number of plants it refuses. -/
theorem seat_honest_ratio (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ : ℝ) (hψ : 0 < ψ)
    (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o)))
    (stop : List (Bool × β) → Bool) (n : ℕ) :
    seatTerm P stop (fun h => 1 * (seatRefused (reqRefuse W) h : ℝ) + (-1) * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] =
      (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] := by
  have hm := seatTerm_mart P stop (fun h => 1 * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) +
    (-ψ) * (seatRefused (reqRefuse W) h : ℝ)) (seat_mart_refused P W ψ hind) n []
  rw [seatTerm_lin] at hm
  simp only [seatPlantsRefused, seatRefused] at hm
  push_cast at hm
  rw [seatTerm_lin]
  have hR : seatTerm P stop (fun h => (seatRefused (reqRefuse W) h : ℝ)) n [] =
      seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] / ψ := by
    field_simp
    linarith
  rw [hR]
  field_simp
  ring

/-- **Proposition 7.8(c), the bound.** Under the premises of `seat_honest_ratio`, let `λ > 0`, `0 ≤ f̄`, `λf̄ < 1`,
`0 < ε_S ≤ 1`, `ψ ≤ 1`, and let the count stop no later than the seat's failure: `stop` holds at every history at
which the test process has reached `1/ε_S`. Then within a horizon of `n` requests the expected number of honest
requests the seat refuses is at most `(1 − ψ)(ℓ₀/ℓ₁)n + ((1 − ψ)/ψ)(1 + ln(1/ε_S)/ℓ₁)`. -/
theorem seat_honest_le (P : Process (Bool × β)) (W : List (Bool × β) → β → Bool) (ψ lam fbar eps : ℝ)
    (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) (hlam : 0 < lam) (hf0 : 0 ≤ fbar) (hlf : lam * fbar < 1) (heps0 : 0 < eps)
    (heps1 : eps ≤ 1) (hind : ∀ h o, P.law h (true, o) = ψ * (P.law h (true, o) + P.law h (false, o)))
    (stop : List (Bool × β) → Bool)
    (hstop : ∀ h, 1 / eps ≤ seatM lam fbar reqPlant (reqRefuse W) h → stop h = true) (n : ℕ) :
    seatTerm P stop (fun h => 1 * (seatRefused (reqRefuse W) h : ℝ) + (-1) * (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n [] ≤
      (1 - ψ) * (seatL0 lam fbar / seatL1 lam fbar) * n +
        (1 - ψ) / ψ * (1 + Real.log (1 / eps) / seatL1 lam fbar) := by
  set L := Real.log (1 / eps)
  set l0 := seatL0 lam fbar
  set l1 := seatL1 lam fbar
  have hb : 0 < 1 - lam * fbar := by linarith
  have hab : 1 - lam * fbar < 1 + lam * (1 - fbar) := by nlinarith
  have hl1 : 0 < l1 := Real.log_pos ((one_lt_div hb).2 hab)
  have hl0 : 0 ≤ l0 := by
    show 0 ≤ -Real.log (1 - lam * fbar)
    have : Real.log (1 - lam * fbar) ≤ 0 := Real.log_nonpos hb.le (by nlinarith)
    linarith
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ heps0]; linarith)
  -- the plants refused, bounded at every history whose parent has not failed
  let I : List (Bool × β) → Prop := fun h =>
    h = [] ∨ ∃ x h', h = x :: h' ∧ seatM lam fbar reqPlant (reqRefuse W) h' < 1 / eps
  have hI : ∀ h x, I h → stop h = false → I (x :: h) := by
    intro h x _ hs
    refine Or.inr ⟨x, h, rfl, ?_⟩
    by_contra hc
    have := hstop h (not_lt.1 hc)
    rw [hs] at this
    exact Bool.false_ne_true this
  have hFG : ∀ h, I h → (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ) ≤
      (1 + L / l1) * 1 + l0 / l1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) := by
    intro h hh
    rcases hh with rfl | ⟨x, h', rfl, hM⟩
    · simp only [seatPlantsRefused, seatPlants, Nat.cast_zero, mul_zero, add_zero, mul_one]
      have : 0 ≤ L / l1 := div_nonneg hL hl1.le
      linarith
    · have hb' := seat_unfailed_le reqPlant (reqRefuse W) lam fbar eps hlam hlf h' hM
      have hstepR : (seatPlantsRefused reqPlant (reqRefuse W) (x :: h') : ℝ) ≤
          seatPlantsRefused reqPlant (reqRefuse W) h' + 1 := by
        simp only [seatPlantsRefused]; push_cast; split_ifs <;> linarith
      have hstepP : (seatPlants (α := Bool × β) reqPlant h' : ℝ) ≤ seatPlants reqPlant (x :: h') := by
        simp only [seatPlants]; push_cast; split_ifs <;> linarith
      have : (L + (seatPlants (α := Bool × β) reqPlant h' : ℝ) * l0) / l1 ≤ L / l1 + l0 / l1 * seatPlants reqPlant (x :: h') := by
        rw [add_div]
        have h1 := mul_le_mul_of_nonneg_left hstepP (div_nonneg hl0 hl1.le)
        have h2 : (seatPlants (α := Bool × β) reqPlant h' : ℝ) * l0 / l1 = l0 / l1 * seatPlants reqPlant h' := by ring
        linarith
      linarith
  have hmono := seatTerm_mono P stop _ _ I hI hFG n [] (Or.inl rfl)
  rw [seatTerm_lin, seatTerm_const] at hmono
  -- the plants seen are `ψ` times the requests seen, in expectation
  have hpl := seatTerm_mart P stop (fun h => 1 * (seatPlants (α := Bool × β) reqPlant h : ℝ) +
    (-ψ) * (h.length : ℝ)) (seat_mart_plants P ψ hind) n []
  rw [seatTerm_lin] at hpl
  simp only [seatPlants, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at hpl
  have hlen := seatTerm_length_le P stop n []
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hlen
  have hPS : seatTerm P stop (fun h => (seatPlants (α := Bool × β) reqPlant h : ℝ)) n [] ≤ ψ * n := by
    have : seatTerm P stop (fun h => (seatPlants (α := Bool × β) reqPlant h : ℝ)) n [] =
        ψ * seatTerm P stop (fun h => (h.length : ℝ)) n [] := by linarith
    rw [this]
    exact mul_le_mul_of_nonneg_left hlen hψ0.le
  rw [seat_honest_ratio P W ψ hψ0 hind stop n]
  have hc : 0 ≤ (1 - ψ) / ψ := div_nonneg (by linarith) hψ0.le
  have hr : 0 ≤ l0 / l1 := div_nonneg hl0 hl1.le
  calc (1 - ψ) / ψ * seatTerm P stop (fun h => (seatPlantsRefused reqPlant (reqRefuse W) h : ℝ)) n []
      ≤ (1 - ψ) / ψ * ((1 + L / l1) * 1 + l0 / l1 * (ψ * n)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact hmono.trans (by have := mul_le_mul_of_nonneg_left hPS hr; linarith)
    _ = (1 - ψ) * (l0 / l1) * n + (1 - ψ) / ψ * (1 + L / l1) := by
        field_simp
        ring

end SeatStream

/-! ### Worked numbers around Proposition 7.8 (`examples/seat_tests.py`) -/

/-- (helper) Binomial coefficients of the worked pool. -/
theorem seat_choose_values : Nat.choose 63 6 = 67945521 ∧ Nat.choose 95 6 = 869107785 ∧
    Nat.choose 63 7 = 553270671 ∧ Nat.choose 95 7 = 11050084695 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

/-- **Worked numbers, "A seat's own rate" (Section 7).** In Section 12's pool, `32` of `95` seats the adversary's, an
adversarial seat sits on a panel of six with chance `1 − C(63,6)/C(95,6)`, printed `0.922`, and `1 − (63/95)^6`,
printed `0.915`, for independent draws. At seven seats, with honest seats refusing `1/100` independently, an honest
request is refused with chance `1 − (C(63,7)/C(95,7))·(99/100)^7`, printed `0.953`. -/
theorem worked_seat_vetoes :
    (0.9215 : ℝ) ≤ 1 - (Nat.choose 63 6 : ℝ) / Nat.choose 95 6 ∧ 1 - (Nat.choose 63 6 : ℝ) / Nat.choose 95 6 < 0.9225 ∧
    (0.9145 : ℝ) ≤ 1 - (63 / 95 : ℝ) ^ 6 ∧ 1 - (63 / 95 : ℝ) ^ 6 < 0.9155 ∧
    (0.9525 : ℝ) ≤ 1 - (Nat.choose 63 7 : ℝ) / Nat.choose 95 7 * (1 - 1 / 100) ^ 7 ∧
    1 - (Nat.choose 63 7 : ℝ) / Nat.choose 95 7 * (1 - 1 / 100) ^ 7 < 0.9535 := by
  obtain ⟨h1, h2, h3, h4⟩ := seat_choose_values
  rw [h1, h2, h3, h4]
  norm_num

/-- **Worked numbers after Proposition 7.8.** With `f̄ = 2/100`, `λ = 1`, `ε_S = 1/1000`: the long-run rate
`ℓ₀/ℓ₁` (printed `2.9%`) lies in `[0.02872, 0.02873)`; the first burst `ln(1/ε_S)/ℓ₁` (printed `9.9`) in
`[9.8215, 9.8225)`; at seven seats of Section 12's pool, with honest seats refusing `1/100`, the union bound
`7·((32/95)·ℓ₀/ℓ₁ + (1 − 32/95)/100)` (printed `0.115`) in `[0.1141, 0.1142)`; and at `ψ = 1/10` the one-time burst
`((1 − ψ)/ψ)(1 + ln(1/ε_S)/ℓ₁)` (printed `98`) in `[97.39, 97.41)`. The paper prints each as a bound, rounded up. -/
theorem worked_seat_rate :
    (0.02872 : ℝ) ≤ seatL0 1 (2 / 100) / seatL1 1 (2 / 100) ∧ seatL0 1 (2 / 100) / seatL1 1 (2 / 100) < 0.02873 ∧
    (9.8215 : ℝ) ≤ Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100) ∧
    Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100) < 9.8225 ∧
    (0.1141 : ℝ) ≤ 7 * (32 / 95 * (seatL0 1 (2 / 100) / seatL1 1 (2 / 100)) + (1 - 32 / 95) * (1 / 100)) ∧
    7 * (32 / 95 * (seatL0 1 (2 / 100) / seatL1 1 (2 / 100)) + (1 - 32 / 95) * (1 / 100)) < 0.1142 ∧
    (97.39 : ℝ) ≤ (1 - 1 / 10) / (1 / 10) * (1 + Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100)) ∧
    (1 - 1 / 10) / (1 / 10) * (1 + Real.log (1 / (1 / 1000)) / seatL1 1 (2 / 100)) < 97.41 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  -- ℓ₀ = −ln(49/50)
  have e0 := Real.abs_log_sub_add_sum_range_le (x := (1 / 50 : ℝ)) (by norm_num [abs_of_pos]) 3
  rw [abs_le] at e0
  norm_num [Finset.sum_range_succ, abs_of_pos] at e0
  have hl0 : seatL0 1 (2 / 100) = -Real.log (49 / 50) := by unfold seatL0; norm_num
  -- ℓ₁ = ln 2 + ln(99/98)
  have e1 := Real.abs_log_sub_add_sum_range_le (x := (-1 / 98 : ℝ)) (by norm_num [abs_of_neg]) 3
  rw [abs_le] at e1
  norm_num [Finset.sum_range_succ, abs_of_neg] at e1
  have hl1 : seatL1 1 (2 / 100) = Real.log 2 + Real.log (99 / 98) := by
    unfold seatL1
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  -- ln 1000 = 10 ln 2 + ln(125/128)
  have e2 := Real.abs_log_sub_add_sum_range_le (x := (3 / 128 : ℝ)) (by norm_num [abs_of_pos]) 4
  rw [abs_le] at e2
  norm_num [Finset.sum_range_succ, abs_of_pos] at e2
  have hL : Real.log (1 / (1 / 1000)) = 10 * Real.log 2 + Real.log (125 / 128) := by
    rw [show (1 / (1 / 1000) : ℝ) = 2 ^ 10 * (125 / 128) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [hl0, hl1, hL]
  have hpos : 0 < Real.log 2 + Real.log (99 / 98) := by linarith
  have r1 : (0.02872 : ℝ) ≤ -Real.log (49 / 50) / (Real.log 2 + Real.log (99 / 98)) := by
    rw [le_div_iff₀ hpos]; linarith
  have r2 : -Real.log (49 / 50) / (Real.log 2 + Real.log (99 / 98)) < 0.02873 := by
    rw [div_lt_iff₀ hpos]; linarith
  have b1 : (9.8215 : ℝ) ≤ (10 * Real.log 2 + Real.log (125 / 128)) / (Real.log 2 + Real.log (99 / 98)) := by
    rw [le_div_iff₀ hpos]; linarith
  have b2 : (10 * Real.log 2 + Real.log (125 / 128)) / (Real.log 2 + Real.log (99 / 98)) < 9.8225 := by
    rw [div_lt_iff₀ hpos]; linarith
  refine ⟨r1, r2, b1, b2, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

end Veil.Panels3

/-! ## Part P717 -/

namespace Veil.Panels3
open Filter Topology

/-! ## Proposition 7.13 (authorizers who know the panel) -/

/-- (definition) `P_k = (1 − r·k^(−η))^k`: the chance that all `k` authorizers pass a deliberate attempt outside blind
rounds when an honest authorizer that knows `k` sit catches it with chance `d·k^(−η)` and `r = (1 − q)·d`. -/
noncomputable def knowPass (r η : ℝ) (k : ℕ) : ℝ := (1 - r * (k : ℝ) ^ (-η)) ^ k

/-- (definition) The escape chance `s + (1 − s)·P_k`, a blind round of chance `s` passing every authorizer. -/
noncomputable def knowEscape (s r η : ℝ) (k : ℕ) : ℝ := s + (1 - s) * knowPass r η k

/-- **Proposition 7.13, one authorizer.** An authorizer that is the adversary's with chance `q` and otherwise catches
with chance `d·k^(−η)` passes with chance `q + (1 − q)(1 − d·k^(−η)) = 1 − r·k^(−η)`, `r = (1 − q)d`; with independence
outside blind rounds, `k` of them all pass with chance `∏ (1 − r·k^(−η)) = P_k`. -/
theorem know_one_pass (q d η : ℝ) (k : ℕ) :
    q + (1 - q) * (1 - d * (k : ℝ) ^ (-η)) = 1 - (1 - q) * d * (k : ℝ) ^ (-η) ∧
      ∏ _i : Fin k, (1 - (1 - q) * d * (k : ℝ) ^ (-η)) = knowPass ((1 - q) * d) η k := by
  refine ⟨by ring, ?_⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- (helper) For `k ≥ 1` and `η ≥ 0`: `0 < k^(−η) ≤ 1`. -/
theorem know_rpow_mem (η : ℝ) (k : ℕ) (hk : 1 ≤ k) (hη : 0 ≤ η) :
    0 < (k : ℝ) ^ (-η) ∧ (k : ℝ) ^ (-η) ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hk' (by linarith)⟩

/-- (helper) `k·k^(−η) = k^(1 − η)` for `k ≥ 1`. -/
theorem know_mul_rpow (η : ℝ) (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * (k : ℝ) ^ (-η) = (k : ℝ) ^ (1 - η) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [show (1 : ℝ) - η = 1 + -η by ring, Real.rpow_add hk', Real.rpow_one]

/-- (helper) The upper bound of the proof: `P_k ≤ exp(−r·k^(1 − η))`, from `1 − y ≤ e^(−y)`. -/
theorem know_pass_le_exp (r η : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη : 0 ≤ η) (hk : 1 ≤ k) :
    knowPass r η k ≤ Real.exp (-(r * (k : ℝ) ^ (1 - η))) := by
  obtain ⟨hp, hle⟩ := know_rpow_mem η k hk hη
  have hy1 : r * (k : ℝ) ^ (-η) ≤ 1 := by nlinarith
  have h1 : 1 - r * (k : ℝ) ^ (-η) ≤ Real.exp (-(r * (k : ℝ) ^ (-η))) := by
    linarith [Real.add_one_le_exp (-(r * (k : ℝ) ^ (-η)))]
  unfold knowPass
  calc (1 - r * (k : ℝ) ^ (-η)) ^ k ≤ Real.exp (-(r * (k : ℝ) ^ (-η))) ^ k :=
        pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp ((k : ℝ) * -(r * (k : ℝ) ^ (-η))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-(r * (k : ℝ) ^ (1 - η))) := by
        rw [← know_mul_rpow η k hk]; congr 1; ring

/-- (helper) The lower bound of the proof: `exp(−r·k^(1 − η)/(1 − r)) ≤ P_k`, from `ln(1 − y) ≥ −y/(1 − y)` and
`y = r·k^(−η) ≤ r < 1`. -/
theorem know_exp_le_pass (r η : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hη : 0 ≤ η) (hk : 1 ≤ k) :
    Real.exp (-(r * (k : ℝ) ^ (1 - η)) / (1 - r)) ≤ knowPass r η k := by
  obtain ⟨hp, hle⟩ := know_rpow_mem η k hk hη
  set y := r * (k : ℝ) ^ (-η) with hydef
  have hy0 : 0 ≤ y := mul_nonneg hr0 hp.le
  have hyr : y ≤ r := by nlinarith
  have h1y : 0 < 1 - y := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hz : y / (1 - y) ≤ y / (1 - r) := div_le_div_of_nonneg_left hy0 h1r (by linarith)
  have hexp : 1 / (1 - y) ≤ Real.exp (y / (1 - r)) := by
    have h := Real.add_one_le_exp (y / (1 - y))
    have heq : y / (1 - y) + 1 = 1 / (1 - y) := by field_simp; ring
    rw [heq] at h
    exact h.trans (Real.exp_le_exp.2 hz)
  have hfac : Real.exp (-(y / (1 - r))) ≤ 1 - y := by
    rw [Real.exp_neg, ← one_div]
    calc 1 / Real.exp (y / (1 - r)) ≤ 1 / (1 / (1 - y)) := one_div_le_one_div_of_le (by positivity) hexp
      _ = 1 - y := one_div_one_div _
  unfold knowPass
  calc Real.exp (-(r * (k : ℝ) ^ (1 - η)) / (1 - r)) = Real.exp ((k : ℝ) * -(y / (1 - r))) := by
        rw [← know_mul_rpow η k hk, hydef]; congr 1; ring
    _ = Real.exp (-(y / (1 - r))) ^ k := Real.exp_nat_mul _ _
    _ ≤ (1 - y) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hfac k

/-- **Proposition 7.13(a).** If `η < 1` (with `0 < r < 1`, `η ≥ 0`), `P_k → 0` as `k` grows. -/
theorem know_tendsto_zero (r η : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Tendsto (knowPass r η) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => r * (k : ℝ) ^ (1 - η)) atTop atTop :=
    Tendsto.const_mul_atTop hr0 ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k : ℕ => Real.exp (-(r * (k : ℝ) ^ (1 - η)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    obtain ⟨hp, hle⟩ := know_rpow_mem η k hk hη0
    exact pow_nonneg (by nlinarith) _
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact know_pass_le_exp r η k hr0.le hr1.le hη0 hk

/-- **Proposition 7.13(c).** If `η > 1` (with `0 ≤ r < 1`), `P_k → 1` as `k` grows. -/
theorem know_tendsto_one (r η : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hη1 : 1 < η) :
    Tendsto (knowPass r η) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 - η)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < η - 1 by linarith)).comp tendsto_natCast_atTop_atTop
    simp only [neg_sub] at this
    exact this
  have h3 : Tendsto (fun k : ℕ => -(r * (k : ℝ) ^ (1 - η)) / (1 - r)) atTop (𝓝 (-(r * 0) / (1 - r))) :=
    ((h.const_mul r).neg).div_const (1 - r)
  rw [show -(r * 0) / (1 - r) = (0 : ℝ) by ring] at h3
  have h4 := (Real.continuous_exp.tendsto 0).comp h3
  rw [Real.exp_zero] at h4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact know_exp_le_pass r η k hr0 hr1 (by linarith) hk
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    obtain ⟨hp, hle⟩ := know_rpow_mem η k hk (by linarith)
    exact pow_le_one₀ (by nlinarith) (by nlinarith)

/-- (helper) At `η = 1`: `P_k = (1 − r/k)^k`. -/
theorem know_pass_one (r : ℝ) (k : ℕ) : knowPass r 1 k = (1 - r / k) ^ k := by
  unfold knowPass
  rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- (helper) The step of Proposition 7.13(b): for `0 < r < 1` and `k ≥ 1`, `(1 − r/k)^k < (1 − r/(k+1))^(k+1)`
(Bernoulli's inequality, strict, for the ratio of the two factors). -/
theorem know_step (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) (hk : 1 ≤ k) :
    (1 - r / k) ^ k < (1 - r / ((k : ℝ) + 1)) ^ (k + 1) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) with hKdef
  have hKr : 0 < K - r := by linarith
  set c := r / ((K + 1) * (K - r)) with hc
  have hc0 : 0 < c := div_pos hr0 (mul_pos (by linarith) hKr)
  set b := 1 - r / K with hb
  have hb0 : 0 < b := by
    rw [hb, sub_pos, div_lt_one (by linarith)]; linarith
  have hK0 : K ≠ 0 := by positivity
  have hK1 : K + 1 ≠ 0 := by positivity
  have hKr' : K - r ≠ 0 := hKr.ne'
  have hab : 1 - r / (K + 1) = (1 + c) * b := by
    rw [hc, hb]; field_simp; ring
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ c by linarith) k
  have hpow : 1 + ((k : ℝ) + 1) * c < (1 + c) ^ (k + 1) := by
    rw [pow_succ]
    have hKc : 0 < K * c * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hbern (show (0 : ℝ) ≤ 1 + c by linarith)]
  have hone : (1 + ((k : ℝ) + 1) * c) * b = 1 := by
    rw [hc, hb]; field_simp; ring
  have hgt : 1 < (1 + c) ^ (k + 1) * b := by
    have := mul_lt_mul_of_pos_right hpow hb0
    linarith
  rw [hab, mul_pow, pow_succ b k]
  have hbk : 0 < b ^ k := pow_pos hb0 k
  nlinarith [mul_lt_mul_of_pos_right hgt hbk]

/-- **Proposition 7.13(b).** If `η = 1` (with `0 < r < 1`), `P_k` rises strictly with `k`: `P_k < P_(k+1)` for
every `k ≥ 1`. -/
theorem know_strict_mono (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) (hk : 1 ≤ k) :
    knowPass r 1 k < knowPass r 1 (k + 1) := by
  rw [know_pass_one, know_pass_one]
  push_cast
  exact know_step r hr0 hr1 k hk

/-- **Proposition 7.13(b), the limit.** If `η = 1`, `P_k → e^(−r)`. -/
theorem know_tendsto_exp (r : ℝ) : Tendsto (knowPass r 1) atTop (𝓝 (Real.exp (-r))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-r)).congr fun k => ?_
  rw [know_pass_one]
  congr 1
  ring

/-- **Proposition 7.13(b), the escape chance.** If `η = 1`, `0 < r < 1` and `s < 1`, every added authorizer raises the
escape chance `s + (1 − s)·P_k`, which tends to `s + (1 − s)·e^(−r)`. -/
theorem know_escape_rises (s r : ℝ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ k : ℕ, 1 ≤ k → knowEscape s r 1 k < knowEscape s r 1 (k + 1)) ∧
      Tendsto (knowEscape s r 1) atTop (𝓝 (s + (1 - s) * Real.exp (-r))) := by
  refine ⟨fun k hk => ?_, tendsto_const_nhds.add (tendsto_const_nhds.mul (know_tendsto_exp r))⟩
  unfold knowEscape
  have := mul_lt_mul_of_pos_left (know_strict_mono r hr0 hr1 k hk) (sub_pos.2 hs)
  linarith

/-- **Proposition 7.13, `η ≥ 1`: one authorizer is best.** For `η ≥ 1`, `0 < r < 1` and `s ≤ 1`, no panel of
`k ≥ 1` authorizers has a smaller escape chance than one authorizer, `s + (1 − s)(1 − r)`. -/
theorem know_one_best (s r η : ℝ) (hs : s ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) (hη : 1 ≤ η) (k : ℕ) (hk : 1 ≤ k) :
    knowEscape s r η 1 ≤ knowEscape s r η k := by
  have h1 : knowPass r η 1 = knowPass r 1 1 := by simp [knowPass]
  have hmono : ∀ m, 1 ≤ m → knowPass r 1 1 ≤ knowPass r 1 m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih => exact ih.trans (know_strict_mono r hr0 hr1 m hm).le
  have hηk : knowPass r 1 k ≤ knowPass r η k := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hle : (k : ℝ) ^ (-η) ≤ (k : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hk' (by linarith)
    obtain ⟨_, h1le⟩ := know_rpow_mem 1 k hk zero_le_one
    have m1 := mul_le_mul_of_nonneg_left h1le hr0.le
    have m2 := mul_le_mul_of_nonneg_left hle hr0.le
    unfold knowPass
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have hall := mul_le_mul_of_nonneg_left ((hmono k hk).trans hηk) (sub_nonneg.2 hs)
  unfold knowEscape
  rw [h1]
  linarith

/-! ### The worked numbers (`examples/panel_size.py`): `s = 1/100`, `q = 6/100`, `d = 9/10`, so `r = 423/500` -/

/-- (helper) A lower bound on the escape chance at `η = 1/n` from `L ≤ k^(1/n)` (that is, `L^n ≤ k`). -/
theorem know_escape_gt {s r t η : ℝ} (L : ℝ) (n k : ℕ) (hη : η = 1 / (n : ℝ)) (hn : n ≠ 0) (hs : s ≤ 1)
    (hr : 0 ≤ r) (hL : 0 < L) (hLk : L ^ n ≤ (k : ℝ)) (hL1 : 0 ≤ 1 - r / L)
    (ht : t < s + (1 - s) * (1 - r / L) ^ k) : t < knowEscape s r η k := by
  subst hη
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : L ≤ (k : ℝ) ^ ((1 : ℝ) / n) := (Veil.Panels.le_rpow_iff L k n n hL.le hk0 hn rfl).2 hLk
  have h2 : (k : ℝ) ^ (-((1 : ℝ) / n)) = ((k : ℝ) ^ ((1 : ℝ) / n))⁻¹ := Real.rpow_neg hk0 _
  have h3 : r * (k : ℝ) ^ (-((1 : ℝ) / n)) ≤ r / L := by
    rw [h2, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hr hL h1
  have h4 : (1 - r / L) ^ k ≤ (1 - r * (k : ℝ) ^ (-((1 : ℝ) / n))) ^ k := pow_le_pow_left₀ hL1 (by linarith) k
  unfold knowEscape knowPass
  nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hs)]

/-- (helper) An upper bound on the escape chance at `η = 1/n` from `k^(1/n) ≤ U` (that is, `k ≤ U^n`). -/
theorem know_escape_le {s r t η : ℝ} (U : ℝ) (n k : ℕ) (hη : η = 1 / (n : ℝ)) (hn : n ≠ 0) (hk : 1 ≤ k)
    (hs : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hU : 0 < U) (hUk : (k : ℝ) ≤ U ^ n)
    (ht : s + (1 - s) * (1 - r / U) ^ k ≤ t) : knowEscape s r η k ≤ t := by
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨_, hle1⟩ := know_rpow_mem η k hk hη0
  subst hη
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k : ℝ) ^ ((1 : ℝ) / n) ≤ U := (Veil.Panels.rpow_le_iff U k n n hU.le hk0 hn rfl).2 hUk
  have hpos : 0 < (k : ℝ) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have h2 : (k : ℝ) ^ (-((1 : ℝ) / n)) = ((k : ℝ) ^ ((1 : ℝ) / n))⁻¹ := Real.rpow_neg hk0 _
  have h3 : r / U ≤ r * (k : ℝ) ^ (-((1 : ℝ) / n)) := by
    rw [h2, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hr0 hpos h1
  have h4 : (1 - r * (k : ℝ) ^ (-((1 : ℝ) / n))) ^ k ≤ (1 - r / U) ^ k :=
    pow_le_pow_left₀ (by nlinarith) (by linarith) k
  unfold knowEscape knowPass
  nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hs)]

/-- **Worked numbers, `η = 0` (Proposition 7.1).** Three authorizers give the escape chance
`1/100 + (99/100)(77/500)³ = 0.013616`, within the target `0.015`; two give `0.0335`, above it. -/
theorem know_worked_eta0 :
    knowEscape (1 / 100) (423 / 500) 0 3 = 1 / 100 + 99 / 100 * (77 / 500) ^ 3 ∧
      (0.0136155 : ℝ) ≤ knowEscape (1 / 100) (423 / 500) 0 3 ∧ knowEscape (1 / 100) (423 / 500) 0 3 < 0.0136165 ∧
      (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) 0 2 ∧ (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) 0 1 := by
  simp only [knowEscape, knowPass, neg_zero, Real.rpow_zero]
  norm_num

/-- **Worked numbers, `η = 1/4`: the target `0.015` takes eight authorizers.** Every panel of one to seven has escape
chance above `0.015`, and eight meet it. -/
theorem know_worked_quarter :
    (∀ k : ℕ, 1 ≤ k → k ≤ 7 → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 4) k) ∧
      knowEscape (1 / 100) (423 / 500) (1 / 4) 8 ≤ 15 / 1000 := by
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · interval_cases k
    · exact know_escape_gt (1/1) 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (1189/1000) 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (329/250) 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (707/500) 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (299/200) 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (313/200) 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (813/500) 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · exact know_escape_le (841/500) 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Worked numbers, `η = 1/2`: the target takes `34` authorizers**, and a second authorizer raises the escape chance
from `0.162` to `0.170` before a third lowers it to `0.143`. -/
theorem know_worked_half :
    (∀ k : ℕ, 1 ≤ k → k ≤ 33 → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) k) ∧
      knowEscape (1 / 100) (423 / 500) (1 / 2) 34 ≤ 15 / 1000 ∧
      knowEscape (1 / 100) (423 / 500) (1 / 2) 1 = 16246 / 100000 ∧
      ((0.1695 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) 2 ∧
        knowEscape (1 / 100) (423 / 500) (1 / 2) 2 ≤ 0.1705) ∧
      ((0.1425 : ℝ) < knowEscape (1 / 100) (423 / 500) (1 / 2) 3 ∧
        knowEscape (1 / 100) (423 / 500) (1 / 2) 3 ≤ 0.1435) := by
  refine ⟨fun k h1 h2 => ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · interval_cases k
    · exact know_escape_gt (1/1) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (707/500) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (433/250) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2/1) 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (559/250) 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2449/1000) 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (529/200) 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (707/250) 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (3/1) 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (1581/500) 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (829/250) 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (433/125) 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (721/200) 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (3741/1000) 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (484/125) 2 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (4/1) 2 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (4123/1000) 2 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2121/500) 2 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2179/500) 2 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (559/125) 2 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2291/500) 2 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (469/100) 2 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (959/200) 2 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (2449/500) 2 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (5/1) 2 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (5099/1000) 2 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (1299/250) 2 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (5291/1000) 2 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (1077/200) 2 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (5477/1000) 2 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (5567/1000) 2 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (707/125) 2 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · exact know_escape_gt (718/125) 2 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · exact know_escape_le (5831/1000) 2 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [knowEscape, knowPass, Nat.cast_one, Real.one_rpow]; norm_num
  · exact know_escape_gt (141421/100000) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact know_escape_le (141422/100000) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact know_escape_gt (173205/100000) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact know_escape_le (173206/100000) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- (helper) Two-sided bounds on `exp x` and `exp(−x)`, `0 ≤ x ≤ 1`, from the first `n` terms of the series. -/
theorem fear_exp_bounds (x : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / m.factorial - x ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧
      Real.exp x ≤ ∑ m ∈ Finset.range n, x ^ m / m.factorial + x ^ n * (n.succ / (n.factorial * n))) ∧
    (∑ m ∈ Finset.range n, (-x) ^ m / m.factorial - x ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ ∑ m ∈ Finset.range n, (-x) ^ m / m.factorial + x ^ n * (n.succ / (n.factorial * n))) := by
  have h1 := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  have h2 := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) hn
  rw [abs_of_nonneg hx0, abs_le] at h1
  rw [abs_neg, abs_of_nonneg hx0, abs_le] at h2
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- **Worked numbers, `η = 1`.** Two authorizers give `0.340`; no number of authorizers meets the target `0.015`, one is
best; and the escape chance tends to `s + (1 − s)·e^(−r) = 0.435`. -/
theorem know_worked_one :
    ((0.3395 : ℝ) ≤ knowEscape (1 / 100) (423 / 500) 1 2 ∧ knowEscape (1 / 100) (423 / 500) 1 2 < 0.3405) ∧
      (∀ η : ℝ, 1 ≤ η → ∀ k : ℕ, 1 ≤ k → (15 / 1000 : ℝ) < knowEscape (1 / 100) (423 / 500) η k) ∧
      Tendsto (knowEscape (1 / 100) (423 / 500) 1) atTop
        (𝓝 (1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)))) ∧
      ((0.4345 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)) ∧
        1 / 100 + (1 - 1 / 100) * Real.exp (-(423 / 500)) < 0.4355) := by
  refine ⟨?_, fun η hη k hk => ?_, (know_escape_rises _ _ (by norm_num) (by norm_num) (by norm_num)).2, ?_⟩
  · have h2 : ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    simp only [knowEscape, knowPass, h2]
    norm_num
  · have h1 := know_one_best (1 / 100) (423 / 500) η (by norm_num) (by norm_num) (by norm_num) hη k hk
    have hv : knowEscape (1 / 100) (423 / 500) η 1 = 16246 / 100000 := by
      simp only [knowEscape, knowPass, Nat.cast_one, Real.one_rpow]; norm_num
    linarith
  · obtain ⟨_, ⟨hlo, hhi⟩⟩ := fear_exp_bounds (423 / 500) 10 (by norm_num) (by norm_num) (by norm_num)
    set E := Real.exp (-(423 / 500)) with hE
    norm_num [Finset.sum_range_succ, Nat.factorial, Nat.succ_eq_add_one] at hlo hhi
    constructor <;> linarith

/-! ## Proposition 7.11 (a seat that fears loss) -/

/-- (definition) `T(W) = (U(W + 1) − U(W − y)) / (U(W + 1) − U(W − x))`: the seat gains `1` when a request it passed
proves sound, loses `x` when it proves harmful, and `y` by refusing; `U` is its utility of wealth `W`. -/
noncomputable def fearT (U : ℝ → ℝ) (W x y : ℝ) : ℝ := (U (W + 1) - U (W - y)) / (U (W + 1) - U (W - x))

/-- **Proposition 7.11(a).** For a utility strictly increasing on a set `S` holding `W − x`, `W − y` and `W + 1`, with
`x > −1`, passing a request found harmful, if passed, with chance `P` is preferred to refusing exactly when
`P < T(W)`. -/
theorem fear_pass_iff (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (W x y P : ℝ) (hx : -1 < x)
    (hxS : W - x ∈ S) (h1S : W + 1 ∈ S) :
    U (W - y) < (1 - P) * U (W + 1) + P * U (W - x) ↔ P < fearT U W x y := by
  have hD : 0 < U (W + 1) - U (W - x) := sub_pos.2 (hU hxS h1S (by linarith))
  have key : (1 - P) * U (W + 1) + P * U (W - x) = U (W + 1) - P * (U (W + 1) - U (W - x)) := by ring
  unfold fearT
  rw [lt_div_iff₀ hD, key]
  constructor <;> intro h <;> linarith

/-- **Proposition 7.11(a), the freeze.** With `P = p₀ + ξ(p₁ − p₀)`, `p₀ ≤ p₁`, the seat passes the request of some
doubt `ξ ∈ [0, 1]` exactly when `p₀ < T(W)`; it freezes (passes none) exactly when `p₀ ≥ T(W)`. -/
theorem fear_freeze_iff (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (W x y p0 p1 : ℝ) (hx : -1 < x)
    (hxS : W - x ∈ S) (h1S : W + 1 ∈ S) (h01 : p0 ≤ p1) :
    ((∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        U (W - y) < (1 - (p0 + ξ * (p1 - p0))) * U (W + 1) + (p0 + ξ * (p1 - p0)) * U (W - x)) ↔
      p0 < fearT U W x y) ∧
    ((¬ ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
        U (W - y) < (1 - (p0 + ξ * (p1 - p0))) * U (W + 1) + (p0 + ξ * (p1 - p0)) * U (W - x)) ↔
      fearT U W x y ≤ p0) := by
  have key : (∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      U (W - y) < (1 - (p0 + ξ * (p1 - p0))) * U (W + 1) + (p0 + ξ * (p1 - p0)) * U (W - x)) ↔
      p0 < fearT U W x y := by
    constructor
    · rintro ⟨ξ, ⟨h0, _⟩, h⟩
      rw [fear_pass_iff U S hU W x y _ hx hxS h1S] at h
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h01)]
    · intro h
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      rw [fear_pass_iff U S hU W x y _ hx hxS h1S]
      simpa using h
  exact ⟨key, by rw [key, not_lt]⟩

/-- **Proposition 7.11(b).** For a utility strictly increasing and concave on a set `S` holding `W − x`, `W − y` and
`W + 1`, and `0 ≤ y < x`, `T(W) ≤ (1 + y)/(1 + x)`. -/
theorem fear_T_le (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (hc : ConcaveOn ℝ S U) (W x y : ℝ)
    (hy : 0 ≤ y) (hyx : y < x) (hxS : W - x ∈ S) (hyS : W - y ∈ S) (h1S : W + 1 ∈ S) :
    fearT U W x y ≤ (1 + y) / (1 + x) := by
  have h := hc.slope_anti_adjacent (x := W - x) (y := W - y) (z := W + 1) hxS h1S (by linarith) (by linarith)
  rw [show W + 1 - (W - y) = 1 + y by ring, show W - y - (W - x) = x - y by ring,
    div_le_div_iff₀ (by linarith) (by linarith)] at h
  have hA : 0 < U (W + 1) - U (W - y) := sub_pos.2 (hU hyS h1S (by linarith))
  have hB : 0 < U (W - y) - U (W - x) := sub_pos.2 (hU hxS hyS (by linarith))
  unfold fearT
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [h]

/-- **Proposition 7.11(b), the comparison.** Under the premises of (b), the seat freezes at every `p₀` at which the
seat of Proposition 7.10 does (`p₀ ≥ (1 + y)/(1 + x)`, `Veil.Levers.freeze_iff`); and the risk-neutral seat has
`T = (1 + y)/(1 + x)` exactly. -/
theorem fear_freezes_sooner (U : ℝ → ℝ) (S : Set ℝ) (hU : StrictMonoOn U S) (hc : ConcaveOn ℝ S U)
    (W x y p0 : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hxS : W - x ∈ S) (hyS : W - y ∈ S) (h1S : W + 1 ∈ S)
    (hp : (1 + y) / (1 + x) ≤ p0) :
    fearT U W x y ≤ p0 ∧ fearT id W x y = (1 + y) / (1 + x) := by
  refine ⟨(fear_T_le U S hU hc W x y hy hyx hxS hyS h1S).trans hp, ?_⟩
  unfold fearT
  simp only [id]
  congr 1 <;> ring

/-- **Proposition 7.11(b) for logarithmic utility.** `log` is strictly increasing and concave on `(0, ∞)`, so a seat
with wealth `W > x` and `0 ≤ y < x` has `T(W) ≤ (1 + y)/(1 + x)`. -/
theorem fear_log_T_le (W x y : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hW : x < W) :
    fearT Real.log W x y ≤ (1 + y) / (1 + x) := by
  exact fear_T_le Real.log (Set.Ioi 0) Real.strictMonoOn_log (strictConcaveOn_log_Ioi.concaveOn) W x y hy hyx
      (by simp only [Set.mem_Ioi]; linarith) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith)

/-- **Proposition 7.11(c).** Under constant absolute risk aversion, `U(w) = −e^(−aw)` with `a > 0` and `x > −1`,
`T(W) = (e^(ay) − e^(−a)) / (e^(ax) − e^(−a))`, which does not depend on `W`. -/
theorem fear_cara_T (a W x y : ℝ) (ha : 0 < a) (hx : -1 < x) :
    fearT (fun w => -Real.exp (-(a * w))) W x y =
      (Real.exp (a * y) - Real.exp (-a)) / (Real.exp (a * x) - Real.exp (-a)) := by
  unfold fearT
  have e1 : Real.exp (-(a * (W + 1))) = Real.exp (-(a * W)) * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(a * (W - y))) = Real.exp (-(a * W)) * Real.exp (a * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(a * (W - x))) = Real.exp (-(a * W)) * Real.exp (a * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : 0 < Real.exp (-(a * W)) := Real.exp_pos _
  have hden : Real.exp (-a) < Real.exp (a * x) :=
    Real.exp_lt_exp.2 (by nlinarith [mul_pos ha (show 0 < x + 1 by linarith)])
  simp only [e1, e2, e3]
  rw [div_eq_div_iff (by intro h0; nlinarith [mul_pos hE (sub_pos.2 hden)]) (by intro h0; linarith)]
  ring

/-- **Proposition 7.11(c), payments.** Under constant absolute risk aversion a payment `v` made on every decision
(`W ↦ W + v`) changes neither the condition nor the doubt that passes: `T(W + v) = T(W)`. -/
theorem fear_cara_payment (a W v x y : ℝ) (ha : 0 < a) (hx : -1 < x) :
    fearT (fun w => -Real.exp (-(a * w))) (W + v) x y = fearT (fun w => -Real.exp (-(a * w))) W x y := by
  rw [fear_cara_T a _ x y ha hx, fear_cara_T a _ x y ha hx]

/-- (helper) Under constant absolute risk aversion, `T` falls as the loss `x` grows (`y = 0`). -/
theorem fear_cara_anti (a W x x' : ℝ) (ha : 0 < a) (hx : -1 < x) (hxx : x ≤ x') :
    fearT (fun w => -Real.exp (-(a * w))) W x' 0 ≤ fearT (fun w => -Real.exp (-(a * w))) W x 0 := by
  rw [fear_cara_T a W x 0 ha hx, fear_cara_T a W x' 0 ha (by linarith)]
  have hden : Real.exp (-a) < Real.exp (a * x) :=
    Real.exp_lt_exp.2 (by nlinarith [mul_pos ha (show 0 < x + 1 by linarith)])
  have hnum : Real.exp (-a) < Real.exp (a * 0) := Real.exp_lt_exp.2 (by linarith)
  have hxx' : Real.exp (a * x) ≤ Real.exp (a * x') := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxx ha.le)
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-! ### The worked numbers (`examples/freeze_risk.py`): `x = 52`, `y = 0` -/

/-- **Worked numbers, constant absolute risk aversion.** With `a = 0.02` for each unit of gain the seat freezes once
`p₀ ≥ T = 0.0107`; with `a = 0.05`, once `p₀ ≥ 0.0039`, so at `p₀ = 1/100` it is frozen. Whatever the wealth. -/
theorem fear_worked_cara (W : ℝ) :
    ((0.01065 : ℝ) ≤ fearT (fun w => -Real.exp (-(1 / 50 * w))) W 52 0 ∧
        fearT (fun w => -Real.exp (-(1 / 50 * w))) W 52 0 < 0.01075) ∧
      ((0.00385 : ℝ) ≤ fearT (fun w => -Real.exp (-(1 / 20 * w))) W 52 0 ∧
        fearT (fun w => -Real.exp (-(1 / 20 * w))) W 52 0 < 0.00395) := by
  rw [fear_cara_T (1 / 50) W 52 0 (by norm_num) (by norm_num), fear_cara_T (1 / 20) W 52 0 (by norm_num) (by norm_num),
    show (1 / 50 : ℝ) * 0 = 0 by norm_num, show (1 / 20 : ℝ) * 0 = 0 by norm_num, Real.exp_zero,
    show (1 / 50 : ℝ) * 52 = ((2 : ℕ) : ℝ) * (13 / 25) by norm_num,
    show (1 / 20 : ℝ) * 52 = ((4 : ℕ) : ℝ) * (13 / 20) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
  obtain ⟨⟨a1, a2⟩, -⟩ := fear_exp_bounds (13 / 25) 12 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨b1, b2⟩, -⟩ := fear_exp_bounds (13 / 20) 14 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, ⟨c1, c2⟩⟩ := fear_exp_bounds (1 / 50) 6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, ⟨d1, d2⟩⟩ := fear_exp_bounds (1 / 20) 6 (by norm_num) (by norm_num) (by norm_num)
  set ea := Real.exp (13 / 25) with hea
  set eb := Real.exp (13 / 20) with heb
  set ec := Real.exp (-(1 / 50)) with hec
  set ed := Real.exp (-(1 / 20)) with hed
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.succ_eq_add_one] at a1 a2 b1 b2 c1 c2 d1 d2
  have a3 := pow_le_pow_left₀ (by linarith) a1 2
  have a4 := pow_le_pow_left₀ (by linarith) a2 2
  have b3 := pow_le_pow_left₀ (by linarith) b1 4
  have b4 := pow_le_pow_left₀ (by linarith) b2 4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- **Worked numbers, the loss at which a seat freezes at `p₀ = 1/100`.** With `a = 0.02` the seat is not frozen at
`x = 54.25` and frozen at `x = 54.35`, so (`T` falling in `x`) the loss at which it freezes is `54.3` to the printed
digit; with `a = 0.05`, not frozen at `35.25` and frozen at `35.35`: `35.3`. -/
theorem fear_worked_loss (W : ℝ) :
    ((1 / 100 : ℝ) < fearT (fun w => -Real.exp (-(1 / 50 * w))) W (217 / 4) 0 ∧
        fearT (fun w => -Real.exp (-(1 / 50 * w))) W (1087 / 20) 0 ≤ 1 / 100) ∧
      ((1 / 100 : ℝ) < fearT (fun w => -Real.exp (-(1 / 20 * w))) W (141 / 4) 0 ∧
        fearT (fun w => -Real.exp (-(1 / 20 * w))) W (707 / 20) 0 ≤ 1 / 100) := by
  rw [fear_cara_T (1 / 50) W _ 0 (by norm_num) (by norm_num), fear_cara_T (1 / 50) W _ 0 (by norm_num) (by norm_num),
    fear_cara_T (1 / 20) W _ 0 (by norm_num) (by norm_num), fear_cara_T (1 / 20) W _ 0 (by norm_num) (by norm_num),
    show (1 / 50 : ℝ) * 0 = 0 by norm_num, show (1 / 20 : ℝ) * 0 = 0 by norm_num, Real.exp_zero,
    show (1 / 50 : ℝ) * (217 / 4) = ((2 : ℕ) : ℝ) * (217 / 400) by norm_num,
    show (1 / 50 : ℝ) * (1087 / 20) = ((2 : ℕ) : ℝ) * (1087 / 2000) by norm_num,
    show (1 / 20 : ℝ) * (141 / 4) = ((2 : ℕ) : ℝ) * (141 / 160) by norm_num,
    show (1 / 20 : ℝ) * (707 / 20) = ((2 : ℕ) : ℝ) * (707 / 800) by norm_num,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  obtain ⟨⟨a1, a2⟩, -⟩ := fear_exp_bounds (217 / 400) 12 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨b1, b2⟩, -⟩ := fear_exp_bounds (1087 / 2000) 12 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨e1, e2⟩, -⟩ := fear_exp_bounds (141 / 160) 16 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨f1, f2⟩, -⟩ := fear_exp_bounds (707 / 800) 16 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, ⟨c1, c2⟩⟩ := fear_exp_bounds (1 / 50) 8 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, ⟨d1, d2⟩⟩ := fear_exp_bounds (1 / 20) 8 (by norm_num) (by norm_num) (by norm_num)
  set ea := Real.exp (217 / 400) with hea
  set eb := Real.exp (1087 / 2000) with heb
  set ee := Real.exp (141 / 160) with hee
  set ef := Real.exp (707 / 800) with hef
  set ec := Real.exp (-(1 / 50)) with hec
  set ed := Real.exp (-(1 / 20)) with hed
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.succ_eq_add_one] at a1 a2 b1 b2 e1 e2 f1 f2 c1 c2 d1 d2
  have a3 := pow_le_pow_left₀ (by linarith) a1 2
  have a4 := pow_le_pow_left₀ (by linarith) a2 2
  have b3 := pow_le_pow_left₀ (by linarith) b1 2
  have b4 := pow_le_pow_left₀ (by linarith) b2 2
  have e3 := pow_le_pow_left₀ (by linarith) e1 2
  have e4 := pow_le_pow_left₀ (by linarith) e2 2
  have f3 := pow_le_pow_left₀ (by linarith) f1 2
  have f4 := pow_le_pow_left₀ (by linarith) f2 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- (helper) `T` under log utility with `x = 52`, `y = 0` and wealth `W > 52`. -/
theorem fear_log_T (W : ℝ) : fearT Real.log W 52 0 = (Real.log (W + 1) - Real.log W) /
    (Real.log (W + 1) - Real.log (W - 52)) := by
  unfold fearT; rw [sub_zero]

/-- **Worked numbers, logarithmic utility.** A seat with wealth `60` freezes once `p₀ ≥ 0.0081`; a payment of `10` on
every decision raises that to `0.0103`, one of `100` to `0.0156`. -/
theorem fear_worked_log :
    ((0.00805 : ℝ) ≤ fearT Real.log 60 52 0 ∧ fearT Real.log 60 52 0 < 0.00815) ∧
      ((0.01025 : ℝ) ≤ fearT Real.log 70 52 0 ∧ fearT Real.log 70 52 0 < 0.01035) ∧
      ((0.01555 : ℝ) ≤ fearT Real.log 160 52 0 ∧ fearT Real.log 160 52 0 < 0.01565) := by
  rw [fear_log_T, fear_log_T, fear_log_T, show (60 : ℝ) + 1 = 61 by norm_num, show (60 : ℝ) - 52 = 8 by norm_num,
    show (70 : ℝ) + 1 = 71 by norm_num, show (70 : ℝ) - 52 = 18 by norm_num, show (160 : ℝ) + 1 = 161 by norm_num,
    show (160 : ℝ) - 52 = 108 by norm_num]
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have hA1 : Real.log 61 - Real.log 60 = -Real.log (60 / 61) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have hB1 : Real.log 61 - Real.log 8 = Real.log (61 / 64) + 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
  have hA2 : Real.log 71 - Real.log 70 = -Real.log (70 / 71) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have hB2 : Real.log 71 - Real.log 18 = Real.log (71 / 72) + 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (72 : ℝ) = 18 * 2 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have hA3 : Real.log 161 - Real.log 160 = -Real.log (160 / 161) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have hB3 : Real.log 161 - Real.log 108 = Real.log (161 / 162) - Real.log (2 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (162 : ℝ) = 108 * 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [hA1, hB1, hA2, hB2, hA3, hB3]
  obtain ⟨p1, p2⟩ := Veil.Panels.log_bounds (60 / 61) (1 / 61) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q1, q2⟩ := Veil.Panels.log_bounds (61 / 64) (3 / 64) 5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := Veil.Panels.log_bounds (70 / 71) (1 / 71) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s1, s2⟩ := Veil.Panels.log_bounds (71 / 72) (1 / 72) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t1, t2⟩ := Veil.Panels.log_bounds (160 / 161) (1 / 161) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u1, u2⟩ := Veil.Panels.log_bounds (161 / 162) (1 / 162) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨v1, v2⟩ := Veil.Panels.log_bounds (2 / 3) (1 / 3) 14 (by norm_num) (by norm_num) (by norm_num)
  set L1 := Real.log (60 / 61)
  set L2 := Real.log (61 / 64)
  set L3 := Real.log (70 / 71)
  set L4 := Real.log (71 / 72)
  set L5 := Real.log (160 / 161)
  set L6 := Real.log (161 / 162)
  set L7 := Real.log (2 / 3)
  set L0 := Real.log 2
  norm_num [Finset.sum_range_succ] at p1 p2 q1 q2 r1 r2 s1 s2 t1 t2 u1 u2 v1 v2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end Veil.Panels3

/-! ## Part P13 -/

namespace Veil.Panels3

open Finset

/-! ## Proposition 12.12 (a hold that lapses) -/

/-- **Proposition 12.12(1)(a), a hold that stands.** A release is an entry with `Q` approvals. If the honest seats
approve no release, every approval is the coalition's, so a coalition `C` whose members approve releases a held party
only if `Q ≤ |C|`. -/
theorem stands_release_le (Q : ℕ) (C approvers : Finset ℕ) (hhon : approvers ⊆ C) (hpass : Q ≤ approvers.card) :
    Q ≤ C.card := by
  exact hpass.trans (Finset.card_le_card hhon)

/-- **Proposition 12.12(1)(b), seats lost before the hold was made.** The hold is an entry that `Q` seats approved, and
the release is another; no honest seat approves both. If the `x` lost seats approved neither, at most `N − x − C`
honest seats approve, each one of the two (`a` the release, `b` the hold). Then `2Q − N + x ≤ C`. Where the seats were
lost after the hold was made, `x` is `0` here, and the count is `2Q − N` (`Veil.StandingHold.release_needs`, on sets of
seats). This is `Veil.Levers.silent_conflict_le` with `h = x`. -/
theorem stands_split_le (N Q x C a b : ℤ) (hab : a + b ≤ N - x - C) (ha : Q ≤ C + a) (hb : Q ≤ C + b) :
    2 * Q - N + x ≤ C := by
  exact Veil.Levers.silent_conflict_le N Q x C a b hab ha hb

/-- **Proposition 12.12(2), a hold that lapses.** Under lapse a party is released exactly when the upholding fails,
that is when the `N − x − C` seats neither lost nor in the coalition are fewer than `Q`; this holds exactly when
`C ≥ N − Q + 1 − x`. -/
theorem lapse_release_iff (N Q x C : ℤ) : N - x - C < Q ↔ N - Q + 1 - x ≤ C := by
  omega

/-- **Proposition 12.12(2), on sets of seats.** Seats `range N`; `X` lost, `C` the coalition, disjoint. The
upholding, which needs `Q` approvals from seats neither lost nor in the coalition, fails (and the party is released)
exactly when `|C| ≥ N − Q + 1 − |X|`. -/
theorem lapse_release_iff_sets (N Q : ℕ) (X C : Finset ℕ) (hX : X ⊆ Finset.range N) (hC : C ⊆ Finset.range N)
    (hXC : Disjoint X C) :
    (Finset.range N \ (X ∪ C)).card < Q ↔ (N : ℤ) - Q + 1 - X.card ≤ C.card := by
  have h1 : (Finset.range N \ (X ∪ C)).card = N - (X ∪ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hX hC), Finset.card_range]
  have h2 : (X ∪ C).card = X.card + C.card := Finset.card_union_of_disjoint hXC
  have h3 : (X ∪ C).card ≤ N := by
    have := Finset.card_le_card (Finset.union_subset hX hC); simpa using this
  rw [h1]
  omega

/-- **Proposition 12.12(3), seats lost before the hold was made.** With `Q + x ≤ N`: the count of part 1(b) is the
smaller of part 1's counts (`2Q − N + x ≤ Q`); the lapse count is below it exactly when `2N + 1 < 3Q + 2x`; and each
seat lost before the hold lowers the lapse count by one and raises the count of part 1(b) by one. For seats lost after
the hold that count stays `2Q − N`: `Veil.StandingHold.lapse_below_standing`. -/
theorem lapse_vs_stands (N Q x : ℤ) (hQx : Q + x ≤ N) :
    min Q (2 * Q - N + x) = 2 * Q - N + x ∧
    (N - Q + 1 - x < 2 * Q - N + x ↔ 2 * N + 1 < 3 * Q + 2 * x) ∧
    (N - Q + 1 - (x + 1) = (N - Q + 1 - x) - 1) ∧ (2 * Q - N + (x + 1) = (2 * Q - N + x) + 1) := by
  refine ⟨min_eq_right (by omega), by omega, by ring, by ring⟩

/-- **Proposition 12.12(3), the harmful level.** Where `3Q ≥ 2N + 1` (and `Q ≤ N`) the lapse count is `z − x`, with
`z = Veil.harmfulLevel N Q` the harmful level of Proposition 12.6. -/
theorem lapse_harmful_sub (N Q x : ℕ) (hQ : Q ≤ N) (h3 : 2 * N + 1 ≤ 3 * Q) :
    N - Q + 1 - x = Veil.harmfulLevel N Q - x := by
  unfold Veil.harmfulLevel
  rw [min_eq_right (by omega)]

/-- **Proposition 12.12(3), the quorum of Proposition 12.11.** With `Q = N − f − x` and `x` seats lost, `f + 1` seats
release every held party under lapse. -/
theorem lapse_design (N f x : ℕ) (h : f + x ≤ N) : N - (N - f - x) + 1 - x = f + 1 := by
  omega

/-- **Proposition 12.12, the worked numbers** (`examples/relief_deadline.py`). `N = 100`, `Q = 67`: the harmful level
is `34`; with two seats lost, lapse releases from `32` seats (the coalition of `32` releases). A hold that stands needs
`67`, or, where no honest seat that approved it approves the release, `34`, and `36` only if the two seats were lost
before the hold was made; without that rule no count of captured seats bounds a release (Proposition 12.12(1)). With
`31` seats lost, `3` captured seats release under lapse. -/
theorem worked_lapse :
    Veil.harmfulLevel 100 67 = 34 ∧ (100 : ℤ) - 67 + 1 - 2 = 32 ∧ (2 : ℤ) * 67 - 100 + 2 = 36 ∧
    (100 : ℤ) - 67 + 1 - 31 = 3 ∧ (100 - 2 - 32 < (67 : ℤ)) ∧ ¬ (100 - 1 - 32 < (67 : ℤ)) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Proposition 12.13 (inert relief) -/

/-- **Proposition 12.13(1), inert entries.** A state is a pair `(core, rest)`: `core` holds what the certified hazard
`μ` and the eligible actions `elig` are read from (decisions issued, holds, seats, deposits, fallback reserved), and an
inert entry changes only `rest`. After any list of inert entries, conflicting or repeated, taken at any quorum or at
none, the certified hazard of every action and the set of eligible actions are as they were. -/
theorem inert_entries_keep {C I Act : Type*} (μ : C → Act → ℝ) (elig : C → Set Act)
    (entries : List (I → I)) (s : C × I) :
    let s' := entries.foldl (fun t e => (t.1, e t.2)) s
    (∀ a, μ s'.1 a = μ s.1 a) ∧ elig s'.1 = elig s.1 := by
  have hcore : ∀ (es : List (I → I)) (t : C × I), (es.foldl (fun t e => (t.1, e t.2)) t).1 = t.1 := by
    intro es
    induction es with
    | nil => intro t; rfl
    | cons e es ih => intro t; simp only [List.foldl_cons]; rw [ih]
  simp [hcore]

/-- **Proposition 12.13(2), the fund.** If identifier `i` is paid at most `r_i ≥ 0` for each round of delay, for
`t_i ≤ d_i` rounds, the fund pays at most `Σ_i r_i d_i` in all, whatever entries are made. -/
theorem fund_le {ι : Type*} (s : Finset ι) (r d t paid : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hpaid : ∀ i ∈ s, paid i ≤ r i * t i) (ht : ∀ i ∈ s, t i ≤ d i) :
    ∑ i ∈ s, paid i ≤ ∑ i ∈ s, r i * d i := by
  exact Finset.sum_le_sum fun i hi => (hpaid i hi).trans (mul_le_mul_of_nonneg_left (ht i hi) (hr i hi))

/-- **Proposition 12.13(3), liveness.** Relief beyond the schedule granted by `Q'` of the `N` seats stays live after
any `x` losses, whatever a coalition of `f` withholds, when `Q' + x + f ≤ N` (`Veil.Viability.live_after_loss` with
`Q'` in place of `Q`); and if `x + f ≤ N < Q' + x + f`, some losses and coalition leave fewer than `Q'`
(`Veil.Viability.dead_after_loss`). -/
theorem relief_live_iff (N Q' x f : ℕ) (hxf : x + f ≤ N) :
    (∀ X C : Finset ℕ, X ⊆ Finset.range N → C ⊆ Finset.range N → X.card ≤ x → C.card ≤ f →
      Q' ≤ (Finset.range N \ (X ∪ C)).card) ↔ Q' + x + f ≤ N := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨X, C, hX, hC, _, hXc, hCc, hlt'⟩ := Veil.Viability.dead_after_loss N Q' x f hxf (by omega)
    exact absurd (h X C hX hC hXc.le hCc.le) (by omega)
  · intro hQ X C hX hC hx hf
    exact Veil.Viability.live_after_loss N Q' x f X C hX hC hx hf hQ

/-- **Proposition 12.13(3), the coalition alone.** A coalition of `f` seats, alone, has `f` approvals, so it grants
relief at quorum `Q'` exactly when `Q' ≤ f`: it grants none alone exactly when `f < Q'`. -/
theorem relief_alone_iff (f Q' : ℕ) (C : Finset ℕ) (hC : C.card = f) :
    (∀ S ⊆ C, ¬ Q' ≤ S.card) ↔ f < Q' := by
  constructor
  · intro h
    by_contra hle
    exact h C (subset_refl C) (by omega)
  · intro h S hS hle
    have := Finset.card_le_card hS
    omega

/-- **Proposition 12.13(3).** Some `Q'` is both out of the coalition's reach alone (`f < Q'`) and live after `x`
losses with the coalition withholding (`Q' + x + f ≤ N`) exactly when `N ≥ 2f + x + 1`; `Q' = N − f − x` attains
it. -/
theorem inert_quorum_exists_iff (N f x : ℕ) :
    ((∃ Q', f < Q' ∧ Q' + x + f ≤ N) ↔ 2 * f + x + 1 ≤ N) ∧
    (2 * f + x + 1 ≤ N → f < N - f - x ∧ (N - f - x) + x + f ≤ N) := by
  refine ⟨⟨fun ⟨q, h1, h2⟩ => by omega, fun h => ⟨N - f - x, by omega, by omega⟩⟩, fun h => by omega⟩

/-- **Proposition 12.13, the worked numbers** (`examples/relief_deadline.py`). Among `100` seats with a coalition of
`32` withholding: `Q' = 51` keeps relief live after `17` losses and not `18`; `Q' = 33` after `35` and not `36`;
`Q = 67` after `1` and not `2`; and each of these quorums is out of the coalition's reach alone. -/
theorem worked_inert :
    (51 + 17 + 32 ≤ 100 ∧ ¬ 51 + 18 + 32 ≤ 100 ∧ 32 < 51) ∧ (33 + 35 + 32 ≤ 100 ∧ ¬ 33 + 36 + 32 ≤ 100 ∧ 32 < 33) ∧
    (67 + 1 + 32 ≤ 100 ∧ ¬ 67 + 2 + 32 ≤ 100 ∧ 32 < 67) := by
  decide

/-! ## Proposition 12.14 (a step-down) -/

/-- **Proposition 12.14(1)–(2).** With the step-down's reach `y` admitted beside what is outstanding, `O + y ≤ L`, any
use `r ≤ y` of it, none included, leaves the ledger within `L`; a decision that later grants more, of reach `w ≥ 0`,
passes only if it fits beside `y`, which is never handed back. Admission itself is
`Veil.Viability.admit_viable_iff`. -/
theorem stepdown_within (O y r w L : ℝ) (hadm : O + y ≤ L) (hr : r ≤ y) :
    O + r ≤ L ∧ (O + y + w ≤ L → 0 ≤ w → O + y ≤ L) := by
  exact ⟨by linarith, fun h hw => by linarith⟩

/-- **Proposition 12.14, the cost.** `n` holds, each reserving the reach `y` and using `used i ≤ y`, charge at most
`n·y`, used or not. -/
theorem stepdown_cost (n : ℕ) (y : ℝ) (used : Fin n → ℝ) (hu : ∀ i, used i ≤ y) :
    ∑ i, used i ≤ n * y := by
  calc ∑ i, used i ≤ ∑ _i : Fin n, y := Finset.sum_le_sum (fun i _ => hu i)
    _ = n * y := by simp

/-- **Proposition 12.14, the worked numbers** (`examples/relief_deadline.py`). With `γ = 1/1000`, `s = 1/100`,
`ρ_A = 77/500`: `ῑ` is `0.0335` at two authorizers and `0.0106` at four; at an exposure of `1/10` a round and the
record `u = 10⁻⁵`, four authorizers cost `γῑ_4/10 + u/10` a round and the reach over `5` rounds is `1.03 × 10⁻⁵`; it
fits in `1.5 × 10⁻⁵` once and not twice; twenty holds spend `2.06 × 10⁻⁴`, `2.3%` of `9 × 10⁻³`. -/
theorem worked_stepdown :
    let ι2 : ℚ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2
    let ι4 : ℚ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 4
    let y : ℚ := 5 * ((1 / 1000) * ι4 * (1 / 10) + (1 / 10 ^ 5) * (1 / 10))
    (0.03345 ≤ ι2 ∧ ι2 < 0.03355) ∧ (0.01055 ≤ ι4 ∧ ι4 < 0.01065) ∧
    (1.025e-5 ≤ y ∧ y < 1.035e-5) ∧ y ≤ 1.5e-5 ∧ ¬ 2 * y ≤ 1.5e-5 ∧
    (2.055e-4 ≤ 20 * y ∧ 20 * y < 2.065e-4) ∧ (0.0225 ≤ 20 * y / 9e-3 ∧ 20 * y / 9e-3 < 0.0235) := by
  norm_num

/-! ## Proposition 12.15 (standby seats) -/

/-- **Proposition 12.15(1).** With `a` of the `x` silent seats replaced by standbys outside the coalition of `f`
that withholds, the seats that approve are `N − f − x + a`, so an entry passes exactly when `Q + x + f ≤ N + a`; with
every lost seat replaced (`a = x`) the coalition blocks exactly when `f ≥ N − Q + 1`, whatever `x`. -/
theorem standby_live_iff (N Q f x a : ℕ) (hfx : f + x ≤ N) (hQ : Q ≤ N) :
    (Q ≤ N - f - x + a ↔ Q + x + f ≤ N + a) ∧ (N - f - x + x < Q ↔ N - Q + 1 ≤ f) := by
  constructor <;> omega

/-- **Proposition 12.15(1), on sets of seats.** Seats `range N`; the coalition `C` withholds, the lost seats `X` are
disjoint from it, and the standbys `S` (outside the coalition) take the places of some lost seats (`S ⊆ X`): the
seats approving are those outside `C`, less the lost ones not replaced, `N − |C| − |X| + |S|` of them. -/
theorem standby_approvers_card (N : ℕ) (C X S : Finset ℕ) (hC : C ⊆ Finset.range N) (hX : X ⊆ Finset.range N)
    (hXC : Disjoint X C) (hSX : S ⊆ X) :
    ((Finset.range N \ C) \ (X \ S)).card + X.card + C.card = N + S.card := by
  have h1 : X \ S ⊆ Finset.range N \ C := by
    intro i hi
    rw [Finset.mem_sdiff] at hi ⊢
    exact ⟨hX hi.1, Finset.disjoint_left.mp hXC hi.1⟩
  rw [Finset.card_sdiff_of_subset h1, Finset.card_sdiff_of_subset hC, Finset.card_range,
    Finset.card_sdiff_of_subset hSX]
  have := Finset.card_le_card hSX
  have h2 : X.card + C.card ≤ N := by
    rw [← Finset.card_union_of_disjoint hXC]
    have := Finset.card_le_card (Finset.union_subset hX hC); simpa using this
  omega

/-- **Proposition 12.15(2).** Abstaining and silence are both not approving, and part 1 counts approvals only: a
coalition whose seats abstain (`ab`) or are silent (`si`), with `ab + si = f`, leaves the same `N − f − x + a`
approvals. -/
theorem abstain_same_as_silent (N f x a ab si : ℕ) (h : ab + si = f) :
    N - (ab + si) - x + a = N - f - x + a := by
  rw [h]

/-- (helper) The cap condition on a set `S` of active seats: under every count `k`, each unit `j` holds at most
`cap k` of the active seats' weight. -/
def CapsHold {ι κ : Type*} {n : ℕ} [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ) (cap : Fin n → ℕ)
    (S : Finset ι) : Prop :=
  ∀ k : Fin n, ∀ j : κ, ∑ i ∈ S.filter (fun i => u k i = j), h i ≤ cap k

/-- **Proposition 12.15(3), one activation.** A standby `b` is activated only while each of its units, under every
count, is below its cap (its weight still fits); then the caps still hold. -/
theorem activate_keeps_caps {ι κ : Type*} {n : ℕ} [DecidableEq ι] [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ)
    (cap : Fin n → ℕ) (S : Finset ι) (b : ι) (hS : CapsHold u h cap S) (hb : b ∉ S)
    (hfit : ∀ k : Fin n, ∑ i ∈ S.filter (fun i => u k i = u k b), h i + h b ≤ cap k) :
    CapsHold u h cap (insert b S) := by
  intro k j
  rw [Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.sum_insert (fun hm => hb (Finset.mem_filter.1 hm).1), add_comm]
    subst hj
    exact hfit k
  · exact hS k j

/-- **Proposition 12.15(3), any sequence of activations and releases.** Activations made under the cap rule, and
seats released, keep the caps at every moment. -/
theorem caps_hold_always {ι κ : Type*} {n : ℕ} [DecidableEq ι] [DecidableEq κ] (u : Fin n → ι → κ) (h : ι → ℕ)
    (cap : Fin n → ℕ) (S : ℕ → Finset ι) (h0 : CapsHold u h cap (S 0))
    (hstep : ∀ t, S (t + 1) ⊆ S t ∨ ∃ b ∉ S t, S (t + 1) = insert b (S t) ∧
      ∀ k : Fin n, ∑ i ∈ (S t).filter (fun i => u k i = u k b), h i + h b ≤ cap k) :
    ∀ t, CapsHold u h cap (S t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rcases hstep t with hsub | ⟨b, hb, heq, hfit⟩
    · intro k j
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)).trans (ih k j)
    · rw [heq]; exact activate_keeps_caps u h cap (S t) b ih hb hfit

/-- **Proposition 12.15(3).** While the caps hold on the active seats, the coalition's active seats, those whose
name lies under some count `k` in the set `A k` of at most `m k` units, weigh at most `Σ_k m_k·cap_k`
(Proposition 12.8, here with no room for new seats). -/
theorem active_coalition_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (u : Fin n → ι → κ) (h : ι → ℕ) (cap : Fin n → ℕ) (S : Finset ι) (hS : CapsHold u h cap S)
    (C : Finset ι) (hCS : C ⊆ S) (A : Fin n → Finset κ) (m : Fin n → ℕ) (hA : ∀ k, (A k).card ≤ m k)
    (hC : ∀ i ∈ C, ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k := by
  have := Veil.seats_le u (fun i => if i ∈ S then h i else 0) ∅ cap 0
    (fun k j => by
      rw [← Finset.sum_filter]
      refine le_of_eq_of_le ?_ (hS k j)
      congr 1
      ext i; simp [and_comm])
    (by simp) C A m hA (fun i hi _ => hC i hi)
  simp only [add_zero] at this
  refine le_of_eq_of_le ?_ this
  exact Finset.sum_congr rfl fun i hi => by simp [hCS hi]

/-- **Proposition 12.15(4), one draw.** If `r − 1` standbys have been drawn from a pool of `P` and at most `A` of the
remaining `P − r + 1` belong to units the counts miss, the `r`-th draw, uniform among those remaining, is one of
them with chance at most `A/(P − r + 1)`, whatever the earlier draws. -/
theorem standby_draw_le (P A r : ℕ) (R M : Finset ℕ) (hR : R.card = P - r + 1) (hM : (R ∩ M).card ≤ A) :
    ((R ∩ M).card : ℝ) / R.card ≤ (A : ℝ) / ((P - r + 1 : ℕ) : ℝ) := by
  rw [hR]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hM) (Nat.cast_nonneg _)

/-- **Proposition 12.15(4), the tail.** Marking more of the pool (`M ⊆ M'`) can only raise the number of draws, among
all `r`-subsets of the pool, with `j` or more marked: so the chance that `j` or more of the `r̄` standbys holding seats
are of units the counts miss is at most its value with `A` items marked when at most `A` are. -/
theorem draw_tail_mono (P r j : ℕ) (M M' : Finset ℕ) (h : M ⊆ M') :
    (((range P).powersetCard r).filter (fun S => j ≤ (S ∩ M).card)).card ≤
      (((range P).powersetCard r).filter (fun S => j ≤ (S ∩ M').card)).card := by
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.trans (Finset.card_le_card (Finset.inter_subset_inter_left h))⟩

/-- (helper) The chance that two or more of `r` draws without replacement from `P` items, `5` of them marked, are
marked: `1 − (C(P − 5, r) + 5·C(P − 5, r − 1))/C(P, r)`. -/
def twoHidden (P r : ℕ) : ℚ :=
  1 - (((P - 5).choose r : ℚ) + 5 * ((P - 5).choose (r - 1) : ℚ)) / (P.choose r : ℚ)

/-- (helper) `C(n, k)` through the falling factorial, for evaluation. -/
theorem choose_eval (n k : ℕ) : (n.choose k : ℚ) = (n.descFactorial k : ℚ) / (k.factorial : ℚ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div (Nat.factorial_dvd_descFactorial n k)
    (by exact_mod_cast (Nat.factorial_pos k).ne')]

/-- **Proposition 12.15, the worked numbers** (`examples/relief_deadline.py`). With the coalition of `32` abstaining
among `100` seats at `Q = 67`: two lost leave `66`, one standby restores `67`; fifteen lost need `14` standbys (`13`
are not enough), where tolerating `15` losses beside `32` without standbys takes `3·32 + 2·15 + 1 = 127` seats; the
blocking count returns to `N − Q + 1 = 34`. One unit the counts miss, with `5` of a pool of `50`, has two or more of the
standbys holding seats with chance `0.0082` at two at once, `0.0718` at five and `0.4328` at fourteen; with a pool of
`200`, `0.0005` at two and `0.0404` at fourteen. -/
theorem worked_standby :
    (100 - 32 - 2 = 66 ∧ 100 - 32 - 2 + 1 = 67) ∧ (100 - 32 - 15 + 14 = 67 ∧ 100 - 32 - 15 + 13 < 67) ∧
    3 * 32 + 2 * 15 + 1 = 127 ∧ 100 - 67 + 1 = 34 ∧
    (0.00815 ≤ twoHidden 50 2 ∧ twoHidden 50 2 < 0.00825) ∧
    (0.07175 ≤ twoHidden 50 5 ∧ twoHidden 50 5 < 0.07185) ∧
    (0.43275 ≤ twoHidden 50 14 ∧ twoHidden 50 14 < 0.43285) ∧
    (0.00045 ≤ twoHidden 200 2 ∧ twoHidden 200 2 < 0.00055) ∧
    (0.04035 ≤ twoHidden 200 14 ∧ twoHidden 200 14 < 0.04045) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [twoHidden, choose_eval]
    norm_num [Nat.descFactorial, Nat.factorial]

/-! ## Proposition 12.2 (a fallback chosen on what the outage shows) -/

/-- **Proposition 12.2(1).** Outages `σ` (finitely many), the class `obs s` the rule can tell `s` by when it must
choose, routes `ρ` with eligibility `elig j s` and charge bound `v j s` through completion, and `c` charged before the
outage is known. Some rule picking one route for each class keeps every admitted outage within the reserve `R`
exactly when every class has a route eligible on all of it whose worst charge in the class, plus `c`, is at most `R`
(the condition `R ≥ c + max_B min_{j: B ⊆ E_j} max_{s ∈ B} v_j(s)`, with no class lacking a route). -/
theorem fallback_reserve_iff {σ β ρ : Type*} (c R : ℝ) (obs : σ → β) (elig : ρ → σ → Prop) (v : ρ → σ → ℝ) :
    (∃ rule : β → ρ, ∀ s, elig (rule (obs s)) s ∧ c + v (rule (obs s)) s ≤ R) ↔
      ∀ b, ∃ j, ∀ s, obs s = b → elig j s ∧ c + v j s ≤ R := by
  constructor
  · rintro ⟨rule, h⟩ b
    exact ⟨rule b, fun s hs => hs ▸ h s⟩
  · intro h
    choose rule hrule using h
    exact ⟨rule, fun s => hrule (obs s) s rfl⟩

/-- **Proposition 12.2(2).** A finer partition never raises the least reserve: if `obs = f ∘ obs'` (what `obs'` sees
determines what `obs` sees), every reserve a rule on `obs` keeps, some rule on `obs'` keeps. -/
theorem finer_obs_le {σ β β' ρ : Type*} (c R : ℝ) (obs' : σ → β') (f : β' → β) (elig : ρ → σ → Prop)
    (v : ρ → σ → ℝ) (h : ∃ rule : β → ρ, ∀ s, elig (rule (f (obs' s))) s ∧ c + v (rule (f (obs' s))) s ≤ R) :
    ∃ rule' : β' → ρ, ∀ s, elig (rule' (obs' s)) s ∧ c + v (rule' (obs' s)) s ≤ R := by
  obtain ⟨rule, hr⟩ := h
  exact ⟨rule ∘ f, hr⟩

/-- **Proposition 12.2(3).** A route `j` eligible on every outage keeps the reserve `c + max_s v_j(s)` whatever is
seen: any `R` with `c + v j s ≤ R` for every `s` is kept by the rule that always picks `j`. -/
theorem all_eligible_route {σ β ρ : Type*} (c R : ℝ) (obs : σ → β) (elig : ρ → σ → Prop) (v : ρ → σ → ℝ) (j : ρ)
    (hj : ∀ s, elig j s) (hR : ∀ s, c + v j s ≤ R) :
    ∃ rule : β → ρ, ∀ s, elig (rule (obs s)) s ∧ c + v (rule (obs s)) s ≤ R := by
  exact ⟨fun _ => j, fun s => ⟨hj s, hR s⟩⟩

/-- (helper) Charges of the worked example of Proposition 12.2: route `0` charges `(2, 8)`, route `1` `(8, 2)`, route
`2` `(5, 5)` in the two outages. -/
def exV : Fin 3 → Fin 2 → ℝ := ![![2, 8], ![8, 2], ![5, 5]]

/-- (helper) The first two routes of `exV` alone. -/
def exV2 : Fin 2 → Fin 2 → ℝ := ![![2, 8], ![8, 2]]

/-- **Proposition 12.2, the worked numbers** (`examples/design_screens.py`, part D). With `c = 1` and the two routes
`(2, 8)` and `(8, 2)`: when the outage is seen in time the least reserve is `3` (`3` kept, `2` not); when it is not,
`9` (`9` kept, `8` not); with the third route `(5, 5)` unseen, `6` (`6` kept, `5` not). -/
theorem worked_fallback :
    ((∃ rule : Fin 2 → Fin 2, ∀ s, 1 + exV2 (rule s) s ≤ 3) ∧
      ¬ ∃ rule : Fin 2 → Fin 2, ∀ s, 1 + exV2 (rule s) s ≤ 2) ∧
    ((∃ rule : Unit → Fin 2, ∀ s, 1 + exV2 (rule ()) s ≤ 9) ∧
      ¬ ∃ rule : Unit → Fin 2, ∀ s, 1 + exV2 (rule ()) s ≤ 8) ∧
    ((∃ rule : Unit → Fin 3, ∀ s, 1 + exV (rule ()) s ≤ 6) ∧
      ¬ ∃ rule : Unit → Fin 3, ∀ s, 1 + exV (rule ()) s ≤ 5) := by
  refine ⟨⟨⟨fun s => s, ?_⟩, ?_⟩, ⟨⟨fun _ => 0, ?_⟩, ?_⟩, ⟨⟨fun _ => 2, ?_⟩, ?_⟩⟩
  · intro s; fin_cases s <;> norm_num [exV2]
  · rintro ⟨rule, h⟩
    have h0 := h 0
    generalize rule 0 = j at h0
    revert h0
    fin_cases j <;> norm_num [exV2]
  · intro s; fin_cases s <;> norm_num [exV2]
  · rintro ⟨rule, h⟩
    have h0 := h 0
    have h1 := h 1
    generalize rule () = j at h0 h1
    revert h0 h1
    fin_cases j <;> norm_num [exV2]
  · intro s; fin_cases s <;> norm_num [exV]
  · rintro ⟨rule, h⟩
    have h0 := h 0
    have h1 := h 1
    generalize rule () = j at h0 h1
    revert h0 h1
    fin_cases j <;> norm_num [exV]

/-! ## Proposition 12.3 (reviewer slots matched to deadlines) -/

/-- **Proposition 12.3(1) (Hall's theorem, Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`).**
Every obligation `i` can be given its own slot among those `E i` that can serve it exactly when every set `R` of
obligations has at least `|R|` slots in `⋃_{i ∈ R} E_i`. -/
theorem slots_assignable_iff {ι α : Type*} [DecidableEq α] (E : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ E i) ↔ ∀ R : Finset ι, R.card ≤ (R.biUnion E).card := by
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).symm

/-- **Proposition 12.3(2).** If every obligation can use every slot of one pool before its deadline (`E i` is the set
`slotsBefore (dl i)` of the pool's slots before obligation `i`'s deadline, growing with the deadline), every
obligation can be given its own slot exactly when, for every deadline `d`, the obligations due by `d` are at most the
pool's slots before `d`. -/
theorem deadline_count_iff {ι α : Type*} [Fintype ι] [DecidableEq α] (slotsBefore : ℕ → Finset α)
    (hmono : Monotone slotsBefore) (dl : ι → ℕ) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ slotsBefore (dl i)) ↔
      ∀ d, (Finset.univ.filter (fun i => dl i ≤ d)).card ≤ (slotsBefore d).card := by
  classical
  rw [slots_assignable_iff]
  constructor
  · intro h d
    refine (h _).trans (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi, hai⟩ := ha
    exact hmono (Finset.mem_filter.1 hi).2 hai
  · intro h R
    rcases R.eq_empty_or_nonempty with hR | hR
    · simp [hR]
    · obtain ⟨i₀, hi₀, hmax⟩ := R.exists_max_image dl hR
      have hsub : R.biUnion (fun i => slotsBefore (dl i)) = slotsBefore (dl i₀) := by
        apply Finset.Subset.antisymm
        · intro a ha
          rw [Finset.mem_biUnion] at ha
          obtain ⟨i, hi, hai⟩ := ha
          exact hmono (hmax i hi) hai
        · intro a ha
          exact Finset.mem_biUnion.2 ⟨i₀, hi₀, ha⟩
      rw [hsub]
      refine le_trans (Finset.card_le_card ?_) (h (dl i₀))
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax i hi⟩

/-- **Proposition 12.3(3), the count is not enough.** Two obligations due by round `1` that only the specialist's
slot `0` can serve, with that slot and another person's slot `1` before round `1`: the count of part 2 passes
(`2 ≤ 2`) and no assignment exists. -/
theorem specialist_count_passes :
    (Finset.univ : Finset (Fin 2)).card ≤ ({0, 1} : Finset (Fin 2)).card ∧
      ¬ ∃ f : Fin 2 → Fin 2, Function.Injective f ∧ ∀ i, f i ∈ ({0} : Finset (Fin 2)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, hf, h⟩
  have h0 := h 0
  have h1 := h 1
  simp only [Finset.mem_singleton] at h0 h1
  exact absurd (hf (h0.trans h1.symm)) (by decide)

/-- **Proposition 12.3(3), pairs are not enough.** Three obligations each served only by the same two slots: every
pair of them has two slots, and the three together cannot be served. -/
theorem triple_pairs_pass :
    (∀ R : Finset (Fin 3), R.card ≤ 2 → R.card ≤ (R.biUnion (fun _ => (Finset.univ : Finset (Fin 2)))).card) ∧
      ¬ ∃ f : Fin 3 → Fin 2, Function.Injective f := by
  refine ⟨?_, ?_⟩
  · intro R hR
    rcases R.eq_empty_or_nonempty with h | h
    · simp [h]
    · have hu : R.biUnion (fun _ => (Finset.univ : Finset (Fin 2))) = Finset.univ := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, and_true, iff_true]; exact h
      rw [hu]
      simpa using hR
  · rintro ⟨f, hf⟩
    have := Fintype.card_le_of_injective f hf
    simp at this

/-! ## Proposition 13.9 (the share that counts) -/

/-- (definition) The chance that an opportunity of a wrong decision that the judge does not recognize as planted is a
plant: plants are the share `p` of cases, recognized with chance `r`, and present the opportunity with chance `oP`;
real cases with chance `oR`. -/
noncomputable def oppPosterior (p r oP oR : ℝ) : ℝ := p * (1 - r) * oP / (p * (1 - r) * oP + (1 - p) * oR)

/-- **Proposition 13.9.** For `0 < p < 1`, `0 ≤ r < 1`, `oP, oR > 0`, `g, y ≥ 0` and `y < L`, a judge that weighs by
expected value decides correctly on an opportunity it does not recognize as planted (the correct decision, worth
`−y`, is strictly better than the wrong one, worth `(1 − ϖ)g − ϖL`) exactly when
`(p/(1 − p))·(oP/oR) > (g + y)/((1 − r)(L − y))`. -/
theorem share_counts_iff (p r oP oR g y L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (hP : 0 < oP) (hR : 0 < oR) (_hg : 0 ≤ g) (_hy : 0 ≤ y) (hyL : y < L) :
    (1 - oppPosterior p r oP oR) * g - oppPosterior p r oP oR * L < -y ↔
      (g + y) / ((1 - r) * (L - y)) < p / (1 - p) * (oP / oR) := by
  have h1r : 0 < 1 - r := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hLy : 0 < L - y := by linarith
  have ha : 0 < p * (1 - r) * oP := by positivity
  have hb : 0 < (1 - p) * oR := by positivity
  have hD : 0 < p * (1 - r) * oP + (1 - p) * oR := by linarith
  have key : (1 - oppPosterior p r oP oR) * g - oppPosterior p r oP oR * L + y
      = ((1 - p) * oR * (g + y) - p * (1 - r) * oP * (L - y)) / (p * (1 - r) * oP + (1 - p) * oR) := by
    unfold oppPosterior
    field_simp
    ring
  have hR' : (g + y) / ((1 - r) * (L - y)) < p / (1 - p) * (oP / oR) ↔
      (1 - p) * oR * (g + y) < p * (1 - r) * oP * (L - y) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hR', ← sub_neg, show (1 - oppPosterior p r oP oR) * g - oppPosterior p r oP oR * L - -y =
      (1 - oppPosterior p r oP oR) * g - oppPosterior p r oP oR * L + y by ring, key, div_lt_iff₀ hD, zero_mul]
  constructor <;> intro h <;> linarith

/-- **Proposition 13.9, a kind no plant presents.** If `oP = 0`, the posterior is `0` and, with `g, y ≥ 0`, the
correct decision is never strictly better: no share of plants moves the judge on that kind. -/
theorem share_none_of_oP_zero (p r oR g y L : ℝ) (hg : 0 ≤ g) (hy : 0 ≤ y) :
    ¬ (1 - oppPosterior p r 0 oR) * g - oppPosterior p r 0 oR * L < -y := by
  simp only [oppPosterior, mul_zero, zero_div, sub_zero, one_mul, zero_mul, sub_zero]
  linarith

/-- **Proposition 13.9 reduces to Proposition 13.8 at `oP = oR`.** The posterior is then `Veil.plantPosterior p r`,
so the condition is that of `Veil.plants_iff`. -/
theorem share_counts_eq_plants (p r o : ℝ) (ho : 0 < o) :
    oppPosterior p r o o = Veil.plantPosterior p r := by
  unfold oppPosterior Veil.plantPosterior
  rw [show p * (1 - r) * o + (1 - p) * o = (p * (1 - r) + (1 - p)) * o by ring, mul_div_mul_right _ _ ho.ne']

/-- **Proposition 13.9, the worked numbers** (`examples/plant_share.py`). With `g = 1`, `L = 100`, `y = 0`, `r = 0`
and `oR = 1`: the judge is moved exactly when `p > 1/51` at `oP = 1/2` and when `p > 1/11` at `oP = 1/10` (against
`1/101` at `oP = oR`); and a leverage of `10` added to `g = 1` raises the least share of Proposition 13.8 to `11/111`
(`examples/checks_inputs.py`). -/
theorem worked_share (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((1 - oppPosterior p 0 (1 / 2) 1) * 1 - oppPosterior p 0 (1 / 2) 1 * 100 < -0 ↔ 1 / 51 < p) ∧
    ((1 - oppPosterior p 0 (1 / 10) 1) * 1 - oppPosterior p 0 (1 / 10) 1 * 100 < -0 ↔ 1 / 11 < p) ∧
    ((1 - oppPosterior p 0 1 1) * 1 - oppPosterior p 0 1 1 * 100 < -0 ↔ 1 / 101 < p) ∧
    ((1 + 10 : ℝ) + 0) / (((1 + 10) + 0) + (1 - 0) * (100 - 0)) = 11 / 111 := by
  have h1p : 0 < 1 - p := by linarith
  have e : ∀ o : ℝ, 0 < o → ((1 - oppPosterior p 0 o 1) * 1 - oppPosterior p 0 o 1 * 100 < -0 ↔
      (1 + 0) / ((1 - 0) * (100 - 0)) < p / (1 - p) * (o / 1)) := fun o ho =>
    share_counts_iff p 0 o 1 1 0 100 hp0 hp1 le_rfl (by norm_num) ho one_pos zero_le_one le_rfl (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [e _ (by norm_num), div_one, div_mul_eq_mul_div, lt_div_iff₀ h1p]; constructor <;> intro h <;> linarith
  · rw [e _ (by norm_num), div_one, div_mul_eq_mul_div, lt_div_iff₀ h1p]; constructor <;> intro h <;> linarith
  · rw [e _ (by norm_num), div_one, mul_one, lt_div_iff₀ h1p]; constructor <;> intro h <;> linarith

/-! ## Proposition 13.12 (a weight check and a change that preserves the function) -/

/-- **Proposition 13.12(a).** If the statistic `T` is the same at `g θ` as at `θ` for every change `g` of the set, the
check passes `g θ` exactly when it passes `θ`; so over any finite law `w` of candidates `θ ω` whose recipe ends with a
change `g ω` of the set, the pass chance is that of the recipe without it. -/
theorem invariant_check_same {Θ G Ω : Type*} [Fintype Ω] (act : G → Θ → Θ) (inT : G → Prop) (T : Θ → ℝ)
    (P : Set ℝ) [DecidablePred (· ∈ P)] (hinv : ∀ g, inT g → ∀ θ, T (act g θ) = T θ) (w : Ω → ℝ) (θ : Ω → Θ)
    (g : Ω → G) (hg : ∀ ω, inT (g ω)) :
    ∑ ω, w ω * (if T (act (g ω) (θ ω)) ∈ P then 1 else 0) = ∑ ω, w ω * (if T (θ ω) ∈ P then 1 else 0) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hinv (g ω) (hg ω) (θ ω)]

/-- **Proposition 13.12(b).** The changes of the set leave the output on every input unchanged. A developer that
controls the last step submits `g θ` for a compromised `θ`, with `T (g θ) ∈ P`: it passes and acts as `θ` does on
every input, while a copy made without that step carries the statistic of `θ` and passes only when `T θ ∈ P`. -/
theorem substitution_passes {Θ G X Y : Type*} (act : G → Θ → Θ) (inT : G → Prop) (out : Θ → X → Y) (T : Θ → ℝ)
    (P : Set ℝ) (hT : ∀ g, inT g → ∀ θ x, out (act g θ) x = out θ x) (θ : Θ) (g : G) (hg : inT g)
    (hpass : T (act g θ) ∈ P) :
    T (act g θ) ∈ P ∧ (∀ x, out (act g θ) x = out θ x) ∧ (T θ ∈ P ↔ T θ ∈ P) := by
  exact ⟨hpass, hT g hg θ, Iff.rfl⟩

/-- (definition) A layer of rectified units: `y = Σ_h v_h max(0, Σ_i w_ih x_i + b_h)`. -/
noncomputable def reluLayer {I H : Type*} [Fintype I] [Fintype H] (w : I → H → ℝ) (b v : H → ℝ) (x : I → ℝ) : ℝ :=
  ∑ h, v h * max 0 (∑ i, w i h * x i + b h)

/-- **Proposition 13.12(c), the rescalings preserve the function.** For `c_h > 0`,
`(w_{·h}, b_h, v_h) ↦ (c_h w_{·h}, c_h b_h, v_h/c_h)` leaves the layer's output unchanged on every input. -/
theorem rescale_same {I H : Type*} [Fintype I] [Fintype H] (w : I → H → ℝ) (b v c : H → ℝ) (hc : ∀ h, 0 < c h)
    (x : I → ℝ) :
    reluLayer (fun i h => c h * w i h) (fun h => c h * b h) (fun h => v h / c h) x = reluLayer w b v x := by
  unfold reluLayer
  refine Finset.sum_congr rfl fun h _ => ?_
  have hz : ∑ i, c h * w i h * x i + c h * b h = c h * (∑ i, w i h * x i + b h) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : max 0 (c h * (∑ i, w i h * x i + b h)) = c h * max 0 (∑ i, w i h * x i + b h) := by
    rw [mul_max_of_nonneg _ _ (hc h).le, mul_zero]
  simp only []
  rw [hz, hm]
  field_simp [(hc h).ne']

/-- **Proposition 13.12(c), the size of the weights leaving an input.** With one `c > 0` for all units, the size
`(Σ_h w_ih²)^{1/2}` of the weights leaving input `i` scales by `c`; if some `w_ih ≠ 0` it takes every positive value
`t` under these changes. -/
theorem outgoing_size_any {H : Type*} [Fintype H] (wi : H → ℝ) (h₀ : H) (hne : wi h₀ ≠ 0) (t : ℝ) (ht : 0 < t) :
    (∀ c : ℝ, 0 < c → Real.sqrt (∑ h, (c * wi h) ^ 2) = c * Real.sqrt (∑ h, wi h ^ 2)) ∧
      ∃ c : ℝ, 0 < c ∧ Real.sqrt (∑ h, (c * wi h) ^ 2) = t := by
  have hscale : ∀ c : ℝ, 0 < c → Real.sqrt (∑ h, (c * wi h) ^ 2) = c * Real.sqrt (∑ h, wi h ^ 2) := by
    intro c hc
    rw [show ∑ h, (c * wi h) ^ 2 = c ^ 2 * ∑ h, wi h ^ 2 by rw [Finset.mul_sum]; ring_nf,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hpos : 0 < Real.sqrt (∑ h, wi h ^ 2) := by
    apply Real.sqrt_pos.2
    exact lt_of_lt_of_le (pow_pos (abs_pos.2 hne) 2 |>.trans_eq (sq_abs _))
      (Finset.single_le_sum (f := fun h => wi h ^ 2) (fun h _ => sq_nonneg _) (Finset.mem_univ h₀))
  refine ⟨hscale, t / Real.sqrt (∑ h, wi h ^ 2), div_pos ht hpos, ?_⟩
  rw [hscale _ (div_pos ht hpos), div_mul_cancel₀ _ hpos.ne']

/-- **Proposition 13.12(c), the invariant.** `Σ_h w_ih² v_h²` is the same after every rescaling with `c_h > 0`. -/
theorem rescale_invariant {H : Type*} [Fintype H] (wi v c : H → ℝ) (hc : ∀ h, 0 < c h) :
    ∑ h, (c h * wi h) ^ 2 * (v h / c h) ^ 2 = ∑ h, wi h ^ 2 * v h ^ 2 := by
  refine Finset.sum_congr rfl fun h _ => ?_
  field_simp [(hc h).ne']

/-! ## Two states that each carry a quorum (Section 12) -/

/-- **Two conflicting states each signed by `Q` of `N` seats share at least `2Q − N` signers** (natural
subtraction): a fork needs at least `2Q − N` seats that sign both. -/
theorem double_signers_ge (N Q : ℕ) (A B : Finset (Fin N)) (hA : Q ≤ A.card) (hB : Q ≤ B.card) :
    2 * Q - N ≤ (A ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ N := by
    have := Finset.card_le_univ (A ∪ B); simpa using this
  omega

/-! ## Dose and pivotality (Section 11) -/

/-- **Dose shares and pivotality differ (Section 11, `examples/stock_latent.py`).** From empty with no recovery,
contributions `7/10` and `2/5` cross the threshold `1` together and neither does alone; their dose shares are `7/11`
and `4/11`; in the order `7/10` then `2/5` the second crosses, in the other order the first does, so each is pivotal in
one of the two orders and a rule by pivotality gives each `1/2`. -/
theorem dose_vs_pivotal :
    (7 / 10 + 2 / 5 : ℚ) ≥ 1 ∧ (7 / 10 : ℚ) < 1 ∧ (2 / 5 : ℚ) < 1 ∧
    (7 / 10 : ℚ) / (7 / 10 + 2 / 5) = 7 / 11 ∧ (2 / 5 : ℚ) / (7 / 10 + 2 / 5) = 4 / 11 ∧
    ((7 / 10 : ℚ) < 1 ∧ 7 / 10 + 2 / 5 ≥ (1 : ℚ)) ∧ ((2 / 5 : ℚ) < 1 ∧ 2 / 5 + 7 / 10 ≥ (1 : ℚ)) ∧
    (1 / 2 : ℚ) * 1 + 1 / 2 * 0 = 1 / 2 := by
  norm_num

/-! ## Appendix D: the slack left by the common integer cap -/

/-- (definition) Appendix D's certified hazard in its units (`10⁻¹⁵`, exposure in calls): `Σ_p (c + u_p) e_p` with
`c = 3,347,884`, `u_p = 10,000` for T1 to T6 and `1,000,000` for T7 and T8. -/
def appBCost (e : Fin 8 → ℕ) : ℕ :=
  ∑ p, (3347884 + (![10000, 10000, 10000, 10000, 10000, 10000, 1000000, 1000000] : Fin 8 → ℕ) p) * e p

/-- **Appendix D, the slack of the common integer cap** (`examples/installation_units.py`). In round 0 the cap
`3,333` costs `89,978,957,604` against the allotment `9 × 10¹⁰`, a slack of `21,042,396`; six more calls of a low-cost
tenant fit in it (`6 × 3,357,884`) and seven do not, and one more call for each of the five low-cost capped tenants fits
too. In rounds 2 to 4 the cap `3,900` costs `89,990,158,000`, a slack of `9,842,000`, in which two calls fit and three
do not. -/
theorem worked_slack :
    appBCost ![3333, 1500, 3333, 3333, 3333, 3333, 3333, 3333] = 89978957604 ∧
    90000000000 - 89978957604 = 21042396 ∧ 6 * 3357884 ≤ 21042396 ∧ ¬ 7 * 3357884 ≤ 21042396 ∧
    5 * 3357884 ≤ 21042396 ∧
    appBCost ![3900, 1500, 0, 3900, 3900, 3500, 3900, 3900] = 89990158000 ∧
    90000000000 - 89990158000 = 9842000 ∧ 2 * 3357884 ≤ 9842000 ∧ ¬ 3 * 3357884 ≤ 9842000 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
  · simp [appBCost, Fin.sum_univ_succ]

end Veil.Panels3

/-! ## Part P1412 -/

namespace Veil.Panels3

/-! ## Section 13: Propositions 13.2, 13.3, 13.13 and 13.15 to 13.17 and Table 13.1 -/

/-- **Proposition 13.2, its worked window (Section 13).** At `μ = 1/50` alone the least window for `z = 1/20` is
`149` rounds: `(1 − 1/50)^149 ≤ 1/20 < (1 − 1/50)^148`. With the channel (`r = 1/100`) it is `100`
(`Veil.Effects.worked_report_channel`); the rate itself is `Veil.Effects.combined_rate`. -/
theorem rep_worked_window :
    (1 - 1 / 50 : ℝ) ^ 149 ≤ 1 / 20 ∧ (1 / 20 : ℝ) < (1 - 1 / 50) ^ 148 := by
  constructor <;> norm_num

/-- **Proposition 13.3 (a check that decides before the effect, Section 13).** Under the premises of
Proposition 13.1 (`Veil.wait_le`), with work taken first in, first out, let a request be admitted in round `u` and
let its effect become irreversible `τ` rounds after the end of round `u` (at time `u + 1 + τ`). If
`⌈T + Y₀/Ω⌉ < τ`, review has completed all the work admitted up to round `u`, the request included, by a round
`t < u + 1 + τ`: it decides the request before its effect becomes irreversible. -/
theorem pre_decides_before (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) (u τ : ℕ)
    (hτ : ⌈T + Y0 / Ω⌉₊ < τ) :
    ∃ t : ℕ, t < u + 1 + τ ∧ ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  refine ⟨u + 1 + ⌈T + Y0 / Ω⌉₊, by omega, ?_⟩
  apply Veil.wait_le a c Q Y0 Y1 Ω T hQ0 hQ hQnn ha hc harr hserv hΩ0 hY1 hΩ hT
  have h := Nat.le_ceil (T + Y0 / Ω)
  push_cast
  linarith

/-- **Proposition 13.3, the worked numbers (Section 13).** With `T = 1`, `Y₀ = 50` and `Ω = 20`,
`⌈T + Y₀/Ω⌉ = ⌈3.5⌉ = 4`, so a class whose effect becomes irreversible within `4` rounds is held. Taken first, an
urgent burst of `10` waits at most `T + 10/20 = 1.5` rounds, against `T + 10/5 = 3` for a reserve of `5`
(`Veil.Levers.priority_wait_le` compares the two formulas). -/
theorem pre_worked :
    ⌈(1 : ℝ) + 50 / 20⌉₊ = 4 ∧ (1 : ℝ) + 10 / 20 = 3 / 2 ∧ (1 : ℝ) + 10 / 5 = 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- **Proposition 13.13 (a checker's certified answers, Section 13).** On a probability space, let `X ≥ 0`
(integrable) count the bad records that reach a checker's data. Let each answer `i` be certified at radius
`radius i`: it changes (`change i ω`) only if more than `radius i` records are bad. Then the chance that some answer
certified at radius `r` or more changes is at most `𝔼[X]/(r + 1)` (Markov's inequality). -/
theorem cert_answers_stand {Ω ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hXi : MeasureTheory.Integrable X μ) (radius : ι → ℕ) (change : ι → Ω → Prop)
    (hcert : ∀ i ω, change i ω → (radius i : ℝ) + 1 ≤ X ω) (r : ℕ) :
    (μ {ω | ∃ i, r ≤ radius i ∧ change i ω}).toReal ≤ (∫ ω, X ω ∂μ) / (r + 1) := by
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsub : {ω | ∃ i, r ≤ radius i ∧ change i ω} ⊆ {ω | (r : ℝ) + 1 ≤ X ω} := by
    rintro ω ⟨i, hi, hch⟩
    have h1 := hcert i ω hch
    have h2 : (r : ℝ) ≤ radius i := by exact_mod_cast hi
    show (r : ℝ) + 1 ≤ X ω
    linarith
  have hmono : (μ {ω | ∃ i, r ≤ radius i ∧ change i ω}).toReal ≤ (μ {ω | (r : ℝ) + 1 ≤ X ω}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (MeasureTheory.ae_of_all μ hX0) hXi ((r : ℝ) + 1)
  change ((r : ℝ) + 1) * (μ {x | (r : ℝ) + 1 ≤ X x}).toReal ≤ ∫ x, X x ∂μ at hmk
  rw [le_div_iff₀ hr]
  nlinarith

/-- **Proposition 13.13 on a finite space (Section 13).** The same with chances `P ω ≥ 0` on a finite type, as
`Veil.inputs_compromise` (Proposition 13.10) with no compromise allowed below the radius: an answer certified at `r`
or more changes with chance at most `Σ P·X/(r + 1)`. -/
theorem cert_answers_stand_fin {Ω ι : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ℕ)
    (radius : ι → ℕ) (change : ι → Ω → Prop) (hcert : ∀ i ω, change i ω → radius i + 1 ≤ X ω) (r : ℕ)
    [DecidablePred (fun ω => ∃ i, r ≤ radius i ∧ change i ω)] :
    ∑ ω, (if ∃ i, r ≤ radius i ∧ change i ω then P ω else 0) ≤ (∑ ω, P ω * (X ω : ℝ)) / (r + 1) := by
  have h := Veil.inputs_compromise P X (fun ω => ∃ i, r ≤ radius i ∧ change i ω) hP r 0 (by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro ω _
    rw [ite_eq_right_iff]
    rintro ⟨⟨i, hi, hch⟩, hX⟩
    exfalso
    have := hcert i ω hch
    omega)
  simpa using h

/-- **Proposition 13.15 (input the adversary can reach, Section 13).** In the round of Section 10 with `n` parties
(`m ≤ n`), let every party's demand be at least the common cap `θ = a/(c(m + φn) + U)`, `U = Σ_p u_p`, so that each is
served `θ`; let a share `φ ≥ 0` of each party's exposure read input the adversary can reach and carry the deliberate
charge `c_I`, with `0 ≤ c_I ≤ c`, besides the charges of `C(e)` (`Veil.hazard`). Then the round's certified hazard
`c·Top_m(e) + Σ_p u_p e_p + c_I·Σ_p φ e_p` is at most the allotment `a ≥ 0`. -/
theorem reach_cap_safe {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c cI φ a : ℝ) (u D : ι → ℝ)
    (hm : m ≤ Fintype.card ι) (_hc : 0 ≤ c) (_hcI0 : 0 ≤ cI) (hcI : cI ≤ c) (hφ : 0 ≤ φ) (ha : 0 ≤ a)
    (_hu : ∀ p, 0 ≤ u p)
    (hden : 0 < c * (m + φ * Fintype.card ι) + ∑ p, u p)
    (hD : ∀ p, a / (c * (m + φ * Fintype.card ι) + ∑ p, u p) ≤ D p) :
    let θ := a / (c * (m + φ * Fintype.card ι) + ∑ p, u p)
    let e : ι → ℝ := fun p => min (D p) θ
    Veil.hazard m c u e + cI * ∑ p, φ * e p ≤ a := by
  intro θ e
  have he : e = fun _ => θ := funext fun p => min_eq_right (hD p)
  rw [he, Veil.hazard_const m c θ u hm]
  have hθ : 0 ≤ θ := div_nonneg ha hden.le
  have hsum : ∑ _p : ι, φ * θ = (Fintype.card ι : ℝ) * (φ * θ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have hkey : (c * m + ∑ p, u p) * θ + cI * ((Fintype.card ι : ℝ) * (φ * θ)) ≤
      (c * (m + φ * Fintype.card ι) + ∑ p, u p) * θ := by
    have h1 : cI * ((Fintype.card ι : ℝ) * (φ * θ)) ≤ c * ((Fintype.card ι : ℝ) * (φ * θ)) :=
      mul_le_mul_of_nonneg_right hcI (by positivity)
    nlinarith
  have hθa : (c * (m + φ * Fintype.card ι) + ∑ p, u p) * θ = a := by
    show _ * (a / _) = a
    field_simp
  linarith

/-- **Proposition 13.15, the worked numbers (Section 13).** In the round of Section 10 (`c = γ·ῑ` at two
authorizers, `m = 6`, `n = 100`, `U = 90·10⁻⁷ + 10·10⁻⁵`, `a = 9·10⁻⁵`), with `c_I = c`, the common cap is `0.290`
when no exposure reads such input; `0.140` with a tenth and `0.025` with all of it are in
`Veil.Effects.worked_defense_numbers`. -/
theorem reach_worked :
    |(9 / 100000 : ℝ) / (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) * 6 +
        (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 290 / 1000| ≤ 5 / 10000 := by
  rw [abs_le]; constructor <;> norm_num

/-- **Proposition 13.16(1) (removal of a whole lineage, Section 13).** On a finite space with chances `P ≥ 0`, let
each of the `N_L` parties that run a lineage be found against wrongfully (`F i`) with chance at most `w`. Under the
rule that removes every party that runs the lineage when one is found against, an honest member is removed through a
wrongful finding with chance at most `N_L·w` (Boole's inequality); a right finding against a party of the lineage
that is the adversary's removes the honest member too, and `lineage_removal_all_le` adds its chance. Under the rule
that removes only the party found against, an honest member is removed with chance at most `w`. -/
theorem lineage_removal_le {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w) :
    ∑ ω, (if ∃ i, F i ω then P ω else 0) ≤ NL * w ∧ ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w := by
  refine ⟨?_, hw⟩
  have hpt : ∀ ω, (if ∃ i, F i ω then P ω else 0) ≤ ∑ i, (if F i ω then P ω else 0) := by
    intro ω
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      calc P ω = (if F i ω then P ω else 0) := by simp [hi]
        _ ≤ ∑ j, (if F j ω then P ω else 0) :=
          Finset.single_le_sum (f := fun j => if F j ω then P ω else 0)
            (fun j _ => by split_ifs <;> simp [hP ω]) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hP ω]
  calc ∑ ω, (if ∃ i, F i ω then P ω else 0) ≤ ∑ ω, ∑ i, (if F i ω then P ω else 0) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ i, ∑ ω, (if F i ω then P ω else 0) := Finset.sum_comm
    _ ≤ ∑ _i : Fin NL, w := Finset.sum_le_sum fun i _ => hw i
    _ = NL * w := by simp

/-- **Proposition 13.16(1), equality (Section 13).** When the wrongful findings against different parties are
disjoint and each has chance exactly `w`, the whole-lineage rule removes an honest member with chance exactly
`N_L·w`. -/
theorem lineage_removal_eq {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) = w)
    (hdisj : ∀ i j ω, F i ω → F j ω → i = j) :
    ∑ ω, (if ∃ i, F i ω then P ω else 0) = NL * w := by
  have hpt : ∀ ω, (if ∃ i, F i ω then P ω else 0) = ∑ i, (if F i ω then P ω else 0) := by
    intro ω
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        rw [ite_eq_right_iff]
        intro hj
        exact absurd (hdisj j i ω hj hi) hji
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    · exact (Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_right_iff]
        intro hj
        exact absurd ⟨j, hj⟩ h).symm
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_comm]
  simp [hw]

/-- **Proposition 13.16(1), every finding (Section 13).** On a finite space with chances `P ≥ 0`, let `F i` be the
event that party `i` of the lineage is found against wrongfully, each with chance at most `w`, and `C` the event that
some party of the lineage is found against rightly. Under the rule that removes every party that runs the lineage when
one is found against, an honest member is removed with chance at most `N_L·w + P(C)`. -/
theorem lineage_removal_all_le {Ω : Type*} [Fintype Ω] (NL : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (F : Fin NL → Ω → Prop) [∀ i, DecidablePred (F i)] (C : Ω → Prop) [DecidablePred C] (w : ℝ)
    (hw : ∀ i, ∑ ω, (if F i ω then P ω else 0) ≤ w) :
    ∑ ω, (if (∃ i, F i ω) ∨ C ω then P ω else 0) ≤ NL * w + ∑ ω, (if C ω then P ω else 0) := by
  have h1 := (lineage_removal_le NL P hP F w hw).1
  have hpt : ∀ ω, (if (∃ i, F i ω) ∨ C ω then P ω else 0) ≤
      (if ∃ i, F i ω then P ω else 0) + (if C ω then P ω else 0) := by
    intro ω
    by_cases hF : ∃ i, F i ω <;> by_cases hC : C ω <;> simp [hF, hC, hP ω]
  calc ∑ ω, (if (∃ i, F i ω) ∨ C ω then P ω else 0)
      ≤ ∑ ω, ((if ∃ i, F i ω then P ω else 0) + (if C ω then P ω else 0)) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ ω, (if ∃ i, F i ω then P ω else 0) + ∑ ω, (if C ω then P ω else 0) := Finset.sum_add_distrib
    _ ≤ NL * w + ∑ ω, (if C ω then P ω else 0) := by linarith

/-- **Proposition 13.16(2), the chance within `T` rounds (Section 13).** If an honest member's chance of a wrongful
loss is `ρ` in each round given none before (at every reachable history of the process), its chance of one within `T`
rounds is `1 − (1 − ρ)^T` (`Veil.Guarantee.harmWithin_const`). -/
theorem lineage_within {α : Type} [Fintype α] (P : Veil.Process α) (loss : List α → α → Bool) (ρ : ℝ)
    (hρ : ∀ h, Veil.Reach P h → Veil.harmNext P loss h = ρ) (T : ℕ) :
    Veil.harmWithin P loss T [] = 1 - (1 - ρ) ^ T := by
  exact Veil.Guarantee.harmWithin_const P loss ρ hρ T [] trivial

/-- **Proposition 13.16(2), the first round at which it reaches `z` (Section 13).** For `0 < ρ < 1` and `0 ≤ z < 1`,
`1 − (1 − ρ)^T ≥ z` (for `z < 1`) exactly when `T ≥ ⌈ln(1 − z)/ln(1 − ρ)⌉`: the chance first reaches `z` at that `T`
(`Veil.lock_iff` with `1 − z` in place of `z`). -/
theorem lineage_first_reach (ρ z : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz1 : z < 1) (T : ℕ) :
    z ≤ 1 - (1 - ρ) ^ T ↔ ⌈Real.log (1 - z) / Real.log (1 - ρ)⌉₊ ≤ T := by
  have h := Veil.lock_iff ρ (1 - z) hρ0 hρ1 (by linarith) T
  have he : Real.log (1 / (1 - z)) / (-Real.log (1 - ρ)) = Real.log (1 - z) / Real.log (1 - ρ) := by
    rw [one_div, Real.log_inv, neg_div_neg_eq]
  rw [Nat.ceil_le, ← he, ← h]
  constructor <;> intro hh <;> linarith

/-- (helper) The mean of a geometric number of rounds: with removal chance `p ∈ (0, 1]` in each round, given none
before, the rounds held, `t + 1` with chance `p(1 − p)^t`, have mean `1/p`. -/
theorem excuse_geom_mean (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * (p * (1 - p) ^ t)) (1 / p) := by
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hn : ‖(1 - p : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h3 := (h1.add h2).mul_left p
  convert h3 using 1
  · funext t; ring
  · have : (1 : ℝ) - (1 - p) = p := by ring
    rw [this]
    field_simp
    ring

/-- **Proposition 13.17 (an excused decline, Section 13).** Let a bad party be removed in each round it holds a role,
given none before, with chance `κ_o + κ_x`, `κ_x > 0` through findings on its declines, each such finding set aside
by an excuse with chance `π_x` independently of the rest, so that with excuses it is removed with chance
`κ_o + (1 − π_x)κ_x > 0`. The expected number of rounds it holds a role is `1/(κ_o + κ_x)` without excuses and
`1/(κ_o + (1 − π_x)κ_x)` with them, so it rises (the factor is at least `1`, for `π_x ≥ 0`) by the factor `(κ_o + κ_x)/(κ_o + (1 − π_x)κ_x)`; and for `h_x ≥ 0`
the factor is at most `1 + h_x` exactly when `π_x ≤ h_x(κ_o + κ_x)/((1 + h_x)κ_x)`. -/
theorem excuse_factor_iff (ko kx πx hx : ℝ) (hkx : 0 < kx) (hπ0 : 0 ≤ πx) (hpos : 0 < ko + (1 - πx) * kx)
    (hle : ko + kx ≤ 1) (hle' : ko + (1 - πx) * kx ≤ 1) (hhx : 0 ≤ hx) :
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * ((ko + kx) * (1 - (ko + kx)) ^ t)) (1 / (ko + kx)) ∧
    HasSum (fun t : ℕ => ((t : ℝ) + 1) * ((ko + (1 - πx) * kx) * (1 - (ko + (1 - πx) * kx)) ^ t))
      (1 / (ko + (1 - πx) * kx)) ∧
    (1 / (ko + (1 - πx) * kx)) / (1 / (ko + kx)) = (ko + kx) / (ko + (1 - πx) * kx) ∧
    1 ≤ (ko + kx) / (ko + (1 - πx) * kx) ∧
    ((ko + kx) / (ko + (1 - πx) * kx) ≤ 1 + hx ↔ πx ≤ hx * (ko + kx) / ((1 + hx) * kx)) := by
  have hsum : 0 < ko + kx := by nlinarith
  refine ⟨excuse_geom_mean _ hsum hle, excuse_geom_mean _ hpos hle', ?_, ?_, ?_⟩
  · field_simp
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith

/-- **Proposition 13.17, the worked number (Section 13).** With `κ_o = κ_x = 1/50`, a rise of at most a tenth
allows `π_x ≤ 2/11`. -/
theorem excuse_worked :
    (1 / 10 : ℝ) * (1 / 50 + 1 / 50) / ((1 + 1 / 10) * (1 / 50)) = 2 / 11 := by
  norm_num

/-- **Table 13.1, the count (Section 13).** The attacks counted by premise, `4 + 7 + 9 + 2 + 6 + 8 + 8 + 5 + 5 + 8 + 7 +
2 + 3`, are the `74` of the `255` modes in which an adversary acts. -/
theorem table_attack_count : 4 + 7 + 9 + 2 + 6 + 8 + 8 + 5 + 5 + 8 + 7 + 2 + 3 = 74 ∧ 74 ≤ 255 := by
  decide

end Veil.Panels3

/-! ## Part P8X -/

namespace Veil.Panels3
open Real Finset Filter Topology

/-! ## Section 8's two remarks and Section 12's charge for a rise a qualification can find -/

/-- (definition) The sum `T·(1 − (1 − ε)^(1/T))` of `T` equal chances `x = 1 − (1 − ε)^(1/T)`. -/
noncomputable def eqChanceSum (ε : ℝ) (T : ℕ) : ℝ := T * (1 - (1 - ε) ^ ((1 : ℝ) / T))

/-- **Section 8, the bound of Proposition 8.2(d) is attained in the limit, part 1.** `T` equal chances
`x = 1 − (1 − ε)^(1/T)` leave no harm with chance exactly `1 − ε`. -/
theorem eqChance_exact (ε : ℝ) (hε : ε < 1) (T : ℕ) (hT : 0 < T) :
    (1 - (1 - (1 - ε) ^ ((1 : ℝ) / T))) ^ T = 1 - ε := by
  have ha : 0 ≤ 1 - ε := by linarith
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul ha, one_div, inv_mul_cancel₀ hT', Real.rpow_one]

/-- (helper) `(1 − ε)^(1/T) = exp(ln(1 − ε)/T)`. -/
theorem eqChance_exp (ε : ℝ) (hε : ε < 1) (T : ℕ) :
    (1 - ε) ^ ((1 : ℝ) / T) = Real.exp (Real.log (1 - ε) / T) := by
  rw [Real.rpow_def_of_pos (by linarith), mul_one_div]

/-- **Section 8, part 2: the sum of the equal chances is at most `−ln(1 − ε)`.** -/
theorem eqChanceSum_le (ε : ℝ) (hε : ε < 1) (T : ℕ) (hT : 0 < T) :
    eqChanceSum ε T ≤ -Real.log (1 - ε) := by
  unfold eqChanceSum
  rw [eqChance_exp ε hε T]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h := Real.add_one_le_exp (Real.log (1 - ε) / T)
  have : (T : ℝ) * (1 - Real.exp (Real.log (1 - ε) / T)) ≤ (T : ℝ) * (-(Real.log (1 - ε) / T)) :=
    mul_le_mul_of_nonneg_left (by linarith) hT'.le
  calc (T : ℝ) * (1 - Real.exp (Real.log (1 - ε) / T)) ≤ (T : ℝ) * (-(Real.log (1 - ε) / T)) := this
    _ = -Real.log (1 - ε) := by field_simp

/-- **Section 8, part 3: the sum rises with `T`.** For `0 < T ≤ T'`, `T(1 − (1 − ε)^(1/T)) ≤ T'(1 − (1 − ε)^(1/T'))`
(the convexity of `u ↦ (1 − ε)^u`). -/
theorem eqChanceSum_mono (ε : ℝ) (hε : ε < 1) (T T' : ℕ) (hT : 0 < T) (hTT : T ≤ T') :
    eqChanceSum ε T ≤ eqChanceSum ε T' := by
  unfold eqChanceSum
  rw [eqChance_exp ε hε T, eqChance_exp ε hε T']
  set L := Real.log (1 - ε)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (T : ℝ) ≤ T' := by exact_mod_cast hTT
  have hT'0 : (0 : ℝ) < T' := lt_of_lt_of_le hT0 hT1
  -- with `z = 1/T` and `y = 1/T'`, `0 < y ≤ z`: `exp(yL) ≤ (1 − y/z) + (y/z)·exp(zL)`
  set z : ℝ := 1 / T
  set y : ℝ := 1 / T'
  have hz : 0 < z := by positivity
  have hy : 0 < y := by positivity
  have hyz : y ≤ z := one_div_le_one_div_of_le hT0 hT1
  have hw0 : 0 ≤ 1 - y / z := by rw [sub_nonneg, div_le_one hz]; exact hyz
  have hw1 : 0 ≤ y / z := by positivity
  have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (z * L)) hw0 hw1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcv
  have hyL : y / z * (z * L) = L / T' := by
    simp only [y, z]; field_simp
  rw [hyL] at hcv
  have hzL : z * L = L / T := by simp only [z]; field_simp
  rw [hzL] at hcv
  -- `T'·(1 − exp(L/T')) ≥ T'·(y/z)·(1 − exp(L/T)) = T·(1 − exp(L/T))`
  have hTy : (T' : ℝ) * (y / z) = T := by simp only [y, z]; field_simp
  have : (T' : ℝ) * ((y / z) * (1 - Real.exp (L / T))) ≤ (T' : ℝ) * (1 - Real.exp (L / T')) :=
    mul_le_mul_of_nonneg_left (by linarith) hT'0.le
  calc (T : ℝ) * (1 - Real.exp (L / T)) = (T' : ℝ) * ((y / z) * (1 - Real.exp (L / T))) := by
        rw [← mul_assoc, hTy]
    _ ≤ _ := this

/-- (helper) For `y ≤ 0`, `1 − exp y ≥ −y/(1 − y)`. -/
theorem eqChance_lower (y : ℝ) (hy : y ≤ 0) : -y / (1 - y) ≤ 1 - Real.exp y := by
  have h1 : 0 < 1 - y := by linarith
  have he : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hey : Real.exp y = 1 / Real.exp (-y) := by rw [Real.exp_neg, one_div, inv_inv]
  rw [hey, div_le_iff₀ h1]
  have hpos : 0 < Real.exp (-y) := Real.exp_pos _
  have : 1 / Real.exp (-y) ≤ 1 / (1 - y) := one_div_le_one_div_of_le h1 he
  have h2 : (1 - 1 / Real.exp (-y)) * (1 - y) ≥ (1 - 1 / (1 - y)) * (1 - y) :=
    mul_le_mul_of_nonneg_right (by linarith) h1.le
  have h3 : (1 - 1 / (1 - y)) * (1 - y) = -y := by field_simp; ring
  linarith

/-- **Section 8, part 4: the sum rises to `−ln(1 − ε)`.** As `T` grows, `T(1 − (1 − ε)^(1/T)) → −ln(1 − ε)`; with
`eqChanceSum_le`, `−ln(1 − ε)` is the least bound that holds for every `T`. -/
theorem eqChanceSum_tendsto (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1) :
    Tendsto (eqChanceSum ε) atTop (𝓝 (-Real.log (1 - ε))) := by
  set L := Real.log (1 - ε)
  have hL : L ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlow : Tendsto (fun T : ℕ => -L / (1 - L / T)) atTop (𝓝 (-L)) := by
    have h0 : Tendsto (fun T : ℕ => L / (T : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat L
    have h1 : Tendsto (fun T : ℕ => 1 - L / (T : ℝ)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun T : ℕ => -L / (1 - L / (T : ℝ))) atTop (𝓝 (-L / (1 - 0))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    unfold eqChanceSum
    rw [eqChance_exp ε hε T]
    have hy : L / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hL hT0.le
    have h := eqChance_lower (L / T) hy
    have h1 : 0 < 1 - L / T := by linarith
    calc -L / (1 - L / T) = (T : ℝ) * (-(L / T) / (1 - L / T)) := by field_simp
      _ ≤ (T : ℝ) * (1 - Real.exp (L / T)) := mul_le_mul_of_nonneg_left h hT0.le
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact eqChanceSum_le ε hε T hT

/-- **Section 8, a draw that reserves `j` of the `k` seats for the level below, the part bound.** If the `j` seats
of a part pass, given the past, each with chance at most `ρ` (Section 7's `ρ = q̄ + (1 − q̄)(1 − d)`), the part passes
with chance at most `ρ^j`. -/
theorem mixed_part_le (j : ℕ) (a : ℕ → ℝ) (ρ : ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ ρ) :
    ∏ i ∈ range j, a i ≤ ρ ^ j := by
  calc ∏ i ∈ range j, a i ≤ ∏ _i ∈ range j, ρ := Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => h1 i)
    _ = ρ ^ j := by simp

/-- **Section 8, the mixed panel's escape chance.** With blind rounds of chance `s ∈ [0, 1]` (whatever passes there,
with chance `b ≤ 1`), and outside them the two parts passing independently, the part of `j` seats with chance
`p₁ ≤ ρ₁^j` and the part of `k − j` with `p₂ ≤ ρ₂^(k − j)`, the escape chance is at most
`s + (1 − s)·ρ₁^j·ρ₂^(k − j)`. -/
theorem mixed_escape_le (s b p₁ p₂ ρ₁ ρ₂ : ℝ) (j k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : b ≤ 1)
    (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ ρ₁ ^ j) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ ρ₂ ^ (k - j)) :
    s * b + (1 - s) * (p₁ * p₂) ≤ s + (1 - s) * (ρ₁ ^ j * ρ₂ ^ (k - j)) := by
  have h1 : p₁ * p₂ ≤ ρ₁ ^ j * ρ₂ ^ (k - j) :=
    mul_le_mul hp₁' hp₂' hp₂ (le_trans hp₁ hp₁')
  have h2 : s * b ≤ s := by nlinarith
  have h3 : (1 - s) * (p₁ * p₂) ≤ (1 - s) * (ρ₁ ^ j * ρ₂ ^ (k - j)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- (helper) Summing a function of `t / T_q` over `T_q·m` rounds counts each qualification period `T_q` times. -/
theorem requal_sum_blocks (Tq m : ℕ) (hTq : 0 < Tq) (g : ℕ → ℝ) :
    ∑ t ∈ range (Tq * m), g (t / Tq) = Tq * ∑ j ∈ range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have : ∀ x ∈ range Tq, g ((Tq * m + x) / Tq) = g m := by
      intro x hx
      have hx' : x < Tq := Finset.mem_range.1 hx
      congr 1
      rw [add_comm, Nat.add_mul_div_left x m hTq, Nat.div_eq_of_lt hx', zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Section 12, the charge for a rise a qualification can find.** Let a qualification every `T_q` rounds find the
rise with chance at least `d_q > 0` given the past, so that in round `t` it is still unseen with chance
`u_t ≤ (1 − d_q)^⌊t/T_q⌋` (`Veil.BottleneckII.requalify_unseen`), and let the configuration harm in round `t`, while
the rise is unseen, with chance `h_t ≤ η·u_t`. Then it harms before a qualification finds the rise with chance at
most `η·T_q/d_q`, whatever the horizon. -/
theorem requal_harm_le (η d : ℝ) (Tq n : ℕ) (hTq : 0 < Tq) (hd0 : 0 < d) (hd1 : d ≤ 1) (hη : 0 ≤ η)
    (u h : ℕ → ℝ) (hu : ∀ t, u t ≤ (1 - d) ^ (t / Tq)) (hh : ∀ t, h t ≤ η * u t) :
    ∑ t ∈ range n, h t ≤ η * Tq / d := by
  have hr0 : 0 ≤ 1 - d := by linarith
  have hstep : ∑ t ∈ range n, h t ≤ η * ∑ t ∈ range n, (1 - d) ^ (t / Tq) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => le_trans (hh t) (mul_le_mul_of_nonneg_left (hu t) hη)
  have hn : n ≤ Tq * n := Nat.le_mul_of_pos_left n hTq
  have hext : ∑ t ∈ range n, (1 - d) ^ (t / Tq) ≤ ∑ t ∈ range (Tq * n), (1 - d) ^ (t / Tq) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun t _ _ => pow_nonneg hr0 _)
  have hblk := requal_sum_blocks Tq n hTq (fun j => (1 - d) ^ j)
  have hgeom : ∑ j ∈ range n, (1 - d) ^ j ≤ 1 / d := by
    have hg := geom_sum_mul (1 - d) n
    have hpow : 0 ≤ (1 - d) ^ n := pow_nonneg hr0 n
    rw [le_div_iff₀ hd0]
    nlinarith
  have hTq' : (0 : ℝ) ≤ Tq := Nat.cast_nonneg _
  calc ∑ t ∈ range n, h t ≤ η * ∑ t ∈ range n, (1 - d) ^ (t / Tq) := hstep
    _ ≤ η * (Tq * (1 / d)) := by
        apply mul_le_mul_of_nonneg_left _ hη
        calc _ ≤ ∑ t ∈ range (Tq * n), (1 - d) ^ (t / Tq) := hext
          _ = Tq * ∑ j ∈ range n, (1 - d) ^ j := hblk
          _ ≤ Tq * (1 / d) := mul_le_mul_of_nonneg_left hgeom hTq'
    _ = η * Tq / d := by ring

/-- **Section 12, the worked number:** at `η = 10⁻⁵`, `T_q = 50`, `d_q = 1/2`, the charge `η·T_q/d_q` is `0.001`. -/
theorem requal_worked : (1 / 100000 : ℝ) * 50 / (1 / 2) = 1 / 1000 := by
  norm_num

end Veil.Panels3
