/-
veil: release 57, panels beyond the certified share: a gap known as a mean, what pairs of seats certify, and a count of
refusals answered by a hold (Section S5.7, after Propositions 7.3, 7.2, and 7.20a). PROOFS, 23 December 2026.
The statements are those of statements/PanelMoments_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JointDraws
import Veil.LateGrading
import Veil.TopSum

/-!
# Veil.PanelMoments: a gap known as a mean, pairs of seats, and a count of refusals

1. **A gap known as a mean** (after Proposition 7.3). An honest seat may pass an attempt and catch the plant paired with
   it. `gap_union` and `mean_gap_le`: whatever the dependence between seats, the attempt passes the panel of Proposition
   7.3 with chance at most the bound of 7.3(a) plus `k b`, with `b` the chance that an honest seat, drawn uniformly,
   passes the attempt and catches the plant. `mean_gap_drawn` is sharper: `b` may count only the draws in which the
   drawn seat is honest. `mean_gap_chord`: with seats independent given the state, a drawn seat's mean gap `Δ` adds at
   most `Δ (1 − ρ ^ k) / (1 − ρ)` to `s + (1 − s) ρ ^ k`. `worked_gap`, `worked_gap_mean_served`: the figures.
2. **What pairs of seats certify** (after Proposition 7.2). From `π₁` and `π₂`, the chances that one drawn seat and two
   both pass a plant: `pairs_certify_at` (a bound linear in both, at any point of contact fixed beforehand),
   `pairs_certify` (`s* + (1 − s*) (q̄ + t*) ^ k`), `two_point_law` (the law on `t*` and `1 − q̄` that has the same `π₁`
   and `π₂`), `share_above_le` (the share of rounds with `X ≥ x`), and `worked_pairs`.
3. **A count of refusals answered by a hold** (after Proposition 7.20a). A token bucket for each party, on a probability
   space. `bucket_account` (on every path), `hold_number` and `hold_number_ever` (the expected number of severe harms),
   `hold_within` and `hold_ever` (the chance of one, within `T` rounds and ever), `hold_top` (with `Top_m`, as in the
   text), `hold_ledger` (within an allowance on every path).

The premises are those of the text, asked given the round's state or given the past. Three of `HoldRule` matter most. An
attempt that takes effect harms with chance at most `γ` times *what it carries*, and what takes effect in a round
carries at most the exposure allotted: with `γ w` for every request, however little it carries, the charge fails
(`Veil.PanelMomentsControls.needs_size`). A party once the adversary's stays so, or its tokens could be refilled by
rounds of honest work that the charge does not count (`Veil.PanelMomentsControls.needs_stay`). And the chance of a blind
round is asked given what the bottleneck knows, the round's allotments included: the adversary may foresee blind rounds,
but the allotments may not follow them (`Veil.PanelMomentsControls.needs_open_allotment`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace Veil.PanelMoments

/-! ### 1. A gap known as a mean -/

section Gap

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (definition) The gap of seat `i`: it is honest, passes the attempt, and catches the plant paired with it. -/
def gap {N' : ℕ} (Adv : Ω → Finset (Fin N')) (A Pl : Fin N' → Set Ω) (i : Fin N') : Set Ω :=
  {ω | i ∉ Adv ω} ∩ A i ∩ (Pl i)ᶜ

omit mΩ in
/-- (definition) In the state and with the verdicts of `ω`, the chance that an honest seat, drawn uniformly, passes the
attempt and catches the plant: the honest seats with a gap, over all honest seats (zero if no seat is honest). -/
noncomputable def honestGap {N' : ℕ} (Adv : Ω → Finset (Fin N')) (A Pl : Fin N' → Set Ω) (ω : Ω) : ℝ :=
  (∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω) / ((N' : ℝ) - #(Adv ω))

/-- (definition) `π_j` of Proposition 7.3: the chance that `j` distinct seats, drawn uniformly without replacement and
independently of the verdicts, all pass a plant (`Veil.JointDraws.drawn_average`). -/
noncomputable def drawnPass {N' : ℕ} (μ : Measure Ω) (Pl : Fin N' → Set Ω) (j : ℕ) : ℝ :=
  (∑ T ∈ (univ : Finset (Fin N')).powersetCard j, μ.real (⋂ i ∈ T, Pl i)) / (N'.choose j : ℝ)

/-- **A gap known as a mean, for any seats (after Proposition 7.3).** All of a set of seats pass the attempt with chance
at most the chance that all pass the plant, plus the sum over the seats of the chance of passing the attempt and
catching the plant, however the verdicts depend on each other. -/
theorem gap_union [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (A Pl : ι → Set Ω) :
    μ.real (⋂ i ∈ S, A i) ≤ μ.real (⋂ i ∈ S, Pl i) + ∑ i ∈ S, μ.real (A i ∩ (Pl i)ᶜ) := by
  have h1 : ⋂ i ∈ S, A i ⊆ (⋂ i ∈ S, Pl i) ∪ ⋃ i ∈ S, A i ∩ (Pl i)ᶜ := by
    intro ω hω
    by_cases h : ∀ i ∈ S, ω ∈ Pl i
    · exact Or.inl (Set.mem_iInter₂.2 h)
    · push Not at h
      obtain ⟨i, hi, h2⟩ := h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_iInter₂.1 hω i hi, h2⟩)
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add le_rfl (measureReal_biUnion_finset_le S _)

omit mΩ in
/-- (helper) Proposition 7.3(a) at one outcome: the share of panels whose honest seats all pass the plant. -/
theorem panels_at (N' A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N')) (hcard : ∀ ω, #(Adv ω) ≤ A₀)
    (Pl : Fin N' → Set Ω) (ω : Ω) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k,
        (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i).indicator (fun _ => (1 : ℝ)) ω) / (N'.choose k : ℝ) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) *
        ((∑ T ∈ (univ : Finset (Fin N')).powersetCard j, (⋂ i ∈ T, Pl i).indicator (fun _ => (1 : ℝ)) ω) /
          (N'.choose j : ℝ)) := by
  classical
  have h := Panels.draws_le (Ω := Unit) N' A₀ k (fun _ => 1)
    (fun _ σ => if σ = (fun i => decide (ω ∈ Pl i)) then 1 else 0) (fun _ => Adv ω) (fun _ => zero_le_one)
    (fun _ σ => by split_ifs <;> norm_num) (fun _ => hcard ω) hk
  have h1 : ∀ S : Finset (Fin N'), (∑ σ : Fin N' → Bool, (if σ = (fun i => decide (ω ∈ Pl i)) then (1 : ℝ) else 0) *
      (if ∀ i ∈ S, i ∉ Adv ω → σ i = true then 1 else 0)) =
      (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i).indicator (fun _ => (1 : ℝ)) ω := by
    intro S
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, decide_eq_true_eq]
    rw [Set.indicator_apply]
    congr 1
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, eq_iff_iff]
    exact forall₂_congr fun i _ => by tauto
  have h2 : ∀ T : Finset (Fin N'), Panels.plantPass (fun σ : Fin N' → Bool =>
      if σ = (fun i => decide (ω ∈ Pl i)) then (1 : ℝ) else 0) T =
      (⋂ i ∈ T, Pl i).indicator (fun _ => (1 : ℝ)) ω := by
    intro T
    unfold Panels.plantPass
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, decide_eq_true_eq]
    rw [Set.indicator_apply]
    congr 1
    simp only [Set.mem_iInter]
  unfold Panels.attemptPass Panels.plantMoment at h
  simpa only [univ_unique, sum_singleton, one_mul, h1, h2] using h

/-- (helper) Averages of indicators over the outcomes are chances. -/
theorem integral_average [IsProbabilityMeasure μ] {α : Type*} (s : Finset α) (E : α → Set Ω)
    (hE : ∀ a, MeasurableSet (E a)) (c : ℝ) :
    ∫ ω, (∑ a ∈ s, (E a).indicator (fun _ => (1 : ℝ)) ω) / c ∂μ = (∑ a ∈ s, μ.real (E a)) / c := by
  rw [integral_div, integral_finsetSum _ fun a _ => (integrable_const (1 : ℝ)).indicator (hE a)]
  congr 1
  exact sum_congr rfl fun a _ => by rw [integral_indicator (hE a), setIntegral_const, smul_eq_mul, mul_one]

/-- (helper) The bound of Proposition 7.3(a), from events: every honest seat of the panel passes the plant. -/
theorem honest_pass_plant [IsProbabilityMeasure μ] (N' A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (Pl : Fin N' → Set Ω) (hAdv : ∀ i, MeasurableSet {ω | i ∈ Adv ω})
    (hPl : ∀ i, MeasurableSet (Pl i)) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i)) / (N'.choose k : ℝ) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j := by
  have hE : ∀ S : Finset (Fin N'), MeasurableSet (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i) := fun S =>
    S.measurableSet_biInter fun i _ => (hAdv i).union (hPl i)
  have hT : ∀ T : Finset (Fin N'), MeasurableSet (⋂ i ∈ T, Pl i) := fun T => T.measurableSet_biInter fun i _ => hPl i
  have hint : ∀ (j : ℕ) (E : Finset (Fin N') → Set Ω), (∀ S, MeasurableSet (E S)) → Integrable (fun ω =>
      (∑ T ∈ (univ : Finset (Fin N')).powersetCard j, (E T).indicator (fun _ => (1 : ℝ)) ω) / (N'.choose j : ℝ)) μ :=
    fun j E h => (integrable_finsetSum _ fun T _ => (integrable_const (1 : ℝ)).indicator (h T)).div_const _
  rw [← integral_average _ _ hE]
  refine (integral_mono (hint k _ hE) (integrable_finsetSum _ fun j _ => (hint j _ hT).const_mul _)
    fun ω => panels_at N' A₀ k hk Adv hcard Pl ω).trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun j _ => (hint j _ hT).const_mul _]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul, integral_average _ _ hT, drawnPass]

/-- (helper) A drawn panel holds a given seat with chance `k / N'`: the average, over the panels, of a sum over seats.
-/
theorem sum_over_panels {N' k : ℕ} (hk : k ≤ N') (x : Fin N' → ℝ) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k, ∑ i ∈ S, x i) / (N'.choose k : ℝ) = k * ((∑ i, x i) / N') := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hN : 0 < N' := by omega
  have h1 : ∑ S ∈ (univ : Finset (Fin N')).powersetCard k, ∑ i ∈ S, x i =
      ∑ i, ((N' - 1).choose (k - 1) : ℝ) * x i := by
    have h2 : ∀ S : Finset (Fin N'), ∑ i ∈ S, x i = ∑ i, if i ∈ S then x i else 0 := fun S => by
      rw [sum_ite_mem, univ_inter]
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h3 := card_filter_powersetCard_subset {i} (univ : Finset (Fin N')) k
    simp only [singleton_subset_iff, card_singleton, card_univ, Fintype.card_fin, mem_univ] at h3
    rw [h3 trivial hk0]
  rw [h1, ← mul_sum]
  have h4 := Nat.add_one_mul_choose_eq (N' - 1) (k - 1)
  rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hk0] at h4
  have h5 : (N' : ℝ) * ((N' - 1).choose (k - 1) : ℝ) = (N'.choose k : ℝ) * k := by exact_mod_cast h4
  have h6 : (N'.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h7 : (N' : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_eq_iff h6]
  field_simp
  linear_combination (∑ i, x i) * h5

/-- **A gap known as a mean, on a drawn seat (after Proposition 7.3).** As `mean_gap_le`, with less added: `k` times the
chance that one seat drawn uniformly from the pool is honest, passes the attempt, and catches the plant. -/
theorem mean_gap_drawn {Ω : Type*} {𝒲 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h𝒲 : 𝒲 ≤ mΩ) {N' : ℕ} (A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (A Pl : Fin N' → Set Ω)
    (hAdv : ∀ i, MeasurableSet[𝒲] {ω | i ∈ Adv ω}) (hA : ∀ i, MeasurableSet[𝒲] (A i))
    (hPl : ∀ i, MeasurableSet[𝒲] (Pl i)) (D : Ω → Finset (Fin N')) (hD : ∀ S, MeasurableSet {ω | D ω = S})
    (hunif : ∀ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real {ω | D ω = S} = 1 / (N'.choose k : ℝ))
    (hind : ∀ S E, MeasurableSet[𝒲] E → IndepSet {ω | D ω = S} E μ) :
    μ.real {ω | ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ A i} ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j +
        k * ((∑ i, μ.real (gap Adv A Pl i)) / N') := by
  have hG𝒲 : ∀ i, MeasurableSet[𝒲] (gap Adv A Pl i) := fun i =>
    ((hAdv i).compl.inter (hA i)).inter (hPl i).compl
  have hG : ∀ i, MeasurableSet (gap Adv A Pl i) := fun i => h𝒲 _ (hG𝒲 i)
  -- every honest seat passes the plant, or one has the gap
  have hE₁ : ∀ S : Finset (Fin N'), MeasurableSet[𝒲] (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i) := fun S =>
    S.measurableSet_biInter fun i _ => (hAdv i).union (hPl i)
  have hE₂ : ∀ S : Finset (Fin N'), MeasurableSet[𝒲] (⋃ i ∈ S, gap Adv A Pl i) := fun S =>
    S.measurableSet_biUnion fun i _ => hG𝒲 i
  have hk' : k ≤ Fintype.card (Fin N') := by rwa [Fintype.card_fin]
  have h1 := JointDraws.drawn_average (μ := μ) k hk' D hD (fun S => ⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i)
    (fun S => h𝒲 _ (hE₁ S)) (by simpa using hunif) fun S => hind S _ (hE₁ S)
  have h2 := JointDraws.drawn_average (μ := μ) k hk' D hD (fun S => ⋃ i ∈ S, gap Adv A Pl i)
    (fun S => h𝒲 _ (hE₂ S)) (by simpa using hunif) fun S => hind S _ (hE₂ S)
  rw [Fintype.card_fin] at h1 h2
  have h3 : {ω | ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ A i} ⊆
      {ω | ω ∈ ⋂ i ∈ D ω, {ω | i ∈ Adv ω} ∪ Pl i} ∪ {ω | ω ∈ ⋃ i ∈ D ω, gap Adv A Pl i} := by
    intro ω hω
    by_cases h4 : ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ Pl i
    · left
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      exact fun i hi => or_iff_not_imp_left.2 fun h5 => h4 i hi h5
    · right
      push Not at h4
      obtain ⟨i, hi, h5, h6⟩ := h4
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨i, hi, ⟨h5, hω i hi h5⟩, h6⟩
  refine (measureReal_mono h3).trans ((measureReal_union_le _ _).trans ?_)
  rw [h1, h2]
  refine add_le_add (honest_pass_plant N' A₀ k hk Adv hcard Pl (fun i => h𝒲 _ (hAdv i)) fun i => h𝒲 _ (hPl i)) ?_
  rw [← sum_over_panels hk]
  refine div_le_div_of_nonneg_right (sum_le_sum fun S _ => ?_) (Nat.cast_nonneg _)
  exact measureReal_biUnion_finset_le S _

/-- **A gap known as a mean (after Proposition 7.3).** The panel `D` is `k` of `N'` seats, drawn uniformly without
replacement and independently of all that `𝒲` holds: which seats are the adversary's, `Adv`, at most `A₀` in every
state, and every seat's verdict on the attempt, `A i`, and on the plant paired with it, `Pl i`. Adversarial seats pass
every attempt and treat plants as they like. Nothing is asked of the honest seats, nor of how the verdicts depend on
each other. Let `b` be the chance that an honest seat, drawn uniformly, passes the attempt and catches the plant. Then
the whole panel passes the attempt with chance at most `Σ_j C(k, j) q̄_k ^ (k − j) π_j`, the bound of Proposition
7.3(a), plus `k b`. -/
theorem mean_gap_le {Ω : Type*} {𝒲 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h𝒲 : 𝒲 ≤ mΩ) {N' : ℕ} (A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (A Pl : Fin N' → Set Ω)
    (hAdv : ∀ i, MeasurableSet[𝒲] {ω | i ∈ Adv ω}) (hA : ∀ i, MeasurableSet[𝒲] (A i))
    (hPl : ∀ i, MeasurableSet[𝒲] (Pl i)) (D : Ω → Finset (Fin N')) (hD : ∀ S, MeasurableSet {ω | D ω = S})
    (hunif : ∀ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real {ω | D ω = S} = 1 / (N'.choose k : ℝ))
    (hind : ∀ S E, MeasurableSet[𝒲] E → IndepSet {ω | D ω = S} E μ) :
    μ.real {ω | ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ A i} ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j +
        k * ∫ ω, honestGap Adv A Pl ω ∂μ := by
  classical
  refine (mean_gap_drawn h𝒲 A₀ k hk Adv hcard A Pl hAdv hA hPl D hD hunif hind).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  have hG : ∀ i, MeasurableSet (gap Adv A Pl i) := fun i =>
    h𝒲 _ (((hAdv i).compl.inter (hA i)).inter (hPl i).compl)
  have h0 : ∀ ω, 0 ≤ ∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω := fun ω =>
    sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  -- at most the honest seats have a gap
  have hle : ∀ ω, ∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω ≤ (N' : ℝ) - #(Adv ω) := fun ω => by
    have h1 : ∀ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω ≤ if i ∈ (Adv ω)ᶜ then 1 else 0 := fun i => by
      by_cases h2 : ω ∈ gap Adv A Pl i
      · rw [Set.indicator_of_mem h2, ite_eq_left (mem_compl.2 h2.1.1)]
      · rw [Set.indicator_of_notMem h2]; split_ifs <;> norm_num
    refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [sum_boole, filter_mem_eq_inter, univ_inter, card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ (Adv ω))]
  have h1 : ∀ ω, 0 ≤ (N' : ℝ) - #(Adv ω) := fun ω => (h0 ω).trans (hle ω)
  have hunit : ∀ ω, 0 ≤ honestGap Adv A Pl ω ∧ honestGap Adv A Pl ω ≤ 1 := fun ω =>
    ⟨div_nonneg (h0 ω) (h1 ω), div_le_one_of_le₀ (hle ω) (h1 ω)⟩
  have hnum : Measurable fun ω => ∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hG i)
  have hcount : Measurable fun ω => ∑ i, {ω | i ∈ Adv ω}.indicator (fun _ => (1 : ℝ)) ω :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (h𝒲 _ (hAdv i))
  have hden : Measurable fun ω => (N' : ℝ) - #(Adv ω) := by
    have h2 : ∀ ω, (N' : ℝ) - #(Adv ω) = N' - ∑ i, {ω | i ∈ Adv ω}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    simp only [h2]
    exact measurable_const.sub hcount
  have hmeas : Measurable (honestGap Adv A Pl) := hnum.div hden
  have hint : Integrable (honestGap Adv A Pl) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hunit ω).1]
    exact (hunit ω).2
  rw [← integral_average _ _ hG]
  refine integral_mono ((integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hG i)).div_const _)
    hint fun ω => ?_
  rcases (h1 ω).eq_or_lt with h2 | h2
  · have h3 : ∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω = 0 := le_antisymm (by rw [h2]; exact hle ω) (h0 ω)
    simp only [h3, zero_div]
    exact (hunit ω).1
  · exact div_le_div_of_nonneg_left (h0 ω) h2 (by linarith [Nat.cast_nonneg (α := ℝ) #(Adv ω)])

/-- (helper) The power lies below its chord up to one. -/
theorem pow_le_chord (k : ℕ) (ρ u : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) (hu1 : ρ + u ≤ 1) :
    (ρ + u) ^ k ≤ ρ ^ k + u * ((1 - ρ ^ k) / (1 - ρ)) := by
  have h0 : 0 < 1 - ρ := by linarith
  have h1 : ((1 - u / (1 - ρ)) * ρ + u / (1 - ρ) * 1) ^ k ≤
      (1 - u / (1 - ρ)) * ρ ^ k + u / (1 - ρ) * (1 : ℝ) ^ k :=
    (convexOn_pow (𝕜 := ℝ) k).2 (Set.mem_Ici.2 hρ) (Set.mem_Ici.2 zero_le_one)
      (by rw [sub_nonneg, div_le_one h0]; linarith) (by positivity) (by ring)
  simp only [one_pow, mul_one] at h1
  have h2 : (1 - u / (1 - ρ)) * ρ + u / (1 - ρ) = ρ + u := by field_simp; ring
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- **A drawn seat's mean gap, with seats independent given the state (after Proposition 7.3).** `m` is the round's
state; in a blind round, `B`, of chance at most `s`, every attempt may pass. Outside blind rounds a drawn seat passes
the attempt with chance at most `ρ + U` given the state, where `ρ` is the bound that plants certify and `U ≥ 0`, with
`ρ + U ≤ 1`, the state's gap, whose mean is at most `Δ`. Then all `k` pass with chance at most
`s + (1 − s) ρ ^ k + Δ (1 − ρ ^ k) / (1 − ρ)`. A gap that is all or nothing attains it
(`Veil.PanelMomentsControls.chord_attained`). -/
theorem mean_gap_chord {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ι : Type*} [Fintype ι]
    (B : Set Ω) (hB : MeasurableSet B) (s : ℝ) (hs : μ.real B ≤ s) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hind : JointDraws.IndepGiven m A μ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (U : Ω → ℝ) (hU : Integrable U μ)
    (hU0 : ∀ ω, 0 ≤ U ω) (hU1 : ∀ ω, ρ + U ω ≤ 1)
    (hseat : ∀ i, ∀ᵐ ω ∂μ, ω ∉ B → (μ⟦A i|m⟧) ω ≤ ρ + U ω) (Δ : ℝ) (hΔ : ∫ ω, U ω ∂μ ≤ Δ) :
    μ.real (⋂ i, A i) ≤ s + (1 - s) * ρ ^ Fintype.card ι +
      Δ * ((1 - ρ ^ Fintype.card ι) / (1 - ρ)) := by
  set k := Fintype.card ι
  have hk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ hρ1.le
  have hc : 0 ≤ (1 - ρ ^ k) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  have i2 : Integrable (fun ω => (1 - ρ ^ k) * B.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul _
  have i12 : Integrable (fun ω => ρ ^ k + (1 - ρ ^ k) * B.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const (ρ ^ k)).add i2
  have i3 : Integrable (fun ω => U ω * ((1 - ρ ^ k) / (1 - ρ))) μ := hU.mul_const _
  have hint : Integrable (fun ω => ρ ^ k + (1 - ρ ^ k) * B.indicator (fun _ => (1 : ℝ)) ω +
      U ω * ((1 - ρ ^ k) / (1 - ρ))) μ := i12.add i3
  have h1 : μ.real (⋂ i, A i) ≤ ∫ ω, ρ ^ k + (1 - ρ ^ k) * B.indicator (fun _ => (1 : ℝ)) ω +
      U ω * ((1 - ρ ^ k) / (1 - ρ)) ∂μ := by
    have h2 : ⋂ i, A i = ⋂ i ∈ (univ : Finset ι), A i := by simp
    rw [h2, ← JointDraws.integral_cond hm _ (univ.measurableSet_biInter fun i _ => hA i)]
    refine integral_mono_ae integrable_condExp hint ?_
    filter_upwards [hind univ, (eventually_all_finset (univ : Finset ι)).2 fun i _ => hseat i,
      (eventually_all_finset (univ : Finset ι)).2 fun i _ => JointDraws.cond_unit (μ := μ) hm (A i) (hA i)]
      with ω h3 h4 h5
    rw [h3]
    have h6 : 0 ≤ U ω * ((1 - ρ ^ k) / (1 - ρ)) := mul_nonneg (hU0 ω) hc
    by_cases h7 : ω ∈ B
    · rw [Set.indicator_of_mem h7]
      have h8 := Finset.prod_le_one₀ (s := (univ : Finset ι)) (f := fun i => (μ⟦A i|m⟧) ω) (fun i hi => (h5 i hi).1)
        fun i hi => (h5 i hi).2
      linarith
    · rw [Set.indicator_of_notMem h7, mul_zero, add_zero]
      calc ∏ i, (μ⟦A i|m⟧) ω ≤ ∏ _i : ι, (ρ + U ω) :=
            Finset.prod_le_prod₀ (fun i hi => (h5 i hi).1) fun i hi => h4 i hi h7
        _ = (ρ + U ω) ^ k := by rw [prod_const, card_univ]
        _ ≤ _ := pow_le_chord k ρ (U ω) hρ hρ1 (hU0 ω) (hU1 ω)
  have h2 := integral_add i12 i3
  have h3 := integral_add (integrable_const (μ := μ) (ρ ^ k)) i2
  rw [integral_const, integral_const_mul, integral_indicator hB, setIntegral_const, probReal_univ, one_smul,
    smul_eq_mul, mul_one] at h3
  rw [integral_mul_const] at h2
  rw [h2, h3] at h1
  have h9 := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 - ρ ^ k)
  have h10 := mul_le_mul_of_nonneg_right hΔ hc
  linarith

/-- **The worked example with a mean gap (after Proposition 7.3).** With `s = 1/100`, `ρ = 0.154`, and an honest gap of
`1/10`, a drawn seat's gap is `0.94/10`: the bound is `0.142` at two seats, `0.124` at three, and above `0.121` at every
number. Whatever the number of seats, a mean gap of a drawn seat above `0.00423` takes it above the target `0.015`. -/
theorem worked_gap : |(1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 +
      94 / 1000 * ((1 - (77 / 500) ^ 2) / (1 - 77 / 500)) : ℝ) - 0.142| < 0.0005 ∧
    |(1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3 + 94 / 1000 * ((1 - (77 / 500) ^ 3) / (1 - 77 / 500)) : ℝ) - 0.124| <
      0.0005 ∧
    (∀ k : ℕ, (0.121 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k +
      94 / 1000 * ((1 - (77 / 500) ^ k) / (1 - 77 / 500))) ∧
    ∀ (k : ℕ) (Δ : ℝ), (0.00423 : ℝ) ≤ Δ → (0.015 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k +
      Δ * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) := by
  refine ⟨by rw [abs_lt]; constructor <;> norm_num, by rw [abs_lt]; constructor <;> norm_num, fun k => ?_,
    fun k Δ hΔ => ?_⟩
  · have h1 : (0 : ℝ) ≤ (77 / 500) ^ k := by positivity
    have h2 : (94 / 1000 : ℝ) * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) = 94 / 846 * (1 - (77 / 500) ^ k) := by ring
    rw [h2]
    linarith
  · have h1 : (0 : ℝ) < (77 / 500) ^ k := by positivity
    have h3 : (77 / 500 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : Δ * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) = Δ * (500 / 423) * (1 - (77 / 500) ^ k) := by ring
    rw [h2]
    have h4 : (0.00423 * (500 / 423) : ℝ) * (1 - (77 / 500) ^ k) ≤ Δ * (500 / 423) * (1 - (77 / 500) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [show (0.00423 * (500 / 423) : ℝ) = 0.005 by norm_num] at h4
    linarith

/-- (definition) The share of requests served at `k` seats when an honest seat's gap `d` is known as a mean only, in the
model of Section S10, measurement 4: the target `0.015` over the bound of `mean_gap_chord`, capped at one, times the
honest requests that `k` seats pass, each refusing one in a hundred. A drawn seat's gap is `0.94 d`. -/
noncomputable def meanGapServed (d : ℝ) (k : ℕ) : ℝ :=
  min 1 (0.015 / (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k + 94 / 100 * d * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)))) *
    (99 / 100) ^ k

/-- (helper) A bound on the share served from a lower bound `L` on the escape chance and one on the seats. -/
theorem served_tail (d L u : ℝ) (k : ℕ) (hk : 6 ≤ k) (hd1 : d ≤ 1 / 10) (hL : 0 < L)
    (h : L ≤ 1 / 100 + 94 / 100 * d / (1 - 77 / 500)) (hu : 0.015 / L * (99 / 100) ^ 6 ≤ u) :
    meanGapServed d k ≤ u := by
  have h1 : (0 : ℝ) ≤ (77 / 500) ^ k := by positivity
  have h2 : L ≤ 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k + 94 / 100 * d * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) := by
    have h3 : (1 : ℝ) / 100 + (1 - 1 / 100) * (77 / 500) ^ k + 94 / 100 * d * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) =
      1 / 100 + 94 / 100 * d / (1 - 77 / 500) + (99 / 100 - 94 / 100 * d / (1 - 77 / 500)) * (77 / 500) ^ k := by ring
    rw [h3]
    have h4 : (0 : ℝ) ≤ 99 / 100 - 94 / 100 * d / (1 - 77 / 500) := by
      have h5 : 94 / 100 * d / (1 - 77 / 500) = d * (470 / 423) := by ring
      rw [h5]; linarith
    linarith [mul_nonneg h4 h1]
  refine le_trans ?_ hu
  unfold meanGapServed
  have h3 : (99 / 100 : ℝ) ^ k ≤ (99 / 100) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  exact mul_le_mul ((min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) hL h2)) h3 (by positivity)
    (by positivity)

/-- **The worked example's served shares with a mean gap (Section S10, measurement 4).** At the best number of seats a
mean gap of `0.03` leaves a served share of `0.3286`, at five seats, and one of `0.1` leaves `0.1185`, at four. -/
theorem worked_gap_mean_served : (∀ k, 1 ≤ k → meanGapServed (3 / 100) k < 0.32857) ∧
    0.32856 < meanGapServed (3 / 100) 5 ∧ (∀ k, 1 ≤ k → meanGapServed (1 / 10) k < 0.11849) ∧
    0.11848 < meanGapServed (1 / 10) 4 := by
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_, ?_⟩
  · rcases le_or_gt 6 k with h | h
    · exact (served_tail _ (0.0433 : ℝ) (0.3265 : ℝ) k h (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).trans_lt (by norm_num)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      interval_cases k <;> norm_num
  · unfold meanGapServed
    rw [min_eq_right (by norm_num)]
    norm_num
  · rcases le_or_gt 6 k with h | h
    · exact (served_tail _ (0.1211 : ℝ) (0.117 : ℝ) k h (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).trans_lt (by norm_num)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      interval_cases k <;> norm_num
  · unfold meanGapServed
    rw [min_eq_right (by norm_num)]
    norm_num

end Gap

/-! ### 2. What pairs of seats certify -/

/-- (definition) The curvature term of a power at a point of contact `τ`: `y ^ k` is its tangent at `τ` plus `(y − τ) ^
2` times this number (`pow_eq_touch`). -/
def curv (τ y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => y * curv τ y k + k * τ ^ (k - 1)

/-- (definition) The quadratic that touches `y ^ k` at `τ` and is one at `y = 1`. -/
def touch (k : ℕ) (τ y : ℝ) : ℝ := τ ^ k + k * τ ^ (k - 1) * (y - τ) + curv τ 1 k * (y - τ) ^ 2

/-- (helper) A power is its tangent plus a square times the curvature term. -/
theorem pow_eq_touch (k : ℕ) (τ y : ℝ) : y ^ k = τ ^ k + k * τ ^ (k - 1) * (y - τ) + curv τ y k * (y - τ) ^ 2 := by
  induction k with
  | zero => simp [curv]
  | succ k ih =>
    rw [pow_succ, ih, curv]
    rcases k with _ | k
    · simp [curv]
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- (helper) The curvature term is at least zero and grows with `y`. -/
theorem curv_mono (k : ℕ) (τ y y' : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) (h : y ≤ y') :
    0 ≤ curv τ y k ∧ curv τ y k ≤ curv τ y' k := by
  induction k with
  | zero => simp [curv]
  | succ k ih =>
    have h1 : 0 ≤ (k : ℝ) * τ ^ (k - 1) := by positivity
    simp only [curv]
    exact ⟨add_nonneg (mul_nonneg hy ih.1) h1,
      add_le_add (mul_le_mul h ih.2 ih.1 (hy.trans h)) le_rfl⟩

/-- (helper) The quadratic is one at one. -/
theorem touch_one (k : ℕ) (τ : ℝ) : touch k τ 1 = 1 := by
  rw [touch, ← pow_eq_touch, one_pow]

/-- **The quadratic lies above the capped power (after Proposition 7.2).** For a point of contact `τ` in `[0, 1]` and
any `y ≥ 0`, `min 1 y ^ k` is at most the quadratic that touches `y ^ k` at `τ` and is one at `1`. -/
theorem capped_le_touch (k : ℕ) (τ y : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hy : 0 ≤ y) : min 1 y ^ k ≤ touch k τ y := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, pow_eq_touch k τ y, touch]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (curv_mono k τ y 1 hτ hy h).2 (sq_nonneg _))
  · rw [min_eq_left h, one_pow, ← touch_one k τ, touch, touch]
    have h1 : 0 ≤ (k : ℝ) * τ ^ (k - 1) := by positivity
    have h2 := (curv_mono k τ 1 1 hτ zero_le_one le_rfl).1
    have h3 : (1 - τ) ^ 2 ≤ (y - τ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 - τ ≤ y - τ) h1
    have h5 := mul_le_mul_of_nonneg_left h3 h2
    linarith

/-- (definition) `V = π₂ − π₁ ^ 2`, the variance of the state's chance that a drawn seat passes a plant. -/
def spread (π₁ π₂ : ℝ) : ℝ := π₂ - π₁ ^ 2

/-- (definition) `s* = V / (V + (c − π₁) ^ 2)` with `c = 1 − q̄`: the share of rounds, blind ones, of the worst law. -/
noncomputable def shareStar (qbar π₁ π₂ : ℝ) : ℝ := spread π₁ π₂ / (spread π₁ π₂ + (1 - qbar - π₁) ^ 2)

/-- (definition) `t* = π₁ − V / (c − π₁)`: the chance on a plant in the other rounds of the worst law. -/
noncomputable def lineStar (qbar π₁ π₂ : ℝ) : ℝ := π₁ - spread π₁ π₂ / (1 - qbar - π₁)

/-- **The worst law (after Proposition 7.2).** The law on `t*` and `c = 1 − q̄` with weight `s*` on `c` is a law, with
`t* ≤ π₁ < c`, and has the given moments `π₁` and `π₂`. -/
theorem two_point_law (qbar π₁ π₂ : ℝ) (hV : 0 ≤ spread π₁ π₂) (hc : π₁ < 1 - qbar) :
    0 ≤ shareStar qbar π₁ π₂ ∧ shareStar qbar π₁ π₂ < 1 ∧ lineStar qbar π₁ π₂ ≤ π₁ ∧
      shareStar qbar π₁ π₂ * (1 - qbar) + (1 - shareStar qbar π₁ π₂) * lineStar qbar π₁ π₂ = π₁ ∧
      shareStar qbar π₁ π₂ * (1 - qbar) ^ 2 + (1 - shareStar qbar π₁ π₂) * lineStar qbar π₁ π₂ ^ 2 = π₂ := by
  have hd : 0 < 1 - qbar - π₁ := by linarith
  have hd2 : 0 < spread π₁ π₂ + (1 - qbar - π₁) ^ 2 := by positivity
  have h2 : π₂ = spread π₁ π₂ + π₁ ^ 2 := by unfold spread; ring
  refine ⟨div_nonneg hV hd2.le, (div_lt_one hd2).2 (by linarith [pow_pos hd 2]),
    sub_le_self _ (div_nonneg hV hd.le), ?_, ?_⟩
  · unfold shareStar lineStar
    field_simp
    ring
  · conv_rhs => rw [h2]
    unfold shareStar lineStar
    field_simp
    ring

section Pairs

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- (helper) The moments of the state's chance `X` that a drawn seat passes a plant are the chances that one drawn seat,
and two, pass a plant. -/
theorem pair_moments [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Pl : ι → Set Ω) (hPl : ∀ i, MeasurableSet (Pl i))
    (hindPl : JointDraws.IndepGiven m Pl μ) (i j : ι) (hij : i ≠ j) (halike : μ⟦Pl j|m⟧ =ᵐ[μ] μ⟦Pl i|m⟧) :
    Integrable (fun ω => (μ⟦Pl i|m⟧) ω ^ 2) μ ∧ ∫ ω, (μ⟦Pl i|m⟧) ω ∂μ = μ.real (Pl i) ∧
      ∫ ω, (μ⟦Pl i|m⟧) ω ^ 2 ∂μ = μ.real (Pl i ∩ Pl j) := by
  classical
  have hsm : AEStronglyMeasurable (μ⟦Pl i|m⟧) μ := integrable_condExp.aestronglyMeasurable
  refine ⟨?_, JointDraws.integral_cond hm _ (hPl i), ?_⟩
  · refine Integrable.of_bound (hsm.pow 2) 1 ?_
    filter_upwards [JointDraws.cond_unit (μ := μ) hm (Pl i) (hPl i)] with ω h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h1.1 h1.2
  · rw [← JointDraws.integral_cond hm _ ((hPl i).inter (hPl j))]
    refine integral_congr_ae ?_
    have h1 := hindPl {i, j}
    rw [set_biInter_insert, set_biInter_singleton] at h1
    filter_upwards [h1, halike] with ω h2 h3
    rw [h2, prod_pair hij, h3]; ring

/-- (helper) The chance that a drawn panel passes the attempt is at most the mean of the capped power. -/
theorem capped_mean [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω) (X : Ω → ℝ)
    (hX : ∀ i, μ⟦Pl i|m⟧ =ᵐ[μ] X) (f : Ω → ℝ) (hf : Integrable f μ)
    (h : ∀ᵐ ω ∂μ, min 1 (qbar + X ω) ^ Fintype.card ι ≤ f ω) : μ.real (⋂ i, A i) ≤ ∫ ω, f ω ∂μ := by
  have h2 : ⋂ i, A i = ⋂ i ∈ (univ : Finset ι), A i := by simp
  rw [h2, ← JointDraws.integral_cond hm _ (univ.measurableSet_biInter fun i _ => hA i)]
  refine integral_mono_ae integrable_condExp hf ?_
  have h1 : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω := fun i =>
    JointDraws.seat_le (V i) (A i) (Pl i) (hV i) (hA i) (hPl i) qbar (hq i) (halike i)
  filter_upwards [hindA univ, (eventually_all_finset (univ : Finset ι)).2 fun i _ => h1 i,
    (eventually_all_finset (univ : Finset ι)).2 fun i _ => JointDraws.cond_unit (μ := μ) hm (A i) (hA i),
    (eventually_all_finset (univ : Finset ι)).2 fun i _ => hX i, h] with ω h3 h4 h5 h6 h7
  rw [h3]
  refine le_trans ?_ h7
  calc ∏ i, (μ⟦A i|m⟧) ω ≤ ∏ _i : ι, min 1 (qbar + X ω) :=
        Finset.prod_le_prod₀ (fun i hi => (h5 i hi).1) fun i hi =>
          le_min (h5 i hi).2 (by rw [← h6 i hi]; exact h4 i hi)
    _ = _ := by rw [prod_const, card_univ]

/-- **What pairs of seats certify, at a point fixed beforehand (after Proposition 7.2).** Premises as in Proposition
7.2, given the round's state `m`: the authorizers are drawn, and give their verdicts on the attempt and on the plant,
independently; each is the adversary's with chance at most `q̄`; an honest one passes the attempt and the plant alike;
and all are drawn the same way, so that each passes a plant with one chance `X`, a quantity of the state. Let `π₁` and
`π₂` be the chances that one drawn seat, and two, pass a plant. For every `τ` in `[0, 1]`, all `k` pass the attempt with
chance at most `τ ^ k + k τ ^ (k − 1) (q̄ + π₁ − τ) + a (π₂ + 2 (q̄ − τ) π₁ + (q̄ − τ) ^ 2)`, the mean of the quadratic
that touches the power at `τ` and is one at one (`a = curv τ 1 k`). It is linear in `π₁` and `π₂`, so with `τ` fixed
before the plants run it is certified as they are. -/
theorem pairs_certify_at [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (hindPl : JointDraws.IndepGiven m Pl μ) (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω)
    (hdrawn : ∀ i j, μ⟦Pl i|m⟧ =ᵐ[μ] μ⟦Pl j|m⟧) (i j : ι) (hij : i ≠ j) (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    μ.real (⋂ i, A i) ≤ τ ^ Fintype.card ι +
      Fintype.card ι * τ ^ (Fintype.card ι - 1) * (qbar + μ.real (Pl i) - τ) +
      curv τ 1 (Fintype.card ι) *
        (μ.real (Pl i ∩ Pl j) + 2 * (qbar - τ) * μ.real (Pl i) + (qbar - τ) ^ 2) := by
  set k := Fintype.card ι
  obtain ⟨h1, h2, h3⟩ := pair_moments hm Pl hPl hindPl i j hij (hdrawn j i)
  have i1 : Integrable (μ⟦Pl i|m⟧) μ := integrable_condExp
  have h4 : (fun ω => touch k τ (qbar + (μ⟦Pl i|m⟧) ω)) = fun ω =>
      (τ ^ k + k * τ ^ (k - 1) * (qbar - τ) + curv τ 1 k * (qbar - τ) ^ 2) +
        (k * τ ^ (k - 1) + curv τ 1 k * (2 * (qbar - τ))) * (μ⟦Pl i|m⟧) ω +
        curv τ 1 k * (μ⟦Pl i|m⟧) ω ^ 2 := by
    ext ω; unfold touch; ring
  have i2 : Integrable (fun ω => (k * τ ^ (k - 1) + curv τ 1 k * (2 * (qbar - τ))) * (μ⟦Pl i|m⟧) ω) μ :=
    JointDraws.cond_scaled _ _
  have i3 : Integrable (fun ω => curv τ 1 k * (μ⟦Pl i|m⟧) ω ^ 2) μ := h1.const_mul _
  have i4 : Integrable (fun ω => (τ ^ k + k * τ ^ (k - 1) * (qbar - τ) + curv τ 1 k * (qbar - τ) ^ 2) +
        (k * τ ^ (k - 1) + curv τ 1 k * (2 * (qbar - τ))) * (μ⟦Pl i|m⟧) ω) μ := (integrable_const _).add i2
  have h5 := capped_mean hm V A Pl hV hA hPl hindA qbar hq halike _ (fun j => hdrawn j i)
    (fun ω => touch k τ (qbar + (μ⟦Pl i|m⟧) ω)) (by rw [h4]; exact i4.add i3) (by
      filter_upwards [JointDraws.cond_unit (μ := μ) hm (Pl i) (hPl i), hq i,
        BlindRace.cond_nonneg (m := m) (μ := μ) (V i)] with ω h6 h7 h8
      exact capped_le_touch k τ _ hτ hτ1 (by linarith [h6.1]))
  have h6 := integral_add i4 i3
  have h7 := integral_add (integrable_const (μ := μ)
    (τ ^ k + k * τ ^ (k - 1) * (qbar - τ) + curv τ 1 k * (qbar - τ) ^ 2)) i2
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, h2] at h7
  rw [integral_const_mul, h3] at h6
  rw [h4, h6, h7] at h5
  refine h5.trans (le_of_eq ?_)
  ring

/-- **What pairs of seats certify (after Proposition 7.2).** Premises as in `pairs_certify_at`. With `π₁` and `π₂` the
chances that one drawn seat, and two, pass a plant, `V = π₂ − π₁ ^ 2`, `c = 1 − q̄ > π₁`, `s* = V / (V + (c − π₁) ^ 2)`,
and `t* = π₁ − V / (c − π₁)`: if `q̄ + t* ≥ 0`, as when `t* ≥ 0`, all `k` pass a deliberate attempt with chance at most
`s* + (1 − s*) (q̄ + t*) ^ k`. So the form of Proposition 7.1 holds with a share and a line that nobody has to state.
The law of `two_point_law` attains it (`Veil.PanelMomentsControls.pairs_attained`). That `V > 0` is not needed. -/
theorem pairs_certify [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (hindPl : JointDraws.IndepGiven m Pl μ) (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω)
    (hdrawn : ∀ i j, μ⟦Pl i|m⟧ =ᵐ[μ] μ⟦Pl j|m⟧) (i j : ι) (hij : i ≠ j) (hc : μ.real (Pl i) < 1 - qbar)
    (ht : 0 ≤ qbar + lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) :
    μ.real (⋂ i, A i) ≤ shareStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) +
      (1 - shareStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) *
        (qbar + lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) ^ Fintype.card ι := by
  obtain ⟨g1, g2, g3⟩ := pair_moments hm Pl hPl hindPl i j hij (hdrawn j i)
  have hV0 : 0 ≤ spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) := by
    have i2 : Integrable (fun ω => 2 * μ.real (Pl i) * (μ⟦Pl i|m⟧) ω) μ := JointDraws.cond_scaled _ _
    have i3 : Integrable (fun ω => (μ⟦Pl i|m⟧) ω ^ 2 - 2 * μ.real (Pl i) * (μ⟦Pl i|m⟧) ω) μ := g1.sub i2
    have h1 : 0 ≤ ∫ ω, (μ⟦Pl i|m⟧) ω ^ 2 - 2 * μ.real (Pl i) * (μ⟦Pl i|m⟧) ω + μ.real (Pl i) ^ 2 ∂μ := by
      refine integral_nonneg fun ω => ?_
      have h2 : (μ⟦Pl i|m⟧) ω ^ 2 - 2 * μ.real (Pl i) * (μ⟦Pl i|m⟧) ω + μ.real (Pl i) ^ 2 =
        ((μ⟦Pl i|m⟧) ω - μ.real (Pl i)) ^ 2 := by ring
      simp only [h2]
      exact sq_nonneg _
    have h3 := integral_add i3 (integrable_const (μ := μ) (μ.real (Pl i) ^ 2))
    have h4 := integral_sub g1 i2
    rw [integral_const_mul, g2, g3] at h4
    rw [integral_const, probReal_univ, one_smul, h4] at h3
    rw [h3] at h1
    unfold spread
    linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := two_point_law qbar _ _ hV0 hc
  have h6 := pairs_certify_at hm V A Pl hV hA hPl hindA hindPl qbar hq halike hdrawn i j hij _ ht (by linarith)
  have h7 := touch_one (Fintype.card ι) (qbar + lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)))
  unfold touch at h7
  refine h6.trans (le_of_eq ?_)
  generalize shareStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) = s at *
  generalize lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) = t at *
  generalize curv (qbar + t) 1 (Fintype.card ι) = a at *
  generalize (qbar + t) ^ (Fintype.card ι - 1) = b at *
  linear_combination s * h7 - (Fintype.card ι * b - 2 * t * a) * h4 - a * h5

omit [Fintype ι] in
/-- **The share of rounds above a line, from pairs of seats (after Proposition 7.2).** The state's chance that a drawn
seat passes a plant is at least `x > π₁` in a share of rounds at most `V / (V + (x − π₁) ^ 2)`. -/
theorem share_above_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Pl : ι → Set Ω) (hPl : ∀ i, MeasurableSet (Pl i))
    (hindPl : JointDraws.IndepGiven m Pl μ) (i j : ι) (hij : i ≠ j) (halike : μ⟦Pl j|m⟧ =ᵐ[μ] μ⟦Pl i|m⟧) (x : ℝ)
    (hx : μ.real (Pl i) < x) (hV : 0 < spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) :
    μ.real {ω | x ≤ (μ⟦Pl i|m⟧) ω} ≤ spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) /
      (spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) + (x - μ.real (Pl i)) ^ 2) := by
  obtain ⟨g1, g2, g3⟩ := pair_moments hm Pl hPl hindPl i j hij halike
  obtain ⟨p, hp⟩ : ∃ p, p = μ.real (Pl i) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) := ⟨_, rfl⟩
  rw [← hv, ← hp]
  rw [← hv] at hV
  rw [← hp] at hx g2
  have hd : 0 < x - p := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = v / (x - p) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact div_pos hV hd
  have i2 : Integrable (fun ω => 2 * (u - p) * (μ⟦Pl i|m⟧) ω) μ := JointDraws.cond_scaled _ _
  have i3 : Integrable (fun ω => (μ⟦Pl i|m⟧) ω ^ 2 + 2 * (u - p) * (μ⟦Pl i|m⟧) ω) μ := g1.add i2
  have h0 : (fun ω => ((μ⟦Pl i|m⟧) ω - p + u) ^ 2) =
      fun ω => (μ⟦Pl i|m⟧) ω ^ 2 + 2 * (u - p) * (μ⟦Pl i|m⟧) ω + (u - p) ^ 2 := by ext ω; ring
  have i4 : Integrable (fun ω => ((μ⟦Pl i|m⟧) ω - p + u) ^ 2) μ := by
    rw [h0]; exact i3.add (integrable_const _)
  have h1 : ∫ ω, ((μ⟦Pl i|m⟧) ω - p + u) ^ 2 ∂μ = v + u ^ 2 := by
    have h3 := integral_add i3 (integrable_const (μ := μ) ((u - p) ^ 2))
    have h4 := integral_add g1 i2
    rw [integral_const_mul, g2, g3] at h4
    rw [integral_const, probReal_univ, one_smul, h4] at h3
    rw [h0, h3, hv, spread, ← hp]; ring
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall fun ω => sq_nonneg
    ((μ⟦Pl i|m⟧) ω - p + u)) i4 ((x - p + u) ^ 2)
  rw [h1] at h2
  have h3 : μ.real {ω | x ≤ (μ⟦Pl i|m⟧) ω} ≤
      μ.real {ω | (x - p + u) ^ 2 ≤ ((μ⟦Pl i|m⟧) ω - p + u) ^ 2} := by
    refine measureReal_mono fun ω h4 => ?_
    rw [Set.mem_ofPred_eq] at h4
    have h5 : x - p + u ≤ (μ⟦Pl i|m⟧) ω - p + u := by linarith
    have h6 : 0 ≤ x - p + u := by linarith
    exact pow_le_pow_left₀ h6 h5 2
  have h5 : 0 < x - p + u := by linarith
  refine h3.trans (((le_div_iff₀' (pow_pos h5 2)).2 h2).trans (le_of_eq ?_))
  have h6 : v = u * (x - p) := by rw [hu]; field_simp
  rw [h6, show u * (x - p) + u ^ 2 = u * (x - p + u) by ring,
    show u * (x - p) + (x - p) ^ 2 = (x - p) * (x - p + u) by ring]
  field_simp

end Pairs

/-- **The worked example from pairs of seats (after Proposition 7.2).** One blind round in a hundred, an honest miss of
`1/10`, and `q̄ = 6/100` with adversarial seats that catch every plant give `π₁ = 0.10246` and `π₂ = 0.01758364`. From
these two the bound reads the share `1/100` and the line `0.154`, whatever the number of seats. The share of rounds in
which a drawn seat passes a plant with chance one half or more is at most `0.043`, which is loose. -/
theorem worked_pairs : shareStar (6 / 100) (10246 / 100000) (1758364 / 100000000) = 1 / 100 ∧
    6 / 100 + lineStar (6 / 100) (10246 / 100000) (1758364 / 100000000) = 154 / 1000 ∧
    (1 / 100 * (94 / 100) + 99 / 100 * (94 / 1000) : ℝ) = 10246 / 100000 ∧
    (1 / 100 * (94 / 100) ^ 2 + 99 / 100 * (94 / 1000) ^ 2 : ℝ) = 1758364 / 100000000 ∧
    |spread (10246 / 100000) (1758364 / 100000000) / (spread (10246 / 100000) (1758364 / 100000000) +
      (1 / 2 - 10246 / 100000) ^ 2) - 0.043| < 0.0005 := by
  unfold shareStar lineStar spread
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [abs_lt]
  constructor <;> norm_num

/-! ### 3. A count of refusals answered by a hold -/

section Hold

variable {Ω : Type*} {ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The refusals counted among the first `n` requests of a round: `R i` is the event that request `i` is
refused and that review does not release it in time. -/
noncomputable def refusalsBefore (R : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ range n, (R i).indicator (fun _ => 1) ω

/-- (definition) The refusals counted in a round. -/
noncomputable def refusals (R : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ := ∑' n, (R n).indicator (fun _ => 1) ω

/-- (definition) A party's tokens at the start of each round. The bucket holds at most `b`, is full at the start, loses
a token for each refusal counted in the round, and gains `g t` at the round's end. -/
noncomputable def tokens (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) : ℕ → Ω → ℝ≥0∞
  | 0, _ => b
  | t + 1, ω => min b (tokens b g R t ω - refusals (R t) ω + g t ω)

/-- (definition) `κ = π / (1 − π)`: the attempts that take effect for each that is refused. -/
noncomputable def kap (π : ℝ≥0) : ℝ≥0 := π / (1 - π)

/-- (definition) The premises of a count of refusals answered by a hold. The round's requests are decided one after
another, `n = 0, 1, …`; `G t n` is the history before request `n` of round `t` is decided, and it may hold the round's
state and all that the adversary knows, blind rounds foreseen included; `O t` is what the bottleneck knows when it
allots the round's exposure. `held p t`: party `p` is the adversary's in round `t`. `asks p t n`: request `n` of round
`t` is one of party `p` and is taken; `made p t n`: it is a deliberate attempt; `effect p t n`: it takes effect;
`refused p t n`: it is refused, and review does not release it in time; `harm p t n`: it does the severe harm.
`size p t n` is the exposure that it carries, and `e p t` what party `p` is allotted in the round. -/
structure HoldRule (μ : Measure Ω) (γ s π r w b : ℝ≥0) (O : ℕ → MeasurableSpace Ω) (G : ℕ → ℕ → MeasurableSpace Ω)
    (blind : ℕ → Set Ω) (held : ι → ℕ → Set Ω) (e : ι → ℕ → Ω → ℝ≥0) (asks made effect refused harm : ι → ℕ → ℕ → Set Ω)
    (size : ι → ℕ → ℕ → Ω → ℝ≥0) : Prop where
  /-- What the bottleneck knows is part of all that happens. -/
  known_le : ∀ t, O t ≤ mΩ
  /-- So is the history before a request. -/
  history_le : ∀ t n, G t n ≤ mΩ
  /-- The history before a request holds the round's state, blind or not. -/
  blind_known : ∀ t n, MeasurableSet[G t n] (blind t)
  /-- Given what the bottleneck knows, a round is blind with chance at most `s`. -/
  blind_le : ∀ t, ∀ᵐ ω ∂μ, (μ⟦blind t|O t⟧) ω ≤ s
  /-- Whether a party is the adversary's is an event. -/
  held_event : ∀ p t, MeasurableSet (held p t)
  /-- A party once the adversary's stays so. -/
  stays : ∀ p t, held p t ⊆ held p (t + 1)
  /-- Whether the request is a deliberate attempt is part of the history before it is decided. -/
  made_known : ∀ p t n, MeasurableSet[G t n] (made p t n)
  /-- Whether it takes effect is an event. -/
  effect_event : ∀ p t n, MeasurableSet (effect p t n)
  /-- Whether it is refused and not released is an event. -/
  refused_event : ∀ p t n, MeasurableSet (refused p t n)
  /-- Whether it harms is an event. -/
  harm_event : ∀ p t n, MeasurableSet (harm p t n)
  /-- What it carries is part of the history before it is decided. -/
  size_known : ∀ p t n, Measurable[G t n] (size p t n)
  /-- Attempts are requests, and those counted are of the adversary's parties. -/
  made_asks : ∀ p t n, made p t n ⊆ asks p t n ∩ held p t
  /-- Only requests that were taken are refused. -/
  refused_asks : ∀ p t n, refused p t n ⊆ asks p t n
  /-- The rule: below one token no request of the party is taken until the next refill. The refill is `r e / w`. -/
  rule : ∀ p t n ω, ω ∈ asks p t n →
    1 + refusalsBefore (refused p t) n ω ≤ tokens b (fun t ω => r * e p t ω / w) (refused p) t ω
  /-- Outside blind rounds an attempt takes effect, or it is refused and not released. -/
  effect_or_refused : ∀ p t n, made p t n ∩ (blind t)ᶜ ⊆ effect p t n ∪ refused p t n
  /-- Outside blind rounds, given the history, it takes effect with chance at most `π`. -/
  effect_le : ∀ p t n, ∀ᵐ ω ∂μ, ω ∈ made p t n ∩ (blind t)ᶜ → (μ⟦effect p t n|G t n⟧) ω ≤ π
  /-- Only attempts do deliberate harm. -/
  harm_made : ∀ p t n, harm p t n ⊆ made p t n
  /-- An attempt that takes effect harms with chance at most `γ` times what it carries. -/
  harm_le : ∀ p t n, ∀ᵐ ω ∂μ, ω ∈ made p t n →
    (μ⟦harm p t n|G t n⟧) ω ≤ γ * size p t n ω * (μ⟦effect p t n|G t n⟧) ω
  /-- One request carries at most `w`. -/
  size_le : ∀ p t n ω, size p t n ω ≤ w
  /-- What takes effect in a round carries at most the exposure allotted. -/
  effect_size : ∀ p t ω, ∑' n, (effect p t n).indicator (fun ω => (size p t n ω : ℝ≥0∞)) ω ≤ e p t ω

omit mΩ in
/-- (helper) Under the rule, the refusals counted in a round are at most the tokens at its start. -/
theorem refusals_le (R A : ℕ → Set Ω) (ω : Ω) (K : ℝ≥0∞) (hR : ∀ n, R n ⊆ A n)
    (h : ∀ n, ω ∈ A n → 1 + refusalsBefore R n ω ≤ K) : refusals R ω ≤ K := by
  have h1 : ∀ n, refusalsBefore R n ω ≤ K := by
    intro n
    induction n with
    | zero => simp [refusalsBefore]
    | succ n ih =>
      rw [refusalsBefore, sum_range_succ]
      by_cases h2 : ω ∈ R n
      · rw [Set.indicator_of_mem h2, add_comm]
        exact h n (hR n h2)
      · rw [Set.indicator_of_notMem h2, add_zero]
        exact ih
  rw [refusals, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le h1

omit mΩ in
/-- (helper) The bucket holds at most `b`. -/
theorem tokens_le (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) (t : ℕ) (ω : Ω) : tokens b g R t ω ≤ b := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact min_le_left _ _

omit mΩ in
/-- **The bucket's account (after Proposition 7.20a).** On every path on which the rule is kept, the refusals counted
against a party while it is the adversary's, in the first `T` rounds, are at most `b`, once, plus what the bucket gains
in those rounds, if a party once the adversary's stays so. -/
theorem bucket_account (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) (held : ℕ → Set Ω)
    (hstay : ∀ t, held t ⊆ held (t + 1)) (ω : Ω) (h : ∀ t, refusals (R t) ω ≤ tokens b g R t ω) (T : ℕ) :
    ∑ t ∈ range T, (held t).indicator (refusals (R t)) ω ≤
      {ω | ∃ t < T, ω ∈ held t}.indicator (fun _ => (b : ℝ≥0∞)) ω +
        ∑ t ∈ range T, (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω := by
  have hmono : ∀ t u, t ≤ u → ω ∈ held t → ω ∈ held u := fun t u htu hω => monotone_nat_of_le_succ hstay htu hω
  have key : ∀ T, ∑ t ∈ range T, (held t).indicator (refusals (R t)) ω +
      {ω | ∃ t < T, ω ∈ held t}.indicator (tokens b g R T) ω ≤
      {ω | ∃ t < T, ω ∈ held t}.indicator (fun _ => (b : ℝ≥0∞)) ω +
        ∑ t ∈ range T, (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hstep : refusals (R T) ω + tokens b g R (T + 1) ω ≤ tokens b g R T ω + g T ω := by
        calc refusals (R T) ω + tokens b g R (T + 1) ω
            ≤ refusals (R T) ω + (tokens b g R T ω - refusals (R T) ω + g T ω) := by
              gcongr; exact min_le_right _ _
          _ = _ := by rw [← add_assoc, add_tsub_cancel_of_le (h T)]
      rw [sum_range_succ, sum_range_succ]
      by_cases hT : ω ∈ held T
      · have h1 : ω ∈ {ω | ∃ t < T + 1, ω ∈ held t} := ⟨T, by omega, hT⟩
        rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT, Set.indicator_of_mem h1, Set.indicator_of_mem h1]
        by_cases h2 : ω ∈ {ω | ∃ t < T, ω ∈ held t}
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2] at ih
          calc _ = ∑ t ∈ range T, (held t).indicator (refusals (R t)) ω +
                (refusals (R T) ω + tokens b g R (T + 1) ω) := by rw [add_assoc]
            _ ≤ ∑ t ∈ range T, (held t).indicator (refusals (R t)) ω + (tokens b g R T ω + g T ω) := by gcongr
            _ = (∑ t ∈ range T, (held t).indicator (refusals (R t)) ω + tokens b g R T ω) + g T ω := by
                rw [add_assoc]
            _ ≤ _ := by rw [← add_assoc]; gcongr
        · have h3 : ∀ (f : ℕ → Ω → ℝ≥0∞), ∑ t ∈ range T, (held t).indicator (f t) ω = 0 := fun f =>
            sum_eq_zero fun t ht => Set.indicator_of_notMem (fun h4 => h2 ⟨t, mem_range.1 ht, h4⟩) _
          rw [h3, h3, zero_add, zero_add]
          exact hstep.trans (by gcongr; exact tokens_le b g R T ω)
      · have h1 : ω ∉ {ω | ∃ t < T + 1, ω ∈ held t} := by
          rintro ⟨t, ht, h2⟩
          exact hT (hmono t T (by omega) h2)
        have h2 : ω ∉ {ω | ∃ t < T, ω ∈ held t} := by
          rintro ⟨t, ht, h2⟩
          exact hT (hmono t T (by omega) h2)
        rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2] at ih
        rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h1]
        simpa only [add_zero] using ih
  exact le_self_add.trans (key T)

/-- (helper) One attempt outside a blind round: the chance that it takes effect is at most `κ` times the chance that it
is refused and not released. -/
theorem effect_le_refused {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (E R J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (π : ℝ≥0) (hπ : π < 1)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ π) (hcover : J ⊆ E ∪ R) : μ (E ∩ J) ≤ kap π * μ (R ∩ J) := by
  have h1 := JointDraws.step_le (μ := μ) hm E J hE hJ π π.2 h
  have h2 : μ.real J ≤ μ.real (E ∩ J) + μ.real (R ∩ J) :=
    (measureReal_mono fun ω hω => (hcover hω).imp (fun h => ⟨h, hω⟩) fun h => ⟨h, hω⟩).trans (measureReal_union_le _ _)
  have h3 : (0 : ℝ) < 1 - π := by have : (π : ℝ) < 1 := by exact_mod_cast hπ
                                  linarith
  have h4 : ((kap π : ℝ≥0) : ℝ) = π / (1 - π) := by
    rw [kap, NNReal.coe_div, NNReal.coe_sub hπ.le, NNReal.coe_one]
  have h5 : μ.real (E ∩ J) ≤ (kap π : ℝ) * μ.real (R ∩ J) := by
    rw [h4, div_mul_eq_mul_div, le_div_iff₀ h3]
    have := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg π)
    linarith
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  exact h5

/-- (helper) One attempt: the chance that it harms, on an event `J` of its history, is at most `γ` times the mean of
what it carries if it takes effect. -/
theorem harm_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (H E J : Set Ω) (hH : MeasurableSet H) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (γ : ℝ≥0) (z : Ω → ℝ≥0)
    (hz : Measurable[m] z) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H|m⟧) ω ≤ γ * z ω * (μ⟦E|m⟧) ω) :
    μ (H ∩ J) ≤ γ * ∫⁻ ω, (E ∩ J).indicator (fun ω => (z ω : ℝ≥0∞)) ω ∂μ := by
  have hz' : Measurable z := hz.mono hm le_rfl
  have h1 := LateGrading.round_charge (μ := μ) hm H E J hH hE hJ (fun ω => γ * z ω) (fun _ => 0)
    (measurable_const.mul (measurable_coe_nnreal_real.comp hz)) (h.mono fun ω h2 h3 => by rw [add_zero]; exact h2 h3)
  have h2 : ∀ ω, (E ∩ J).indicator (fun ω => ENNReal.ofReal (γ * z ω)) ω =
      γ * (E ∩ J).indicator (fun ω => (z ω : ℝ≥0∞)) ω := fun ω => by
    by_cases h3 : ω ∈ E ∩ J
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_mul]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, mul_zero]
  simp only [h2, ENNReal.ofReal_zero, Set.indicator_zero, lintegral_zero, add_zero] at h1
  rwa [lintegral_const_mul _ (hz'.coe_nnreal_ennreal.indicator (hE.inter (hm _ hJ)))] at h1

variable {γ s π r w b : ℝ≥0} {O : ℕ → MeasurableSpace Ω} {G : ℕ → ℕ → MeasurableSpace Ω} {blind : ℕ → Set Ω}
  {held : ι → ℕ → Set Ω} {e : ι → ℕ → Ω → ℝ≥0} {asks made effect refused harm : ι → ℕ → ℕ → Set Ω}
  {size : ι → ℕ → ℕ → Ω → ℝ≥0}

/-- (helper) The harms of a blind round: at most `γ s` times the mean of what the adversary's parties are allotted. -/
theorem blind_part [IsProbabilityMeasure μ] [Countable ι]
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (t : ℕ) :
    ∑' p, ∑' n, μ (harm p t n ∩ (made p t n ∩ blind t)) ≤ γ * s * ∫⁻ ω, top t ω ∂μ := by
  have hB : MeasurableSet (blind t) := H.history_le t 0 _ (H.blind_known t 0)
  have hM : ∀ p n, MeasurableSet (made p t n) := fun p n => H.history_le t n _ (H.made_known p t n)
  have hz : ∀ p n, Measurable (size p t n) := fun p n => (H.size_known p t n).mono (H.history_le t n) le_rfl
  have hmeas : ∀ p n, Measurable ((effect p t n ∩ (made p t n ∩ blind t)).indicator
      fun ω => (size p t n ω : ℝ≥0∞)) := fun p n =>
    (hz p n).coe_nnreal_ennreal.indicator ((H.effect_event p t n).inter ((hM p n).inter hB))
  have h1 : ∑' p, ∑' n, μ (harm p t n ∩ (made p t n ∩ blind t)) ≤
      ∑' p, ∑' n, γ * ∫⁻ ω, (effect p t n ∩ (made p t n ∩ blind t)).indicator
        (fun ω => (size p t n ω : ℝ≥0∞)) ω ∂μ := by
    refine _root_.tsum_le_tsum fun p => _root_.tsum_le_tsum fun n => ?_
    exact harm_charge (H.history_le t n) _ _ _ (H.harm_event p t n) (H.effect_event p t n)
      ((H.made_known p t n).inter (H.blind_known t n)) γ _ (H.size_known p t n)
      ((H.harm_le p t n).mono fun ω h2 h3 => h2 h3.1)
  have h2 : ∑' p, ∑' n, γ * ∫⁻ ω, (effect p t n ∩ (made p t n ∩ blind t)).indicator
        (fun ω => (size p t n ω : ℝ≥0∞)) ω ∂μ = γ * ∫⁻ ω, ∑' p, ∑' n, (effect p t n ∩ (made p t n ∩ blind t)).indicator
        (fun ω => (size p t n ω : ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_tsum fun p => (Measurable.tsum (hmeas p)).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [lintegral_tsum fun n => (hmeas p n).aemeasurable, ← ENNReal.tsum_mul_left]
  have h3 : ∀ ω, ∑' p, ∑' n, (effect p t n ∩ (made p t n ∩ blind t)).indicator (fun ω => (size p t n ω : ℝ≥0∞)) ω ≤
      top t ω * (blind t).indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ blind t
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      refine le_trans (_root_.tsum_le_tsum fun p => ?_) (hcov t ω)
      by_cases hp : ω ∈ held p t
      · rw [Set.indicator_of_mem hp]
        refine le_trans (_root_.tsum_le_tsum fun n => ?_) (H.effect_size p t ω)
        have h4 : effect p t n ∩ (made p t n ∩ blind t) ⊆ effect p t n := Set.inter_subset_left
        exact Set.indicator_le_indicator_of_subset h4 (fun _ => zero_le) ω
      · refine le_of_eq_of_le (tsum_eq_zero_iff.2 fun n => ?_) zero_le
        exact Set.indicator_of_notMem (fun h4 : ω ∈ effect p t n ∩ (made p t n ∩ blind t) =>
          hp (H.made_asks p t n h4.2.1).2) _
    · rw [Set.indicator_of_notMem hω, mul_zero]
      refine le_of_eq (tsum_eq_zero_iff.2 fun p => tsum_eq_zero_iff.2 fun n => ?_)
      exact Set.indicator_of_notMem (fun h4 : ω ∈ effect p t n ∩ (made p t n ∩ blind t) => hω h4.2.2) _
  have h5 : ∫⁻ ω, top t ω * (blind t).indicator 1 ω ∂μ ≤ s * ∫⁻ ω, top t ω ∂μ := by
    have htop' : Measurable[O t] fun ω => (top t ω : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp (htop t)
    rw [← LateGrading.lintegral_mul_cond (μ := μ) (H.known_le t) _ _ htop' (measurable_one.indicator hB),
      ← lintegral_const_mul _ (htop'.mono (H.known_le t) le_rfl)]
    refine lintegral_mono_ae ?_
    filter_upwards [LedgerSpace.cond_ennreal (μ := μ) (m := O t) (blind t) hB, H.blind_le t] with ω h6 h7
    rw [h6, mul_comm]
    gcongr
    exact (ENNReal.ofReal_le_ofReal h7).trans (le_of_eq ENNReal.ofReal_coe_nnreal)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ γ * ∫⁻ ω, top t ω * (blind t).indicator 1 ω ∂μ := by gcongr with ω; exact h3 ω
    _ ≤ γ * (s * ∫⁻ ω, top t ω ∂μ) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- (helper) The harms outside blind rounds: each attempt costs at most `γ κ w` for each refusal that it brings. -/
theorem open_part [IsProbabilityMeasure μ] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (p : ι) (t n : ℕ) :
    μ (harm p t n ∩ (made p t n ∩ (blind t)ᶜ)) ≤ γ * kap π * (w * μ (refused p t n ∩ held p t)) := by
  have hJ : MeasurableSet[G t n] (made p t n ∩ (blind t)ᶜ) := (H.made_known p t n).inter (H.blind_known t n).compl
  have h1 := harm_charge (μ := μ) (H.history_le t n) _ _ _ (H.harm_event p t n) (H.effect_event p t n) hJ γ _
    (H.size_known p t n) ((H.harm_le p t n).mono fun ω h2 h3 => h2 h3.1)
  have h2 : ∫⁻ ω, (effect p t n ∩ (made p t n ∩ (blind t)ᶜ)).indicator (fun ω => (size p t n ω : ℝ≥0∞)) ω ∂μ ≤
      w * μ (effect p t n ∩ (made p t n ∩ (blind t)ᶜ)) := by
    rw [← lintegral_indicator_const ((H.effect_event p t n).inter (H.history_le t n _ hJ))]
    refine lintegral_mono fun ω => Set.indicator_le_indicator ?_
    exact ENNReal.coe_le_coe.2 (H.size_le p t n ω)
  have h3 := effect_le_refused (μ := μ) (H.history_le t n) _ (refused p t n) _ (H.effect_event p t n) hJ π hπ
    (H.effect_le p t n) (H.effect_or_refused p t n)
  have h4 : μ (refused p t n ∩ (made p t n ∩ (blind t)ᶜ)) ≤ μ (refused p t n ∩ held p t) :=
    measure_mono fun ω h5 => ⟨h5.1, (H.made_asks p t n h5.2.1).2⟩
  calc _ ≤ _ := h1
    _ ≤ γ * (w * (kap π * μ (refused p t n ∩ held p t))) := by
        gcongr
        exact h2.trans (by gcongr; exact h3.trans (by gcongr))
    _ = _ := by ring

/-- (helper) The refusals counted against the adversary's parties in `T` rounds, in the mean: `b` for each party, once,
and the refills. -/
theorem refusals_mean [IsProbabilityMeasure μ] [Countable ι]
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    ∑ t ∈ range T, ∑' p, ∑' n, w * μ (refused p t n ∩ held p t) ≤
      w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} + r * ∑ t ∈ range T, ∫⁻ ω, top t ω ∂μ := by
  have hever : ∀ p, MeasurableSet {ω | ∃ t < T, ω ∈ held p t} := fun p => by
    have h1 : {ω | ∃ t < T, ω ∈ held p t} = ⋃ t ∈ range T, held p t := by ext ω; simp
    rw [h1]
    exact (range T).measurableSet_biUnion fun t _ => H.held_event p t
  have hR : ∀ p t n, Measurable ((refused p t n ∩ held p t).indicator fun _ => (1 : ℝ≥0∞)) := fun p t n =>
    measurable_const.indicator ((H.refused_event p t n).inter (H.held_event p t))
  -- the sum of the chances is the mean of the count
  have h1 : ∑ t ∈ range T, ∑' p, ∑' n, w * μ (refused p t n ∩ held p t) =
      ∫⁻ ω, ∑ t ∈ range T, ∑' p, ∑' n, w * (refused p t n ∩ held p t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_finsetSum _ fun t _ => Measurable.tsum fun p => Measurable.tsum fun n =>
      (hR p t n).const_mul _]
    refine sum_congr rfl fun t _ => ?_
    rw [lintegral_tsum fun p => (Measurable.tsum fun n => (hR p t n).const_mul _).aemeasurable]
    refine tsum_congr fun p => ?_
    rw [lintegral_tsum fun n => ((hR p t n).const_mul _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ (hR p t n), lintegral_indicator_const ((H.refused_event p t n).inter (H.held_event p t)),
      one_mul]
  -- on every path
  have h2 : ∀ ω, ∑ t ∈ range T, ∑' p, ∑' n, w * (refused p t n ∩ held p t).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      ∑' p, w * b * {ω | ∃ t < T, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑ t ∈ range T, r * (top t ω : ℝ≥0∞) := by
    intro ω
    have h3 : ∀ p t, ∑' n, w * (refused p t n ∩ held p t).indicator (fun _ => (1 : ℝ≥0∞)) ω =
        w * (held p t).indicator (refusals (refused p t)) ω := by
      intro p t
      rw [ENNReal.tsum_mul_left]
      congr 1
      by_cases h4 : ω ∈ held p t
      · rw [Set.indicator_of_mem h4, refusals]
        refine tsum_congr fun n => ?_
        by_cases h5 : ω ∈ refused p t n <;> simp [h4, h5]
      · rw [Set.indicator_of_notMem h4]
        exact tsum_eq_zero_iff.2 fun n =>
          Set.indicator_of_notMem (fun h5 : ω ∈ refused p t n ∩ held p t => h4 h5.2) _
    have h4 : ∀ p, ∑ t ∈ range T, w * (held p t).indicator (refusals (refused p t)) ω ≤
        w * b * {ω | ∃ t < T, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω +
          ∑ t ∈ range T, r * (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω := by
      intro p
      have h5 := bucket_account b (fun t ω => r * e p t ω / w) (refused p) (held p) (H.stays p) ω
        (fun t => refusals_le _ (asks p t) ω _ (H.refused_asks p t) fun n => H.rule p t n ω) T
      rw [← mul_sum]
      refine (mul_le_mul_right h5 _).trans ?_
      rw [mul_add, mul_sum]
      refine add_le_add (le_of_eq ?_) (sum_le_sum fun t _ => ?_)
      · by_cases h6 : ω ∈ {ω | ∃ t < T, ω ∈ held p t}
        · rw [Set.indicator_of_mem h6, Set.indicator_of_mem h6, mul_one]
        · rw [Set.indicator_of_notMem h6, Set.indicator_of_notMem h6, mul_zero, mul_zero]
      · by_cases h6 : ω ∈ held p t
        · rw [Set.indicator_of_mem h6, Set.indicator_of_mem h6]
          have h7 : w * (r * e p t ω / w) ≤ r * e p t ω := by
            rw [mul_div_assoc']
            exact div_le_of_le_mul₀ zero_le zero_le (le_of_eq (mul_comm _ _))
          exact_mod_cast h7
        · rw [Set.indicator_of_notMem h6, Set.indicator_of_notMem h6, mul_zero, mul_zero]
    simp only [h3]
    rw [← Summable.tsum_finsetSum fun t _ => CompleteLattice.summable]
    refine (_root_.tsum_le_tsum h4).trans ?_
    rw [_root_.tsum_add]
    gcongr
    rw [Summable.tsum_finsetSum fun t _ => CompleteLattice.summable]
    refine sum_le_sum fun t _ => ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact hcov t ω
  have htop' : ∀ t, Measurable fun ω => (top t ω : ℝ≥0∞) := fun t =>
    measurable_coe_nnreal_ennreal.comp ((htop t).mono (H.known_le t) le_rfl)
  have hI : ∀ p, Measurable ({ω | ∃ t < T, ω ∈ held p t}.indicator fun _ => (1 : ℝ≥0∞)) := fun p =>
    measurable_const.indicator (hever p)
  have hA : Measurable fun ω => ∑' p, w * b * {ω | ∃ t < T, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Measurable.tsum fun p => (hI p).const_mul _
  rw [h1]
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  rw [lintegral_add_left hA, lintegral_tsum fun p => ((hI p).const_mul _).aemeasurable,
    lintegral_finsetSum _ fun t _ => (htop' t).const_mul _, ← ENNReal.tsum_mul_left, mul_sum]
  congr 1
  · refine tsum_congr fun p => ?_
    rw [lintegral_const_mul _ (hI p), lintegral_indicator_const (hever p), one_mul]
  · exact sum_congr rfl fun t _ => lintegral_const_mul _ (htop' t)

/-- **A count of refusals answered by a hold: the expected number of harms (after Proposition 7.20a).** Under
`HoldRule`, with `top t`, known to the bottleneck when it allots the round, at least what the adversary's parties are
allotted together: the expected number of severe harms by deliberate attempts in `T` rounds is at most the sum of
`γ (s̄ + κ r) E[top t]` over the rounds, plus `γ κ w b` for each party that is the adversary's in one of them. The
adversary may foresee which rounds are blind, and choose and order its requests by all that has happened. -/
theorem hold_number [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    ∑ t ∈ range T, ∑' p, ∑' n, μ (harm p t n) ≤ ∑ t ∈ range T, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} := by
  have h1 : ∀ t p n, μ (harm p t n) ≤ μ (harm p t n ∩ (made p t n ∩ blind t)) +
      γ * kap π * (w * μ (refused p t n ∩ held p t)) := fun t p n => by
    refine le_trans ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
      (add_le_add le_rfl (open_part hπ H p t n))
    by_cases h2 : ω ∈ blind t
    · exact Or.inl ⟨hω, H.harm_made p t n hω, h2⟩
    · exact Or.inr ⟨hω, H.harm_made p t n hω, h2⟩
  have h2 : ∀ t, ∑' p, ∑' n, μ (harm p t n) ≤ γ * s * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * ∑' p, ∑' n, w * μ (refused p t n ∩ held p t) := fun t => by
    refine le_trans (_root_.tsum_le_tsum fun p => _root_.tsum_le_tsum fun n => h1 t p n) ?_
    simp only [_root_.tsum_add, ENNReal.tsum_mul_left]
    gcongr
    exact blind_part H top htop hcov t
  refine (sum_le_sum fun t _ => h2 t).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  calc _ ≤ γ * s * ∑ t ∈ range T, ∫⁻ ω, top t ω ∂μ + γ * kap π *
        (w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} + r * ∑ t ∈ range T, ∫⁻ ω, top t ω ∂μ) := by
        gcongr; exact refusals_mean H top htop hcov T
    _ = _ := by ring

/-- (helper) A harm somewhere in the first `T` rounds has at most the expected number of harms as its chance. -/
theorem harm_le_number [Countable ι] (E : ι → ℕ → ℕ → Set Ω) (T : ℕ) :
    μ {ω | ∃ t < T, ∃ p n, ω ∈ E p t n} ≤ ∑ t ∈ range T, ∑' p, ∑' n, μ (E p t n) := by
  have h1 : {ω | ∃ t < T, ∃ p n, ω ∈ E p t n} = ⋃ t ∈ range T, ⋃ p, ⋃ n, E p t n := by ext ω; simp
  rw [h1]
  refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun t _ => ?_)
  exact (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun p => measure_iUnion_le _)

/-- **A count of refusals answered by a hold, within a horizon (after Proposition 7.20a).** Premises as in
`hold_number`. The chance that a deliberate attempt does severe harm within `T` rounds is at most the sum of the
deliberate terms `γ (s̄ + κ r) E[top t]`, plus `γ κ w b` once for each party that is the adversary's by then. -/
theorem hold_within [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    μ {ω | ∃ t < T, ∃ p n, ω ∈ harm p t n} ≤ ∑ t ∈ range T, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} := by
  exact (harm_le_number _ T).trans (hold_number hπ H top htop hcov T)

/-- **The expected number of harms, over all rounds (after Proposition 7.20a).** `hold_number` without a horizon. -/
theorem hold_number_ever [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) :
    ∑' t, ∑' p, ∑' n, μ (harm p t n) ≤ ∑' t, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t, ω ∈ held p t} := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T => (hold_number hπ H top htop hcov T).trans ?_
  refine add_le_add (_root_.sum_le_tsum _) (mul_le_mul_right (_root_.tsum_le_tsum fun p => ?_) _)
  exact measure_mono fun ω ⟨t, _, h⟩ => ⟨t, h⟩

/-- **A count of refusals answered by a hold, ever (after Proposition 7.20a).** Premises as in `hold_number`. The chance
that a deliberate attempt ever does severe harm is at most the sum of the deliberate terms `γ (s̄ + κ r) E[top t]` over
all rounds, plus `γ κ w b` once for each party that is ever the adversary's. -/
theorem hold_ever [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤ ∑' t, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t, ω ∈ held p t} := by
  have h1 : {ω | ∃ t p n, ω ∈ harm p t n} = ⋃ t, ⋃ p, ⋃ n, harm p t n := by ext ω; simp
  rw [h1]
  refine le_trans ?_ (hold_number_ever hπ H top htop hcov)
  exact (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun t =>
    (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun p => measure_iUnion_le _))

/-- **The ledger's charge with a count of refusals (after Proposition 7.20a).** If the ledger admits a round, or a
party, only while the sum of the deliberate terms `γ (s̄ + κ r) top t` and of `γ κ w b` for each of the adversary's
parties admitted stays within `L` on every path, then a deliberate attempt ever does severe harm with chance at most
`L`. -/
theorem hold_ledger [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (L : ℝ≥0∞)
    (hL : ∀ᵐ ω ∂μ, ∑' t, γ * (s + kap π * r) * (top t ω : ℝ≥0∞) +
      γ * kap π * w * b * ∑' p, {ω | ∃ t, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ L) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤ L := by
  refine (hold_ever hπ H top htop hcov).trans ?_
  have hever : ∀ p, MeasurableSet {ω | ∃ t, ω ∈ held p t} := fun p => by
    have h1 : {ω | ∃ t, ω ∈ held p t} = ⋃ t, held p t := by ext ω; simp
    rw [h1]
    exact MeasurableSet.iUnion fun t => H.held_event p t
  have htop' : ∀ t, Measurable fun ω => (top t ω : ℝ≥0∞) := fun t =>
    measurable_coe_nnreal_ennreal.comp ((htop t).mono (H.known_le t) le_rfl)
  have hI : ∀ p, Measurable ({ω | ∃ t, ω ∈ held p t}.indicator fun _ => (1 : ℝ≥0∞)) := fun p =>
    measurable_const.indicator (hever p)
  have h2 : ∑' t, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ + γ * kap π * w * b * ∑' p, μ {ω | ∃ t, ω ∈ held p t} =
      ∫⁻ ω, ∑' t, γ * (s + kap π * r) * (top t ω : ℝ≥0∞) +
        γ * kap π * w * b * ∑' p, {ω | ∃ t, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_add_left (Measurable.tsum fun t => (htop' t).const_mul _),
      lintegral_tsum fun t => ((htop' t).const_mul _).aemeasurable, lintegral_const_mul _ (Measurable.tsum hI),
      lintegral_tsum fun p => (hI p).aemeasurable]
    congr 1
    · exact tsum_congr fun t => (lintegral_const_mul _ (htop' t)).symm
    · congr 1
      exact tsum_congr fun p => by rw [lintegral_indicator_const (hever p), one_mul]
  rw [h2]
  calc _ ≤ ∫⁻ _, L ∂μ := lintegral_mono_ae hL
    _ = L := by rw [lintegral_const, measure_univ, mul_one]

end Hold

section Top

variable {Ω : Type*} {ι : Type} [Fintype ι] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {γ s π r w b : ℝ≥0} {O : ℕ → MeasurableSpace Ω} {G : ℕ → ℕ → MeasurableSpace Ω} {blind : ℕ → Set Ω}
  {held : ι → ℕ → Set Ω} {e : ι → ℕ → Ω → ℝ≥0} {asks made effect refused harm : ι → ℕ → ℕ → Set Ω}
  {size : ι → ℕ → ℕ → Ω → ℝ≥0}

omit mΩ in
/-- (helper) Parties of which at most `m` hold exposure hold together at most `Top_m`. -/
theorem held_le_top (m : ℕ) (hm : m ≤ Fintype.card ι) (S : ι → Set Ω) (x : ι → Ω → ℝ≥0) (ω : Ω)
    (h : ∀ A : Finset ι, (∀ p ∈ A, ω ∈ S p ∧ 0 < x p ω) → #A ≤ m) :
    ∑' p, (S p).indicator (fun ω => (x p ω : ℝ≥0∞)) ω ≤ ((topSum m fun p => (x p ω : ℝ)).toNNReal : ℝ≥0∞) := by
  classical
  set A := (univ : Finset ι).filter fun p => ω ∈ S p ∧ 0 < x p ω with hA
  have h1 : #A ≤ m := h A fun p hp => (mem_filter.1 hp).2
  obtain ⟨B, hAB, -, hB⟩ := exists_subsuperset_card_eq (subset_univ A) h1 (by rwa [card_univ])
  have h2 : ∑' p, (S p).indicator (fun ω => (x p ω : ℝ≥0∞)) ω ≤ ((∑ p ∈ B, x p ω : ℝ≥0) : ℝ≥0∞) := by
    rw [tsum_fintype, ENNReal.ofNNReal_finsetSum]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset hAB)
    rw [hA, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h3 : ω ∈ S p
    · rw [Set.indicator_of_mem h3]
      split_ifs with h4
      · rfl
      · have h5 : x p ω = 0 := by
          by_contra h6
          exact h4 ⟨h3, pos_iff_ne_zero.2 h6⟩
        rw [h5, ENNReal.coe_zero]
    · rw [Set.indicator_of_notMem h3, ite_eq_right fun h4 => h3 h4.1]
  refine h2.trans (ENNReal.coe_le_coe.2 ?_)
  rw [← Real.toNNReal_coe (r := ∑ p ∈ B, x p ω)]
  refine Real.toNNReal_le_toNNReal ?_
  rw [NNReal.coe_sum]
  exact le_topSum m _ B hB

/-- (helper) `Top_m` of measurable exposures is measurable. -/
theorem topSum_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω} (m : ℕ) (hm : m ≤ Fintype.card ι) (x : ι → Ω → ℝ≥0)
    (hx : ∀ p, Measurable (x p)) : Measurable fun ω => (topSum m fun p => (x p ω : ℝ)).toNNReal := by
  have h : ((univ : Finset ι).powersetCard m).Nonempty := powersetCard_univ_nonempty hm
  have h1 : (fun ω => topSum m fun p => (x p ω : ℝ)) =
      ((univ : Finset ι).powersetCard m).sup' h fun A ω => ∑ p ∈ A, (x p ω : ℝ) := by
    ext ω
    rw [topSum_eq_sup' _ h, Finset.sup'_apply]
  have h2 : Measurable fun ω => topSum m fun p => (x p ω : ℝ) := by
    rw [h1]
    exact Finset.measurable_sup' h fun A _ => Finset.measurable_fun_sum _ fun p _ => (hx p).coe_nnreal_real
  exact h2.real_toNNReal

/-- **A count of refusals answered by a hold, in the text's terms (after Proposition 7.20a).** The parties are finitely
many, the adversary's hold exposure at most `m` at a time, and the allotments `e p t` are part of what the bottleneck
knows when, given that, the round is blind with chance at most `s̄`. Then the ledger may charge
`γ (s̄ + κ r) Top_m(e_t)` a round, and `γ κ w b` once for each party that is the adversary's: the chance that a
deliberate attempt ever does severe harm is at most the sum of the charges. -/
theorem hold_top [IsProbabilityMeasure μ] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size)
    (he : ∀ p t, Measurable[O t] (e p t)) (m : ℕ) (hm : m ≤ Fintype.card ι)
    (hfew : ∀ t ω (A : Finset ι), (∀ p ∈ A, ω ∈ held p t ∧ 0 < e p t ω) → #A ≤ m) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤
      ∑' t, γ * (s + kap π * r) * ∫⁻ ω, ((topSum m fun p => (e p t ω : ℝ)).toNNReal : ℝ≥0∞) ∂μ +
        γ * kap π * w * b * ∑ p, μ {ω | ∃ t, ω ∈ held p t} := by
  have h := hold_ever hπ H (fun t ω => (topSum m fun p => (e p t ω : ℝ)).toNNReal)
    (fun t => topSum_measurable (m₀ := O t) m hm (fun p => e p t) fun p => he p t)
    fun t ω => held_le_top m hm (fun p => held p t) (fun p => e p t) ω (hfew t ω)
  rwa [tsum_fintype (fun p => μ {ω | ∃ t, ω ∈ held p t})] at h

end Top

end Veil.PanelMoments
