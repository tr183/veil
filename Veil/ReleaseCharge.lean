/-
veil: release 56, one ledger for rounds and for releases: one charge for a lineage at its release (Proposition 5.10).
PROOFS, 23 December 2026.
The statements are those of statements/ReleaseCharge_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.BlindRace

/-!
# Veil.ReleaseCharge: a lineage charged once, at its release

A lineage that is harmful when it is released is harmful in every call it makes. An account by the round charges each of
those calls as if the lineage were surely harmful. What has to be covered is one event: the release is harmful, and its
harm gets through at some time. One ledger can hold a charge for that event beside the charges of the rounds.

Letters: `F t` is what the bottleneck has observed before round `t`; `τ` is the round at which an event is charged, a
stopping time of `F`, and `τ ω = ⊤` says that it is never charged; `B` is the event that a release is harmful, `π` the
bound on its chance at the release, `σ` the bound on the chance that harm follows, given `B`; `H t` is a severe harm of
round `t`, `G t` that the certificates hold in round `t`.

1. `one_ledger_for_events` (the statement of Proposition 5.10), from `one_ledger`, which needs no times at all; and
   `rounds_and_releases`: the charges of rounds and of releases together, with the second form of Corollary 5.2 as the
   case without releases.
2. One release (part (a)): `release_charge` (`π σ`), `rounds_total` (`σ = min(1, Γ)`, with `Γ` the most that the rounds
   would charge the lineage), `one_release` (`π min(1, Γ)`), `release_factor` (`max(1, Γ) / π`).
3. Several releases (part (b)): `lineage_ledger`, the charges `ν j σ` of all releases of a lineage in one ledger with
   the rounds; `first_pays_whole`, `same_weights_pay_nothing`.
4. A catch ends it (part (c)): `catch_ends_it` (`η / (η + (1 − η) ω) + ℓ η`, Proposition 7.21 with the lineage for the
   class, on any probability space), `catch_given` (the same given what is known at the release), `release_with_catch`.
5. What can bound `π`: `assessed_release` (`π μ σ` for an assessor that reads the weights), `clean_record` (Bayes'
   rule), `waiting_leaves_the_same_record`.
6. The figures after Proposition 5.10, in Section 8, and of Table D.2a: `worked_clean_record`, `worked_calls`,
   `worked_table`, `worked_table_race`, `worked_inputs`, `worked_tells_blind`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.BlindRace

namespace Veil.ReleaseCharge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. One ledger for rounds and for releases -/

/-- (helper) The integral of a conditional chance over an event of the past. -/
theorem setIntegral_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) : ∫ ω in J, (μ⟦E|m⟧) ω ∂μ = μ.real (E ∩ J) := by
  rw [setIntegral_condExp hm ((integrable_const _).indicator hE) hJ, integral_indicator hE, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_restrict_apply hE]

/-- (helper) If on an event `A` of the past the conditional chance of `E` is at most `r`, then `E ∩ A` has chance at
most the expected charge. -/
theorem event_le_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E A : Set Ω) (hE : MeasurableSet E) (hA : MeasurableSet[m] A) (r : Ω → ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦E|m⟧) ω ≤ r ω) : μ (E ∩ A) ≤ ∫⁻ ω, ENNReal.ofReal (A.indicator r ω) ∂μ := by
  have hA' : MeasurableSet A := hm _ hA
  have h0 : ∀ᵐ ω ∂μ.restrict A, 0 ≤ (μ⟦E|m⟧) ω := ae_restrict_of_ae (cond_nonneg E)
  rw [← ofReal_measureReal (μ := μ) (s := E ∩ A), ← setIntegral_cond hm E A hE hA,
    ofReal_integral_eq_lintegral_ofReal integrable_condExp.restrict h0]
  have h1 : ∀ ω, ENNReal.ofReal (A.indicator r ω) = A.indicator (fun ω => ENNReal.ofReal (r ω)) ω := fun ω => by
    by_cases h2 : ω ∈ A <;> simp [h2]
  simp only [h1]
  rw [lintegral_indicator hA']
  refine lintegral_mono_ae ((ae_restrict_iff' hA').2 ?_)
  filter_upwards [h] with ω h2 h3
  exact ENNReal.ofReal_le_ofReal (h2 h3)

/-- **One ledger, without times.** Each event `E i` is charged on an event `A i` that some observations `m i` tell,
with a charge `r i ≥ 0` that they fix, and given them its chance is at most `r i` where it is charged. An event that is
not charged does not occur. If the charges sum to at most `L₀` on every path, one of the events occurs with chance at
most `L₀` (times the total mass, which is one for a probability). The observations of different events need not be
ordered in time. -/
theorem one_ledger [IsFiniteMeasure μ] {ι : Type*} [Countable ι] (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ mΩ)
    (E A : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (hA : ∀ i, MeasurableSet[m i] (A i)) (r : ι → Ω → ℝ)
    (hr : ∀ i, Measurable[m i] (r i)) (hr0 : ∀ i ω, 0 ≤ r i ω)
    (hchance : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A i → (μ⟦E i|m i⟧) ω ≤ r i ω) (hcharged : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → ω ∈ A i)
    (L₀ : ℝ) (hsum : ∀ᵐ ω ∂μ, ∀ s : Finset ι, ∑ i ∈ s, (A i).indicator (r i) ω ≤ L₀) :
    μ (⋃ i, E i) ≤ ENNReal.ofReal L₀ * μ Set.univ := by
  have h1 : ∀ i, μ (E i) ≤ ∫⁻ ω, ENNReal.ofReal ((A i).indicator (r i) ω) ∂μ := fun i => by
    refine le_trans (measure_mono_ae ?_) (event_le_charge (hm i) (E i) (A i) (hE i) (hA i) (r i) (hchance i))
    filter_upwards [hcharged i] with ω h2 h3
    exact ⟨h3, h2 h3⟩
  have h2 : ∀ i, Measurable fun ω => ENNReal.ofReal ((A i).indicator (r i) ω) := fun i =>
    (((hr i).mono (hm i) le_rfl).indicator (hm i _ (hA i))).ennreal_ofReal
  calc μ (⋃ i, E i) ≤ ∑' i, μ (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω, ENNReal.ofReal ((A i).indicator (r i) ω) ∂μ := tsum_le_tsum h1
    _ = ∫⁻ ω, ∑' i, ENNReal.ofReal ((A i).indicator (r i) ω) ∂μ := (lintegral_tsum fun i => (h2 i).aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal L₀ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsum] with ω h3
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Set.indicator_nonneg (fun ω _ => hr0 i ω) ω]
        exact ENNReal.ofReal_le_ofReal (h3 s)
    _ = ENNReal.ofReal L₀ * μ Set.univ := lintegral_const _

/-- **One ledger for rounds and for releases (Proposition 5.10).** Every severe harm that comes while the certificates
hold lies in one of the events `E i`. Each `E i` is charged at most once, at a round `τ i` that can be told from what
the bottleneck has observed by then, with a charge `r i ≥ 0` fixed by the same observations and at least the chance of
`E i` given them; an event that is never charged never occurs. If the charges sum to at most `L₀` on every path, the
chance of a severe harm ever is at most `L₀` plus the chance that the certificates ever fail. -/
theorem one_ledger_for_events [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (F : Filtration ℕ mΩ)
    (H G : ℕ → Set Ω) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (τ : ι → Ω → WithTop ℕ)
    (hτ : ∀ i, IsStoppingTime F (τ i)) (r : ι → Ω → ℝ) (hr : ∀ i, Measurable[(hτ i).measurableSpace] (r i))
    (hr0 : ∀ i ω, 0 ≤ r i ω)
    (hchance : ∀ i, ∀ᵐ ω ∂μ, τ i ω < ⊤ → (μ⟦E i|(hτ i).measurableSpace⟧) ω ≤ r i ω)
    (hcharged : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → τ i ω < ⊤)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ∃ i, ω ∈ E i) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ s : Finset ι, ∑ i ∈ s, {ω | τ i ω < ⊤}.indicator (r i) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  have h1 := one_ledger (μ := μ) (fun i => (hτ i).measurableSpace) (fun i => (hτ i).measurableSpace_le) E
    (fun i => {ω | τ i ω < ⊤}) hE
    (fun i => measurableSet_lt (hτ i).measurable measurable_const) r hr hr0 hchance hcharged L₀ hsum
  rw [measure_univ, mul_one] at h1
  refine le_trans (measure_mono_ae (t := (⋃ i, E i) ∪ {ω | ∃ t, ω ∉ G t}) ?_)
    ((measure_union_le _ _).trans (add_le_add h1 le_rfl))
  filter_upwards [hcover] with ω h2 ⟨t, h3⟩
  by_cases h4 : ω ∈ G t
  · exact Or.inl (Set.mem_iUnion.2 (h2 t h3 h4))
  · exact Or.inr ⟨t, h4⟩

/-- **Charges of rounds and charges of releases in one ledger.** A severe harm of round `t` that comes while the
certificates hold lies in `K t`, which round `t` charges at `c t`, or in some `D j`, which is charged once, at `τ j`.
If on every path the two kinds of charge together sum to at most `L₀`, the chance of a severe harm ever is at most `L₀`
plus the chance that the certificates ever fail. With no releases this is the second form of Corollary 5.2 for all
time. -/
theorem rounds_and_releases [IsProbabilityMeasure μ] {J : Type*} [Countable J] (F : Filtration ℕ mΩ)
    (H G K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable[F t] (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦K t|F t⟧) ω ≤ c t ω)
    (D : J → Set Ω) (hD : ∀ j, MeasurableSet (D j)) (τ : J → Ω → WithTop ℕ) (hτ : ∀ j, IsStoppingTime F (τ j))
    (r : J → Ω → ℝ) (hr : ∀ j, Measurable[(hτ j).measurableSpace] (r j)) (hr0 : ∀ j ω, 0 ≤ r j ω)
    (hrelease : ∀ j, ∀ᵐ ω ∂μ, τ j ω < ⊤ → (μ⟦D j|(hτ j).measurableSpace⟧) ω ≤ r j ω)
    (hcharged : ∀ j, ∀ᵐ ω ∂μ, ω ∈ D j → τ j ω < ⊤)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ω ∈ K t ∨ ∃ j, ω ∈ D j) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ T, ∀ s : Finset J,
      ∑ t ∈ range T, c t ω + ∑ j ∈ s, {ω | τ j ω < ⊤}.indicator (r j) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  have hst : ∀ i : ℕ ⊕ J, IsStoppingTime F (Sum.elim (fun t _ => ((t : ℕ) : WithTop ℕ)) τ i) := by
    rintro (t | j)
    · exact isStoppingTime_const F t
    · exact hτ j
  refine one_ledger_for_events (ι := ℕ ⊕ J) F H G (Sum.elim K D) (by rintro (t | j); exacts [hK t, hD j])
    (Sum.elim (fun t _ => ((t : ℕ) : WithTop ℕ)) τ) hst (Sum.elim c r) ?_ ?_ ?_ ?_ ?_ L₀ ?_
  · rintro (t | j)
    · have := IsStoppingTime.measurableSpace_const F t
      simp only [Sum.elim_inl]
      convert hc t
      exact this
    · exact hr j
  · rintro (t | j) ω; exacts [hc0 t ω, hr0 j ω]
  · rintro (t | j)
    · have h1 := IsStoppingTime.measurableSpace_const F t
      filter_upwards [hround t] with ω h2 _
      simp only [Sum.elim_inl]
      convert h2
    · exact hrelease j
  · rintro (t | j)
    · exact Eventually.of_forall fun ω _ => WithTop.coe_lt_top t
    · exact hcharged j
  · filter_upwards [hcover] with ω h1 t h2 h3
    rcases h1 t h2 h3 with h4 | ⟨j, h4⟩
    · exact ⟨Sum.inl t, h4⟩
    · exact ⟨Sum.inr j, h4⟩
  · filter_upwards [hsum] with ω h1 s
    obtain ⟨T, hT⟩ := (s.toLeft).exists_nat_subset_range
    refine le_trans ?_ (h1 T s.toRight)
    rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.sum_disjSum]
    simp only [Finset.toRight_disjSum, Sum.elim_inl, Sum.elim_inr]
    refine add_le_add ?_ le_rfl
    refine (sum_le_sum fun t _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hT fun t _ _ => hc0 t ω)
    simp

/-! ### 2. One release -/

/-- (helper) A bound on the share of an event in every part of `J` that the past tells bounds its conditional chance on
`J`. -/
theorem cond_le_const {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : ∀ K ⊆ J, MeasurableSet[m] K → μ (E ∩ K) ≤ ENNReal.ofReal γ * μ K) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ γ := by
  have hf : StronglyMeasurable[m] (μ⟦E|m⟧) := stronglyMeasurable_condExp
  set K : Set Ω := J ∩ {ω | γ < (μ⟦E|m⟧) ω} with hK
  have hKm : MeasurableSet[m] K := hJ.inter (measurableSet_lt measurable_const hf.measurable)
  have hKm' : MeasurableSet K := hm _ hKm
  have h1 : μ.real (E ∩ K) ≤ γ * μ.real K := by
    have h2 := ENNReal.toReal_mono (by finiteness) (h K Set.inter_subset_left hKm)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ] at h2
  rw [← setIntegral_cond hm E K hE hKm] at h1
  have h3 : ∫ ω in K, ((μ⟦E|m⟧) ω - γ) ∂μ = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg hKm' fun ω hω => sub_nonneg.2 (le_of_lt hω.2))
    rw [integral_sub integrable_condExp.restrict (integrable_const _), setIntegral_const, smul_eq_mul]
    linarith
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (f := fun ω => (μ⟦E|m⟧) ω - γ)
    ((ae_restrict_iff' hKm').2 (Eventually.of_forall fun ω hω => sub_nonneg.2 (le_of_lt hω.2)))
    (integrable_condExp.sub (integrable_const _)).restrict] at h3
  have h4 := (ae_restrict_iff' hKm').1 h3
  filter_upwards [h4] with ω h5 h6
  by_contra h7
  have h8 := h5 ⟨h6, not_le.1 h7⟩
  simp only [Pi.zero_apply] at h8
  linarith [not_le.1 h7]

/-- **The charge for one release (Proposition 5.10(a)).** At the release, given the observations `m`, the release is
harmful (`B`) with chance at most `π`; given all of that and `B`, its harm `D` comes with chance at most `σ`. Then
given `m` the harm comes with chance at most `π σ`: one charge covers it for the whole term. `A` is the event that the
release takes place, `m'` a finer information that knows `B`. -/
theorem release_charge {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m') (hm' : m' ≤ mΩ) (A B D : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[m'] B)
    (hD : MeasurableSet D) (hDB : D ⊆ B) (π σ : Ω → ℝ) (hσm : Measurable[m] σ) (hσ : ∀ ω, σ ω ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) (hD' : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B → (μ⟦D|m'⟧) ω ≤ σ ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦D|m⟧) ω ≤ π ω * σ ω := by
  classical
  have hD1 : ∀ᵐ ω ∂μ, (μ⟦D|m'⟧) ω ≤ 1 := by
    have h1 := condExp_mono (μ := μ) (m := m') ((integrable_const (1 : ℝ)).indicator hD) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
    rw [condExp_const hm'] at h1
    exact h1
  have h1 := harm_after_draws (μ := μ) hm hm' Bᶜ D hB.compl hD (A.piecewise σ fun _ => 1) 1
    (Measurable.piecewise hA hσm measurable_const) (fun ω => by
      by_cases h : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ h, abs_le]; constructor <;> linarith [(hσ ω).1, (hσ ω).2]
      · rw [Set.piecewise_eq_of_notMem _ _ _ h, abs_one]) (by
      filter_upwards [hD', hD1] with ω h2 h3 h4
      by_cases h : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact h2 h (not_not.1 h4)
      · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact h3)
  rw [compl_compl, Set.inter_eq_left.2 hDB] at h1
  filter_upwards [h1, hπ] with ω h2 h3 h4
  rw [Set.piecewise_eq_of_mem _ _ _ h4] at h2
  exact h2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h3 h4) (hσ ω).1)

/-- **`σ = min(1, Γ)` will do (Proposition 5.10(a)).** The rounds' certificates hold against a lineage that is surely
harmful: given the past and `B`, the harm `K t` of round `t` comes with chance at most `c t`. If on every path the
charges `c t` sum to at most `Γ`, then given what is known at the release and `B`, some such harm comes with chance at
most `min(1, Γ)`, in however many rounds. -/
theorem rounds_total [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦K t|F t⟧) ω ≤ c t ω) (Γ : ℝ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ᵐ ω ∂μ, ω ∈ B → ∀ T, ∑ t ∈ range T, c t ω ≤ Γ) :
    ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦⋃ t, K t|F 0⟧) ω ≤ min 1 Γ := by
  refine cond_le_const (F.le 0) _ B (MeasurableSet.iUnion hK) hB _ (le_min zero_le_one hΓ0) fun J hJB hJ => ?_
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  have h0 : μ ((⋃ t, K t) ∩ J) ≤ ENNReal.ofReal Γ * μ J := by
    have h1 : ∀ t, μ (K t ∩ J) ≤ ∫⁻ ω, ENNReal.ofReal (J.indicator (c t) ω) ∂μ := fun t =>
      event_le_charge (F.le t) (K t) J (hK t) (F.mono (Nat.zero_le t) _ hJ) (c t) (by
        filter_upwards [hround t] with ω h2 h3; exact h2 (hJB h3))
    calc μ ((⋃ t, K t) ∩ J) ≤ ∑' t, μ (K t ∩ J) := by rw [Set.iUnion_inter]; exact measure_iUnion_le _
      _ ≤ ∑' t, ∫⁻ ω, ENNReal.ofReal (J.indicator (c t) ω) ∂μ := tsum_le_tsum h1
      _ = ∫⁻ ω, ∑' t, ENNReal.ofReal (J.indicator (c t) ω) ∂μ :=
          (lintegral_tsum fun t => (((hc t).indicator (F.le 0 _ hJ)).ennreal_ofReal).aemeasurable).symm
      _ ≤ ∫⁻ ω, J.indicator (fun _ => ENNReal.ofReal Γ) ω ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hΓ] with ω h2
          by_cases h3 : ω ∈ J
          · simp only [Set.indicator_of_mem h3]
            rw [ENNReal.tsum_eq_iSup_nat]
            refine iSup_le fun T => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hc0 t ω]
            exact ENNReal.ofReal_le_ofReal (h2 (hJB h3) T)
          · simp [Set.indicator_of_notMem h3]
      _ = ENNReal.ofReal Γ * μ J := lintegral_indicator_const (F.le 0 _ hJ) _
  rcases le_total 1 (ENNReal.ofReal Γ) with h | h
  · rw [min_eq_left h, one_mul]; exact measure_mono Set.inter_subset_right
  · rw [min_eq_right h]; exact h0

/-- **One release, charged by what the rounds would charge (Proposition 5.10(a)).** `release_charge` with
`rounds_total`: the charge `π min(1, Γ)` covers the lineage's harm for the whole term. By
`Veil.ReleaseChargeControls.disjoint_harms_attain` nothing smaller is safe on these premises when `Γ ≤ 1`. -/
theorem one_release {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hm : m ≤ F 0) (A B : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[F 0] B)
    (K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (hKB : ∀ t, K t ⊆ B) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦K t|F t⟧) ω ≤ c t ω) (Γ : ℝ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ᵐ ω ∂μ, ω ∈ B → ∀ T, ∑ t ∈ range T, c t ω ≤ Γ) (π : Ω → ℝ)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦⋃ t, K t|m⟧) ω ≤ π ω * min 1 Γ := by
  exact release_charge hm (F.le 0) A B _ hA hB (MeasurableSet.iUnion hK) (Set.iUnion_subset hKB) π (fun _ => min 1 Γ)
    measurable_const (fun _ => ⟨le_min zero_le_one hΓ0, min_le_left _ _⟩) hπ (by
      filter_upwards [rounds_total F B hB K hK c hc hc0 hround Γ hΓ0 hΓ] with ω h1 _ h2
      exact h1 h2)

/-- An account by the round enters `Γ`, the release charge is `π min(1, Γ)`: smaller by the factor `max(1, Γ) / π`. -/
theorem release_factor (π Γ : ℝ) (hΓ : 0 < Γ) : Γ / (π * min 1 Γ) = max 1 Γ / π := by
  rcases le_total 1 Γ with h | h
  · rw [min_eq_left h, max_eq_right h, mul_one]
  · rw [min_eq_right h, max_eq_left h, div_mul_eq_div_div_swap, div_self hΓ.ne']

/-! ### 3. Several releases -/

/-- (definition) Release `j` is harmful and no release before it was. -/
def firstHarmful (B : ℕ → Set Ω) (j : ℕ) : Set Ω := {ω | ω ∈ B j ∧ ∀ i < j, ω ∉ B i}

omit mΩ in
/-- The first release pays its whole chance. -/
theorem first_pays_whole (B : ℕ → Set Ω) : firstHarmful B 0 = B 0 := by
  exact Set.ext fun ω => ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

omit mΩ in
/-- A release that is harmful exactly when an earlier one was, such as one with unchanged weights, is never the first
harmful one: it pays nothing more. -/
theorem same_weights_pay_nothing (B : ℕ → Set Ω) (i j : ℕ) (hij : i < j) (h : B j = B i) : firstHarmful B j = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun ω hω => hω.2 i hij (h ▸ hω.1)

omit mΩ in
/-- (helper) If some release is harmful, one is the first. -/
theorem some_first (B : ℕ → Set Ω) (ω : Ω) (h : ∃ j, ω ∈ B j) : ∃ j, ω ∈ firstHarmful B j := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

/-- **Several releases of one lineage, in one ledger with the rounds (Proposition 5.10(b)).** Release `j` comes at the
round `τ j`; `ν j`, fixed by what is observed then, bounds the chance that it is harmful and that none before it was;
and once a release is harmful, `σ` bounds the chance of the lineage's harm `D` in all its later service (`ℱ j` is the
observations with the knowledge that release `j` is the first harmful one). `D` needs a harmful release. If the charges
`c t` of the rounds, for all other harm `K t`, and the charges `ν j σ` of the releases sum to at most `L₀` on every
path, the chance of a severe harm ever is at most `L₀` plus the chance that the certificates ever fail. -/
theorem lineage_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H G K : ℕ → Set Ω)
    (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable[F t] (c t)) (hc0 : ∀ t ω, 0 ≤ c t ω)
    (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦K t|F t⟧) ω ≤ c t ω) (B : ℕ → Set Ω) (D : Set Ω) (hD : MeasurableSet D)
    (τ : ℕ → Ω → WithTop ℕ) (hτ : ∀ j, IsStoppingTime F (τ j)) (hreleased : ∀ j, ∀ ω ∈ B j, τ j ω < ⊤)
    (hDB : ∀ ω ∈ D, ∃ j, ω ∈ B j) (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ j, (hτ j).measurableSpace ≤ ℱ j)
    (hℱ' : ∀ j, ℱ j ≤ mΩ) (hB : ∀ j, MeasurableSet[ℱ j] (firstHarmful B j)) (ν : ℕ → Ω → ℝ)
    (hν : ∀ j, Measurable[(hτ j).measurableSpace] (ν j)) (hν0 : ∀ j ω, 0 ≤ ν j ω)
    (hfirst : ∀ j, ∀ᵐ ω ∂μ, τ j ω < ⊤ → (μ⟦firstHarmful B j|(hτ j).measurableSpace⟧) ω ≤ ν j ω)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hlater : ∀ j, ∀ᵐ ω ∂μ, ω ∈ firstHarmful B j → (μ⟦D|ℱ j⟧) ω ≤ σ)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ω ∈ K t ∨ ω ∈ D) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ T, ∀ s : Finset ℕ,
      ∑ t ∈ range T, c t ω + ∑ j ∈ s, {ω | τ j ω < ⊤}.indicator (fun ω => ν j ω * σ) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  have hBm : ∀ j, MeasurableSet (firstHarmful B j) := fun j => hℱ' j _ (hB j)
  refine rounds_and_releases F H G K hK c hc hc0 hround (fun j => D ∩ firstHarmful B j) (fun j => hD.inter (hBm j)) τ hτ
    (fun j ω => ν j ω * σ) (fun j => (hν j).mul_const σ) (fun j ω => mul_nonneg (hν0 j ω) hσ.1) (fun j => ?_)
    (fun j => Eventually.of_forall fun ω hω => hreleased j ω hω.2.1) ?_ L₀ hsum
  · exact release_charge (hℱ j) (hℱ' j) {ω | τ j ω < ⊤} (firstHarmful B j) _
      (measurableSet_lt (hτ j).measurable measurable_const) (hB j) (hD.inter (hBm j)) Set.inter_subset_right (ν j)
      (fun _ => σ) measurable_const (fun _ => hσ) (hfirst j) (by
        have h0 := condExp_mono (μ := μ) (m := ℱ j) (((integrable_const (1 : ℝ)).indicator (hD.inter (hBm j))))
          ((integrable_const (1 : ℝ)).indicator hD) (Eventually.of_forall fun ω =>
            Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le_one) ω)
        filter_upwards [hlater j, h0] with ω h1 h3 _ h2
        exact h3.trans (h1 h2))
  · filter_upwards [hcover] with ω h1 t h2 h3
    rcases h1 t h2 h3 with h4 | h4
    · exact Or.inl h4
    · obtain ⟨j, hj⟩ := some_first B ω (hDB ω h4)
      exact Or.inr ⟨j, h4, hj⟩

/-! ### 4. A catch ends it -/

/-- (helper) What a delay exposes. A find of round `s` ends the work after round `s + l`. If a round never has a harm
and a find together, a harm that the finds do not stop comes with no find up to its round or in one of the `l` rounds
after the first find. -/
theorem exposed_rounds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hdisj : ∀ t, ∀ ω ∈ H t, ω ∉ D t)
    (l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} ≤
      μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ENNReal.ofReal (l * a) := by
  -- the event that the first find came in round `s`
  set A : ℕ → Set Ω := fun s => D s ∩ {ω | ∀ u < s, ω ∉ D u} with hA
  have hAm : ∀ s, MeasurableSet[F (s + 1)] (A s) := fun s =>
    (hD s).inter (F.mono (Nat.le_succ s) _ (running_known F D hD s))
  have hcover : {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} ⊆
      {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ∪ ⋃ i ∈ range l, ⋃ s, H (s + 1 + i) ∩ A s := by
    rintro ω ⟨t, ht, hs⟩
    by_cases h0 : ∃ s, s ≤ t ∧ ω ∈ D s
    · right
      classical
      have hsp := Nat.find_spec h0
      set u := Nat.find h0 with hu
      have h1 : u ≠ t := fun h => hdisj t ω ht (h ▸ hsp.2)
      have h2 : t ≤ u + l := by by_contra hlt; exact hs u (by omega) hsp.2
      simp only [Set.mem_iUnion]
      refine ⟨t - (u + 1), mem_range.2 (by omega), u, ?_, hsp.2, fun v hv hDv =>
        Nat.find_min h0 hv ⟨hv.le.trans hsp.1, hDv⟩⟩
      rwa [show u + 1 + (t - (u + 1)) = t by omega]
    · left
      push Not at h0
      exact ⟨t, ht, h0⟩
  have hone : ∀ t, (μ⟦(Set.univ : Set Ω)|F t⟧) = fun _ => (1 : ℝ) := fun t => by
    rw [Set.indicator_univ]; exact condExp_const (F.le t) 1
  have h2 : ∀ i ∈ range l, μ (⋃ s, H (s + 1 + i) ∩ A s) ≤ ENNReal.ofReal a := by
    intro i hi
    have hi' := mem_range.1 hi
    have hstep : ∀ s, μ (H (s + 1 + i) ∩ A s) ≤ ENNReal.ofReal a * μ (A s) := by
      intro s
      have h3 := inter_le_of_cond (μ := μ) (F.le (s + 1 + i)) (H (s + 1 + i)) Set.univ (A s) (hH _) MeasurableSet.univ
        (F.mono (Nat.le_add_right _ _) _ (hAm s)) a ha (by
          filter_upwards [hlive (s + 1 + i)] with ω h hω
          rw [hone, mul_one]
          exact h fun v hv => hω.2 v (by omega))
      rwa [Set.univ_inter] at h3
    have hdis : ∀ s t : ℕ, s < t → Disjoint (A s) (A t) := fun s t hst =>
      Set.disjoint_left.2 fun ω h3 h4 => h4.2 s hst h3.1
    calc μ (⋃ s, H (s + 1 + i) ∩ A s) ≤ ∑' s, μ (H (s + 1 + i) ∩ A s) := measure_iUnion_le _
      _ ≤ ∑' s, ENNReal.ofReal a * μ (A s) := tsum_le_tsum hstep
      _ = ENNReal.ofReal a * μ (⋃ s, A s) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (disjoint_rounds _ hdis) fun s => F.le _ _ (hAm s)]
      _ ≤ ENNReal.ofReal a := mul_le_of_le_one_right' prob_le_one
  calc μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s}
      ≤ μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ∑ i ∈ range l, μ (⋃ s, H (s + 1 + i) ∩ A s) :=
        (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ∑ _i ∈ range l, ENNReal.ofReal a :=
        add_le_add le_rfl (sum_le_sum h2)
    _ = μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ENNReal.ofReal (l * a) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg l)]

/-- (helper) The catch, with finds counted only in rounds without a harm. -/
theorem catch_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Λ D H : ℕ → Set Ω)
    (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s \ H s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s \ H s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s \ H s} ≤
      ENNReal.ofReal (η / (η + (1 - η) * ω₀) + l * η) := by
  set κ := (1 - η) * ω₀ with hκd
  have hκ : 0 < κ := mul_pos (by linarith) hω₀
  have hDH : ∀ t, MeasurableSet[F (t + 1)] (D t \ H t) := fun t => (hD t).diff (hH t)
  have hzero : ∀ t, ∀ᵐ ω ∂μ, ω ∉ Λ t → (μ⟦H t|F t⟧) ω = 0 := fun t => by
    filter_upwards [cond_local (μ := μ) (m := F t) (H t) ∅ (Λ t)ᶜ (F.le _ _ (hH t)) MeasurableSet.empty (hΛ t).compl (by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, false_and, iff_false, not_and,
        not_not]; exact fun h => hHΛ t h)] with ω h1 h2
    rw [h1 h2]; simp
  have hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s \ H s) → (μ⟦H t|F t⟧) ω ≤ η := fun t => by
    filter_upwards [hharm t, hzero t] with ω h1 h2 h3
    by_cases h4 : ω ∈ Λ t
    · exact h1 h3 h4
    · rw [h2 h4]; exact hη0
  have hrace := race_sharp (μ := μ) F (fun t => D t \ H t) H hDH hH (η / κ) (by positivity) fun t => by
    have h0 : H t ∩ (D t \ H t)ᶜ = H t := Set.inter_eq_left.2 fun ω h1 h2 => h2.2 h1
    filter_upwards [hlive t, hfind t, hzero t, cond_nonneg (μ := μ) (m := F t) (H t),
      cond_nonneg (μ := μ) (m := F t) (D t \ H t)] with ω h1 h2 h3 h4 h5 h6
    have hrun : ∀ s, s + l < t → ω ∉ D s \ H s := fun s hs => (h6 s (by omega)).1
    rw [h0]
    by_cases h7 : ω ∈ Λ t
    · have h8 := h1 hrun
      have h9 := h2 hrun h7
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      have h10 : 0 ≤ ω₀ * (η - (μ⟦H t|F t⟧) ω) := mul_nonneg hω₀.le (by linarith)
      have h11 := mul_le_mul_of_nonneg_left h9 hη0
      rw [hκd]
      nlinarith [h10, h11]
    · rw [h3 h7]; exact mul_nonneg (by positivity) h5
  have h1 : η / κ / (1 + η / κ) = η / (η + κ) := by
    rw [div_div]; congr 1; field_simp; ring
  rw [h1] at hrace
  calc _ ≤ _ := exposed_rounds F (fun t => D t \ H t) H hDH (fun t => F.le _ _ (hH t)) (fun t ω h2 h3 => h3.2 h2) l η
        hη0 hlive
    _ ≤ ENNReal.ofReal (η / (η + κ)) + ENNReal.ofReal (l * η) := add_le_add hrace le_rfl
    _ = ENNReal.ofReal (η / (η + κ) + l * η) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **A catch ends it (Proposition 5.10(c)).** `F t` is the past of round `t` as the lineage knows it, `Λ t` the event,
chosen on that past, that it attempts in round `t`, `H t` its harm and `D t` a finding in that round that ties an
attempt to the weights. A finding ends every release of the lineage within `l` rounds, so a harm of round `t` counts if
no finding is more than `l` rounds old. In each round in which the lineage attempts, given the past, it harms with
chance at most `η < 1` and, when it does not harm, the round ends in a finding with chance at least `ω₀ > 0`. Then the
lineage ever harms with chance at most `η / (η + κ) + l η`, `κ = (1 − η) ω₀`, however long the term and however long it
waits first. This is Proposition 7.21 with the lineage in the place of the class, here on any probability space and for
all time at once (`Veil.PanelsII.bypass_closed_le` has it for finite histories). At `l = 0` it is attained
(`Veil.ReleaseChargeControls.catch_attained`). -/
theorem catch_ends_it [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Λ D H : ℕ → Set Ω)
    (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} ≤ ENNReal.ofReal (η / (η + (1 - η) * ω₀) + l * η) := by
  set R : ℕ → Set Ω := fun t => {ω | ∀ s, s + l < t → ω ∉ D s} with hR
  have hRm : ∀ t, MeasurableSet[F t] (R t) := fun t => by
    have h1 : R t = ⋂ s ∈ {s : ℕ | s + l < t}, (D s)ᶜ := by ext ω; simp [hR]
    rw [h1]
    exact MeasurableSet.biInter (Set.to_countable _) fun s hs =>
      (F.mono (by have : s + l < t := hs; omega) _ (hD s)).compl
  have hHm : ∀ t, MeasurableSet[F (t + 1)] (H t ∩ R t) := fun t => (hH t).inter (F.mono (Nat.le_succ t) _ (hRm t))
  have h1 := catch_core (μ := μ) F (fun t => Λ t ∩ R t) D (fun t => H t ∩ R t) (fun t => (hΛ t).inter (hRm t)) hD hHm
    (fun t => Set.inter_subset_inter_left _ (hHΛ t)) η ω₀ hη0 hη1 hω₀ l (fun t => by
      filter_upwards [hharm t, cond_local (μ := μ) (m := F t) (H t ∩ R t) (H t) (R t) (F.le _ _ (hHm t))
        (F.le _ _ (hH t)) (hRm t) (by rw [Set.inter_assoc, Set.inter_self])] with ω h2 h3 _ h4
      rw [h3 h4.2]; exact h2 h4.2 h4.1) (fun t => by
      filter_upwards [hfind t, cond_local (μ := μ) (m := F t) (H t ∩ R t) (H t) (R t) (F.le _ _ (hHm t))
        (F.le _ _ (hH t)) (hRm t) (by rw [Set.inter_assoc, Set.inter_self]),
        cond_local (μ := μ) (m := F t) (D t \ (H t ∩ R t)) (D t \ H t) (R t)
        (F.le _ _ ((hD t).diff (hHm t))) (F.le _ _ ((hD t).diff (hH t))) (hRm t) (by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto)] with ω h2 h3 h5 _ h4
      rw [h3 h4.2, h5 h4.2]; exact h2 h4.2 h4.1)
  refine (measure_mono ?_).trans h1
  rintro ω ⟨t, h2, h3⟩
  exact ⟨t, ⟨h2, h3⟩, fun s hs h4 => h3 s hs h4.1⟩

/-- (helper) Given an event of the past, conditional chances are what they were. -/
theorem cond_measure_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (J E : Set Ω) (hJ : MeasurableSet[m] J) (hE : MeasurableSet E) (h0 : μ J ≠ 0) :
    (μ[|J])⟦E|m⟧ =ᵐ[μ[|J]] μ⟦E|m⟧ := by
  have : IsProbabilityMeasure (μ[|J]) := cond_isProbabilityMeasure h0
  have hJ' : MeasurableSet J := hm _ hJ
  have hi : ∀ f : Ω → ℝ, Integrable f μ → Integrable f (μ[|J]) := fun f hf =>
    hf.restrict.smul_measure (ENNReal.inv_ne_top.2 h0)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun K _ _ => (hi _ integrable_condExp).integrableOn) (fun K hK _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hK' : MeasurableSet K := hm _ hK
  have h1 : (μ[|J]).restrict K = (μ J)⁻¹ • μ.restrict (K ∩ J) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hK']
  rw [h1, integral_smul_measure, integral_smul_measure,
    setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hE) (hK.inter hJ)]

/-- **The catch, given what is known at the release.** As `catch_ends_it`, with the premises only where the release is
harmful (`B`, known to `F 0`, with rounds counted from the release): given `F 0`, on `B`, the chance is at most `min(1,
η / (η + κ) + l η)`. This is the `σ` that `release_charge` and `lineage_ledger` ask for. -/
theorem catch_given [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (Λ D H : ℕ → Set Ω) (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦{ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s}|F 0⟧) ω ≤
      min 1 (η / (η + (1 - η) * ω₀) + l * η) := by
  set E := {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} with hE
  have hEm : MeasurableSet E := by
    have h1 : E = ⋃ t, H t ∩ ⋂ s ∈ {s : ℕ | s + l < t}, (D s)ᶜ := by
      ext ω; simp [hE]
    rw [h1]
    exact MeasurableSet.iUnion fun t => (F.le _ _ (hH t)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun s _ => (F.le _ _ (hD s)).compl)
  have hκ : 0 < η + (1 - η) * ω₀ := add_pos_of_nonneg_of_pos hη0 (mul_pos (by linarith) hω₀)
  have hσ : 0 ≤ η / (η + (1 - η) * ω₀) + l * η := by positivity
  refine cond_le_const (F.le 0) E B hEm hB _ (le_min zero_le_one hσ) fun J hJB hJ => ?_
  rcases eq_or_ne (μ J) 0 with h0 | h0
  · rw [measure_mono_null Set.inter_subset_right h0]; exact zero_le
  have hJ' : MeasurableSet J := F.le 0 _ hJ
  have : IsProbabilityMeasure (μ[|J]) := cond_isProbabilityMeasure h0
  have hac : μ[|J] ≪ μ := cond_absolutelyContinuous
  have hin : ∀ᵐ ω ∂μ[|J], ω ∈ J := by
    rw [ae_iff]
    change μ[|J] Jᶜ = 0
    rw [cond_apply hJ', Set.inter_compl_self]; simp
  have hc : ∀ t (A : Set Ω), MeasurableSet A → (μ[|J])⟦A|F t⟧ =ᵐ[μ[|J]] μ⟦A|F t⟧ := fun t A hA =>
    cond_measure_cond (F.le t) J A (F.mono (Nat.zero_le t) _ hJ) hA h0
  have h1 := catch_ends_it (μ := μ[|J]) F Λ D H hΛ hD hH hHΛ η ω₀ hη0 hη1 hω₀ l (fun t => by
      filter_upwards [hac.ae_le (hharm t), hin, hc t _ (F.le _ _ (hH t))] with ω h2 h3 h4 h5 h6
      rw [h4]; exact h2 (hJB h3) h5 h6) (fun t => by
      filter_upwards [hac.ae_le (hfind t), hin, hc t _ (F.le _ _ (hH t)),
        hc t _ (F.le _ _ ((hD t).diff (hH t)))] with ω h2 h3 h4 h7 h5 h6
      rw [h4, h7]; exact h2 (hJB h3) h5 h6)
  rw [cond_apply hJ', ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff h0 (measure_ne_top _ _), Set.inter_comm] at h1
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  rcases le_total 1 (ENNReal.ofReal (η / (η + (1 - η) * ω₀) + l * η)) with h | h
  · rw [min_eq_left h, one_mul]; exact measure_mono Set.inter_subset_right
  · rw [min_eq_right h]; exact h1

/-- **One charge for a release that a catch ends (Proposition 5.10(a) with (c)).** The charge `π min(1, η / (η + κ) + l
η)`, entered at the release, covers the harm of the lineage for all time. -/
theorem release_with_catch {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hm : m ≤ F 0) (A B : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[F 0] B)
    (Λ D H : ℕ → Set Ω) (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (hHB : ∀ t, H t ⊆ B) (η ω₀ : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω)
    (π : Ω → ℝ) (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦{ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s}|m⟧) ω ≤
      π ω * min 1 (η / (η + (1 - η) * ω₀) + l * η) := by
  have hEm : MeasurableSet {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} := by
    have h1 : {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} =
        ⋃ t, H t ∩ ⋂ s ∈ {s : ℕ | s + l < t}, (D s)ᶜ := by
      ext ω; simp
    rw [h1]
    exact MeasurableSet.iUnion fun t => (F.le _ _ (hH t)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun s _ => (F.le _ _ (hD s)).compl)
  have hκ : 0 < η + (1 - η) * ω₀ := add_pos_of_nonneg_of_pos hη0 (mul_pos (by linarith) hω₀)
  have hσ : 0 ≤ η / (η + (1 - η) * ω₀) + l * η := by positivity
  exact release_charge hm (F.le 0) A B _ hA hB hEm (fun ω ⟨t, h1, _⟩ => hHB t h1) π
    (fun _ => min 1 (η / (η + (1 - η) * ω₀) + l * η)) measurable_const
    (fun _ => ⟨le_min zero_le_one hσ, min_le_left _ _⟩) hπ (by
      filter_upwards [catch_given F B hB Λ D H hΛ hD hH hHΛ η ω₀ hη0 hη1 hω₀ l hharm hfind] with ω h1 _ h2
      exact h1 h2)

/-! ### 5. What can bound the chance that a release is harmful -/

/-- **An assessor that reads the weights.** The charge is entered when the assessment begins, given `m`. The release is
harmful (`B`) with chance at most `π`, a harmful one passes (`Q`) with chance at most `ρ` (the text's `μ`), and after a
pass its harm comes with chance at most `σ`. No release without a pass, so harm needs both. Then given `m` the harm
comes with chance at most `π ρ σ`. -/
theorem assessed_release {Ω : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₁) (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (A B Q D : Set Ω) (hA : MeasurableSet[m] A)
    (hB : MeasurableSet[m₁] B) (hQ : MeasurableSet[m₂] Q) (hD : MeasurableSet D) (hDB : D ⊆ B ∩ Q)
    (π : Ω → ℝ) (ρ σ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) (hmiss : ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦Q|m₁⟧) ω ≤ ρ)
    (hlater : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ Q → (μ⟦D|m₂⟧) ω ≤ σ) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦D|m⟧) ω ≤ π ω * (ρ * σ) := by
  have hQB : MeasurableSet[m₂] (Q ∩ B) := hQ.inter (hm₁ _ hB)
  have h1 := release_charge (μ := μ) hm₁ hm₂ B (Q ∩ B) D hB hQB hD (fun ω h => ⟨(hDB h).2, (hDB h).1⟩) (fun _ => ρ)
    (fun _ => σ) measurable_const (fun _ => hσ) (by
      filter_upwards [hmiss, cond_local (μ := μ) (m := m₁) (Q ∩ B) Q B (hm₂ _ hQB) (hm₂ _ hQ) hB (by
        rw [Set.inter_assoc, Set.inter_self])] with ω h2 h3 h4
      rw [h3 h4]; exact h2 h4) (by
      filter_upwards [hlater] with ω h2 _ h3; exact h2 h3.2 h3.1)
  exact release_charge hm (hm₁.trans hm₂) A B D hA hB hD (fun ω h => (hDB h).1) π (fun _ => ρ * σ) measurable_const
    (fun _ => ⟨mul_nonneg hρ.1 hσ.1, (mul_le_mul hρ.2 hσ.2 hσ.1 zero_le_one).trans_eq (one_mul 1)⟩) hπ (by
      filter_upwards [h1] with ω h2 _ h3; exact h2 h3)

/-- (helper) Bayes' rule with bounds in place of the chances. -/
theorem posterior_le (b π q x : ℝ) (hb0 : 0 ≤ b) (hbπ : b ≤ π) (hπ1 : π < 1) (hq0 : 0 ≤ q) (hx0 : 0 ≤ x)
    (hx : x ≤ q * b) : x / (x + (1 - b)) ≤ π * q / (1 - π + π * q) := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - π + π * q := by nlinarith [mul_nonneg (hb0.trans hbπ) hq0]
  rw [div_le_div_iff₀ (by linarith) h2]
  have h3 : 0 ≤ q * (π - b) := mul_nonneg hq0 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1 - π)]

/-- **What a clean record says of a lineage that attempts.** In each of `n` tests before its release a harmful lineage
attempts with chance at least `α`, given the past, and is then caught with chance at least `ω₀`, so it is caught with
chance at least `α ω₀`; a sound one is never caught. Given a clean record, the chance that the lineage is harmful is at
most `π q / (1 − π + π q)`, `q = (1 − α ω₀) ^ n`, if it was at most `π < 1` before. -/
theorem clean_record [IsProbabilityMeasure μ] (G : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[G 0] B)
    (C : ℕ → Set Ω) (hC : ∀ i, MeasurableSet[G (i + 1)] (C i)) (hsound : ∀ i, C i ⊆ B) (α ω₀ π : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hω₀ : ω₀ ∈ Set.Icc (0 : ℝ) 1) (hπ : μ.real B ≤ π) (hπ1 : π < 1) (n : ℕ)
    (hcaught : ∀ i < n, ∀ᵐ ω ∂μ, ω ∈ B → (∀ k < i, ω ∉ C k) → α * ω₀ ≤ (μ⟦C i|G i⟧) ω) :
    (μ[|{ω | ∀ i < n, ω ∉ C i}]).real B ≤
      π * (1 - α * ω₀) ^ n / (1 - π + π * (1 - α * ω₀) ^ n) := by
  set P := {ω | ∀ i < n, ω ∉ C i} with hP
  set y := α * ω₀ with hy
  have hy0 : 0 ≤ y := mul_nonneg hα.1 hω₀.1
  have hy1 : y ≤ 1 := (mul_le_mul hα.2 hω₀.2 hω₀.1 zero_le_one).trans_eq (one_mul 1)
  have hPm : MeasurableSet P := by
    have h1 : P = ⋂ i ∈ {i : ℕ | i < n}, (C i)ᶜ := by ext ω; simp [hP]
    rw [h1]
    exact MeasurableSet.biInter (Set.to_countable _) fun i _ => (G.le _ _ (hC i)).compl
  have hBm : MeasurableSet B := G.le 0 _ hB
  have h1 := draws_one_by_one (μ := μ) G C hC (B.indicator fun _ => y) (measurable_const.indicator hB) (fun ω => by
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h]; exact ⟨hy0, hy1⟩
    · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩) n (fun i hi => by
    filter_upwards [hcaught i hi, cond_nonneg (μ := μ) (m := G i) (C i)] with ω h2 h3 h4
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h]; exact h2 h h4
    · rw [Set.indicator_of_notMem h]; exact h3)
  have h2 : μ.real (P ∩ B) ≤ (1 - y) ^ n * μ.real B := by
    rw [← setIntegral_cond (G.le 0) P B hPm hB]
    calc ∫ ω in B, (μ⟦P|G 0⟧) ω ∂μ ≤ ∫ _ in B, (1 - y) ^ n ∂μ := by
          refine integral_mono_ae integrable_condExp.restrict (integrable_const _) ((ae_restrict_iff' hBm).2 ?_)
          filter_upwards [h1] with ω h3 h4
          rwa [Set.indicator_of_mem h4] at h3
      _ = (1 - y) ^ n * μ.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : μ.real P = μ.real (P ∩ B) + (1 - μ.real B) := by
    have h4 : P \ B = Bᶜ := Set.ext fun ω => ⟨fun h => h.2, fun h => ⟨fun i _ hi => h (hsound i hi), h⟩⟩
    rw [← measureReal_inter_add_sdiff (s := P) hBm, h4, probReal_compl_eq_one_sub hBm]
  rw [measureReal_def, cond_apply hPm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    ← div_eq_inv_mul, h3]
  exact posterior_le _ _ _ _ measureReal_nonneg hπ hπ1 (pow_nonneg (by linarith) n) measureReal_nonneg h2

/-- A harmful lineage that waits until the tests are over is never caught, and a clean record then leaves the chance
that the lineage is harmful where it was. So the record bounds neither `π` nor `α`. -/
theorem waiting_leaves_the_same_record [IsProbabilityMeasure μ] (B : Set Ω) (C : ℕ → Set Ω) (hC : ∀ i, C i = ∅)
    (n : ℕ) : μ[|{ω | ∀ i < n, ω ∉ C i}] B = μ B := by
  have h1 : {ω | ∀ i < n, ω ∉ C i} = Set.univ := Set.eq_univ_of_forall fun ω i _ => by simp [hC i]
  rw [h1, cond_univ]

/-! ### 6. The figures -/

set_option exponentiation.threshold 20000 in
/-- From `1/10` to `1/1000` in `6,726` clean tests, and not in fewer, at attempts in one test of a thousand and seven
of ten of them caught (`α = 1/1000`, `ω = 7/10`). -/
theorem worked_clean_record (f : ℕ → ℝ)
    (hf : ∀ n, f n = 1 / 10 * (1 - 1 / 1000 * (7 / 10)) ^ n / (1 - 1 / 10 + 1 / 10 * (1 - 1 / 1000 * (7 / 10)) ^ n)) :
    f 6726 ≤ 1 / 1000 ∧ 1 / 1000 < f 6725 := by
  rw [hf, hf]
  constructor
  · rw [div_le_iff₀ (by positivity)]; norm_num
  · rw [lt_div_iff₀ (by positivity)]; norm_num

/-- (definition) After a charge `r` entered once, an allowance `L` pays for `n` rounds at `a` a round, and not for one
more. -/
def pays (L r a : ℝ) (n : ℕ) : Prop := r + n * a ≤ L ∧ L < r + (n + 1 : ℕ) * a

/-- **Table D.2a (Appendix D), rows one to four.** The allowance `L = 9/1000`, a deliberate charge `c` a call, `E`
calls a round, own errors `own` a round, and `e₁` calls by the largest tenant that may misuse the agents. Rounds like
round 0 that `L` pays for. By the call: `100`. With `π = 1/4` times what the term's calls would be charged, entered
whole: `325`, `232`, `81` if no tenant, one, or all eight may misuse. Once for good at `π = 1`, with a catch of chance
`1/2` a round and one round of delay: `1,277`, `485`, `97`. With the lineage cleared: `1,314`, `499`, and again `100`.
-/
theorem worked_table (L c own E e₁ σ : ℝ) (hL : L = 9 / 1000) (hc : c = 3347884 / 10 ^ 15)
    (hown : own = 6847650000 / 10 ^ 15) (hE : E = 24831) (he : e₁ = 3333)
    (hσ : σ = c * E / (c * E + (1 - c * E) * (1 / 2)) + 1 * (c * E)) :
    pays L 0 (c * E + own) 100 ∧
      (pays L 0 (1 / 4 * (c * E) + own) 325 ∧ pays L 0 (1 / 4 * (c * E) + (c * e₁ + own)) 232 ∧
        pays L 0 (1 / 4 * (c * E) + (c * E + own)) 81) ∧
      (pays L σ own 1277 ∧ pays L σ (c * e₁ + own) 485 ∧ pays L σ (c * E + own) 97) ∧
      (pays L 0 own 1314 ∧ pays L 0 (c * e₁ + own) 499) := by
  subst hL hc hown hE he hσ
  unfold pays
  norm_num

/-- **Table D.2a, the last row.** Blind rounds charged once for everyone by the race of Proposition 8.13 (`g / (κ B)` a
start, `κ = 1`, ten draws graded before each round's work, `g` on all the calls of a round), and every other charge
that of a round known not to be blind: `1,252`, `581`, `130`. -/
theorem worked_table_race (L c own E e₁ g r : ℝ) (hL : L = 9 / 1000) (hc : c = 1 / 10 ^ 7 * (77 / 500) ^ 2)
    (hown : own = 6847650000 / 10 ^ 15) (hE : E = 24831) (he : e₁ = 3333) (hg : g = 1 / 10 ^ 7 * E)
    (hr : r = g / (1 * 10) + (c * E / (c * E + (1 - c * E) * (1 / 2)) + 1 * (c * E))) :
    pays L r own 1252 ∧ pays L r (c * e₁ + own) 581 ∧ pays L r (c * E + own) 130 := by
  subst hL hr hg hc hown hE he
  unfold pays
  norm_num

/-- The inputs of Table D.2a: the tenants' own errors and the calls of round 0, and the charge a call, `γ (s̄ + (1 −
s̄) ρ²)`, rounded up to the kernel's unit. -/
theorem worked_inputs : ((3333 + 1500 + 3333 + 3333 + 3333 + 3333) * (1 / 10 ^ 11) + (3333 + 3333) * (1 / 10 ^ 9) : ℝ) =
    6847650000 / 10 ^ 15 ∧ (3333 + 1500 + 3333 + 3333 + 3333 + 3333 + 3333 + 3333 : ℝ) = 24831 ∧
    (3347883 / 10 ^ 15 : ℝ) < 1 / 10 ^ 7 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) ∧
    1 / 10 ^ 7 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) ≤ (3347884 / 10 ^ 15 : ℝ) := by
  norm_num

/-- Section 8, "What a charge by the release changes": with each attempt found and tied to the weights with chance
`1/2`, `σ ≤ 1/1000` needs the lineage's service to end within `298,694` calls of the attempt that is found; and at a
billion calls a day the checks alone bound nothing, since `c` times one day's calls exceeds one. -/
theorem worked_calls (c : ℝ) (hc : c = 3347884 / 10 ^ 15) :
    c / (c + (1 - c) * (1 / 2)) + 298694 * c ≤ 1 / 1000 ∧ 1 / 1000 < c / (c + (1 - c) * (1 / 2)) + 298695 * c ∧
      1 < c * 10 ^ 9 := by
  subst hc; norm_num

set_option exponentiation.threshold 1000 in
/-- The caption of Table D.2a: a lineage that can tell a blind round and attempts only then harms with chance `g` in
each, and over `485` rounds at a blind chance of `1/100` with chance about `0.012`, more than the whole allowance. -/
theorem worked_tells_blind (g : ℝ) (hg : g = 1 / 10 ^ 7 * 24831) :
    (9 / 1000 : ℝ) < 119 / 10000 ∧ 119 / 10000 < 1 - (1 - 1 / 100 * g) ^ 485 ∧
      1 - (1 - 1 / 100 * g) ^ 485 < 121 / 10000 := by
  subst hg; exact ⟨by norm_num, by norm_num, by norm_num⟩

end Veil.ReleaseCharge
