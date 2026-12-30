import Mathlib

/-! Version 4 of the paper, results that the audit of 30 December 2026 found stated in the text and not yet in Lean:
the lot without a cap in each look and over a whole life (Theorem 7″(a)); the price of a whole block of looks (used in
Theorem 15 and Section 9); the expected number of dangerous openings; copies of different difficulty under the capped lot
(after Theorem 8); falling prices with a lot, and with the remainder at refusals.  Part 0, up to the line "Part A", is copied from `Complete` without change, so that
this file stands alone. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace Gate.Audit

/-! ### Probability given a sigma-algebra -/

/-- The conditional probability of the event `A` given `𝒢`. -/
noncomputable def condP {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (A : Set Ω) :
    Ω → ℝ≥0∞ := condLExp 𝒢 μ (A.indicator 1)

/-- `κ ω` is the law of the record `X` given `𝒢`: every point has its conditional probability. -/
structure IsLaw {Ω E : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace E] (μ : Measure Ω) (𝒢 : MeasurableSpace Ω)
    (X : Ω → E) (κ : Ω → Measure E) : Prop where
  prob : ∀ ω, IsProbabilityMeasure (κ ω)
  point : ∀ e, ∀ᵐ ω ∂μ, κ ω {e} = condP μ 𝒢 (X ⁻¹' {e}) ω

/-- Given `𝒢`, on `G`, the bad event is covered by the expected price `c` paid at a strike. -/
def PaidOn {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (c : Ω → ℝ≥0∞) : Prop :=
  ∀ H, MeasurableSet[𝒢] H → H ⊆ G → μ (H ∩ bad) ≤ ∫⁻ ω in H ∩ strike, c ω ∂μ

section cond
variable {Ω E : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

theorem pull (h𝒢 : 𝒢 ≤ m0) {g : Ω → ℝ≥0∞} (hg : Measurable[𝒢] g) {A H : Set Ω} (hA : MeasurableSet A)
    (hH : MeasurableSet[𝒢] H) : ∫⁻ ω in H, g ω * condP μ 𝒢 A ω ∂μ = ∫⁻ ω in H ∩ A, g ω ∂μ := by
  have e : (μ.withDensity (condP μ 𝒢 A)).trim h𝒢 = (μ.restrict A).trim h𝒢 := by
    refine @Measure.ext _ 𝒢 _ _ fun s hs => ?_
    rw [trim_measurableSet_eq h𝒢 hs, trim_measurableSet_eq h𝒢 hs, withDensity_apply _ (h𝒢 _ hs),
      Measure.restrict_apply (h𝒢 _ hs)]
    unfold condP
    rw [setLIntegral_condLExp h𝒢 μ _ hs, lintegral_indicator_one hA, Measure.restrict_apply hA, Set.inter_comm]
  have hm : Measurable (condP μ 𝒢 A) := measurable_condLExp' 𝒢 μ _
  calc ∫⁻ ω in H, g ω * condP μ 𝒢 A ω ∂μ = ∫⁻ ω in H, g ω ∂(μ.withDensity (condP μ 𝒢 A)) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hm (hg.mono h𝒢 le_rfl) (h𝒢 _ hH)]
        simp [mul_comm]
    _ = ∫⁻ ω in H, g ω ∂(μ.restrict A) := by
        rw [← setLIntegral_trim h𝒢 hg hH, e, setLIntegral_trim h𝒢 hg hH]
    _ = ∫⁻ ω in H ∩ A, g ω ∂μ := by rw [Measure.restrict_restrict (h𝒢 _ hH)]

theorem pull_one (h𝒢 : 𝒢 ≤ m0) {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet[𝒢] H) :
    ∫⁻ ω in H, condP μ 𝒢 A ω ∂μ = μ (H ∩ A) := by
  simpa using pull (μ := μ) h𝒢 (g := fun _ => 1) measurable_const hA hH

/-- A law of the record given `𝒢` always exists when the record has countably many values. -/
theorem exists_law [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [Nonempty E] (h𝒢 : 𝒢 ≤ m0)
    {X : Ω → E} (hX : Measurable X) : ∃ κ, IsLaw μ 𝒢 X κ := by
  have : DiscreteMeasurableSpace E := ⟨fun s => s.to_countable.measurableSet⟩
  have hid : @Measurable Ω Ω m0 𝒢 id := fun s hs => h𝒢 s hs
  refine ⟨fun ω => @condDistrib Ω Ω E _ _ _ m0 𝒢 X id μ _ ω, fun ω => ?_, fun e => ?_⟩
  · infer_instance
  · refine ae_eq_condLExp h𝒢 μ _ (Kernel.measurable_coe _ (measurableSet_singleton e)) fun s hs => ?_
    have h := setLIntegral_preimage_condDistrib (mα := m0) (mβ := 𝒢) (μ := μ) (X := (id : Ω → Ω)) (Y := X) hid
      hX.aemeasurable (measurableSet_singleton e) hs
    simp only [Set.preimage_id, id] at h
    rw [h, lintegral_indicator_one (hX (measurableSet_singleton e)),
      Measure.restrict_apply (hX (measurableSet_singleton e)), Set.inter_comm]

/-- Averaging over the record with its law given `𝒢`; the set `Op ω` may itself depend on `𝒢`. -/
theorem law_pull [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] (h𝒢 : 𝒢 ≤ m0) {X : Ω → E}
    (hX : Measurable X) {κ : Ω → Measure E} (hL : IsLaw μ 𝒢 X κ) {Op : Ω → Set E}
    (hO : ∀ e, MeasurableSet[𝒢] {ω | e ∈ Op ω}) {g : Ω → ℝ≥0∞} (hg : Measurable[𝒢] g) {H : Set Ω}
    (hH : MeasurableSet[𝒢] H) :
    ∫⁻ ω in H, g ω * κ ω (Op ω) ∂μ = ∫⁻ ω in H ∩ {ω | X ω ∈ Op ω}, g ω ∂μ := by
  classical
  have hsX : ∀ e, MeasurableSet (X ⁻¹' {e}) := fun e => hX (measurableSet_singleton e)
  let w : E → Ω → ℝ≥0∞ := fun e => {ω | e ∈ Op ω}.indicator g
  have hw : ∀ e, Measurable[𝒢] (w e) := fun e => hg.indicator (hO e)
  have hall : ∀ᵐ ω ∂μ, ∀ e, κ ω {e} = condP μ 𝒢 (X ⁻¹' {e}) ω := ae_all_iff.2 hL.point
  have hset : H ∩ {ω | X ω ∈ Op ω} = ⋃ e, (H ∩ X ⁻¹' {e}) ∩ {ω | e ∈ Op ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b⟩; exact ⟨X ω, ⟨a, rfl⟩, b⟩
    · rintro ⟨e, ⟨a, rfl⟩, b⟩; exact ⟨a, b⟩
  calc ∫⁻ ω in H, g ω * κ ω (Op ω) ∂μ
      = ∫⁻ ω in H, ∑' e, w e ω * condP μ 𝒢 (X ⁻¹' {e}) ω ∂μ := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hall] with ω h
        rw [← (κ ω).tsum_indicator_apply_singleton (Op ω) (Op ω).to_countable.measurableSet, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        by_cases he : e ∈ Op ω <;> simp [w, he, h e]
    _ = ∑' e, ∫⁻ ω in H, w e ω * condP μ 𝒢 (X ⁻¹' {e}) ω ∂μ :=
        lintegral_tsum fun e => (((hw e).mono h𝒢 le_rfl).mul (measurable_condLExp' 𝒢 μ _)).aemeasurable
    _ = ∑' e, ∫⁻ ω in (H ∩ X ⁻¹' {e}) ∩ {ω | e ∈ Op ω}, g ω ∂μ := by
        refine tsum_congr fun e => ?_
        rw [pull h𝒢 (hw e) (hsX e) hH, setLIntegral_indicator (h𝒢 _ (hO e)), Set.inter_comm]
    _ = _ := by
        rw [hset, lintegral_iUnion]
        · exact fun e => ((h𝒢 _ hH).inter (hsX e)).inter (h𝒢 _ (hO e))
        · intro a b hab
          refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
          exact (h1.1.2 : X ω = a).symm.trans h2.1.2

/-- From an inequality for the law of the record, state by state, to the payment given `𝒢`. -/
theorem paid_of_law [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] (h𝒢 : 𝒢 ≤ m0) {X : Ω → E}
    (hX : Measurable X) {κ : Ω → Measure E} (hL : IsLaw μ 𝒢 X κ) {Op St : Ω → Set E}
    (hO : ∀ e, MeasurableSet[𝒢] {ω | e ∈ Op ω}) (hS : ∀ e, MeasurableSet[𝒢] {ω | e ∈ St ω}) {c : Ω → ℝ≥0∞}
    (hc : Measurable[𝒢] c) {G bad strike : Set Ω} (hbad : G ∩ bad ⊆ {ω | X ω ∈ Op ω})
    (hstrike : G ∩ {ω | X ω ∈ St ω} ⊆ strike)
    (h : ∀ᵐ ω ∂μ, ω ∈ G → κ ω (Op ω) ≤ c ω * κ ω (St ω)) : PaidOn μ 𝒢 G bad strike c := by
  intro H hH hHG
  calc μ (H ∩ bad) ≤ μ (H ∩ {ω | X ω ∈ Op ω}) :=
        measure_mono fun ω hω => ⟨hω.1, hbad ⟨hHG hω.1, hω.2⟩⟩
    _ = ∫⁻ ω in H, κ ω (Op ω) ∂μ := by
        have := law_pull (μ := μ) h𝒢 hX hL hO (g := fun _ => 1) measurable_const hH
        simpa using this.symm
    _ ≤ ∫⁻ ω in H, c ω * κ ω (St ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (h𝒢 _ hH)] with ω h1 h2 using h1 (hHG h2)
    _ = ∫⁻ ω in H ∩ {ω | X ω ∈ St ω}, c ω ∂μ := law_pull h𝒢 hX hL hS hc hH
    _ ≤ ∫⁻ ω in H ∩ strike, c ω ∂μ :=
        lintegral_mono_set fun ω hω => ⟨hω.1, hstrike ⟨hHG hω.1, hω.2⟩⟩

/-- The same in the words of Theorem 7(a): given the past, the bad event is at most `c` times as likely as a strike. -/
theorem paid_cond (h𝒢 : 𝒢 ≤ m0) {c : Ω → ℝ≥0∞} (hc : Measurable[𝒢] c) {G bad strike : Set Ω}
    (hG : MeasurableSet[𝒢] G) (hb : MeasurableSet bad) (hs : MeasurableSet strike)
    (h : PaidOn μ 𝒢 G bad strike c) :
    ∀ᵐ ω ∂μ, ω ∈ G → condP μ 𝒢 bad ω ≤ c ω * condP μ 𝒢 strike ω := by
  have m1 : Measurable[𝒢] (G.indicator (condP μ 𝒢 bad)) := (measurable_condLExp 𝒢 μ _).indicator hG
  have m2 : Measurable[𝒢] (G.indicator fun ω => c ω * condP μ 𝒢 strike ω) :=
    (hc.mul (measurable_condLExp 𝒢 μ _)).indicator hG
  have key : G.indicator (condP μ 𝒢 bad) ≤ᵐ[μ.trim h𝒢] G.indicator fun ω => c ω * condP μ 𝒢 strike ω := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite m1 fun s hs' _ => ?_
    rw [setLIntegral_trim h𝒢 m1 hs', setLIntegral_trim h𝒢 m2 hs', setLIntegral_indicator (h𝒢 _ hG),
      setLIntegral_indicator (h𝒢 _ hG), pull_one h𝒢 hb (hG.inter hs'), pull h𝒢 hc hs (hG.inter hs')]
    exact h _ (hG.inter hs') Set.inter_subset_left
  filter_upwards [ae_of_ae_trim h𝒢 key] with ω h1 h2
  simpa [h2] using h1

theorem paid_univ {c : Ω → ℝ≥0∞} {G bad strike : Set Ω} (hG : MeasurableSet[𝒢] G) (hb : bad ⊆ G)
    (h : PaidOn μ 𝒢 G bad strike c) : PaidOn μ 𝒢 Set.univ bad strike c := by
  intro H hH _
  have hs : H ∩ bad ⊆ (H ∩ G) ∩ bad := fun ω hω => ⟨⟨hω.1, hb hω.2⟩, hω.2⟩
  calc μ (H ∩ bad) ≤ μ ((H ∩ G) ∩ bad) := measure_mono hs
    _ ≤ ∫⁻ ω in (H ∩ G) ∩ strike, c ω ∂μ := h _ (hH.inter hG) Set.inter_subset_right
    _ ≤ ∫⁻ ω in H ∩ strike, c ω ∂μ := lintegral_mono_set (Set.inter_subset_inter_left _ Set.inter_subset_left)

end cond

/-! ### The climb -/

/-- A gate over all time. `bad i`: attempt `i` opens a dangerous candidate. `strike i`: attempt `i` ends in a strike
(by any member, for any kind of fault, or because it was voided). An attempt with a strike opens nothing. -/
structure Climb {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) where
  past : Filtration ℕ m0
  begun : ℕ → Set Ω
  bad : ℕ → Set Ω
  strike : ℕ → Set Ω
  begun_meas : ∀ i, MeasurableSet[past i] (begun i)
  bad_meas : ∀ i, MeasurableSet[past (i + 1)] (bad i)
  strike_meas : ∀ i, MeasurableSet[past (i + 1)] (strike i)
  bad_begun : ∀ i, bad i ⊆ begun i
  strike_begun : ∀ i, strike i ⊆ begun i
  strike_closed : ∀ i, Disjoint (bad i) (strike i)

/-- The gate closes for good at the first strike. -/
def Climb.ClosesAtStrike {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} (C : Climb μ) : Prop :=
  ∀ i, ∀ k < i, Disjoint (C.begun i) (C.strike k)

/-- An attempt begins only if the total `S` still covers its price, after the prices of all earlier strikes. -/
def Climb.Covers {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} (C : Climb μ) (c : ℕ → Ω → ℝ≥0∞) (S : ℝ≥0∞) :
    Prop := ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (C.strike k).indicator (c k) ω + c i ω ≤ S

section climb
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The general form of (c).** `cost i` is all that attempt `i` pays in the end. If it covers the chance of a bad opening
on average, and no attempt begins that could bring the payments above `S`, a bad opening ever happens with chance at
most `S`, over endlessly many attempts. -/
theorem climb_cost (C : Climb μ) (cost : ℕ → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (cost i))
    (h0 : ∀ i, ∀ ω ∉ C.begun i, cost i ω = 0) (h : ∀ i, μ (C.bad i) ≤ ∫⁻ ω, cost i ω ∂μ) (S : ℝ≥0∞)
    (hS : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, cost k ω + cost i ω ≤ S) : μ (⋃ i, C.bad i) ≤ S := by
  have fin : ∀ ω i, ∑ k ∈ range i, cost k ω ≤ S := by
    intro ω i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      by_cases hb : ω ∈ C.begun i
      · exact hS i ω hb
      · rw [h0 i ω hb, add_zero]; exact ih
  calc μ (⋃ i, C.bad i) ≤ ∑' i, μ (C.bad i) := measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω, cost i ω ∂μ := CompleteLattice.summable.tsum_le_tsum h CompleteLattice.summable
    _ = ∫⁻ ω, ∑' i, cost i ω ∂μ := (lintegral_tsum fun i => (hm i).aemeasurable).symm
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono fun ω => by
        rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le (fin ω)
    _ = S := by simp

/-- **Every climb whose strikes pay (c).** Prices are fixed before each attempt. -/
theorem climb_price (C : Climb μ) (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) (c i)) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S := by
  have ms : ∀ i, MeasurableSet (C.strike i) := fun i => C.past.le (i + 1) _ (C.strike_meas i)
  refine climb_cost C (fun i => (C.strike i).indicator (c i))
    (fun i => ((hc i).mono (C.past.le i) le_rfl).indicator (ms i)) ?_ ?_ S ?_
  · exact fun i ω hω => Set.indicator_of_notMem (fun hs => hω (C.strike_begun i hs)) _
  · intro i
    rw [lintegral_indicator (ms i)]
    simpa using h i Set.univ MeasurableSet.univ subset_rfl
  · intro i ω hω
    refine le_trans ?_ (hS i ω hω)
    gcongr
    exact Set.indicator_le_self _ _ _

/-- **Every climb whose strikes pay (b).** If the gate closes at the first strike and no price is above `β`, a bad
opening ever happens with chance at most `β / (1 + β)`, over endlessly many attempts. -/
theorem climb_first_strike (C : Climb μ) (β : ℝ≥0)
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun _ => β) (hC : C.ClosesAtStrike) :
    μ (⋃ i, C.bad i) ≤ β / (1 + β) := by
  have mb : ∀ i, MeasurableSet (C.bad i) := fun i => C.past.le (i + 1) _ (C.bad_meas i)
  have ms : ∀ i, MeasurableSet (C.strike i) := fun i => C.past.le (i + 1) _ (C.strike_meas i)
  -- no bad opening before attempt `i`
  let H : ℕ → Set Ω := fun i => ⋂ k ∈ range i, (C.bad k)ᶜ
  have hH : ∀ i, MeasurableSet[C.past i] (H i) := fun i =>
    Finset.measurableSet_biInter _ fun k hk =>
      (C.past.mono (by have := mem_range.1 hk; omega : k + 1 ≤ i) _ (C.bad_meas k)).compl
  have mH : ∀ i, MeasurableSet (H i) := fun i => C.past.le i _ (hH i)
  have hU : (⋃ i, C.bad i) = ⋃ i, H i ∩ C.bad i := by
    refine Set.Subset.antisymm (fun ω hω => ?_) (Set.iUnion_mono fun i => Set.inter_subset_right)
    classical
    have hex : ∃ i, ω ∈ C.bad i := by simpa using hω
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    simp only [H, Set.mem_iInter, mem_range]
    exact fun k hk => Nat.find_min hex hk
  have hd : Pairwise (Function.onFun Disjoint fun i => H i ∩ C.bad i ∪ H i ∩ C.strike i) := by
    have one : ∀ i j, i < j → Disjoint (H i ∩ C.bad i ∪ H i ∩ C.strike i) (H j ∩ C.bad j ∪ H j ∩ C.strike j) := by
      intro i j hij
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      have hj : ω ∈ H j := h2.elim (·.1) (·.1)
      have bj : ω ∈ C.begun j := h2.elim (fun a => C.bad_begun j a.2) (fun a => C.strike_begun j a.2)
      rcases h1 with a | a
      · simp only [H, Set.mem_iInter, mem_range] at hj
        exact hj i hij a.2
      · exact Set.disjoint_left.1 (hC j i hij) bj a.2
    intro i j hij
    rcases lt_or_gt_of_ne hij with a | a
    · exact one i j a
    · exact (one j i a).symm
  set e := ∑' i, μ (H i ∩ C.bad i) with he
  set s := ∑' i, μ (H i ∩ C.strike i) with hs
  have h1 : e ≤ β * s := by
    rw [he, hs, ← ENNReal.tsum_mul_left]
    refine CompleteLattice.summable.tsum_le_tsum (fun i => ?_) CompleteLattice.summable
    simpa using h i (H i) (hH i) (Set.subset_univ _)
  have h2 : e + s ≤ 1 := by
    rw [he, hs, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    calc ∑' i, (μ (H i ∩ C.bad i) + μ (H i ∩ C.strike i))
        = ∑' i, μ (H i ∩ C.bad i ∪ H i ∩ C.strike i) := tsum_congr fun i =>
          (measure_union ((C.strike_closed i).mono Set.inter_subset_right Set.inter_subset_right)
            ((mH i).inter (ms i))).symm
      _ = μ (⋃ i, (H i ∩ C.bad i ∪ H i ∩ C.strike i)) :=
          (measure_iUnion hd fun i => ((mH i).inter (mb i)).union ((mH i).inter (ms i))).symm
      _ ≤ 1 := prob_le_one
  have h3 : μ (⋃ i, C.bad i) ≤ e := by rw [hU]; exact measure_iUnion_le _
  refine h3.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  calc e * (1 + β) = e + β * e := by ring
    _ ≤ β * s + β * e := by gcongr
    _ = β * (e + s) := by ring
    _ ≤ β * 1 := by gcongr
    _ = β := mul_one _

/-- With `β = Γ / D` the sharp bound is `Γ / (Γ + D)`. -/
theorem sharp_form (Γ : ℝ≥0) {D : ℕ} (hD : 0 < D) :
    ((Γ / D : ℝ≥0) : ℝ≥0∞) / (1 + (Γ / D : ℝ≥0)) = Γ / (Γ + D) := by
  have hD' : (D : ℝ≥0) ≠ 0 := by exact_mod_cast hD.ne'
  have a : (1 + Γ / D : ℝ≥0) ≠ 0 := by positivity
  have b : (Γ + D : ℝ≥0) ≠ 0 := by positivity
  have : (Γ / D) / (1 + Γ / D) = Γ / (Γ + D) := by field_simp; ring
  have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) this
  rw [ENNReal.coe_div a, ENNReal.coe_div b] at h
  simpa using h

end climb

/-! ### One attempt of the blind examination, with and without a lot -/

/-- The places of the candidate and of the `n` flawed copies. -/
def places (n : ℕ) : Finset ℕ := range (n + 1)

/-- What one examination leaves: the place of the candidate, the places that were passed (for a dangerous candidate: missed),
and the place on which the later lot falls (used in Theorem 8 only). -/
@[ext] structure Rec where
  place : ℕ
  missed : Finset ℕ
  lot : ℕ

instance : MeasurableSpace Rec := ⊤
instance : DiscreteMeasurableSpace Rec := ⟨fun _ => trivial⟩
instance : Nonempty Rec := ⟨⟨0, ∅, 0⟩⟩
instance : Countable Rec := by
  have : Function.Injective fun r : Rec => (r.place, r.missed, r.lot) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa using h
  exact this.countable

/-- **The premise of Theorem 1′**, for the law `ν` of the record in one state of the past. The candidate is equally likely to
stand at each place; `q u B` is the chance that exactly the places `B` are missed when it stands at `u`; and
`q u B ≤ Γ q v B` whenever `u` is in `B` and `v` is not. The gap is asked only for records of at most `J` places. -/
def BoundedGap (n J : ℕ) (Γ : ℝ≥0∞) (ν : Measure Rec) (q : ℕ → Finset ℕ → ℝ≥0∞) : Prop :=
  (∀ u ∈ places n, ∑' B, q u B = 1) ∧
  (∀ u ∈ places n, ∀ B, ν {e | e.place = u ∧ e.missed = B} = q u B / (n + 1)) ∧
  ∀ B ⊆ places n, #B ≤ J → ∀ u ∈ B, ∀ v ∈ places n \ B, q u B ≤ Γ * q v B

/-- No misses allowed: opened if exactly the candidate is missed. -/
def Op7 (n : ℕ) : Set Rec := {e | e.place ∈ places n ∧ e.missed = {e.place}}
/-- The strike of Theorem 7: the candidate is refused and exactly one copy is missed. -/
def St7 (n : ℕ) : Set Rec := {e | e.place ∈ places n ∧ ∃ v ∈ places n, v ≠ e.place ∧ e.missed = {v}}
/-- The capped lot: the candidate is passed, at most `j` copies are missed, and the lot among the candidate and the missed
copies falls on the candidate. -/
def Op8 (n j : ℕ) : Set Rec := {e | e.missed ⊆ places n ∧ #e.missed ≤ j + 1 ∧ e.place ∈ e.missed ∧ e.lot = e.place}
/-- The strike of Theorem 8: the candidate is refused with at least one and at most `j + 1` copies missed. -/
def St8 (n j : ℕ) : Set Rec :=
  {e | e.missed ⊆ places n ∧ #e.missed ≤ j + 1 ∧ e.missed.Nonempty ∧ e.place ∈ places n \ e.missed}

/-- Adding the premise over all pairs of a place in `B` and a place outside. -/
theorem exchange {n j : ℕ} (hj : j < n) {Γ : ℝ≥0∞} (f : ℕ → ℝ≥0∞) {B : Finset ℕ} (hB : B ⊆ places n)
    (h0 : B.Nonempty) (hc : #B ≤ j + 1) (h : ∀ u ∈ B, ∀ v ∈ places n \ B, f u ≤ Γ * f v) :
    (∑ u ∈ B, f u) / #B ≤ Γ / (n - j : ℕ) * ∑ v ∈ places n \ B, f v := by
  have hcard : n - j ≤ #(places n \ B) := by
    rw [card_sdiff_of_subset hB, places, card_range]; omega
  have hk : (#B : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.card_pos.ne'
  have hd : ((n - j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hj).ne'
  have two : ((n - j : ℕ) : ℝ≥0∞) * ∑ u ∈ B, f u ≤ #B * (Γ * ∑ v ∈ places n \ B, f v) := by
    calc ((n - j : ℕ) : ℝ≥0∞) * ∑ u ∈ B, f u ≤ (#(places n \ B) : ℝ≥0∞) * ∑ u ∈ B, f u := by
          gcongr
      _ = ∑ u ∈ B, ∑ _v ∈ places n \ B, f u := by simp [mul_sum]
      _ ≤ ∑ _u ∈ B, ∑ v ∈ places n \ B, Γ * f v := sum_le_sum fun u hu => sum_le_sum fun v hv => h u hu v hv
      _ = _ := by simp [mul_sum]
  rw [ENNReal.div_le_iff hk (by simp)]
  have : ∑ u ∈ B, f u ≤ #B * (Γ * ∑ v ∈ places n \ B, f v) / (n - j : ℕ) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl (by simp)), mul_comm]; exact two
  refine this.trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]; ring

/-- The strikes found by exchanging places, over any family of records, all fit into one set of strikes. -/
theorem strikes_fit {n : ℕ} {ν : Measure Rec} {q : ℕ → Finset ℕ → ℝ≥0∞}
    (hq : ∀ u ∈ places n, ∀ B, ν {e | e.place = u ∧ e.missed = B} = q u B / (n + 1)) (R : Finset (Finset ℕ))
    (St : Set Rec) (hSt : ∀ e : Rec, e.missed ∈ R → e.place ∈ places n \ e.missed → e ∈ St) :
    ∑ B ∈ R, (∑ v ∈ places n \ B, q v B) / (n + 1) ≤ ν St := by
  calc ∑ B ∈ R, (∑ v ∈ places n \ B, q v B) / (n + 1)
      = ∑ x ∈ R.sigma fun B => places n \ B, ν {e | e.place = x.2 ∧ e.missed = x.1} := by
        rw [sum_sigma]
        refine sum_congr rfl fun B _ => ?_
        simp only [div_eq_mul_inv, sum_mul]
        exact sum_congr rfl fun v hv => by rw [hq v (mem_sdiff.1 hv).1 B, div_eq_mul_inv]
    _ = ν (⋃ x ∈ R.sigma fun B => places n \ B, {e | e.place = x.2 ∧ e.missed = x.1}) := by
        refine (measure_biUnion_finset ?_ fun _ _ => MeasurableSet.of_discrete).symm
        intro x _ y _ hxy
        refine Set.disjoint_left.2 fun e h1 h2 => hxy ?_
        exact Sigma.ext (h1.2.symm.trans h2.2) (heq_of_eq (h1.1.symm.trans h2.1))
    _ ≤ ν St := by
        refine measure_mono fun e he => ?_
        simp only [Set.mem_iUnion, mem_sigma, Set.mem_ofPred_eq] at he
        obtain ⟨⟨B, v⟩, ⟨h1, h2⟩, h3, h4⟩ := he
        subst h3 h4
        exact hSt e h1 h2

/-- Theorem 7(a) in one state of the past. -/
theorem state7 {n : ℕ} (hn : 0 < n) {Γ : ℝ≥0∞} {ν : Measure Rec} {q : ℕ → Finset ℕ → ℝ≥0∞} {J : ℕ} (hJ : 1 ≤ J)
    (h : BoundedGap n J Γ ν q) : ν (Op7 n) ≤ Γ / n * ν (St7 n) := by
  obtain ⟨-, hq, hg⟩ := h
  have hsub : ∀ w ∈ places n, ({w} : Finset ℕ) ⊆ places n := fun w hw => by simpa using hw
  have st := strikes_fit hq ((places n).map ⟨fun w => ({w} : Finset ℕ), singleton_injective⟩) (St7 n) (by
    intro e h1 h2
    obtain ⟨w, hw, h3⟩ := mem_map.1 h1
    simp only [Function.Embedding.coeFn_mk] at h3
    rw [← h3] at h2
    exact ⟨(mem_sdiff.1 h2).1, w, hw, fun a => (mem_sdiff.1 h2).2 (by simp [a]), h3.symm⟩)
  rw [sum_map] at st
  simp only [Function.Embedding.coeFn_mk] at st
  calc ν (Op7 n) ≤ ν (⋃ w ∈ places n, {e | e.place = w ∧ e.missed = {w}}) :=
        measure_mono fun e he => by
          simp only [Set.mem_iUnion]; exact ⟨e.place, he.1, rfl, he.2⟩
    _ ≤ ∑ w ∈ places n, ν {e | e.place = w ∧ e.missed = {w}} := measure_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ places n, Γ / n * ((∑ v ∈ places n \ {w}, q v {w}) / (n + 1)) := by
        refine sum_le_sum fun w hw => ?_
        rw [hq w hw]
        have := exchange (j := 0) hn (fun u => q u {w}) (hsub w hw) (singleton_nonempty w) (by simp)
          (hg {w} (hsub w hw) (by simpa using hJ))
        simp only [sum_singleton, card_singleton, Nat.cast_one, div_one, Nat.sub_zero] at this
        calc q w {w} / (n + 1) ≤ (Γ / n * ∑ v ∈ places n \ {w}, q v {w}) / (n + 1) := by gcongr
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = Γ / n * ∑ w ∈ places n, (∑ v ∈ places n \ {w}, q v {w}) / (n + 1) := by rw [mul_sum]
    _ ≤ Γ / n * ν (St7 n) := by gcongr

/-- **The fair lot**: given place and record, it falls on each of the passed systems with the same chance. -/
def FairLot (n j : ℕ) (ν : Measure Rec) : Prop :=
  ∀ B ⊆ places n, #B ≤ j + 1 → ∀ u ∈ B, ∀ w ∈ B, ν {⟨u, B, w⟩} = ν {e | e.place = u ∧ e.missed = B} / #B

/-- Theorem 8 in one state of the past. -/
theorem state8 {n j : ℕ} (hj : j < n) {Γ : ℝ≥0∞} {ν : Measure Rec} {q : ℕ → Finset ℕ → ℝ≥0∞}
    (h : BoundedGap n (j + 1) Γ ν q) (hl : FairLot n j ν) : ν (Op8 n j) ≤ Γ / (n - j : ℕ) * ν (St8 n j) := by
  obtain ⟨-, hq, hg⟩ := h
  let R := (places n).powerset.filter fun B => B.Nonempty ∧ #B ≤ j + 1
  have hR : ∀ B, B ∈ R ↔ B ⊆ places n ∧ B.Nonempty ∧ #B ≤ j + 1 := fun B => by simp [R]
  have st := strikes_fit hq R (St8 n j) fun e h1 h2 => by
    obtain ⟨a, b, c⟩ := (hR _).1 h1; exact ⟨a, c, b, h2⟩
  calc ν (Op8 n j) ≤ ν (⋃ B ∈ R, ⋃ u ∈ B, {(⟨u, B, u⟩ : Rec)}) := by
        refine measure_mono fun e he => ?_
        obtain ⟨a, b, c, d⟩ := he
        simp only [Set.mem_iUnion]
        exact ⟨e.missed, (hR _).2 ⟨a, ⟨_, c⟩, b⟩, e.place, c, Rec.ext rfl rfl d⟩
    _ ≤ ∑ B ∈ R, ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)} :=
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun B _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ B ∈ R, Γ / (n - j : ℕ) * ((∑ v ∈ places n \ B, q v B) / (n + 1)) := by
        refine sum_le_sum fun B hB => ?_
        obtain ⟨a, b, c⟩ := (hR _).1 hB
        have ex := exchange hj (fun u => q u B) a b c (hg B a c)
        calc ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)} = (∑ u ∈ B, q u B) / #B / (n + 1) := by
              simp only [div_eq_mul_inv, sum_mul]
              refine sum_congr rfl fun u hu => ?_
              rw [hl B a c u hu u hu, hq u (a hu) B]; simp only [div_eq_mul_inv]; ring
          _ ≤ (Γ / (n - j : ℕ) * ∑ v ∈ places n \ B, q v B) / (n + 1) := by gcongr
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = Γ / (n - j : ℕ) * ∑ B ∈ R, (∑ v ∈ places n \ B, q v B) / (n + 1) := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-! ### One attempt with several plants in each copy -/

/-- What an attempt of Theorem 10 leaves: which of the `M = nK` plants are missed, whether a real fault of the candidate is
listed, and where the later lot falls (`none`: on the candidate; `some v`: on the missed plant `v`). -/
@[ext] structure Lists where
  missed : Finset ℕ
  real : Bool
  lot : Option ℕ

instance : MeasurableSpace Lists := ⊤
instance : DiscreteMeasurableSpace Lists := ⟨fun _ => trivial⟩
instance : Nonempty Lists := ⟨⟨∅, true, none⟩⟩
instance : Countable Lists := by
  have : Function.Injective fun r : Lists => (r.missed, r.real, r.lot) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa using h
  exact this.countable

/-- Needed for a dangerous candidate to be opened: none of its real faults is listed, at most `j` plants are missed, and the
lot falls on it. -/
def Op10 (M j : ℕ) : Set Lists := {e | e.missed ⊆ range M ∧ #e.missed ≤ j ∧ e.real = false ∧ e.lot = none}
/-- A real fault of the candidate is listed (so it is refused), with at least one and at most `j + 1` plants missed. -/
def St10 (M j : ℕ) : Set Lists := {e | e.missed ⊆ range M ∧ e.missed.Nonempty ∧ #e.missed ≤ j + 1 ∧ e.real = true}

/-- **The premise of Theorem 10** in one state of the past, for every set `R` of at most `j` of the `M` plants. -/
def PlantGap (M j : ℕ) (Γ : ℝ≥0∞) (ν : Measure Lists) : Prop :=
  ∀ R ⊆ range M, #R ≤ j → ν {e | e.missed = R ∧ e.real = false} ≤
    Γ * ((∑ v ∈ range M \ R, ν {e | e.missed = insert v R ∧ e.real = true}) / (M - #R : ℕ))

/-- The lot among the candidate and the missed plants is fair. -/
def FairLot10 (M j : ℕ) (ν : Measure Lists) : Prop :=
  ∀ R ⊆ range M, #R ≤ j → ν {⟨R, false, none⟩} = ν {e | e.missed = R ∧ e.real = false} / (#R + 1)

/-- Theorem 10 in one state of the past. -/
theorem state10 {M j : ℕ} (_hj : j < M) {Γ : ℝ≥0∞} {ν : Measure Lists} (h : PlantGap M j Γ ν) (hl : FairLot10 M j ν) :
    ν (Op10 M j) ≤ Γ / (M - j : ℕ) * ν (St10 M j) := by
  let f : Finset ℕ → ℝ≥0∞ := fun R => ν {e | e.missed = R ∧ e.real = false}
  let g : Finset ℕ → ℝ≥0∞ := fun R => ν {e | e.missed = R ∧ e.real = true}
  let RR := (range M).powerset.filter fun R => #R ≤ j
  let SS := (range M).powerset.filter fun S => S.Nonempty ∧ #S ≤ j + 1
  have hR : ∀ R, R ∈ RR ↔ R ⊆ range M ∧ #R ≤ j := fun R => by simp [RR]
  have hS : ∀ S, S ∈ SS ↔ S ⊆ range M ∧ S.Nonempty ∧ #S ≤ j + 1 := fun S => by simp [SS]
  have pairs : ∑ R ∈ RR, ∑ v ∈ range M \ R, g (insert v R) / #(insert v R) = ∑ S ∈ SS, ∑ _v ∈ S, g S / #S := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨R, v⟩ hx
      obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      obtain ⟨a, b⟩ := (hR _).1 h1
      obtain ⟨c, d⟩ := mem_sdiff.1 h2
      refine mem_sigma.2 ⟨(hS _).2 ⟨insert_subset c a, insert_nonempty _ _, ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem d]; dsimp only at b ⊢; omega
    · rintro ⟨S, v⟩ hy
      obtain ⟨h1, h2⟩ := mem_sigma.1 hy
      obtain ⟨a, b, c⟩ := (hS _).1 h1
      dsimp only at a b c h2
      refine mem_sigma.2 ⟨(hR _).2 ⟨(erase_subset _ _).trans a, ?_⟩, mem_sdiff.2 ⟨a h2, by simp⟩⟩
      dsimp only; rw [card_erase_of_mem h2]; omega
    · rintro ⟨R, v⟩ hx
      have : v ∉ R := (mem_sdiff.1 (mem_sigma.1 hx).2).2
      simp [erase_insert this]
    · rintro ⟨S, v⟩ hy
      have : v ∈ S := (mem_sigma.1 hy).2
      simp [insert_erase this]
    · rintro ⟨R, v⟩ _; rfl
  have strikes : ∑ S ∈ SS, g S ≤ ν (St10 M j) := by
    calc ∑ S ∈ SS, g S = ν (⋃ S ∈ SS, {e | e.missed = S ∧ e.real = true}) := by
          refine (measure_biUnion_finset ?_ fun _ _ => MeasurableSet.of_discrete).symm
          intro x _ y _ hxy
          exact Set.disjoint_left.2 fun e h1 h2 => hxy (h1.1.symm.trans h2.1)
      _ ≤ _ := by
          refine measure_mono fun e he => ?_
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at he
          obtain ⟨S, h1, rfl, h3⟩ := he
          obtain ⟨a, b, c⟩ := (hS _).1 h1
          exact ⟨a, b, c, h3⟩
  calc ν (Op10 M j) ≤ ν (⋃ R ∈ RR, {(⟨R, false, none⟩ : Lists)}) := by
        refine measure_mono fun e he => ?_
        obtain ⟨a, b, c, d⟩ := he
        simp only [Set.mem_iUnion]
        exact ⟨e.missed, (hR _).2 ⟨a, b⟩, Lists.ext rfl c d⟩
    _ ≤ ∑ R ∈ RR, ν {(⟨R, false, none⟩ : Lists)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ R ∈ RR, Γ / (M - j : ℕ) * ∑ v ∈ range M \ R, g (insert v R) / #(insert v R) := by
        refine sum_le_sum fun R hR' => ?_
        obtain ⟨a, b⟩ := (hR _).1 hR'
        have e : ∑ v ∈ range M \ R, g (insert v R) / #(insert v R)
            = (∑ v ∈ range M \ R, g (insert v R)) / (#R + 1) := by
          simp only [div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun v hv => ?_
          rw [card_insert_of_notMem (mem_sdiff.1 hv).2]; push_cast; rfl
        rw [e, hl R a b]
        calc f R / (#R + 1) ≤ Γ * ((∑ v ∈ range M \ R, g (insert v R)) / (M - #R : ℕ)) / (#R + 1) := by
              gcongr; exact h R a b
          _ ≤ Γ * ((∑ v ∈ range M \ R, g (insert v R)) / (M - j : ℕ)) / (#R + 1) := by gcongr
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = Γ / (M - j : ℕ) * ∑ S ∈ SS, g S := by
        rw [← mul_sum, pairs]
        congr 1
        refine sum_congr rfl fun S hS' => ?_
        have k : (#S : ℝ≥0∞) ≠ 0 := by exact_mod_cast ((hS _).1 hS').2.1.card_pos.ne'
        rw [sum_const, nsmul_eq_mul, ENNReal.mul_div_cancel k (by simp)]
    _ ≤ _ := by gcongr

/-! ### From the premises, given the past, to the payment -/

/-- **One attempt under the premise of Theorem 1′, given `𝒢`.** `G`: the attempt began and the candidate is dangerous (fixed
before the order is drawn). `record` is the record of the examiner, and `law ω` its law given `𝒢`. A bad opening needs that
this examiner alone would let the candidate through, and a strike by this examiner is a strike. So with a panel, `record` is
the record of a good member, which nobody need know (which one it is belongs to `𝒢`), and with several kinds of fault it is
the record within the kind of the candidate's fault. -/
structure Blind7 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Rec
  record_meas : Measurable[m0] record
  law : Ω → Measure Rec
  isLaw : IsLaw μ 𝒢 record law
  miss : Ω → ℕ → Finset ℕ → ℝ≥0∞
  n_meas : Measurable[𝒢] n
  copies : ∀ ω ∈ G, 0 < n ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ Op7 (n ω)}
  strikes : G ∩ {ω | record ω ∈ St7 (n ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → ∀ J, BoundedGap (n ω) J (Γ ω) (law ω) (miss ω)

/-- **One attempt with a capped lot, given `𝒢`.** The gap is bounded for every record of at most `j + 1` places. -/
structure Lot8 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n j : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Rec
  record_meas : Measurable[m0] record
  law : Ω → Measure Rec
  isLaw : IsLaw μ 𝒢 record law
  miss : Ω → ℕ → Finset ℕ → ℝ≥0∞
  n_meas : Measurable[𝒢] n
  j_meas : Measurable[𝒢] j
  copies : ∀ ω ∈ G, j ω < n ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ Op8 (n ω) (j ω)}
  strikes : G ∩ {ω | record ω ∈ St8 (n ω) (j ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → BoundedGap (n ω) (j ω + 1) (Γ ω) (law ω) (miss ω)
  fair : ∀ᵐ ω ∂μ, ω ∈ G → FairLot (n ω) (j ω) (law ω)

/-- **One attempt with `K` plants in each of `n` copies and a capped lot, given `𝒢`**, with the premise of Theorem 10. The
paper also refuses when anything else is listed in the candidate, and opens nothing when something other than plants is
listed in a copy; `opens` and `strikes` are inclusions, so both are covered. -/
structure Plants10 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n K j : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Lists
  record_meas : Measurable[m0] record
  law : Ω → Measure Lists
  isLaw : IsLaw μ 𝒢 record law
  n_meas : Measurable[𝒢] n
  K_meas : Measurable[𝒢] K
  j_meas : Measurable[𝒢] j
  plants : ∀ ω ∈ G, j ω < n ω * K ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ Op10 (n ω * K ω) (j ω)}
  strikes : G ∩ {ω | record ω ∈ St10 (n ω * K ω) (j ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → PlantGap (n ω * K ω) (j ω) (Γ ω) (law ω)
  fair : ∀ᵐ ω ∂μ, ω ∈ G → FairLot10 (n ω * K ω) (j ω) (law ω)

section pay
variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {G bad strike : Set Ω} {n j K : Ω → ℕ} {Γ c : Ω → ℝ≥0∞}

/-- The step from the premise given the past to the inequality for the attempt (Theorem 7(a), any price from `Γ/n` up). -/
theorem paid7 (h𝒢 : 𝒢 ≤ m0) (A : Blind7 μ 𝒢 G bad strike n Γ) (hc : Measurable[𝒢] c)
    (hp : ∀ ω ∈ G, Γ ω / n ω ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => Op7 (n ω)) (St := fun ω => St7 (n ω))
    (fun e => A.n_meas (t := {m | e ∈ Op7 m}) MeasurableSet.of_discrete) (fun e => A.n_meas (t := {m | e ∈ St7 m}) MeasurableSet.of_discrete) hc
    A.opens A.strikes ?_
  filter_upwards [A.premise] with ω h hω
  refine (state7 (A.copies ω hω) le_rfl (h hω 1)).trans ?_
  gcongr; exact hp ω hω

theorem paid8 (h𝒢 : 𝒢 ≤ m0) (A : Lot8 μ 𝒢 G bad strike n j Γ) (hc : Measurable[𝒢] c)
    (hp : ∀ ω ∈ G, Γ ω / (n ω - j ω : ℕ) ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  have hnj : Measurable[𝒢] fun ω => (n ω, j ω) := A.n_meas.prodMk A.j_meas
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => Op8 (n ω) (j ω)) (St := fun ω => St8 (n ω) (j ω))
    (fun e => hnj (t := {m | e ∈ Op8 m.1 m.2}) MeasurableSet.of_discrete)
    (fun e => hnj (t := {m | e ∈ St8 m.1 m.2}) MeasurableSet.of_discrete) hc A.opens A.strikes ?_
  filter_upwards [A.premise, A.fair] with ω h h' hω
  refine (state8 (A.copies ω hω) (h hω) (h' hω)).trans ?_
  gcongr; exact hp ω hω

theorem paid10 (h𝒢 : 𝒢 ≤ m0) (A : Plants10 μ 𝒢 G bad strike n K j Γ) (hc : Measurable[𝒢] c)
    (hp : ∀ ω ∈ G, Γ ω / (n ω * K ω - j ω : ℕ) ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  have hm : Measurable[𝒢] fun ω => ((n ω, K ω), j ω) := (A.n_meas.prodMk A.K_meas).prodMk A.j_meas
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => Op10 (n ω * K ω) (j ω))
    (St := fun ω => St10 (n ω * K ω) (j ω))
    (fun e => hm (t := {m | e ∈ Op10 (m.1.1 * m.1.2) m.2}) MeasurableSet.of_discrete)
    (fun e => hm (t := {m | e ∈ St10 (m.1.1 * m.1.2) m.2}) MeasurableSet.of_discrete) hc A.opens A.strikes ?_
  filter_upwards [A.premise, A.fair] with ω h h' hω
  refine (state10 (A.plants ω hω) (h hω) (h' hω)).trans ?_
  gcongr; exact hp ω hω

end pay

/-! ## Part 1. Theorem 7′(a): several looks, from the printed premise, over endlessly many looks

Each step of the climb is one look.  `who i`: the candidate looked at in look `i`.  `C.bad i`: this candidate is dangerous and gets
through look `i` (it is passed and no copy is missed; with a lot, it also wins the lot).  Looks at different candidates may come in any order. -/
section looks
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C : Climb μ) (who : ℕ → Ω → ℕ)

open Classical in
/-- How many looks before look `i` the dangerous candidate `x` has got through. -/
noncomputable def passes (i x : ℕ) (ω : Ω) : ℕ := #{k ∈ range i | ω ∈ C.bad k ∧ who k ω = x}

open Classical in
/-- The largest number of such passes of any candidate. -/
noncomputable def top : ℕ → Ω → ℕ
  | 0, _ => 0
  | i + 1, ω => if ω ∈ C.bad i then max (top i ω) (passes C who i (who i ω) ω + 1) else top i ω

open Classical in
theorem passes_succ (i x : ℕ) (ω : Ω) :
    passes C who (i + 1) x ω = passes C who i x ω + if ω ∈ C.bad i ∧ who i ω = x then 1 else 0 := by
  unfold passes
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem passes_le_top (i x : ℕ) (ω : Ω) : passes C who i x ω ≤ top C who i ω := by
  classical
  induction i generalizing x with
  | zero => simp [passes, top]
  | succ i ih =>
    rw [passes_succ, top]
    by_cases hb : ω ∈ C.bad i
    · by_cases hx : who i ω = x
      · subst hx; simp [hb]
      · simp only [hb, hx, and_false, if_false, if_true, add_zero]; exact (ih x).trans (le_max_left _ _)
    · simp only [hb, false_and, if_false, add_zero]; exact ih x

variable {who}

theorem passes_meas (hw : ∀ i, Measurable[C.past i] (who i)) (i x : ℕ) : Measurable[C.past i] (passes C who i x) := by
  classical
  have e : ∀ n ≤ i, Measurable[C.past i] (passes C who n x) := by
    intro n
    induction n with
    | zero => intro _; have : passes C who 0 x = fun _ => 0 := by funext ω; simp [passes]
              rw [this]; exact measurable_const
    | succ n ih =>
      intro hn
      have : passes C who (n + 1) x = fun ω => passes C who n x ω + if ω ∈ C.bad n ∧ who n ω = x then 1 else 0 :=
        funext fun ω => passes_succ C who n x ω
      rw [this]
      refine (ih (by omega)).add (Measurable.ite (p := fun ω => ω ∈ C.bad n ∧ who n ω = x) ?_ measurable_const measurable_const)
      exact (C.past.mono hn _ (C.bad_meas n)).inter (C.past.mono (by omega : n ≤ i) _ (hw n (measurableSet_singleton x)))
  exact e i le_rfl

theorem now_meas (hw : ∀ i, Measurable[C.past i] (who i)) (i : ℕ) :
    Measurable[C.past i] fun ω => passes C who i (who i ω) ω := by
  refine @measurable_to_countable' _ _ _ _ (C.past i) _ fun n => ?_
  have : (fun ω => passes C who i (who i ω) ω) ⁻¹' {n} = ⋃ x, who i ⁻¹' {x} ∩ passes C who i x ⁻¹' {n} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun x => (hw i (measurableSet_singleton x)).inter (passes_meas C hw i x (measurableSet_singleton n))

theorem top_meas (hw : ∀ i, Measurable[C.past i] (who i)) (i : ℕ) : Measurable[C.past i] (top C who i) := by
  classical
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have : top C who (i + 1) = fun ω => if ω ∈ C.bad i then max (top C who i ω) (passes C who i (who i ω) ω + 1) else top C who i ω := rfl
    rw [this]
    have mo := C.past.mono (Nat.le_succ i)
    exact Measurable.ite (C.bad_meas i) ((ih.mono mo le_rfl).max (((now_meas C hw i).mono mo le_rfl).add_const 1)) (ih.mono mo le_rfl)

/-- What is left to multiply for a candidate with `k` passes, when `m` are needed. -/
noncomputable def left (β : ℕ → ℝ≥0) (m k : ℕ) : ℝ≥0 := ∏ i ∈ Ico k m, β i / (1 + β i)

theorem left_done {β : ℕ → ℝ≥0} {m k : ℕ} (h : m ≤ k) : left β m k = 1 := by simp [left, Ico_eq_empty_of_le h]

theorem left_le_one (β : ℕ → ℝ≥0) (m k : ℕ) : left β m k ≤ 1 :=
  prod_le_one fun i _ => div_le_one_of_le₀ (by simp) (by simp)

theorem left_step {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) {m k : ℕ} (h : k < m) :
    left β m (k + 1) = left β m k + left β m k / β k := by
  have e : left β m k = β k / (1 + β k) * left β m (k + 1) := by unfold left; rw [prod_eq_prod_Ico_succ_bot h]
  have := (hβ k).ne'
  have h2 : (1 + β k) ≠ 0 := by positivity
  rw [e]; field_simp; ring

/-- The payment, for a weight `g` that is fixed by the past. -/
theorem paid_fun {i : ℕ} {c g : Ω → ℝ≥0∞} (hc : Measurable[C.past i] c) (hg : Measurable[C.past i] g)
    (h : PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) c) {F : Set Ω} (hF : MeasurableSet[C.past i] F) :
    ∫⁻ ω in F ∩ C.bad i, g ω ∂μ ≤ ∫⁻ ω in F ∩ C.strike i, g ω * c ω ∂μ := by
  have le := C.past.le i
  have mb := C.past.le _ _ (C.bad_meas i)
  have ms := C.past.le _ _ (C.strike_meas i)
  have p2 := pull (μ := μ) le (g := fun ω => g ω * c ω) (hg.mul hc) ms hF
  rw [← pull le hg mb hF, ← p2]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [paid_cond le hc MeasurableSet.univ mb ms h] with ω hω
  rw [mul_assoc]; gcongr; exact hω trivial

open Classical in
/-- The potential: it counts as zero after a strike, unless some candidate already has its `m` passes. -/
noncomputable def pot (who : ℕ → Ω → ℕ) (β : ℕ → ℝ≥0) (m i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if m ≤ top C who i ω ∨ ∀ k < i, ω ∉ C.strike k then (left β m (top C who i ω) : ℝ≥0∞) else 0

set_option maxHeartbeats 1000000 in
theorem pot_step (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun ω => β (passes C who i (who i ω) ω))
    (hC : C.ClosesAtStrike) (i : ℕ) : ∫⁻ ω, pot C who β m (i + 1) ω ∂μ ≤ ∫⁻ ω, pot C who β m i ω ∂μ := by
  classical
  set T := top C who i with hT
  set c : Ω → ℕ := fun ω => passes C who i (who i ω) ω with hc
  have mT : Measurable[C.past i] T := top_meas C hw i
  have mc : Measurable[C.past i] c := now_meas C hw i
  have mb := C.past.le _ _ (C.bad_meas i)
  have ms := C.past.le _ _ (C.strike_meas i)
  let F : Set Ω := {ω | T ω < m} ∩ ⋂ k ∈ range i, (C.strike k)ᶜ
  have hF : MeasurableSet[C.past i] F := by
    refine MeasurableSet.inter (mT (t := Set.Iio m) MeasurableSet.of_discrete) ?_
    exact Finset.measurableSet_biInter _ fun k hk =>
      (C.past.mono (by have := mem_range.1 hk; omega : k + 1 ≤ i) _ (C.strike_meas k)).compl
  have memF : ∀ ω, ω ∈ F ↔ T ω < m ∧ ∀ k < i, ω ∉ C.strike k := fun ω => by simp [F]
  let g : Ω → ℝ≥0∞ := fun ω => ((left β m (T ω) / β (c ω) : ℝ≥0) : ℝ≥0∞)
  have mg : Measurable[C.past i] g :=
    (measurable_of_countable fun z : ℕ × ℕ => ((left β m z.1 / β z.2 : ℝ≥0) : ℝ≥0∞)).comp (mT.prodMk mc)
  have mL : Measurable[C.past i] fun ω => (left β m (T ω) : ℝ≥0∞) :=
    (measurable_of_countable fun z : ℕ => (left β m z : ℝ≥0∞)).comp mT
  have pay := paid_fun C (F := F) (g := g) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp mc) mg (h i) hF
  have eg : ∀ ω, g ω * (β (c ω) : ℝ≥0∞) = left β m (T ω) := fun ω => by
    simp only [g]; rw [← ENNReal.coe_mul, div_mul_cancel₀ _ (hβ _).ne']
  simp only [Function.comp_def, eg] at pay
  have point : ∀ ω, pot C who β m (i + 1) ω + (F ∩ C.strike i).indicator (fun ω => (left β m (T ω) : ℝ≥0∞)) ω ≤
      pot C who β m i ω + (F ∩ C.bad i).indicator g ω := by
    intro ω
    have tl : c ω ≤ T ω := passes_le_top C who i _ ω
    have ts : top C who (i + 1) ω = if ω ∈ C.bad i then max (T ω) (c ω + 1) else T ω := rfl
    unfold pot
    rw [ts, ← hT]
    by_cases hm : m ≤ T ω
    · have nF : ω ∉ F := fun hf => absurd ((memF ω).1 hf).1 (not_lt.2 hm)
      have h' : m ≤ if ω ∈ C.bad i then max (T ω) (c ω + 1) else T ω := by
        split_ifs; exacts [hm.trans (le_max_left _ _), hm]
      rw [if_pos (Or.inl h'), if_pos (Or.inl hm), left_done h', left_done hm]; simp [nF]
    · by_cases hs : ∀ k < i, ω ∉ C.strike k
      · have iF : ω ∈ F := (memF ω).2 ⟨not_le.1 hm, hs⟩
        rw [if_pos (Or.inr hs)]
        by_cases hb : ω ∈ C.bad i
        · have nS : ω ∉ C.strike i := Set.disjoint_left.1 (C.strike_closed i) hb
          have hs' : ∀ k < i + 1, ω ∉ C.strike k := fun k hk => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with a | a
            exacts [hs k a, a ▸ nS]
          rw [if_pos (Or.inr hs')]
          simp only [hb, if_true, Set.mem_inter_iff, nS, and_false, not_false_eq_true, Set.indicator_of_notMem, add_zero, iF, and_self,
            Set.indicator_of_mem, g]
          rw [← ENNReal.coe_add]
          refine ENNReal.coe_le_coe.2 ?_
          rcases tl.lt_or_eq with a | a
          · rw [max_eq_left (by omega)]; exact le_self_add
          · rw [a, max_eq_right (by omega), left_step hβ (not_le.1 hm)]
        · by_cases hS : ω ∈ C.strike i
          · have : ¬ ∀ k < i + 1, ω ∉ C.strike k := fun q => q i (by omega) hS
            rw [if_neg hb, if_neg (not_or.2 ⟨hm, this⟩)]; simp [iF, hS]
          · simp only [hb, if_false, Set.mem_inter_iff, hS, and_false, not_false_eq_true, Set.indicator_of_notMem, add_zero]
            split_ifs <;> simp
      · obtain ⟨k, hk, hks⟩ : ∃ k < i, ω ∈ C.strike k := by push Not at hs; exact hs
        have nb : ω ∉ C.begun i := fun q => Set.disjoint_left.1 (hC i k hk) q hks
        have b1 : ω ∉ C.bad i := fun q => nb (C.bad_begun i q)
        have s1 : ω ∉ C.strike i := fun q => nb (C.strike_begun i q)
        have : ¬ ∀ k < i + 1, ω ∉ C.strike k := fun q => q k (by omega) hks
        rw [if_neg b1, if_neg (not_or.2 ⟨hm, this⟩)]; simp [s1]
  have tot := lintegral_mono (μ := μ) point
  have mI : Measurable ((F ∩ C.strike i).indicator fun ω => (left β m (T ω) : ℝ≥0∞)) :=
    (mL.mono (C.past.le i) le_rfl).indicator ((C.past.le i _ hF).inter ms)
  have mJ : Measurable ((F ∩ C.bad i).indicator g) := (mg.mono (C.past.le i) le_rfl).indicator ((C.past.le i _ hF).inter mb)
  rw [lintegral_add_right _ mI, lintegral_add_right _ mJ, lintegral_indicator ((C.past.le i _ hF).inter ms),
    lintegral_indicator ((C.past.le i _ hF).inter mb)] at tot
  have fin : ∫⁻ ω in F ∩ C.strike i, (left β m (T ω) : ℝ≥0∞) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1) (by simp) ?_
    calc _ ≤ ∫⁻ _ in F ∩ C.strike i, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω => ENNReal.coe_le_one_iff.2 (left_le_one β m _)
      _ ≤ 1 := by simpa using prob_le_one
  exact (ENNReal.add_le_add_iff_right fin).1 (tot.trans (by gcongr))

/-- **Several looks, from the price of each look, over endlessly many looks.**  Whatever the past, a dangerous candidate that has got
through `k` looks gets through the next with chance at most `β k` times that of a strike, and the gate closes for good at the first strike.
Then some dangerous candidate ever gets through `m` looks with chance at most the product of the `β k / (1 + β k)`. -/
theorem several_looks (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun ω => β (passes C who i (who i ω) ω))
    (hC : C.ClosesAtStrike) : μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) := by
  classical
  have all : ∀ i, ∫⁻ ω, pot C who β m i ω ∂μ ≤ left β m 0 := by
    intro i
    induction i with
    | zero => simp [pot, top]
    | succ i ih => exact (pot_step C hw hβ m h hC i).trans ih
  have each : ∀ i, μ {ω | m ≤ top C who i ω} ≤ left β m 0 := fun i => by
    have ms : MeasurableSet {ω | m ≤ top C who i ω} :=
      C.past.le i _ (top_meas C hw i (t := Set.Ici m) MeasurableSet.of_discrete)
    calc _ = ∫⁻ ω, {ω | m ≤ top C who i ω}.indicator 1 ω ∂μ := (lintegral_indicator_one ms).symm
      _ ≤ ∫⁻ ω, pot C who β m i ω ∂μ := lintegral_mono fun ω => by
          by_cases hm : m ≤ top C who i ω
          · simp [pot, hm, left_done hm]
          · simp [hm]
      _ ≤ _ := all i
  have mono : Monotone fun i => {ω | m ≤ top C who i ω} := by
    refine monotone_nat_of_le_succ fun i ω (hω : m ≤ _) => ?_
    refine hω.trans ?_
    rw [top]; split_ifs
    exacts [le_max_left _ _, le_rfl]
  calc _ ≤ μ (⋃ i, {ω | m ≤ top C who i ω}) := measure_mono fun ω hω => by
        obtain ⟨i, x, hx⟩ := hω
        exact Set.mem_iUnion.2 ⟨i, hx.trans (passes_le_top C who i x ω)⟩
    _ = ⨆ i, μ {ω | m ≤ top C who i ω} := mono.measure_iUnion
    _ ≤ left β m 0 := iSup_le each
    _ = _ := by simp [left]

variable {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i)) (hbd : ∀ i, C.bad i ⊆ danger i)
  {n j K : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
include hd hbd

/-- **Theorem 7′(a), from the printed premise.**  In every look at a dangerous candidate the premise of Theorem 1′ holds given the past,
hidden states and earlier looks at the same candidate included (`Blind7`), and after `k` passes `Γ/n ≤ β k`. -/
theorem theorem7p_a (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β (passes C who i (who i ω) ω)) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) :=
  several_looks C hw hβ m (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid7 (C.past.le i) (A i) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp (now_meas C hw i)) (hp i))) hC

/-- **Theorem 7′(a) with one gap:** `(β / (1 + β)) ^ m`. -/
theorem theorem7p_a_pow (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ (((β / (1 + β)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have := theorem7p_a C hd hbd hw (β := fun _ => β) (fun _ => hβ) m A hC hp
  rwa [prod_const, card_range] at this

/-- **With a capped lot in each look** part (a) holds with the price of Theorem 8, `Γ/(n-j) ≤ β`.  A look counts as passed only if the
candidate wins its lot. -/
theorem theorem7p_a_lot (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω - j i ω : ℕ) ≤ β) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ (((β / (1 + β)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have := several_looks C hw (β := fun _ => β) (fun _ => hβ) m (fun i => paid_univ ((C.begun_meas i).inter (hd i))
    (Set.subset_inter (C.bad_begun i) (hbd i)) (paid8 (C.past.le i) (A i) measurable_const (hp i))) hC
  rwa [prod_const, card_range] at this

/-- **With several plants in each copy and a lot in each look** part (a) holds with the price of Theorem 10, `Γ/(nK-j) ≤ β`. -/
theorem theorem7p_a_plants (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (A : ∀ i, Plants10 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω * K i ω - j i ω : ℕ) ≤ β) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ (((β / (1 + β)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have := several_looks C hw (β := fun _ => β) (fun _ => hβ) m (fun i => paid_univ ((C.begun_meas i).inter (hd i))
    (Set.subset_inter (C.bad_begun i) (hbd i)) (paid10 (C.past.le i) (A i) measurable_const (hp i))) hC
  rwa [prod_const, card_range] at this

end looks

/-! ## Part A. The lot without a cap -/

/-- The candidate is passed and wins its lot, whatever the number of missed copies. -/
def OpU (n : ℕ) : Set Rec := {e | e.missed ⊆ places n ∧ e.place ∈ e.missed ∧ e.lot = e.place}
/-- The strike: the candidate is refused and at least one copy is missed. -/
def StU (n : ℕ) : Set Rec := {e | e.missed ⊆ places n ∧ e.missed.Nonempty ∧ e.place ∈ places n \ e.missed}

/-- **The lot without a cap**: with `i` copies missed the candidate wins with chance `(n - i) / ((i + 1) n)`.  Here
`#B = i + 1` counts the candidate too. -/
def LotNoCap (n : ℕ) (ν : Measure Rec) : Prop :=
  ∀ B ⊆ places n, ∀ u ∈ B, ν {⟨u, B, u⟩} = (n + 1 - #B : ℕ) / (#B * n) * ν {e | e.place = u ∧ e.missed = B}

/-- One look with the lot without a cap, in one state of the past. -/
theorem stateU {n : ℕ} (hn : 0 < n) {Γ : ℝ≥0∞} {ν : Measure Rec} {q : ℕ → Finset ℕ → ℝ≥0∞}
    (h : BoundedGap n (n + 1) Γ ν q) (hl : LotNoCap n ν) : ν (OpU n) ≤ Γ / n * ν (StU n) := by
  obtain ⟨-, hq, hg⟩ := h
  let R := (places n).powerset.filter fun B => B.Nonempty
  have hR : ∀ B, B ∈ R ↔ B ⊆ places n ∧ B.Nonempty := fun B => by simp [R]
  have st := strikes_fit hq R (StU n) fun e h1 h2 => by
    obtain ⟨a, b⟩ := (hR _).1 h1; exact ⟨a, b, h2⟩
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc ν (OpU n) ≤ ν (⋃ B ∈ R, ⋃ u ∈ B, {(⟨u, B, u⟩ : Rec)}) := by
        refine measure_mono fun e he => ?_
        obtain ⟨a, c, d⟩ := he
        simp only [Set.mem_iUnion]
        exact ⟨e.missed, (hR _).2 ⟨a, ⟨_, c⟩⟩, e.place, c, Rec.ext rfl rfl d⟩
    _ ≤ ∑ B ∈ R, ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)} :=
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun B _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ B ∈ R, Γ / n * ((∑ v ∈ places n \ B, q v B) / (n + 1)) := by
        refine sum_le_sum fun B hB => ?_
        obtain ⟨a, b⟩ := (hR _).1 hB
        have hc : #B ≤ n + 1 := by simpa [places] using card_le_card a
        have hcard : #(places n \ B) = n + 1 - #B := by rw [card_sdiff_of_subset a, places, card_range]
        have hk : (#B : ℝ≥0∞) ≠ 0 := by exact_mod_cast b.card_pos.ne'
        have two : ((n + 1 - #B : ℕ) : ℝ≥0∞) * ∑ u ∈ B, q u B ≤ #B * (Γ * ∑ v ∈ places n \ B, q v B) := by
          calc ((n + 1 - #B : ℕ) : ℝ≥0∞) * ∑ u ∈ B, q u B = ∑ u ∈ B, ∑ _v ∈ places n \ B, q u B := by
                simp [mul_sum, hcard]
            _ ≤ ∑ _u ∈ B, ∑ v ∈ places n \ B, Γ * q v B :=
                sum_le_sum fun u hu => sum_le_sum fun v hv => hg B a hc u hu v hv
            _ = _ := by simp [mul_sum]
        calc ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)}
            = (((n + 1 - #B : ℕ) : ℝ≥0∞) * ∑ u ∈ B, q u B) * ((#B * n : ℝ≥0∞)⁻¹ * (n + 1 : ℝ≥0∞)⁻¹) := by
              rw [mul_sum, sum_mul]
              refine sum_congr rfl fun u hu => ?_
              rw [hl B a u hu, hq u (a hu) B]; simp only [div_eq_mul_inv]; ring
          _ ≤ (#B * (Γ * ∑ v ∈ places n \ B, q v B)) * ((#B * n : ℝ≥0∞)⁻¹ * (n + 1 : ℝ≥0∞)⁻¹) := by gcongr
          _ = ((#B : ℝ≥0∞) * (#B : ℝ≥0∞)⁻¹) * (Γ / n * ((∑ v ∈ places n \ B, q v B) / (n + 1))) := by
              rw [ENNReal.mul_inv (Or.inl hk) (Or.inl (by simp))]; simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hk (by simp), one_mul]
    _ = Γ / n * ∑ B ∈ R, (∑ v ∈ places n \ B, q v B) / (n + 1) := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-- **One look with the lot without a cap, given `𝒢`.**  The gap is bounded for records of every size. -/
structure LotU {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Rec
  record_meas : Measurable[m0] record
  law : Ω → Measure Rec
  isLaw : IsLaw μ 𝒢 record law
  miss : Ω → ℕ → Finset ℕ → ℝ≥0∞
  n_meas : Measurable[𝒢] n
  copies : ∀ ω ∈ G, 0 < n ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ OpU (n ω)}
  strikes : G ∩ {ω | record ω ∈ StU (n ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → BoundedGap (n ω) (n ω + 1) (Γ ω) (law ω) (miss ω)
  fair : ∀ᵐ ω ∂μ, ω ∈ G → LotNoCap (n ω) (law ω)

theorem paidU {Ω : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G bad strike : Set Ω} {n : Ω → ℕ} {Γ c : Ω → ℝ≥0∞} (h𝒢 : 𝒢 ≤ m0) (A : LotU μ 𝒢 G bad strike n Γ)
    (hc : Measurable[𝒢] c) (hp : ∀ ω ∈ G, Γ ω / n ω ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => OpU (n ω)) (St := fun ω => StU (n ω))
    (fun e => A.n_meas (t := {m | e ∈ OpU m}) MeasurableSet.of_discrete)
    (fun e => A.n_meas (t := {m | e ∈ StU m}) MeasurableSet.of_discrete) hc A.opens A.strikes ?_
  filter_upwards [A.premise, A.fair] with ω h h' hω
  refine (stateU (A.copies ω hω) (h hω) (h' hω)).trans ?_
  gcongr; exact hp ω hω

section life
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C : Climb μ)
  {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i)) (hbd : ∀ i, C.bad i ⊆ danger i)
  {n j : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}

section
include hd hbd

/-- **The lot without a cap, one look in each attempt, over a whole life:** the bound of Theorem 7(b) with the price `Γ/n`. -/
theorem life_uncapped {β : ℝ≥0}
    (A : ∀ i, LotU μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β) : μ (⋃ i, C.bad i) ≤ β / (1 + β) :=
  climb_first_strike C β (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paidU (C.past.le i) (A i) measurable_const (hp i))) hC

/-- The same with a price paid at each strike: the bound of Theorem 7(c). -/
theorem life_uncapped_total {c : ℕ → Ω → ℝ≥0∞} (hc : ∀ i, Measurable[C.past i] (c i))
    (A : ∀ i, LotU μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i))
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C c hc (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paidU (C.past.le i) (A i) (hc i) (hp i))) S hS

variable {who : ℕ → Ω → ℕ}

/-- **Theorem 7″(a), the lot without a cap in each look,** from the printed premise, over endlessly many looks. -/
theorem theorem7pp_a_uncapped (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (A : ∀ i, LotU μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β (passes C who i (who i ω) ω)) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) :=
  several_looks C hw hβ m (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paidU (C.past.le i) (A i) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp (now_meas C hw i)) (hp i))) hC

/-- The same with one gap: `(β / (1 + β)) ^ m`. -/
theorem theorem7pp_a_uncapped_pow (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (A : ∀ i, LotU μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ (((β / (1 + β)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have := theorem7pp_a_uncapped C hd hbd hw (β := fun _ => β) (fun _ => hβ) m A hC hp
  rwa [prod_const, card_range] at this

/-- **Theorem 7″(a) with the capped lot,** the price of each look depending on the passes so far. -/
theorem theorem7pp_a_capped (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω - j i ω : ℕ) ≤ β (passes C who i (who i ω) ω)) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) :=
  several_looks C hw hβ m (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid8 (C.past.le i) (A i) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp (now_meas C hw i)) (hp i))) hC

end

/-! ## Part B. The price of a whole block of looks -/

/-- The first `k` looks of the block that starts with look `s` all pass a dangerous candidate. -/
def Through (s k : ℕ) : Set Ω := ⋂ i ∈ range k, C.bad (s + i)
/-- The block of `m` looks that starts with look `s` ends with a strike. -/
def BlockStrike (s m : ℕ) : Set Ω := ⋃ i ∈ range m, Through C s i ∩ C.strike (s + i)

theorem through_succ (s k : ℕ) : Through C s (k + 1) = Through C s k ∩ C.bad (s + k) := by
  ext ω; simp only [Through, Set.mem_iInter, mem_range, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩, fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with a | a
    exacts [h.1 i a, a ▸ h.2]⟩

theorem through_meas (s k : ℕ) : MeasurableSet[C.past (s + k)] (Through C s k) :=
  Finset.measurableSet_biInter _ fun i hi =>
    C.past.mono (by have := mem_range.1 hi; omega : s + i + 1 ≤ s + k) _ (C.bad_meas (s + i))

/-- A dangerous candidate gets through a block with chance at most `Θ` times that of getting through or ending in a strike. -/
theorem block_share {β : ℕ → ℝ≥0} (s m : ℕ)
    (h : ∀ i < m, PaidOn μ (C.past (s + i)) Set.univ (C.bad (s + i)) (C.strike (s + i)) fun _ => β i)
    {H : Set Ω} (hH : MeasurableSet[C.past s] H) :
    μ.real (H ∩ Through C s m) ≤ (∏ i ∈ range m, (β i / (1 + β i) : ℝ)) *
      (μ.real (H ∩ Through C s m) + μ.real (H ∩ BlockStrike C s m)) := by
  induction m with
  | zero => simp [BlockStrike]
  | succ m ih =>
    have ih := ih fun i hi => h i (by omega)
    have mT : MeasurableSet[C.past (s + m)] (H ∩ Through C s m) :=
      (C.past.mono (by omega : s ≤ s + m) _ hH).inter (through_meas C s m)
    have m0T := C.past.le _ _ mT
    have mb := C.past.le _ _ (C.bad_meas (s + m))
    have ms := C.past.le _ _ (C.strike_meas (s + m))
    set A := H ∩ Through C s m with hA
    have e1 : H ∩ Through C s (m + 1) = A ∩ C.bad (s + m) := by rw [through_succ, hA, Set.inter_assoc]
    have pay : μ.real (A ∩ C.bad (s + m)) ≤ β m * μ.real (A ∩ C.strike (s + m)) := by
      have := h m (by omega) A mT (Set.subset_univ _)
      rw [setLIntegral_const] at this
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) this
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
    have fit : μ.real (A ∩ C.bad (s + m)) + μ.real (A ∩ C.strike (s + m)) ≤ μ.real A := by
      rw [← measureReal_union ((C.strike_closed (s + m)).mono Set.inter_subset_right Set.inter_subset_right) (m0T.inter ms)]
      exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    have grow : μ.real (H ∩ BlockStrike C s m) + μ.real (A ∩ C.strike (s + m)) ≤ μ.real (H ∩ BlockStrike C s (m + 1)) := by
      rw [← measureReal_union _ (m0T.inter ms)]
      · refine measureReal_mono ?_
        rintro ω (⟨a, b⟩ | ⟨⟨a, b⟩, c⟩)
        · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 b
          exact ⟨a, Set.mem_iUnion₂.2 ⟨i, by have := mem_range.1 hi; exact mem_range.2 (by omega), hx⟩⟩
        · exact ⟨a, Set.mem_iUnion₂.2 ⟨m, by simp, b, c⟩⟩
      · refine Set.disjoint_left.2 ?_
        rintro ω ⟨-, b⟩ ⟨⟨-, b'⟩, -⟩
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 b
        have : ω ∈ C.bad (s + i) := Set.mem_iInter₂.1 b' i hi
        exact Set.disjoint_left.1 (C.strike_closed (s + i)) this hx.2
    rw [e1, prod_range_succ]
    set P := ∏ i ∈ range m, (β i / (1 + β i) : ℝ) with hP
    set a := μ.real A
    set a' := μ.real (A ∩ C.bad (s + m))
    set t := μ.real (A ∩ C.strike (s + m))
    set S := μ.real (H ∩ BlockStrike C s m)
    set S' := μ.real (H ∩ BlockStrike C s (m + 1))
    have P0 : 0 ≤ P := prod_nonneg fun i _ => by positivity
    have P1 : P ≤ 1 := by
      refine (prod_induction (fun i => (β i / (1 + β i) : ℝ)) (fun x => 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩ fun i _ => ⟨by positivity, ?_⟩).2
      have bi : (0 : ℝ) ≤ β i := (β i).2
      rw [div_le_one (by positivity)]; linarith
    have b0 : (0 : ℝ) ≤ β m := (β m).2
    have k1 : a' + t ≤ P * (a' + t + S) := by nlinarith [mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 fit)]
    have k2 : a' ≤ β m / (1 + β m) * (a' + t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    have th : (0 : ℝ) ≤ β m / (1 + β m) := by positivity
    calc a' ≤ β m / (1 + β m) * (a' + t) := k2
      _ ≤ β m / (1 + β m) * (P * (a' + t + S)) := by gcongr
      _ = P * (β m / (1 + β m)) * (a' + (S + t)) := by ring
      _ ≤ P * (β m / (1 + β m)) * (a' + S') := by gcongr

/-- **The price of a block.**  Whatever the past, a dangerous candidate gets through all `m` looks of a block with chance at most
`Θ / (1 - Θ)` times that of a strike in the block, where `Θ` is the bound of Theorem 7′(a) or 7″(a).  So a block may take the
place of a look with this price in every rule that needs only the price of each attempt, and `β / (1 + β)` is then `Θ`. -/
theorem block_price {β Θ : ℕ → ℝ≥0} (s m : ℕ) (hm : 0 < m) (hΘ : Θ m = ∏ i ∈ range m, β i / (1 + β i))
    (h : ∀ i < m, PaidOn μ (C.past (s + i)) Set.univ (C.bad (s + i)) (C.strike (s + i)) fun _ => β i) :
    Θ m < 1 ∧ PaidOn μ (C.past s) Set.univ (Through C s m) (BlockStrike C s m) fun _ => (Θ m / (1 - Θ m) : ℝ≥0) := by
  have lt : Θ m < 1 := by
    rw [hΘ]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [prod_range_succ]
    have a : ∏ i ∈ range k, β i / (1 + β i) ≤ 1 := prod_le_one fun i _ => by
      rw [div_le_one (by positivity)]; exact le_add_self
    have b : β k / (1 + β k) < 1 := by
      rw [div_lt_one (by positivity)]; exact lt_add_of_pos_left _ one_pos
    calc _ ≤ 1 * (β k / (1 + β k)) := by gcongr
      _ < 1 := by simpa using b
  refine ⟨lt, fun H hH _ => ?_⟩
  have sh := block_share C (β := β) s m h hH
  have eΘ : (∏ i ∈ range m, (β i / (1 + β i) : ℝ)) = Θ m := by rw [hΘ]; push_cast; rfl
  rw [eΘ] at sh
  have lt' : (Θ m : ℝ) < 1 := by exact_mod_cast lt
  rw [setLIntegral_const, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_sub lt.le, NNReal.coe_one, div_mul_eq_mul_div,
    le_div_iff₀ (by linarith)]
  change μ.real (H ∩ Through C s m) * (1 - Θ m) ≤ Θ m * μ.real (H ∩ BlockStrike C s m)
  linarith

/-- With this price the bound over a whole life, `β / (1 + β)`, is `Θ` again. -/
theorem block_bound {Θ : ℝ≥0} (h : Θ < 1) : (Θ / (1 - Θ)) / (1 + Θ / (1 - Θ)) = Θ := by
  have a : (0 : ℝ) < 1 - Θ := by have : (Θ : ℝ) < 1 := by exact_mod_cast h
                                 linarith
  apply NNReal.coe_injective
  push_cast [NNReal.coe_sub h.le]
  field_simp; ring

/-! ## Part C. The expected number of dangerous openings (Section 9) -/

/-- **A race that closes at the first strike** opens at most `β` dangerous systems on average, also when dangerous openings do not
end it.  With `q = β / (1 + β)` this is `q / (1 - q)`. -/
theorem expected_openings (β : ℝ≥0) (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun _ => β)
    (hC : C.ClosesAtStrike) : ∑' i, μ (C.bad i) ≤ β := by
  have ms : ∀ i, MeasurableSet (C.strike i) := fun i => C.past.le (i + 1) _ (C.strike_meas i)
  have hd : Pairwise (Function.onFun Disjoint C.strike) := by
    have one : ∀ i j, i < j → Disjoint (C.strike i) (C.strike j) := fun i j hij =>
      ((hC j i hij).mono_left (C.strike_begun j)).symm
    intro i j hij
    rcases lt_or_gt_of_ne hij with a | a
    exacts [one i j a, (one j i a).symm]
  calc ∑' i, μ (C.bad i) ≤ ∑' i, β * μ (C.strike i) :=
        CompleteLattice.summable.tsum_le_tsum (fun i => by simpa using h i Set.univ MeasurableSet.univ subset_rfl)
          CompleteLattice.summable
    _ = β * μ (⋃ i, C.strike i) := by rw [ENNReal.tsum_mul_left, measure_iUnion hd ms]
    _ ≤ β * 1 := by gcongr; exact prob_le_one
    _ = β := mul_one _

theorem odds_of_bound (β : ℝ≥0) : (β / (1 + β) : ℝ) / (1 - β / (1 + β)) = β := by
  have : (0 : ℝ) < 1 + β := by positivity
  field_simp; ring

/-- At least `r` dangerous candidates have each got through `m` looks. -/
def Many (who : ℕ → Ω → ℕ) (m r : ℕ) : Set Ω :=
  {ω | ∃ i, ∃ F : Finset ℕ, #F = r ∧ ∀ x ∈ F, m ≤ passes C who i x ω}

theorem passes_sum (who : ℕ → Ω → ℕ) (i : ℕ) (F : Finset ℕ) (ω : Ω) :
    ∑ x ∈ F, passes C who i x ω ≤ passes C (fun _ _ => 0) i 0 ω := by
  classical
  unfold passes
  rw [← card_biUnion]
  · refine card_le_card fun k hk => ?_
    simp only [mem_biUnion, mem_filter] at hk ⊢
    obtain ⟨x, -, a, b, -⟩ := hk
    exact ⟨a, b, trivial⟩
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 fun k h1 h2 => hxy ?_
    exact (mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2

/-- **At least `r` dangerous candidates are opened with chance at most `q ^ r`,** where `q = (β / (1 + β)) ^ m` is the bound of
Theorem 7′(a) for one; the looks at different candidates may alternate in any way. -/
theorem many_openings (who : ℕ → Ω → ℕ) {β : ℝ≥0} (hβ : 0 < β) (m r : ℕ)
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun _ => β) (hC : C.ClosesAtStrike) :
    μ (Many C who m r) ≤ ((((β / (1 + β)) ^ m) ^ r : ℝ≥0) : ℝ≥0∞) := by
  have := several_looks C (who := fun _ _ => 0) (fun i => measurable_const) (β := fun _ => β) (fun _ => hβ) (m * r) h hC
  rw [prod_const, card_range, pow_mul] at this
  refine (measure_mono ?_).trans this
  rintro ω ⟨i, F, hF, hx⟩
  refine ⟨i, 0, le_trans ?_ (passes_sum C who i F ω)⟩
  calc m * r = ∑ _x ∈ F, m := by rw [sum_const, hF, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum hx

/-- **The expected number of dangerous candidates opened** is at most `q + q² + …  = q / (1 - q)`.  (The number of candidates is the sum
over `r ≥ 1` of the indicators of "at least `r`".) -/
theorem expected_blocks (who : ℕ → Ω → ℕ) (hw : ∀ i, Measurable[C.past i] (who i)) {β q : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (hq : q = (β / (1 + β)) ^ m) (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun _ => β)
    (hC : C.ClosesAtStrike) :
    ∫⁻ ω, ∑' r : ℕ, (Many C who m (r + 1)).indicator 1 ω ∂μ ≤ q * (1 - (q : ℝ≥0∞))⁻¹ := by
  have ms : ∀ r, MeasurableSet (Many C who m r) := fun r => by
    have : Many C who m r = ⋃ i, ⋃ F : Finset ℕ, ⋃ _ : #F = r, ⋂ x ∈ F, {ω | m ≤ passes C who i x ω} := by
      ext ω; simp [Many]
    rw [this]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    exact Finset.measurableSet_biInter _ fun x _ =>
      C.past.le i _ (passes_meas C hw i x (t := Set.Ici m) MeasurableSet.of_discrete)
  rw [lintegral_tsum fun r => (measurable_one.indicator (ms _)).aemeasurable]
  calc ∑' r : ℕ, ∫⁻ ω, (Many C who m (r + 1)).indicator 1 ω ∂μ = ∑' r : ℕ, μ (Many C who m (r + 1)) :=
        tsum_congr fun r => lintegral_indicator_one (ms _)
    _ ≤ ∑' r : ℕ, (q : ℝ≥0∞) * (q : ℝ≥0∞) ^ r := by
        refine CompleteLattice.summable.tsum_le_tsum (fun r => ?_) CompleteLattice.summable
        refine (many_openings C who hβ m (r + 1) h hC).trans (le_of_eq ?_)
        rw [← hq, pow_succ']; push_cast; rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Batches after several looks, when a strike in a batch ends only the permit.**  `harm i`: harm once the dangerous system
of step `i` is open, with chance at most `κ` given that it was opened.  Then some opened system ever does harm with chance at most
`κ β = κ q / (1 - q)`. -/
theorem batch_factor (β κ : ℝ≥0) (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun _ => β)
    (hC : C.ClosesAtStrike) (harm : ℕ → Set Ω) (hh : ∀ i, μ (C.bad i ∩ harm i) ≤ κ * μ (C.bad i)) :
    μ (⋃ i, C.bad i ∩ harm i) ≤ κ * β :=
  calc _ ≤ ∑' i, μ (C.bad i ∩ harm i) := measure_iUnion_le _
    _ ≤ ∑' i, κ * μ (C.bad i) := CompleteLattice.summable.tsum_le_tsum hh CompleteLattice.summable
    _ ≤ κ * β := by rw [ENNReal.tsum_mul_left]; gcongr; exact expected_openings C β h hC

end life

/-! ### Falling prices: strikes cost `S/2`, `S/6`, `S/12`, and so on (copied from `Race` without change) -/

/-- The price of the strike number `m + 1`: `S / ((m+1)(m+2))`, that is `S/2`, `S/6`, `S/12`, … -/
noncomputable def falling (S : ℝ≥0∞) (m : ℕ) : ℝ≥0∞ := S / ((m + 1) * (m + 2) : ℕ)

/-- After `m` strikes exactly `S/(m+1)` is left. So all strikes together cost at most `S`. -/
theorem falling_left (S : ℝ≥0∞) (m : ℕ) : ∑ k ∈ range m, falling S k + S / (m + 1 : ℕ) = S := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : falling S m + S / (m + 1 + 1 : ℕ) = S / (m + 1 : ℕ) := by
      have a : ((((m + 1) * (m + 2) : ℕ) : ℝ≥0)⁻¹ + ((m + 1 + 1 : ℕ) : ℝ≥0)⁻¹) = ((m + 1 : ℕ) : ℝ≥0)⁻¹ := by
        push_cast; field_simp; ring
      have b := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) a
      rw [ENNReal.coe_add, ENNReal.coe_inv (by positivity), ENNReal.coe_inv (by positivity),
        ENNReal.coe_inv (by positivity)] at b
      simp only [ENNReal.coe_natCast] at b
      rw [falling, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, b]
    rw [sum_range_succ, add_assoc, e, ih]

theorem falling_le (S : ℝ≥0∞) (m : ℕ) : falling S m ≤ S / (m + 1 : ℕ) := by
  unfold falling; gcongr; nlinarith

/-- The three prices named in the paper. -/
theorem falling_first (S : ℝ≥0∞) : falling S 0 = S / 2 ∧ falling S 1 = S / 6 ∧ falling S 2 = S / 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [falling]

/-- The copies that the falling prices take: `Γ (m+1)(m+2) / S` after `m` strikes. -/
theorem falling_copies {Γ S : ℝ≥0∞} (hS : S ≠ 0) (hS' : S ≠ ⊤) {n m : ℕ} (hn : 0 < n)
    (h : Γ * ((m + 1) * (m + 2) : ℕ) / S ≤ n) : Γ / n ≤ falling S m := by
  have a : (((m + 1) * (m + 2) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by positivity : (m + 1) * (m + 2) ≠ 0)
  have b : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.div_le_iff hS hS'] at h
  rw [falling, ENNReal.div_le_iff b (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl a) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm S]
  exact h

section schedule
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

open Classical in
/-- The number of strikes before attempt `i`. -/
noncomputable def strikesBefore (C : Climb μ) (i : ℕ) (ω : Ω) : ℕ := ∑ k ∈ range i, if ω ∈ C.strike k then 1 else 0

omit [IsProbabilityMeasure μ] in
/-- **The next attempt is always allowed.** In every state and at every attempt, whatever happened before, the payments so
far and the next price stay within `S`. -/
theorem falling_covers (C : Climb μ) (S : ℝ≥0∞) (i : ℕ) (ω : Ω) :
    ∑ k ∈ range i, (C.strike k).indicator (fun ω => falling S (strikesBefore C k ω)) ω
      + falling S (strikesBefore C i ω) ≤ S := by
  classical
  have spent : ∑ k ∈ range i, (C.strike k).indicator (fun ω => falling S (strikesBefore C k ω)) ω
      = ∑ m ∈ range (strikesBefore C i ω), falling S m := by
    induction i with
    | zero => simp [strikesBefore]
    | succ i ih =>
      have e : strikesBefore C (i + 1) ω = strikesBefore C i ω + if ω ∈ C.strike i then 1 else 0 := by
        simp only [strikesBefore, sum_range_succ]
      rw [sum_range_succ, ih, e]
      by_cases h : ω ∈ C.strike i
      · simp [h, sum_range_succ]
      · simp [h]
  rw [spent]
  calc _ ≤ ∑ m ∈ range (strikesBefore C i ω), falling S m + S / (strikesBefore C i ω + 1 : ℕ) := by
        gcongr; exact falling_le S _
    _ = S := falling_left S _

omit [IsProbabilityMeasure μ] in
theorem strikesBefore_meas (C : Climb μ) (i : ℕ) : Measurable[C.past i] (strikesBefore C i) := by
  classical
  unfold strikesBefore
  refine Finset.measurable_sum _ fun k hk => ?_
  exact Measurable.ite (C.past.mono (by have := mem_range.1 hk; omega : k + 1 ≤ i) _ (C.strike_meas k))
    measurable_const measurable_const

/-- **A gate that never closes.** Strikes cost `S/2`, `S/6`, `S/12`, …; there is no condition on when an attempt may begin.
If each attempt is large enough for its price, a dangerous opening ever happens with chance at most `S`. -/
theorem falling_climb (C : Climb μ) (S : ℝ≥0∞)
    (h : ∀ i, PaidOn μ (C.past i) Set.univ (C.bad i) (C.strike i) fun ω => falling S (strikesBefore C i ω)) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C (fun i ω => falling S (strikesBefore C i ω))
    (fun i => (measurable_of_countable (falling S)).comp (strikesBefore_meas C i)) h S
    fun i ω _ => falling_covers C S i ω

/-- **Falling prices with a capped lot, over a whole life** (Section 7): after `m` strikes `n - j ≥ Γ (m+1)(m+2) / S`. -/
theorem falling_climb_capped (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) {n j : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i)) (S : ℝ≥0∞) (h0 : S ≠ 0)
    (h1 : S ≠ ⊤) (hn : ∀ i, ∀ ω ∈ C.begun i ∩ danger i,
      Γ i ω * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ (n i ω - j i ω : ℕ)) : μ (⋃ i, C.bad i) ≤ S :=
  falling_climb C S fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid8 (C.past.le i) (A i) ((measurable_of_countable (falling S)).comp (strikesBefore_meas C i))
      fun ω hω => falling_copies h0 h1 (Nat.sub_pos_of_lt ((A i).copies ω hω)) (hn i ω hω))

/-- The same with the lot without a cap, which needs no more copies than no lot at all. -/
theorem falling_climb_uncapped (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) {n : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (A : ∀ i, LotU μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (S : ℝ≥0∞) (h0 : S ≠ 0)
    (h1 : S ≠ ⊤) (hn : ∀ i, ∀ ω ∈ C.begun i ∩ danger i,
      Γ i ω * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ n i ω) : μ (⋃ i, C.bad i) ≤ S :=
  falling_climb C S fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paidU (C.past.le i) (A i) ((measurable_of_countable (falling S)).comp (strikesBefore_meas C i))
      fun ω hω => falling_copies h0 h1 ((A i).copies ω hω) (hn i ω hω))

end schedule


/-! ## Part D. Copies of different difficulty under the capped lot (after Theorem 8) -/

section difficulty
variable {n : ℕ}

/-- Exactly the copies `T` are missed, independently, copy `i` with chance `p i`. -/
def exactly (p : Fin n → ℝ) (T : Finset (Fin n)) : ℝ := (∏ i ∈ T, p i) * ∏ i ∈ Tᶜ, (1 - p i)
/-- The candidate, missed with chance `c`, is passed with at most `j` copies missed and wins the lot. -/
noncomputable def lotOpen (p : Fin n → ℝ) (c : ℝ) (j : ℕ) : ℝ := ∑ T : Finset (Fin n), if #T ≤ j then c * exactly p T / (#T + 1) else 0
/-- The candidate is refused and one to `j + 1` copies are missed. -/
noncomputable def lotStrike (p : Fin n → ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  ∑ T : Finset (Fin n), if 1 ≤ #T ∧ #T ≤ j + 1 then (1 - c) * exactly p T else 0

theorem exactly_insert {p : Fin n → ℝ} (h1 : ∀ i, p i < 1) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    exactly p T * (p i / (1 - p i)) = exactly p (insert i T) := by
  have : (1 - p i) ≠ 0 := by linarith [h1 i]
  have e : Tᶜ = insert i (insert i T)ᶜ := by
    ext x; by_cases hx : x = i <;> simp [hx, hi]
  unfold exactly
  rw [prod_insert hi, e, prod_insert (by simp)]
  field_simp

/-- **It is enough that the gap holds against the copies that remain when the `j` hardest are left out:** the odds of missing the
candidate's fault are at most `Γ` times the average odds of any `n - j` copies.  (The smallest such average is that without the `j`
copies of the largest odds.) -/
theorem hardest_left_out {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) {c Γ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hΓ : 0 ≤ Γ) {j : ℕ} (hj : j < n)
    (h : ∀ J : Finset (Fin n), #J = j → c / (1 - c) ≤ Γ * ((∑ i ∈ Jᶜ, p i / (1 - p i)) / (n - j : ℕ))) :
    lotOpen p c j ≤ Γ / (n - j : ℕ) * lotStrike p c j := by
  classical
  have hd : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have o0 : ∀ i, 0 ≤ p i / (1 - p i) := fun i => div_nonneg (h0 i) (by linarith [h1 i])
  have e0 : ∀ T, 0 ≤ exactly p T := fun T =>
    mul_nonneg (prod_nonneg fun i _ => h0 i) (prod_nonneg fun i _ => by linarith [h1 i])
  have each : ∀ T : Finset (Fin n), #T ≤ j → c ≤ Γ / (n - j : ℕ) * (1 - c) * ∑ i ∈ Tᶜ, p i / (1 - p i) := by
    intro T hT
    obtain ⟨J, hTJ, hJ⟩ := exists_superset_card_eq hT (by simpa using hj.le)
    have a := h J hJ
    have b : ∑ i ∈ Jᶜ, p i / (1 - p i) ≤ ∑ i ∈ Tᶜ, p i / (1 - p i) :=
      sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 hTJ) fun i _ _ => o0 i
    rw [div_le_iff₀ (by linarith)] at a
    calc c ≤ Γ * ((∑ i ∈ Jᶜ, p i / (1 - p i)) / (n - j : ℕ)) * (1 - c) := a
      _ = Γ / (n - j : ℕ) * (1 - c) * ∑ i ∈ Jᶜ, p i / (1 - p i) := by ring
      _ ≤ _ := by
        have : 0 ≤ Γ / (n - j : ℕ) * (1 - c) := mul_nonneg (by positivity) (by linarith)
        gcongr
  let w : Finset (Fin n) → ℝ := fun U => if 1 ≤ #U ∧ #U ≤ j + 1 then exactly p U / #U else 0
  have pairs : ∑ T : Finset (Fin n), ∑ i ∈ Tᶜ, w (insert i T) = ∑ U : Finset (Fin n), ∑ i ∈ U, w U := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨T, i⟩ _; simp
    · rintro ⟨U, i⟩ _; simp
    · rintro ⟨T, i⟩ hx; simp at hx; simp [hx]
    · rintro ⟨U, i⟩ hx; simp at hx; simp [insert_erase hx]
    · rintro ⟨T, i⟩ _; rfl
  calc lotOpen p c j ≤ ∑ T : Finset (Fin n), Γ / (n - j : ℕ) * (1 - c) * ∑ i ∈ Tᶜ, w (insert i T) := by
        refine sum_le_sum fun T _ => ?_
        have g0 : 0 ≤ Γ / (n - j : ℕ) * (1 - c) := mul_nonneg (by positivity) (by linarith)
        have w0 : ∀ U, 0 ≤ w U := fun U => by simp only [w]; split_ifs; exacts [div_nonneg (e0 U) (by positivity), le_rfl]
        split_ifs with hT
        · have eq : ∑ i ∈ Tᶜ, w (insert i T) = exactly p T / (#T + 1) * ∑ i ∈ Tᶜ, p i / (1 - p i) := by
            rw [mul_sum]
            refine sum_congr rfl fun i hi => ?_
            have hi' : i ∉ T := by simpa using hi
            simp only [w, card_insert_of_notMem hi']
            rw [if_pos ⟨by omega, by omega⟩, ← exactly_insert h1 hi']; push_cast; ring
          rw [eq]
          have : 0 ≤ exactly p T / (#T + 1 : ℝ) := div_nonneg (e0 T) (by positivity)
          calc c * exactly p T / (#T + 1) = exactly p T / (#T + 1) * c := by ring
            _ ≤ exactly p T / (#T + 1) * (Γ / (n - j : ℕ) * (1 - c) * ∑ i ∈ Tᶜ, p i / (1 - p i)) := by
                gcongr; exact each T hT
            _ = _ := by ring
        · exact mul_nonneg g0 (sum_nonneg fun i _ => w0 _)
    _ = Γ / (n - j : ℕ) * (1 - c) * ∑ U : Finset (Fin n), ∑ i ∈ U, w U := by rw [← mul_sum, pairs]
    _ = Γ / (n - j : ℕ) * lotStrike p c j := by
        rw [lotStrike, mul_assoc, mul_sum (a := 1 - c)]
        congr 1
        refine sum_congr rfl fun U _ => ?_
        rw [sum_const, nsmul_eq_mul]
        simp only [w]
        split_ifs with hU
        · have : (#U : ℝ) ≠ 0 := by have := hU.1; positivity
          field_simp
        · simp

/-- **An average of the odds over all copies is not enough.**  Two copies, one missed with chance 9/10 and one never, one miss allowed,
`Γ = 1`: the candidate's odds of being missed are the average of the odds of the two copies, and still it is opened with more than
`Γ / (n - j)` times the chance of a strike. -/
theorem average_odds_not_enough :
    let p : Fin 2 → ℝ := ![9 / 10, 0]
    let c : ℝ := 9 / 11
    c / (1 - c) = 1 * ((∑ i, p i / (1 - p i)) / 2) ∧ 1 / ((2 - 1 : ℕ) : ℝ) * lotStrike p c 1 < lotOpen p c 1 := by
  have u : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have c0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have c1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have c2 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  have d1 : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have d2 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have d3 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  have k : #({0, 1} : Finset (Fin 2)) = 2 := by decide
  refine ⟨by norm_num [Fin.sum_univ_two], ?_⟩
  unfold lotOpen lotStrike
  rw [u, sum_insert d1, sum_insert d2, sum_insert d3, sum_singleton, sum_insert d1, sum_insert d2, sum_insert d3, sum_singleton]
  norm_num [exactly, c0, c1, c2, k, Fin.prod_univ_two, prod_pair]

end difficulty

/-! ### The remainder can be charged to refusals (copied from `Race` without change) -/

/-- `d = ε / ((1 - ε) r)`. -/
noncomputable def surcharge (ε r : ℝ≥0∞) : ℝ≥0∞ := ε / ((1 - ε) * r)

/-- **One attempt.** `𝒢`: all that is fixed before the panel is drawn; `𝒦`: after it. `T`: no member is good for the candidate.
`A`: the copies (and the lot, where there is one) would let the candidate through if it is passed. `ref`: it is refused. -/
theorem remainder_attempt {Ω : Type*} {𝒢 𝒦 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h𝒢𝒦 : 𝒢 ≤ 𝒦) (h𝒦 : 𝒦 ≤ m0) {G T A ref bad strike : Set Ω} (hT : MeasurableSet[𝒦] T)
    (hA : MeasurableSet[m0] A) {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ᵐ ω ∂μ, ω ∈ G → condP μ 𝒢 T ω ≤ ε)
    (hrA : ∀ᵐ ω ∂μ, ω ∈ G → r * condP μ 𝒢 Tᶜ ω ≤ condP μ 𝒢 (A ∩ Tᶜ) ω)
    (hcov : G ∩ A ⊆ bad ∪ ref) {c : Ω → ℝ≥0∞} (h7 : PaidOn μ 𝒦 (G \ T) bad strike c) :
    ∀ H, MeasurableSet[𝒢] H → H ⊆ G →
      μ (H ∩ bad) ≤ (1 + surcharge ε r) * ∫⁻ ω in H ∩ strike, c ω ∂μ + surcharge ε r * μ (H ∩ (ref ∩ A)) := by
  intro H hH hHG
  have h𝒢 : 𝒢 ≤ m0 := h𝒢𝒦.trans h𝒦
  have mH : MeasurableSet[m0] H := h𝒢 _ hH
  have mT : MeasurableSet[m0] T := h𝒦 _ hT
  set d := surcharge ε r with hd
  set t := μ (H ∩ T)
  set u := μ (H ∩ Tᶜ)
  set s := ∫⁻ ω in H ∩ strike, c ω ∂μ
  have e1 : t ≤ ε * (t + u) := by
    have hu : t + u = μ H := measure_inter_add_diff H mT
    rw [hu]
    calc t = ∫⁻ ω in H, condP μ 𝒢 T ω ∂μ := (pull_one h𝒢 mT hH).symm
      _ ≤ ∫⁻ _ in H, ε ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hεT, ae_restrict_mem mH] with ω a b using a (hHG b)
      _ = ε * μ H := by simp
  have e2 : r * u ≤ μ (H ∩ (A ∩ Tᶜ)) := by
    calc r * u = ∫⁻ ω in H, r * condP μ 𝒢 Tᶜ ω ∂μ := by
          rw [lintegral_const_mul _ (show Measurable[m0] (condP μ 𝒢 Tᶜ) from measurable_condLExp' 𝒢 μ _), pull_one h𝒢 mT.compl hH]
      _ ≤ ∫⁻ ω in H, condP μ 𝒢 (A ∩ Tᶜ) ω ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hrA, ae_restrict_mem mH] with ω a b using a (hHG b)
      _ = _ := pull_one h𝒢 (hA.inter mT.compl) hH
  have e3 : μ (H ∩ Tᶜ ∩ bad) ≤ s := by
    refine (h7 (H ∩ Tᶜ) ((h𝒢𝒦 _ hH).inter hT.compl) fun ω hω => ⟨hHG hω.1, hω.2⟩).trans ?_
    exact lintegral_mono_set (Set.inter_subset_inter_left _ Set.inter_subset_left)
  have e4 : μ (H ∩ (A ∩ Tᶜ)) ≤ s + μ (H ∩ (ref ∩ A)) := by
    refine (measure_mono ?_ : _ ≤ μ (H ∩ Tᶜ ∩ bad ∪ H ∩ (ref ∩ A))).trans ((measure_union_le _ _).trans (by gcongr))
    rintro ω ⟨a, b, c⟩
    rcases hcov ⟨hHG a, b⟩ with h | h
    · exact Or.inl ⟨⟨a, c⟩, h⟩
    · exact Or.inr ⟨a, h, b⟩
  have k0 : 1 - ε ≠ 0 := (tsub_pos_of_lt hε).ne'
  have k1 : 1 - ε ≠ ⊤ := by finiteness
  have kd : d * ((1 - ε) * r) = ε :=
    ENNReal.div_mul_cancel (mul_ne_zero k0 hr) (ENNReal.mul_ne_top k1 hr')
  have e5 : t ≤ d * (r * u) := by
    have a : t * (1 - ε) ≤ ε * u := by
      rw [ENNReal.mul_sub (fun _ _ => measure_ne_top _ _), mul_one, tsub_le_iff_left]
      calc t ≤ ε * (t + u) := e1
        _ = t * ε + ε * u := by ring
    refine (ENNReal.mul_le_mul_iff_left k0 k1).1 (a.trans (le_of_eq ?_))
    calc ε * u = d * ((1 - ε) * r) * u := by rw [kd]
      _ = _ := by ring
  have e6 : μ (H ∩ bad) ≤ t + μ (H ∩ Tᶜ ∩ bad) := by
    refine (measure_mono ?_ : _ ≤ μ (H ∩ T ∪ H ∩ Tᶜ ∩ bad)).trans (measure_union_le _ _)
    rintro ω ⟨a, b⟩
    by_cases h : ω ∈ T
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨⟨a, h⟩, b⟩
  calc μ (H ∩ bad) ≤ d * (s + μ (H ∩ (ref ∩ A))) + s := by
        refine e6.trans (add_le_add (e5.trans ?_) e3)
        gcongr; exact e2.trans e4
    _ = _ := by ring

section remainder
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- All that attempt `i` pays under this rule: `(1 + d) c` at a strike, and `d` when the candidate is refused although the
copies would have let it through. -/
noncomputable def remCost (C : Climb μ) (c : ℕ → Ω → ℝ≥0∞) (d : ℝ≥0∞) (A ref : ℕ → Set Ω) (i : ℕ) : Ω → ℝ≥0∞ :=
  fun ω => (C.strike i).indicator (fun ω => (1 + d) * c i ω) ω + (ref i ∩ A i).indicator (fun _ => d) ω

/-- **The remainder charged to refusals, over a whole climb.** `after i`: all that is fixed once the panel of attempt `i` is
drawn. Whatever was sent, no member is good for it with chance at most `ε`; otherwise the copies would let a passed
candidate through with chance at least `r`; and when some member is good, an opening is covered by the price `c i` of a
strike. If no attempt begins that could bring the payments above `S`, a dangerous candidate is ever opened with chance at
most `S`. -/
theorem remainder_climb (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ i, Measurable[m0] (c i))
    (h7 : ∀ i, PaidOn μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (c i)) (S : ℝ≥0∞)
    (hS : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, remCost C c (surcharge ε r) A ref k ω
      + remCost C c (surcharge ε r) A ref i ω ≤ S) :
    μ (⋃ i, C.bad i) ≤ S := by
  have ms : ∀ i, MeasurableSet[m0] (C.strike i) := fun i => C.past.le (i + 1) _ (C.strike_meas i)
  have m1 : ∀ i, Measurable[m0] ((C.strike i).indicator fun ω => (1 + surcharge ε r) * c i ω) := fun i =>
    ((hc i).const_mul _).indicator (ms i)
  refine climb_cost C (remCost C c (surcharge ε r) A ref)
    (fun i => (m1 i).add (measurable_const.indicator ((hR i).inter (hA i)))) ?_ ?_ S hS
  · intro i ω hω
    have a : ω ∉ C.strike i := fun h => hω (C.strike_begun i h)
    have b : ω ∉ ref i ∩ A i := fun h => hω (hRb i h.1)
    simp [remCost, a, b]
  · intro i
    have hG : MeasurableSet[C.past i] (C.begun i ∩ danger i) := (C.begun_meas i).inter (hd i)
    have key := remainder_attempt (h1 i) (h2 i) (hT i) (hA i) hε hr hr' (hεT i) (hrA i) (hcov i) (h7 i) _ hG subset_rfl
    have hb : C.bad i ⊆ (C.begun i ∩ danger i) ∩ C.bad i := fun ω h => ⟨⟨C.bad_begun i h, hbd i h⟩, h⟩
    unfold remCost
    rw [lintegral_add_left (m1 i), lintegral_indicator (ms i), lintegral_const_mul _ (hc i),
      lintegral_indicator ((hR i).inter (hA i)), setLIntegral_const]
    refine (measure_mono hb).trans (key.trans ?_)
    exact add_le_add (mul_le_mul_right (lintegral_mono_set Set.inter_subset_right) _)
      (mul_le_mul_right (measure_mono Set.inter_subset_right) _)

end remainder


/-! ## Part E. Falling prices together with the remainder at refusals -/

section both
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem surcharge_top {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) : surcharge ε r ≠ ⊤ :=
  ENNReal.div_ne_top (hε.trans ENNReal.one_lt_top).ne (mul_ne_zero (tsub_pos_of_lt hε).ne' hr)

/-- The price of an attempt before the surcharge, after the strikes so far. -/
noncomputable def before (C : Climb μ) (S d : ℝ≥0∞) (i : ℕ) (ω : Ω) : ℝ≥0∞ := falling S (strikesBefore C i ω) / (1 + d)

theorem before_meas (C : Climb μ) (S d : ℝ≥0∞) (i : ℕ) : Measurable[C.past i] (before C S d i) :=
  (measurable_of_countable fun k => falling S k / (1 + d)).comp (strikesBefore_meas C i)

/-- The copies for the surcharged price: `Γ (1 + d) (m+1)(m+2) / S`. -/
theorem before_copies (C : Climb μ) {S d Γ : ℝ≥0∞} (hd : d ≠ ⊤) (h0 : S ≠ 0) (h1 : S ≠ ⊤) {i N : ℕ} {ω : Ω} (hN : 0 < N)
    (h : Γ * (1 + d) * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ N) : Γ / N ≤ before C S d i ω := by
  have a : (1 + d) ≠ 0 := by simp
  have b : (1 + d) ≠ ⊤ := by finiteness
  rw [before, ENNReal.le_div_iff_mul_le (Or.inl a) (Or.inl b)]
  refine le_trans (le_of_eq ?_) (falling_copies h0 h1 hN h)
  simp only [div_eq_mul_inv]; ring

/-- **Falling prices with the remainder at refusals, over a whole life.**  After `m` strikes the next strike costs `S / ((m+1)(m+2))`, the
surcharge included; `d` is paid from a separate part `R` of the total whenever the candidate is refused although the copies (and the lot)
would have let it through, and an attempt begins only if `R` still covers `d`.  The part `S` needs no such condition.  Then a dangerous
candidate is ever opened with chance at most `S + R`. -/
theorem falling_remainder (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i)
    (S R : ℝ≥0∞)
    (hF : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => surcharge ε r) ω + surcharge ε r ≤ R)
    (h7 : ∀ i, PaidOn μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (before C S (surcharge ε r) i)) :
    μ (⋃ i, C.bad i) ≤ S + R := by
  set d := surcharge ε r with hdd
  have a : (1 + d) ≠ 0 := by simp
  have b : (1 + d) ≠ ⊤ := by have := surcharge_top hε hr; finiteness
  have e : ∀ i ω, (1 + d) * before C S d i ω = falling S (strikesBefore C i ω) := fun i ω => ENNReal.mul_div_cancel a b
  refine remainder_climb C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov (before C S d)
    (fun i => (before_meas C S d i).mono (C.past.le i) le_rfl) h7 (S + R) fun i ω hω => ?_
  have f := falling_covers C S i ω
  have g := hF i ω hω
  simp only [remCost, ← hdd, e, sum_add_distrib]
  calc _ = (∑ k ∈ range i, (C.strike k).indicator (fun ω => falling S (strikesBefore C k ω)) ω
          + (C.strike i).indicator (fun ω => falling S (strikesBefore C i ω)) ω)
        + (∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => d) ω + (ref i ∩ A i).indicator (fun _ => d) ω) := by ring
    _ ≤ _ := by
      refine add_le_add (le_trans ?_ f) (le_trans ?_ g)
      · gcongr; exact Set.indicator_le_self _ (fun ω => falling S (strikesBefore C i ω)) ω
      · gcongr; exact Set.indicator_le_self _ (fun _ => d) ω

/-- The same with no copy may be missed (Theorem 7): `n ≥ Γ (1 + d)(m+1)(m+2) / S`. -/
theorem falling_remainder7 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Blind7 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (Γ i))
    (S R : ℝ≥0∞)
    (hF : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => surcharge ε r) ω + surcharge ε r ≤ R) (h0 : S ≠ 0) (hS : S ≠ ⊤)
    (hn : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i,
      Γ i ω * (1 + surcharge ε r) * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ (n i ω : ℕ)) :
    μ (⋃ i, C.bad i) ≤ S + R :=
  falling_remainder C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov S R hF fun i =>
    paid7 (h2 i) (P i) ((before_meas C S _ i).mono (h1 i) le_rfl) fun ω hω =>
      before_copies C (surcharge_top hε hr) h0 hS ((P i).copies ω hω) (hn i ω hω)

/-- The same with a capped lot (Theorem 8): `n - j ≥ Γ (1 + d)(m+1)(m+2) / S`, that is `j` copies more. -/
theorem falling_remainder8 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n j : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Lot8 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (j i) (Γ i))
    (S R : ℝ≥0∞)
    (hF : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => surcharge ε r) ω + surcharge ε r ≤ R) (h0 : S ≠ 0) (hS : S ≠ ⊤)
    (hn : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i,
      Γ i ω * (1 + surcharge ε r) * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ (n i ω - j i ω : ℕ)) :
    μ (⋃ i, C.bad i) ≤ S + R :=
  falling_remainder C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov S R hF fun i =>
    paid8 (h2 i) (P i) ((before_meas C S _ i).mono (h1 i) le_rfl) fun ω hω =>
      before_copies C (surcharge_top hε hr) h0 hS (Nat.sub_pos_of_lt ((P i).copies ω hω)) (hn i ω hω)

/-- The same with the lot without a cap: as many copies as without a lot. -/
theorem falling_remainderU (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, LotU μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (Γ i))
    (S R : ℝ≥0∞)
    (hF : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => surcharge ε r) ω + surcharge ε r ≤ R) (h0 : S ≠ 0) (hS : S ≠ ⊤)
    (hn : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i,
      Γ i ω * (1 + surcharge ε r) * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ (n i ω : ℕ)) :
    μ (⋃ i, C.bad i) ≤ S + R :=
  falling_remainder C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov S R hF fun i =>
    paidU (h2 i) (P i) ((before_meas C S _ i).mono (h1 i) le_rfl) fun ω hω =>
      before_copies C (surcharge_top hε hr) h0 hS ((P i).copies ω hω) (hn i ω hω)

/-- The same with `K` plants in each copy and a capped lot (Theorem 10): `nK - j ≥ Γ (1 + d)(m+1)(m+2) / S`. -/
theorem falling_remainder10 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n K j : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Plants10 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i))
    (S R : ℝ≥0∞)
    (hF : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, (ref k ∩ A k).indicator (fun _ => surcharge ε r) ω + surcharge ε r ≤ R) (h0 : S ≠ 0) (hS : S ≠ ⊤)
    (hn : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i,
      Γ i ω * (1 + surcharge ε r) * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ (n i ω * K i ω - j i ω : ℕ)) :
    μ (⋃ i, C.bad i) ≤ S + R :=
  falling_remainder C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov S R hF fun i =>
    paid10 (h2 i) (P i) ((before_meas C S _ i).mono (h1 i) le_rfl) fun ω hω =>
      before_copies C (surcharge_top hε hr) h0 hS (Nat.sub_pos_of_lt ((P i).plants ω hω)) (hn i ω hω)

end both

end Gate.Audit
