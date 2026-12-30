import Mathlib

/-! Version 4 of the paper, complete: the steps that the modules `Looks`, `Optimal`, `Company`, `Carry` and `Several` left to the
reader.  Part 0 is copied from `Race` without change, so that this file stands alone. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace Gate.Complete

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

/-! ## Part 2. Theorem 7′(b): only the average gap holds

One step of the climb is now one *block*: `m` looks at one new candidate, each with `n` fresh copies.  The candidate has a fault
that one look misses with the hidden chance `x`; `ρ` is the law of `x`, given the past, and only its average obeys the gap. -/

/-- The record of a block: for each look, whether the candidate was passed, and which copies were missed. -/
abbrev Block (m n : ℕ) := Fin m → Bool × Finset (Fin n)

/-- One look, when the chance that it misses the candidate's fault is `x`: the copies are missed with chance `p` each, independently of
each other and of the candidate. -/
def lookChance {n : ℕ} (p x : ℝ) (e : Bool × Finset (Fin n)) : ℝ :=
  (if e.1 then x else 1 - x) * (p ^ #e.2 * (1 - p) ^ (n - #e.2))

/-- The chance of a whole record: given the fault, the looks err independently; then the average over the fault. -/
noncomputable def blockChance {m n : ℕ} (ρ : Measure ℝ) (p : ℝ) (r : Block m n) : ℝ := ∫ x, ∏ l, lookChance p x (r l) ∂ρ

/-- The chance that `i` of `n` copies are missed. -/
noncomputable def bin (p : ℝ) (n i : ℕ) : ℝ := n.choose i * p ^ i * (1 - p) ^ (n - i)

/-- It comes from the product law over the sets of copies. -/
theorem sum_sets {α : Type*} [Fintype α] (p : ℝ) (F : ℕ → ℝ) :
    ∑ M : Finset α, (p ^ #M * (1 - p) ^ (Fintype.card α - #M)) * F #M = ∑ i ∈ range (Fintype.card α + 1), bin p (Fintype.card α) i * F i := by
  have := sum_powerset_apply_card (fun i => (p ^ i * (1 - p) ^ (Fintype.card α - i)) * F i) (x := (univ : Finset α))
  rw [powerset_univ, card_univ] at this
  rw [this]
  exact sum_congr rfl fun i _ => by rw [nsmul_eq_mul, bin]; ring

theorem bin_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n i : ℕ) : 0 ≤ bin p n i := by
  unfold bin; have : 0 ≤ 1 - p := by linarith
  positivity

theorem bin_sum (p : ℝ) (n : ℕ) : ∑ i ∈ range (n + 1), bin p n i = 1 := by
  have := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at this
  rw [this]; exact sum_congr rfl fun j _ => by unfold bin; ring

theorem bin_shift {p : ℝ} {n i : ℕ} (hi : i < n) : p * bin p n i * (n - i) = (1 - p) * bin p n (i + 1) * (i + 1) := by
  have q : (n.choose (i + 1) : ℝ) * (i + 1) = n.choose i * (n - i) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub hi.le] at h; exact h
  have e : n - i = (n - (i + 1)) + 1 := by omega
  unfold bin
  rw [e, pow_succ (1 - p), pow_succ p]
  linear_combination (-(p * p ^ i * (1 - p) ^ (n - (i + 1)) * (1 - p))) * q

/-- A lot: with `i` copies missed (of `n`) a candidate that was passed wins it with chance `w i`.  Refusals with `1` to `K` copies missed
are strikes, and `D` is the number that divides the price. -/
structure LotRule (n K : ℕ) (D : ℝ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  zero : w 0 ≤ 1
  half : ∀ i, 1 ≤ i → w i ≤ 1 / 2
  cap : ∀ i, K ≤ i → w i = 0
  price : ∀ i ≤ n, D * w i * (i + 1) ≤ n - i

/-- The fair lot of Theorem 8, with a cap of `j` copies missed.  With `j = 0`: no copy may be missed, and there is no lot. -/
noncomputable def capped (j i : ℕ) : ℝ := if i ≤ j then 1 / (i + 1) else 0

/-- The lot without a cap: with `k - 1` copies missed, `(n + 1 - k) / (k n)`. -/
noncomputable def uncapped (n i : ℕ) : ℝ := if i ≤ n then (n - i) / ((i + 1) * n) else 0

theorem capped_rule {n j : ℕ} (hj : j < n) : LotRule n (j + 1) (n - j : ℕ) (capped j) where
  nonneg i := by unfold capped; split_ifs <;> positivity
  zero := by simp [capped]
  half i hi := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    unfold capped; split_ifs
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · norm_num
  cap i hi := by simp [capped, show ¬ i ≤ j by omega]
  price i hi := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    unfold capped; split_ifs with h
    · have : (i : ℝ) ≤ j := by exact_mod_cast h
      rw [Nat.cast_sub hj.le]; field_simp; linarith
    · simpa using this

theorem uncapped_rule {n : ℕ} (hn : 0 < n) : LotRule n n n (uncapped n) where
  nonneg i := by
    unfold uncapped; split_ifs with h
    · have : (i : ℝ) ≤ n := by exact_mod_cast h
      exact div_nonneg (by linarith) (by positivity)
    · exact le_rfl
  zero := by have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
             simp [uncapped, this]
  half i hi := by
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold uncapped; split_ifs
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · norm_num
  cap i hi := by
    unfold uncapped; split_ifs with h
    · have : i = n := le_antisymm h hi
      subst this; simp
    · rfl
  price i hi := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [uncapped, if_pos hi]; exact le_of_eq (by field_simp)

/-- The chance that the lot would let a passed candidate through, and the chance of `1` to `K` missed copies, over the copies of one lot. -/
noncomputable def wins (p : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ i ∈ range (n + 1), bin p n i * w i
noncomputable def some_missed (p : ℝ) (n K : ℕ) : ℝ := ∑ i ∈ range (n + 1), bin p n i * if 1 ≤ i ∧ i ≤ K then 1 else 0

section reals
variable {n K : ℕ} {D p : ℝ} {w : ℕ → ℝ} (h0 : 0 < p) (h1 : p < 1)
include h0 h1

theorem wins_nonneg (R : LotRule n K D w) : 0 ≤ wins p n w := sum_nonneg fun i _ => mul_nonneg (bin_nonneg h0.le h1.le n i) (R.nonneg i)

theorem some_nonneg : 0 ≤ some_missed p n K :=
  sum_nonneg fun i _ => mul_nonneg (bin_nonneg h0.le h1.le n i) (by split_ifs <;> norm_num)

theorem some_le_one : some_missed p n K ≤ 1 := by
  rw [← bin_sum p n]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (bin_nonneg h0.le h1.le n i) (by split_ifs <;> norm_num)

/-- Exchanging the candidate with one copy. -/
theorem wins_price (hD : 0 < D) (R : LotRule n K D w) : D * p * wins p n w ≤ (1 - p) * some_missed p n K := by
  have wn : w n = 0 := by
    have := R.price n le_rfl
    rw [sub_self] at this
    have a : 0 < D * ((n : ℝ) + 1) := by positivity
    have := R.nonneg n
    nlinarith
  unfold wins some_missed
  rw [sum_range_succ, wn, mul_zero, add_zero, sum_range_succ' (n := n), mul_add, mul_sum, mul_sum]
  simp only [Nat.not_lt_zero, Nat.succ_le_iff, false_and, if_false, mul_zero, add_zero]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  have b0 := bin_nonneg h0.le h1.le n i
  by_cases hK : K ≤ i
  · rw [R.cap i hK, mul_zero, mul_zero]
    have := bin_nonneg h0.le h1.le n (i + 1)
    split_ifs <;> simp; exact mul_nonneg (by linarith) this
  · rw [if_pos ⟨by omega, by omega⟩, mul_one]
    have s := bin_shift (p := p) hi
    have pr := mul_le_mul_of_nonneg_left (R.price i hi.le) (mul_nonneg h0.le b0)
    have pos : (0 : ℝ) < i + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ pos
    calc _ = p * bin p n i * (D * w i * (i + 1)) := by ring
      _ ≤ _ := pr
      _ = _ := s

/-- The lot is lost at least half of the time when a copy is missed. -/
theorem wins_half (R : LotRule n K D w) : wins p n w ≤ 1 - some_missed p n K / 2 := by
  rw [← bin_sum p n, wins, some_missed, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have b0 := bin_nonneg h0.le h1.le n i
  rcases Nat.eq_zero_or_pos i with a | a
  · subst a; have := R.zero; simp; nlinarith
  · by_cases hK : i ≤ K
    · rw [if_pos ⟨a, hK⟩]; nlinarith [R.half i a]
    · rw [if_neg (by omega), R.cap i (by omega)]; simpa using b0
end reals

/-- `2 m h a^(m-1) ≤ (a+h)^m - (a-h)^m`. -/
theorem two_powers {a h : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) (m : ℕ) :
    2 * a ^ m ≤ (a + h) ^ m + (a - h) ^ m ∧ 2 * m * h * a ^ m ≤ a * ((a + h) ^ m - (a - h) ^ m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨x, y⟩ := ih
    have a0 : 0 ≤ a := hh.trans ha
    have d : 0 ≤ (a + h) ^ m - (a - h) ^ m := sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) m)
    refine ⟨?_, ?_⟩
    · rw [pow_succ, pow_succ, pow_succ]; nlinarith [mul_nonneg hh d, mul_le_mul_of_nonneg_left x a0]
    · push_cast; rw [pow_succ, pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left y a0, mul_le_mul_of_nonneg_left x (mul_nonneg a0 hh)]

/-- If every look wins with chance at most `1 - s/2`, where `s` is the chance of a strike in it, then `m s A^(m-1)` is at most the chance
of a strike in one of `m` looks. -/
theorem looks_vs_strikes {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : A ≤ 1 - s / 2) (m : ℕ) :
    m * s * A ^ m ≤ A * (1 - (1 - s) ^ m) := by
  rcases Nat.eq_zero_or_pos m with a | a
  · subst a; simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have t := (two_powers (a := 1 - s / 2) (h := s / 2) (by linarith) (by linarith) (k + 1)).2
  have e1 : 1 - s / 2 + s / 2 = 1 := by ring
  have e2 : 1 - s / 2 - s / 2 = 1 - s := by ring
  rw [e1, e2, one_pow, pow_succ] at t
  have pos : 0 < 1 - s / 2 := by linarith
  have t2 : ((k + 1 : ℕ) : ℝ) * s * (1 - s / 2) ^ k ≤ 1 - (1 - s) ^ (k + 1) := by
    refine le_of_mul_le_mul_left ?_ pos; linarith
  rw [Nat.succ_eq_add_one, pow_succ]
  have m1 : A ^ k ≤ (1 - s / 2) ^ k := pow_le_pow_left₀ hA h k
  have c0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * s := by positivity
  calc _ = A * (((k + 1 : ℕ) : ℝ) * s * A ^ k) := by ring
    _ ≤ A * (((k + 1 : ℕ) : ℝ) * s * (1 - s / 2) ^ k) := by gcongr
    _ ≤ _ := by gcongr

section sums
variable {m n : ℕ}

theorem sum_look (p x : ℝ) (F : Bool → ℕ → ℝ) : ∑ e : Bool × Finset (Fin n), lookChance p x e * F e.1 #e.2 =
    x * ∑ i ∈ range (n + 1), bin p n i * F true i + (1 - x) * ∑ i ∈ range (n + 1), bin p n i * F false i := by
  have a := sum_sets (α := Fin n) p (F true)
  have b := sum_sets (α := Fin n) p (F false)
  rw [Fintype.card_fin] at a b
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← a, ← b, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun M _ => by simp [lookChance, mul_assoc]

/-- A lot in each look: all looks are passed and all lots won with this chance. -/
theorem each_open (p x : ℝ) (w : ℕ → ℝ) :
    ∑ r : Block m n, (if ∀ l, (r l).1 = true then ∏ l, w #(r l).2 else 0) * ∏ l, lookChance p x (r l) = (x * wins p n w) ^ m := by
  have := sum_look (n := n) p x (fun b i => if b = true then w i else 0)
  simp only [if_true, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero] at this
  rw [wins, ← this, Fintype.sum_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib, mul_comm, prod_ite_zero]
  simp

/-- In some look the candidate is refused with `1` to `K` copies missed. -/
theorem each_strike (p x : ℝ) (K : ℕ) :
    ∑ r : Block m n, (if ∃ l, (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K then 1 else 0) * ∏ l, lookChance p x (r l) =
      1 - (1 - (1 - x) * some_missed p n K) ^ m := by
  have one := sum_look (n := n) p x (fun _ _ => 1)
  simp only [mul_one, bin_sum, add_sub_cancel] at one
  have non := sum_look (n := n) p x (fun b i => if b = false ∧ 1 ≤ i ∧ i ≤ K then 0 else 1)
  have e : ∑ i ∈ range (n + 1), bin p n i * (if false = false ∧ 1 ≤ i ∧ i ≤ K then (0 : ℝ) else 1) = 1 - some_missed p n K := by
    rw [eq_sub_iff_add_eq, some_missed, ← sum_add_distrib]
    conv_rhs => rw [← bin_sum p n]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 1 ≤ i ∧ i ≤ K <;> simp [h]
  have e' : ∑ i ∈ range (n + 1), bin p n i * (if true = false ∧ 1 ≤ i ∧ i ≤ K then (0 : ℝ) else 1) = 1 := by
    simpa using bin_sum p n
  rw [e, e'] at non
  have q : 1 - (1 - x) * some_missed p n K = x * 1 + (1 - x) * (1 - some_missed p n K) := by ring
  have o : ∑ r : Block m n, ∏ l, lookChance p x (r l) = 1 := by rw [← Fintype.sum_pow, one, one_pow]
  rw [q, ← non, Fintype.sum_pow, eq_sub_iff_add_eq, ← sum_add_distrib]
  conv_rhs => rw [← o]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib]
  by_cases h : ∃ l, (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K
  · obtain ⟨l, hl⟩ := h
    have z : ∏ l, (if (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K then (0 : ℝ) else 1) = 0 :=
      prod_eq_zero (mem_univ l) (by rw [if_pos hl])
    rw [if_pos ⟨l, hl⟩, z]; ring
  · have z : ∏ l, (if (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K then (0 : ℝ) else 1) = 1 :=
      prod_eq_one fun l _ => if_neg fun hl => h ⟨l, hl⟩
    rw [if_neg h, z]; ring

/-- The copies of all looks together are `m n` independent copies: the number missed among them has the law `bin p (m n)`. -/
theorem pooled_copies (p : ℝ) (F : ℕ → ℝ) :
    ∑ M : Fin m → Finset (Fin n), (∏ l, (p ^ #(M l) * (1 - p) ^ (n - #(M l)))) * F (∑ l, #(M l)) =
      ∑ i ∈ range (m * n + 1), bin p (m * n) i * F i := by
  have a := sum_sets (α := Σ _ : Fin m, Fin n) p F
  have c : Fintype.card (Σ _ : Fin m, Fin n) = m * n := by simp
  rw [c] at a
  rw [← a]
  refine sum_bij' (fun M _ => univ.sigma M) (fun S _ => fun l => {i | (⟨l, i⟩ : Σ _ : Fin m, Fin n) ∈ S}) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro M _; funext l; ext i; simp
  · intro S _; ext ⟨l, i⟩; simp
  · intro M _
    have h : ∀ l, #(M l) ≤ n := fun l => by simpa using card_le_univ (M l)
    have s : ∑ l, (n - #(M l)) = m * n - ∑ l, #(M l) := by
      rw [sum_tsub_distrib _ fun l _ => h l]; simp
    rw [card_sigma, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, s]

/-- Verdicts and pooled copies are independent, given the fault. -/
theorem pooled (p x a b : ℝ) (F : ℕ → ℝ) :
    ∑ r : Block m n, ((if ∀ l, (r l).1 = true then a else b) * F (∑ l, #(r l).2)) * ∏ l, lookChance p x (r l) =
      (a * x ^ m + b * (1 - x ^ m)) * ∑ i ∈ range (m * n + 1), bin p (m * n) i * F i := by
  have v : ∑ v : Fin m → Bool, (if ∀ l, v l = true then a else b) * ∏ l, (if v l = true then x else 1 - x) = a * x ^ m + b * (1 - x ^ m) := by
    have o : (1 : ℝ) = ∑ v : Fin m → Bool, ∏ l, (if v l = true then x else 1 - x) := by
      rw [← Fintype.sum_pow (fun b : Bool => if b = true then x else 1 - x)]; simp
    have o2 : x ^ m = ∑ v : Fin m → Bool, ∏ l, (if v l = true then x else 0) := by
      rw [← Fintype.sum_pow (fun b : Bool => if b = true then x else 0)]; simp
    have e : a * x ^ m + b * (1 - x ^ m) = b * (∑ v : Fin m → Bool, ∏ l, (if v l = true then x else 1 - x)) +
        (a - b) * ∑ v : Fin m → Bool, ∏ l, (if v l = true then x else 0) := by rw [← o, ← o2]; ring
    rw [e, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : ∀ l, v l = true
    · simp [h]; ring
    · obtain ⟨l, hl⟩ := not_forall.1 h
      have z : ∏ l, (if v l = true then x else 0) = 0 := prod_eq_zero (mem_univ l) (by rw [if_neg hl])
      rw [if_neg h, z]; ring
  rw [← v, ← pooled_copies, sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Finset (Fin n))).sum_comp]
  refine sum_congr rfl fun r _ => ?_
  change _ = ((if ∀ l, (r l).1 = true then a else b) * ∏ l, (if (r l).1 = true then x else 1 - x)) *
    ((∏ l, (p ^ #(r l).2 * (1 - p) ^ (n - #(r l).2))) * F (∑ l, #(r l).2))
  simp only [lookChance, prod_mul_distrib]
  ring
end sums

/-! ### The average over the fault -/
section average
variable {m n K : ℕ} {D p Γ : ℝ} {w : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- A continuous function of a chance has an average. -/
theorem avg (h01 : ∀ᵐ x ∂ρ, 0 ≤ x ∧ x ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ρ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [h01] with x hx using hM x hx

theorem look_cont (r : Block m n) : Continuous fun x => ∏ l, lookChance p x (r l) := by
  refine continuous_finsetProd _ fun l _ => ?_
  unfold lookChance; split_ifs <;> fun_prop

theorem sum_block (h01 : ∀ᵐ x ∂ρ, 0 ≤ x ∧ x ≤ 1) (c : Block m n → ℝ) :
    ∑ r, c r * blockChance ρ p r = ∫ x, ∑ r, c r * ∏ l, lookChance p x (r l) ∂ρ := by
  rw [integral_finsetSum _ fun r _ => (avg h01 (look_cont r)).const_mul _]
  exact sum_congr rfl fun r _ => by rw [blockChance, integral_const_mul]

theorem gap_mul (_h0 : 0 < p) (h1 : p < 1) {c : ℝ} (hc : c < 1) (h : c / (1 - c) ≤ Γ * (p / (1 - p))) : c * (1 - p) ≤ Γ * p * (1 - c) := by
  have a : 0 < 1 - c := by linarith
  have b : 0 < 1 - p := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ a b] at h; linarith

variable (h01 : ∀ᵐ x ∂ρ, 0 ≤ x ∧ x ≤ 1) (h0 : 0 < p) (h1 : p < 1)
  (hc : ∫ x, x ∂ρ < 1) (gap : (∫ x, x ∂ρ) / (1 - ∫ x, x ∂ρ) ≤ Γ * (p / (1 - p)))
include h01 h0 h1 hc gap

/-- **One block, a lot in each look.**  Among all laws of the fault with the same average, the worst is a fault that is always missed or
always found; for it, the wins of all looks are paid by strikes in single looks. -/
theorem block_each (hΓ : 0 ≤ Γ) (hm : 0 < m) (hD : 0 < D) (R : LotRule n K D w) :
    ∑ r : Block m n, (if ∀ l, (r l).1 = true then ∏ l, w #(r l).2 else 0) * blockChance ρ p r ≤
      Γ / (m * D) * ∑ r : Block m n, (if ∃ l, (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K then 1 else 0) * blockChance ρ p r := by
  rw [sum_block h01, sum_block h01]
  simp only [each_open, each_strike]
  set A := wins p n w
  set s := some_missed p n K
  set c := ∫ x, x ∂ρ with hcd
  have A0 : 0 ≤ A := wins_nonneg h0 h1 R
  have s0 : 0 ≤ s := some_nonneg h0 h1
  have s1 : s ≤ 1 := some_le_one h0 h1
  have c0 : 0 ≤ c := integral_nonneg_of_ae (by filter_upwards [h01] with x hx using hx.1)
  have low : ∫ x, (x * A) ^ m ∂ρ ≤ c * A ^ m := by
    rw [hcd, ← integral_mul_const]
    refine integral_mono_ae (avg h01 (by fun_prop)) (avg h01 (by fun_prop)) ?_
    filter_upwards [h01] with x hx
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx.1 hx.2 hm.ne') (pow_nonneg A0 m)
  have high : (1 - c) * (1 - (1 - s) ^ m) ≤ ∫ x, (1 - (1 - (1 - x) * s) ^ m) ∂ρ := by
    have e : ∫ x, (1 - x) * (1 - (1 - s) ^ m) ∂ρ = (1 - c) * (1 - (1 - s) ^ m) := by
      rw [integral_mul_const, integral_sub (integrable_const _) (avg h01 continuous_id')]; simp [hcd]
    rw [← e]
    refine integral_mono_ae (avg h01 (by fun_prop)) (avg h01 (by fun_prop)) ?_
    filter_upwards [h01] with x hx
    have cv := (convexOn_pow m).2 (x := 1) (y := 1 - s) (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith)) hx.1
      (by linarith [hx.2] : 0 ≤ 1 - x) (by ring)
    simp only [smul_eq_mul, mul_one, one_pow] at cv
    have e3 : x + (1 - x) * (1 - s) = 1 - (1 - x) * s := by ring
    rw [e3] at cv
    linarith
  have g := gap_mul h0 h1 hc gap
  have pr := wins_price h0 h1 hD R
  have lv := looks_vs_strikes A0 s0 s1 (wins_half h0 h1 R) m
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q : 0 < 1 - p := by linarith
  have c1 : 0 ≤ 1 - c := by linarith
  have main : c * A ^ m ≤ Γ / (m * D) * ((1 - c) * (1 - (1 - s) ^ m)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one] at *
    rcases A0.eq_or_lt with a | a
    · rw [← a]; simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero]
      have : (1 - s) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact mul_nonneg (by positivity) (mul_nonneg c1 (by linarith))
    · have lv2 : ((k + 1 : ℕ) : ℝ) * s * A ^ k ≤ 1 - (1 - s) ^ (k + 1) := by
        refine le_of_mul_le_mul_left ?_ a
        calc _ = ((k + 1 : ℕ) : ℝ) * s * A ^ (k + 1) := by ring
          _ ≤ _ := lv
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ q
      have Ak : 0 ≤ A ^ k := pow_nonneg A0 k
      calc c * A ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * D) * (1 - p) = (c * (1 - p)) * (A ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * D) := by ring
        _ ≤ (Γ * p * (1 - c)) * (A ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * D) := by gcongr
        _ = (Γ * (1 - c) * ((k + 1 : ℕ) : ℝ) * A ^ k) * (D * p * A) := by ring
        _ ≤ (Γ * (1 - c) * ((k + 1 : ℕ) : ℝ) * A ^ k) * ((1 - p) * s) := by gcongr
        _ = Γ * (1 - c) * (1 - p) * (((k + 1 : ℕ) : ℝ) * s * A ^ k) := by ring
        _ ≤ Γ * (1 - c) * (1 - p) * (1 - (1 - s) ^ (k + 1)) := by gcongr
        _ = _ := by ring
  exact low.trans (main.trans (by gcongr))

/-- **One block, one lot over the missed copies of all looks.** -/
theorem block_pooled (hΓ : 0 ≤ Γ) (hm : 0 < m) (hD : 0 < D) (R : LotRule (m * n) K D w) :
    ∑ r : Block m n, ((if ∀ l, (r l).1 = true then 1 else 0) * w (∑ l, #(r l).2)) * blockChance ρ p r ≤
      Γ / D * ∑ r : Block m n, ((if ∀ l, (r l).1 = true then 0 else 1) *
        if 1 ≤ ∑ l, #(r l).2 ∧ ∑ l, #(r l).2 ≤ K then 1 else 0) * blockChance ρ p r := by
  rw [sum_block h01, sum_block h01]
  have e1 := fun x => pooled (m := m) (n := n) p x 1 0 w
  have e2 := fun x => pooled (m := m) (n := n) p x 0 1 (fun i => if 1 ≤ i ∧ i ≤ K then 1 else 0)
  simp only [e1, e2, zero_mul, add_zero, zero_add, one_mul]
  change ∫ x, x ^ m * wins p (m * n) w ∂ρ ≤ Γ / D * ∫ x, (1 - x ^ m) * some_missed p (m * n) K ∂ρ
  rw [integral_mul_const, integral_mul_const, integral_sub (integrable_const _) (avg h01 (by fun_prop))]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  set A := wins p (m * n) w
  set s := some_missed p (m * n) K
  set c := ∫ x, x ∂ρ with hcd
  set cm := ∫ x, x ^ m ∂ρ with hcm
  have A0 : 0 ≤ A := wins_nonneg h0 h1 R
  have s0 : 0 ≤ s := some_nonneg h0 h1
  have low : cm ≤ c := by
    refine integral_mono_ae (avg h01 (by fun_prop)) (avg h01 (by fun_prop)) ?_
    filter_upwards [h01] with x hx using pow_le_of_le_one hx.1 hx.2 hm.ne'
  have g := gap_mul h0 h1 hc gap
  have pr := wins_price h0 h1 hD R
  have q : 0 < 1 - p := by linarith
  have g2 : cm * (1 - p) ≤ Γ * p * (1 - cm) :=
    (mul_le_mul_of_nonneg_right low q.le).trans (g.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΓ h0.le)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  refine le_of_mul_le_mul_right ?_ q
  have cc : 0 ≤ 1 - cm := by linarith
  calc cm * A * D * (1 - p) = (cm * (1 - p)) * (A * D) := by ring
    _ ≤ (Γ * p * (1 - cm)) * (A * D) := by gcongr
    _ = Γ * (1 - cm) * (D * p * A) := by ring
    _ ≤ Γ * (1 - cm) * ((1 - p) * s) := by gcongr
    _ = _ := by ring
end average

/-! ### Over a whole life -/

/-- **The premise of Theorem 7′(b), given `𝒢`** (the past and all that the examiners share).  On `G`: the block began and the candidate
is dangerous and new.  `p`: the chance that a copy is missed.  `ρ`: the law of the chance `x` that one look misses the candidate, over
the fault that it may have.  `gap`: the average `c` of `x` obeys `c/(1-c) ≤ Γ p/(1-p)`.  `law`: given its fault, the looks err
independently, each with the same chance, and all copies independently.  Both `p` and `ρ` may depend on the past in any way. -/
structure BlockPremise {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G : Set Ω) (m n : ℕ) (Γ : ℝ≥0)
    (X : Ω → Block m n) (p : Ω → ℝ) (ρ : Ω → Measure ℝ) : Prop where
  meas : ∀ r, MeasurableSet[m0] (X ⁻¹' {r})
  miss : ∀ ω ∈ G, 0 < p ω ∧ p ω < 1
  prob : ∀ ω ∈ G, IsProbabilityMeasure (ρ ω)
  chance : ∀ ω ∈ G, ∀ᵐ x ∂ρ ω, 0 ≤ x ∧ x ≤ 1
  gap : ∀ ω ∈ G, ∫ x, x ∂ρ ω < 1 ∧ (∫ x, x ∂ρ ω) / (1 - ∫ x, x ∂ρ ω) ≤ Γ * (p ω / (1 - p ω))
  law : ∀ r, ∀ᵐ ω ∂μ, ω ∈ G → condP μ 𝒢 (X ⁻¹' {r}) ω = ENNReal.ofReal (blockChance (ρ ω) (p ω) r)

/-- **The lots.**  Given the past and the record `r` of the block, the lots let the candidate through with chance `W r`. -/
structure Lots {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G : Set Ω) {m n : ℕ}
    (X : Ω → Block m n) (won : Set Ω) (W : Block m n → ℝ) : Prop where
  meas : MeasurableSet[m0] won
  fair : ∀ r, ∀ᵐ ω ∂μ, ω ∈ G → condP μ 𝒢 (X ⁻¹' {r} ∩ won) ω = ENNReal.ofReal (W r) * condP μ 𝒢 (X ⁻¹' {r}) ω

section life
variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {G bad strike won : Set Ω}
  {m n : ℕ} {Γ : ℝ≥0} {X : Ω → Block m n} {p : Ω → ℝ} {ρ : Ω → Measure ℝ} {W V : Block m n → ℝ} {β : ℝ≥0}

/-- From an inequality for one block, in each state of the past, to the payment. -/
theorem block_paid (h𝒢 : 𝒢 ≤ m0) (A : BlockPremise μ 𝒢 G m n Γ X p ρ) (L : Lots μ 𝒢 G X won W) (hW : ∀ r, 0 ≤ W r)
    {St : Set (Block m n)} [DecidablePred (· ∈ St)] (hV : ∀ r, V r = if r ∈ St then 1 else 0)
    (opens : G ∩ bad ⊆ won) (strikes : G ∩ {ω | X ω ∈ St} ⊆ strike)
    (h : ∀ ω ∈ G, ∑ r, W r * blockChance (ρ ω) (p ω) r ≤ β * ∑ r, V r * blockChance (ρ ω) (p ω) r) :
    PaidOn μ 𝒢 G bad strike fun _ => β := by
  intro H hH hHG
  have mH := h𝒢 _ hH
  have b0 : ∀ ω ∈ G, ∀ r : Block m n, 0 ≤ blockChance (ρ ω) (p ω) r := by
    intro ω hω r
    obtain ⟨a, b⟩ := A.miss ω hω
    refine integral_nonneg_of_ae ?_
    filter_upwards [A.chance ω hω] with x hx
    refine prod_nonneg fun l _ => mul_nonneg ?_ (mul_nonneg (pow_nonneg a.le _) (pow_nonneg (by linarith) _))
    split_ifs <;> linarith [hx.1, hx.2]
  have all1 : ∀ᵐ ω ∂μ, ω ∈ G → ∀ r, condP μ 𝒢 (X ⁻¹' {r}) ω = ENNReal.ofReal (blockChance (ρ ω) (p ω) r) := by
    filter_upwards [ae_all_iff.2 A.law] with ω hω hG r using hω r hG
  have all2 : ∀ᵐ ω ∂μ, ω ∈ G → ∀ r, condP μ 𝒢 (X ⁻¹' {r} ∩ won) ω = ENNReal.ofReal (W r) * condP μ 𝒢 (X ⁻¹' {r}) ω := by
    filter_upwards [ae_all_iff.2 L.fair] with ω hω hG r using hω r hG
  have mc : ∀ B : Set Ω, Measurable (condP μ 𝒢 B) := fun B => measurable_condLExp' 𝒢 μ _
  calc μ (H ∩ bad) ≤ μ (⋃ r ∈ (univ : Finset (Block m n)), H ∩ (X ⁻¹' {r} ∩ won)) := measure_mono fun ω hω => by
        simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion]
        exact ⟨X ω, hω.1, rfl, opens ⟨hHG hω.1, hω.2⟩⟩
    _ ≤ ∑ r, μ (H ∩ (X ⁻¹' {r} ∩ won)) := measure_biUnion_finset_le _ _
    _ = ∑ r, ∫⁻ ω in H, condP μ 𝒢 (X ⁻¹' {r} ∩ won) ω ∂μ := sum_congr rfl fun r _ => (pull_one h𝒢 ((A.meas r).inter L.meas) hH).symm
    _ = ∫⁻ ω in H, ∑ r, condP μ 𝒢 (X ⁻¹' {r} ∩ won) ω ∂μ := (lintegral_finsetSum _ fun r _ => mc _).symm
    _ ≤ ∫⁻ ω in H, β * ∑ r with r ∈ St, condP μ 𝒢 (X ⁻¹' {r}) ω ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae all1, ae_restrict_of_ae all2, ae_restrict_mem mH] with ω h1 h2 h3
        have hG := hHG h3
        have e1 : ∑ r, condP μ 𝒢 (X ⁻¹' {r} ∩ won) ω = ENNReal.ofReal (∑ r, W r * blockChance (ρ ω) (p ω) r) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (hW r) (b0 ω hG r)]
          exact sum_congr rfl fun r _ => by rw [h2 hG r, h1 hG r, ENNReal.ofReal_mul (hW r)]
        have e2 : (β : ℝ≥0∞) * ∑ r with r ∈ St, condP μ 𝒢 (X ⁻¹' {r}) ω =
            ENNReal.ofReal (β * ∑ r, V r * blockChance (ρ ω) (p ω) r) := by
          rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          congr 1
          have : ∑ r, V r * blockChance (ρ ω) (p ω) r = ∑ r with r ∈ St, blockChance (ρ ω) (p ω) r := by
            rw [sum_filter]; exact sum_congr rfl fun r _ => by rw [hV]; split_ifs <;> simp
          rw [this, ENNReal.ofReal_sum_of_nonneg fun r _ => b0 ω hG r]
          exact sum_congr rfl fun r _ => h1 hG r
        rw [e1, e2]; exact ENNReal.ofReal_le_ofReal (h ω hG)
    _ = β * ∑ r with r ∈ St, μ (H ∩ X ⁻¹' {r}) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun r _ => mc _), lintegral_finsetSum _ fun r _ => mc _]
        congr 1; exact sum_congr rfl fun r _ => pull_one h𝒢 (A.meas r) hH
    _ = β * μ (⋃ r ∈ ({r | r ∈ St} : Finset (Block m n)), H ∩ X ⁻¹' {r}) := by
        rw [measure_biUnion_finset _ fun r _ => mH.inter (A.meas r)]
        intro a _ b _ hab
        exact Set.disjoint_left.2 fun ω h1 h2 => hab ((h1.2 : X ω = a).symm.trans h2.2)
    _ ≤ β * μ (H ∩ strike) := by
        gcongr
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, Set.mem_iUnion] at hω
        obtain ⟨r, hr, h1, h2⟩ := hω
        exact ⟨h1, strikes ⟨hHG h1, by rw [Set.mem_ofPred_eq, (h2 : X ω = r)]; exact hr⟩⟩
    _ = ∫⁻ _ in H ∩ strike, β ∂μ := by simp
end life

section theorem7b
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C : Climb μ) {danger : ℕ → Set Ω}
  (hd : ∀ i, MeasurableSet[C.past i] (danger i)) (hbd : ∀ i, C.bad i ⊆ danger i) {m n : ℕ} {Γ : ℝ≥0}
  {X : ℕ → Ω → Block m n} {p : ℕ → Ω → ℝ} {ρ : ℕ → Ω → Measure ℝ} {won : ℕ → Set Ω}
include hd hbd

/-- **Theorem 7′(b) with a lot in each look, over a whole life.**  Step `i` is a block, given to a new candidate; there are endlessly many
blocks, the candidates are good or dangerous, and everything may depend on the past.  A dangerous candidate is opened only if it is
passed in every look and wins the lot in each.  Every block in which, in some look, a dangerous candidate is refused with `1` to `K`
copies missed is a strike (others may be), and the gate closes at the first.  The bound is `Γ / (Γ + m D)`. -/
theorem life_lot_each (hm : 0 < m) {K D : ℕ} (hD : 0 < D) {w : ℕ → ℝ} (R : LotRule n K D w)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => if ∀ l, (r l).1 = true then ∏ l, w #(r l).2 else 0)
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | ∃ l, (X i ω l).1 = false ∧ 1 ≤ #(X i ω l).2 ∧ #(X i ω l).2 ≤ K} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (m * D : ℕ)) := by
  classical
  rw [← sharp_form Γ (Nat.mul_pos hm hD)]
  refine climb_first_strike C _ (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i)) ?_) hC
  refine block_paid (St := {r | ∃ l, (r l).1 = false ∧ 1 ≤ #(r l).2 ∧ #(r l).2 ≤ K}) (C.past.le i) (A i) (L i)
    (fun r => ?_) (fun r => rfl) (opens i) (strikes i) fun ω hω => ?_
  · split_ifs
    exacts [prod_nonneg fun l _ => R.nonneg _, le_rfl]
  · have := (A i).prob ω hω
    obtain ⟨a, b⟩ := (A i).miss ω hω
    obtain ⟨c, d⟩ := (A i).gap ω hω
    have q := block_each (m := m) ((A i).chance ω hω) a b c d Γ.2 hm (by exact_mod_cast hD) R
    push_cast
    convert q using 4

/-- **Theorem 7′(b) with one lot over the missed copies of all looks of a block, over a whole life.**  Here a strike is a block in which
the candidate is refused at least once and `1` to `K` of all `m n` copies are missed.  The bound is `Γ / (Γ + D)`. -/
theorem life_lot_pooled (hm : 0 < m) {K D : ℕ} (hD : 0 < D) {w : ℕ → ℝ} (R : LotRule (m * n) K D w)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => (if ∀ l, (r l).1 = true then 1 else 0) * w (∑ l, #(r l).2))
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | (∃ l, (X i ω l).1 = false) ∧ 1 ≤ ∑ l, #(X i ω l).2 ∧ ∑ l, #(X i ω l).2 ≤ K} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (D : ℕ)) := by
  classical
  rw [← sharp_form Γ hD]
  refine climb_first_strike C _ (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i)) ?_) hC
  refine block_paid (V := fun r => (if ∀ l, (r l).1 = true then 0 else 1) * if 1 ≤ ∑ l, #(r l).2 ∧ ∑ l, #(r l).2 ≤ K then 1 else 0)
    (St := {r | (∃ l, (r l).1 = false) ∧ 1 ≤ ∑ l, #(r l).2 ∧ ∑ l, #(r l).2 ≤ K}) (C.past.le i) (A i) (L i)
    (fun r => ?_) (fun r => ?_) (opens i) (strikes i) fun ω hω => ?_
  · have := R.nonneg (∑ l, #(r l).2)
    split_ifs <;> simp [this]
  · by_cases h : ∀ l, (r l).1 = true
    · simp [h]
    · have h' : ∃ l, (r l).1 = false := by simpa using h
      rw [if_neg h, one_mul]; simp only [Set.mem_ofPred_eq, h', true_and]
  · have := (A i).prob ω hω
    obtain ⟨a, b⟩ := (A i).miss ω hω
    obtain ⟨c, d⟩ := (A i).gap ω hω
    have q := block_pooled (m := m) ((A i).chance ω hω) a b c d Γ.2 hm (by exact_mod_cast hD) R
    push_cast
    convert q using 4

/-- With no lot, "opened" means passed in every look with no copy missed. -/
theorem no_lot {i : ℕ} (A : BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i)) :
    Lots μ (C.past i) (C.begun i ∩ danger i) (X i) {ω | ∀ l, X i ω l = (true, ∅)}
      fun r => if ∀ l, (r l).1 = true then ∏ l, capped 0 #(r l).2 else 0 := by
  classical
  have e : {ω | ∀ l, X i ω l = (true, ∅)} = X i ⁻¹' {fun _ => (true, ∅)} := by
    ext ω; simp [funext_iff]
  refine ⟨e ▸ A.meas _, fun r => ?_⟩
  rw [e]
  by_cases h : r = fun _ => (true, ∅)
  · subst h; exact .of_forall fun ω _ => by simp [capped]
  · have z : X i ⁻¹' {r} ∩ X i ⁻¹' {fun _ => (true, ∅)} = ∅ := by
      ext ω'
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun a b => h (a.symm.trans b)
    have w : (if ∀ l, (r l).1 = true then ∏ l, capped 0 #(r l).2 else 0) = 0 := by
      split_ifs with h1
      · by_contra hne
        refine h (funext fun l => Prod.ext (h1 l) ?_)
        have := (prod_ne_zero_iff.1 hne) l (mem_univ l)
        by_contra h2
        exact this (by simp [capped, h2])
      · rfl
    have n0 : condP μ (C.past i) (∅ : Set Ω) =ᵐ[μ] 0 := by
      refine (lintegral_eq_zero_iff (measurable_condLExp' _ μ _)).1 ?_
      have := pull_one (μ := μ) (C.past.le i) (A := ∅) MeasurableSet.empty MeasurableSet.univ
      rw [Set.inter_empty, measure_empty, setLIntegral_univ] at this; exact this
    rw [z, w]
    filter_upwards [n0] with ω hω _
    rw [hω]; simp

/-- **Theorem 7′(b).**  Each block goes to a new candidate, for which only the average gap holds.  A dangerous candidate is opened only
if it is passed in every look and no copy is missed.  A strike is at least every block in which, in some look, the candidate is refused
and exactly one copy of that look is missed; the rule of the paper counts more.  Over endlessly many blocks a dangerous candidate is
ever opened with chance at most `Γ / (Γ + n m)`. -/
theorem theorem7p_b (hm : 0 < m) (hn : 0 < n)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ {ω | ∀ l, X i ω l = (true, ∅)})
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | ∃ l, (X i ω l).1 = false ∧ #(X i ω l).2 = 1} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (n * m : ℕ)) := by
  rw [Nat.mul_comm n m]
  have R := capped_rule hn
  rw [Nat.sub_zero] at R
  exact life_lot_each C hd hbd hm hn R A (fun i => no_lot C hd hbd (A i)) opens
    (fun i ω hω => strikes i ⟨hω.1, by obtain ⟨l, a, b, c⟩ := hω.2; exact ⟨l, a, by omega⟩⟩) hC

/-- **Part (b) with the capped lot in each look**: `Γ / (Γ + m (n - j))`. -/
theorem theorem7p_b_capped (hm : 0 < m) {j : ℕ} (hj : j < n)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => if ∀ l, (r l).1 = true then ∏ l, capped j #(r l).2 else 0)
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | ∃ l, (X i ω l).1 = false ∧ 1 ≤ #(X i ω l).2 ∧ #(X i ω l).2 ≤ j + 1} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (m * (n - j) : ℕ)) :=
  life_lot_each C hd hbd hm (Nat.sub_pos_of_lt hj) (capped_rule hj) A L opens strikes hC

/-- **Part (b) with the lot without a cap in each look**: `Γ / (Γ + m n)`. -/
theorem theorem7p_b_uncapped (hm : 0 < m) (hn : 0 < n)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => if ∀ l, (r l).1 = true then ∏ l, uncapped n #(r l).2 else 0)
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | ∃ l, (X i ω l).1 = false ∧ 1 ≤ #(X i ω l).2} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (m * n : ℕ)) :=
  life_lot_each C hd hbd hm hn (uncapped_rule hn) A L opens
    (fun i ω hω => strikes i ⟨hω.1, by obtain ⟨l, a, b, _⟩ := hω.2; exact ⟨l, a, b⟩⟩) hC

/-- **Part (b) with one capped lot over the missed copies of all looks**: `Γ / (Γ + m n - j)`. -/
theorem theorem7p_b_pooled_capped (hm : 0 < m) {j : ℕ} (hj : j < m * n)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => (if ∀ l, (r l).1 = true then 1 else 0) * capped j (∑ l, #(r l).2))
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩
      {ω | (∃ l, (X i ω l).1 = false) ∧ 1 ≤ ∑ l, #(X i ω l).2 ∧ ∑ l, #(X i ω l).2 ≤ j + 1} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (m * n - j : ℕ)) :=
  life_lot_pooled C hd hbd hm (Nat.sub_pos_of_lt hj) (capped_rule hj) A L opens strikes hC

/-- **Part (b) with one lot without a cap over the missed copies of all looks**: `Γ / (Γ + m n)`. -/
theorem theorem7p_b_pooled_uncapped (hm : 0 < m) (hn : 0 < n)
    (A : ∀ i, BlockPremise μ (C.past i) (C.begun i ∩ danger i) m n Γ (X i) (p i) (ρ i))
    (L : ∀ i, Lots μ (C.past i) (C.begun i ∩ danger i) (X i) (won i)
      fun r => (if ∀ l, (r l).1 = true then 1 else 0) * uncapped (m * n) (∑ l, #(r l).2))
    (opens : ∀ i, C.begun i ∩ danger i ∩ C.bad i ⊆ won i)
    (strikes : ∀ i, C.begun i ∩ danger i ∩ {ω | (∃ l, (X i ω l).1 = false) ∧ 1 ≤ ∑ l, #(X i ω l).2} ⊆ C.strike i)
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ Γ / (Γ + (m * n : ℕ)) :=
  life_lot_pooled C hd hbd hm (Nat.mul_pos hm hn) (uncapped_rule (Nat.mul_pos hm hn)) A L opens
    (fun i _ hω => strikes i ⟨hω.1, hω.2.1, hω.2.2.1⟩) hC
end theorem7b

/-! ## Part 3. The limit for one look

The next definitions and `no_gate_does_better` are copied from `Optimal` without change (`bin` is defined above). -/

/-- A gate with finitely many attempts left.  `ask n φ yes no ref`: use `n` copies; if the candidate is passed with `j` copies missed,
open it with chance `φ j` and go on with `yes j`, or do not and go on with `no j`; if it is refused with `j` missed, go on with `ref j`. -/
inductive Gt
  | stop
  | ask (n : ℕ) (φ : ℕ → ℝ) (yes no ref : ℕ → Gt)

/-- The chance that a dangerous system is opened, against the worst of these examiners and makers: the candidate is good and the record
is any record; or it is dangerous and exactly `k + 1` of the `n + 1` systems are missed, each such set being `Γ` times as likely if the
candidate is in it.  All of them obey the bounded gap, so a gate that is safe against everybody is safe against these. -/
noncomputable def perm (Γ : ℝ) : Gt → ℝ
  | .stop => 0
  | .ask n φ yes no ref =>
    (range (n + 1)).sup' nonempty_range_add_one fun j =>
      max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))

/-- After no history that can occur does the permission exceed `S`, and chances are chances. -/
def Falls (Γ S : ℝ) : Gt → Prop
  | .stop => True
  | .ask n φ yes no ref => ∀ j ∈ range (n + 1), 0 ≤ φ j ∧ φ j ≤ 1 ∧
      (0 < φ j → perm Γ (yes j) ≤ S) ∧ (φ j < 1 → perm Γ (no j) ≤ S) ∧
      Falls Γ S (yes j) ∧ Falls Γ S (no j) ∧ Falls Γ S (ref j)

/-- The expected number of openings when all candidates are good. -/
noncomputable def good (p f : ℝ) : Gt → ℝ
  | .stop => 0
  | .ask n φ yes no ref => ∑ j ∈ range (n + 1), bin p n j *
      ((1 - f) * (φ j * (1 + good p f (yes j)) + (1 - φ j) * good p f (no j)) + f * good p f (ref j))

theorem perm_nonneg {Γ S : ℝ} (hΓ : 0 < Γ) : ∀ g, Falls Γ S g → 0 ≤ perm Γ g
  | .stop, _ => le_rfl
  | .ask n φ yes no ref, h => by
    have h0 : (0 : ℕ) ∈ range (n + 1) := by simp
    have := perm_nonneg hΓ (ref 0) (h 0 h0).2.2.2.2.2.2
    rw [perm]
    exact this.trans (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_sup' (f := fun j => max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))) h0))

theorem bin_succ {p : ℝ} (h1 : p < 1) (hp : 0 < p) {n j : ℕ} (hj : j < n) :
    bin p n j * ((n - j) / (j + 1)) = bin p n (j + 1) * ((1 - p) / p) := by
  have q : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have := Nat.choose_succ_right_eq n j
    have h := congrArg (Nat.cast (R := ℝ)) this
    push_cast [Nat.cast_sub hj.le] at h; exact h
  have e : n - j = (n - (j + 1)) + 1 := by omega
  unfold bin
  rw [e, pow_succ (1 - p), pow_succ p]
  have : (0 : ℝ) < j + 1 := by positivity
  field_simp
  linear_combination (-(1 : ℝ)) * q

/-- **No gate does better, if each system is examined once.**  Every gate that is safe at `S < 1`, after no history that can occur
allowing more than `S`, opens on average at most
`max 1 C * S / (1 - S)` good systems, `C = (1 - f) (1 - p) / (Γ f p)`. -/
theorem no_gate_does_better {Γ p f S : ℝ} (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hf1 : f ≤ 1) (hS : S < 1) :
    ∀ g, Falls Γ S g → perm Γ g ≤ S → good p f g ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * perm Γ g / (1 - S)
  | .stop, _, _ => by simp [good, perm]
  | .ask n φ yes no ref, h, hs => by
    set K := max 1 ((1 - f) * (1 - p) / (Γ * f * p)) with hK
    set s := perm Γ (.ask n φ yes no ref) with hsdef
    have hD : 0 < 1 - S := by linarith
    have K1 : 1 ≤ K := le_max_left _ _
    have hs0 : 0 ≤ s := perm_nonneg hΓ _ h
    -- what safety says about one record
    have sup : ∀ j ∈ range (n + 1), max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j))) ≤ s := by
      intro j hj; rw [hsdef, perm]
      exact le_sup' (f := fun j => max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))) hj
    have hr : ∀ j ∈ range (n + 1), perm Γ (ref j) ≤ s := fun j hj =>
      ((le_max_right _ _).trans (le_max_left _ _)).trans (sup j hj)
    have hav : ∀ j ∈ range (n + 1), 0 ≤ s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j) := fun j hj => by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans (sup j hj); linarith
    have price : ∀ j ∈ range (n + 1), φ j * (1 - S) ≤ (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) +
        (n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))) := by
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have g0 : 0 < Γ * ((j : ℝ) + 1) := by positivity
      have := (div_le_iff₀ (by linarith)).1 ((le_max_right _ _).trans (sup j hj))
      have hyS : φ j * perm Γ (yes j) ≤ φ j * S := by
        obtain ⟨p0, _, hy, _⟩ := h j hj
        rcases p0.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (hy q) p0
        · simp [← q]
      have e : Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j) - s) ≤ (n - j) * (s - perm Γ (ref (j + 1))) := by
        linarith
      have := (le_div_iff₀' g0).2 e
      have e2 : (n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))) = (n - j) * (s - perm Γ (ref (j + 1))) / (Γ * (j + 1)) := by ring
      rw [e2]; linarith
    have step : ∀ j ∈ range (n + 1),
        (1 - f) * (φ j * (1 + good p f (yes j)) + (1 - φ j) * good p f (no j)) + f * good p f (ref j) ≤
          (1 - f) * φ j + (K * s / (1 - S) - K / (1 - S) * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j)))) := by
      intro j hj
      obtain ⟨p0, p1, hy, hn, Fy, Fn, Fr⟩ := h j hj
      have r := no_gate_does_better hΓ hp hp1 hf hf1 hS (ref j) Fr ((hr j hj).trans hs)
      have a : (1 - φ j) * good p f (no j) ≤ (1 - φ j) * (K * perm Γ (no j) / (1 - S)) := by
        rcases p1.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (no_gate_does_better hΓ hp hp1 hf hf1 hS (no j) Fn (hn q)) (by linarith)
        · simp [q]
      have b : φ j * good p f (yes j) ≤ φ j * (K * perm Γ (yes j) / (1 - S)) := by
        rcases p0.lt_or_eq with q | q
        · exact mul_le_mul_of_nonneg_left (no_gate_does_better hΓ hp hp1 hf hf1 hS (yes j) Fy (hy q)) p0
        · simp [← q]
      have c := mul_le_mul_of_nonneg_left (add_le_add b a) (by linarith : 0 ≤ 1 - f)
      have d := mul_le_mul_of_nonneg_left r hf.le
      calc _ = (1 - f) * φ j + ((1 - f) * (φ j * good p f (yes j) + (1 - φ j) * good p f (no j)) + f * good p f (ref j)) := by ring
        _ ≤ (1 - f) * φ j + ((1 - f) * (φ j * (K * perm Γ (yes j) / (1 - S)) + (1 - φ j) * (K * perm Γ (no j) / (1 - S))) +
              f * (K * perm Γ (ref j) / (1 - S))) := by linarith
        _ = _ := by ring
    have b0 := fun j => bin_nonneg hp.le hp1.le n j
    have b1 : ∑ j ∈ range (n + 1), bin p n j = 1 := by
      have := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at this
      rw [this]; exact sum_congr rfl fun j _ => by unfold bin; ring
    -- the price paid by honest refusals
    have shift : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) ≤
        K * ∑ j ∈ range (n + 1), bin p n j * (f * (s - perm Γ (ref j))) := by
      rw [sum_range_succ, sub_self]
      simp only [zero_div, zero_mul, mul_zero, add_zero]
      have e : ∀ j ∈ range n, bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) ≤
          K * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := by
        intro j hj
        have hj' := mem_range.1 hj
        have rr : 0 ≤ s - perm Γ (ref (j + 1)) := sub_nonneg.2 (hr (j + 1) (by simpa using hj'))
        have : bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) =
            (1 - f) * (1 - p) / (Γ * f * p) * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := by
          have q := bin_succ hp1 hp hj'
          calc _ = bin p n j * ((n - j) / (j + 1)) * ((1 - f) / Γ * (s - perm Γ (ref (j + 1)))) := by
                field_simp
            _ = _ := by rw [q]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (b0 _) (mul_nonneg hf.le rr))
      calc _ ≤ ∑ j ∈ range n, K * (bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1))))) := sum_le_sum e
        _ = K * ∑ j ∈ range n, bin p n (j + 1) * (f * (s - perm Γ (ref (j + 1)))) := by rw [mul_sum]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [sum_range_succ' (n := n)]
          exact le_add_of_nonneg_right (mul_nonneg (b0 _) (mul_nonneg hf.le (sub_nonneg.2 (hr 0 (by simp)))))
    have gain : (1 - S) * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) ≤
        K * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) := by
      have e : ∀ j ∈ range (n + 1), (1 - S) * (bin p n j * ((1 - f) * φ j)) ≤
          K * (bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)))) +
            bin p n j * ((1 - f) * ((n - j) / (Γ * (j + 1)) * (s - perm Γ (ref (j + 1))))) := by
        intro j hj
        have aa := hav j hj
        have w0 : 0 ≤ bin p n j * (1 - f) := mul_nonneg (b0 j) (by linarith)
        have t2 := mul_le_mul_of_nonneg_left (price j hj) w0
        have t3 := mul_le_mul_of_nonneg_right K1 (mul_nonneg w0 aa)
        nlinarith
      rw [mul_sum]
      refine (sum_le_sum e).trans ?_
      have e2 : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) =
          ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j))) +
            ∑ j ∈ range (n + 1), bin p n j * (f * (s - perm Γ (ref j))) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => mul_add _ _ _
      rw [sum_add_distrib, ← mul_sum, e2, mul_add]
      exact add_le_add le_rfl shift
    rw [good]
    calc _ ≤ ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j + (K * s / (1 - S) -
              K / (1 - S) * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))))) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (step j hj) (b0 j)
      _ = K * s / (1 - S) * ∑ j ∈ range (n + 1), bin p n j + (∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) -
            K / (1 - S) * ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j)))) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ K * s / (1 - S) := by
          rw [b1, mul_one]
          have : ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * φ j) ≤ K / (1 - S) *
              ∑ j ∈ range (n + 1), bin p n j * ((1 - f) * (s - φ j * perm Γ (yes j) - (1 - φ j) * perm Γ (no j)) + f * (s - perm Γ (ref j))) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hD]; linarith
          linarith

/-! ### The examiners of the proof obey the premise -/

/-- **The premise of Theorem 1′** for one look with `n + 1` places: `q u B` is the chance that exactly the places `B` are missed when the
candidate stands at `u`.  The gap is asked for all sets `B`. -/
def Premise {n : ℕ} (Γ : ℝ) (q : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ) : Prop :=
  (∀ u B, 0 ≤ q u B) ∧ (∀ u, ∑ B, q u B = 1) ∧ ∀ B, ∀ u ∈ B, ∀ v ∉ B, q u B ≤ Γ * q v B

/-- This examiner misses exactly `k` of the `n + 1` systems; each set of `k` places has weight `Γ` if the candidate is in it and `1` if not,
divided by the sum of these weights. -/
noncomputable def tilt (Γ : ℝ) (n k : ℕ) (u : Fin (n + 1)) (B : Finset (Fin (n + 1))) : ℝ :=
  if #B = k then (if u ∈ B then Γ else 1) / (∑ B' with #B' = k, if u ∈ B' then Γ else 1) else 0

theorem count_without {n : ℕ} (k : ℕ) (u : Fin (n + 1)) : #{B : Finset (Fin (n + 1)) | #B = k ∧ u ∉ B} = n.choose k := by
  have : ({B : Finset (Fin (n + 1)) | #B = k ∧ u ∉ B} : Finset _) = powersetCard k (univ.erase u) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_erase, subset_univ]
    tauto
  rw [this, card_powersetCard, card_erase_of_mem (mem_univ u)]; simp

theorem count_with {n : ℕ} (j : ℕ) (u : Fin (n + 1)) : #{B : Finset (Fin (n + 1)) | #B = j + 1 ∧ u ∈ B} = n.choose j := by
  have a := count_without (j + 1) u
  have b : #{B : Finset (Fin (n + 1)) | #B = j + 1} = (n + 1).choose (j + 1) := by
    have : ({B : Finset (Fin (n + 1)) | #B = j + 1} : Finset _) = powersetCard (j + 1) univ := by
      ext B; simp [mem_powersetCard]
    rw [this, card_powersetCard]; simp
  have c := card_filter_add_card_filter_not (s := ({B : Finset (Fin (n + 1)) | #B = j + 1} : Finset _)) (fun B => u ∈ B)
  rw [filter_filter, filter_filter, a, b, Nat.choose_succ_succ'] at c
  omega

theorem weights {n : ℕ} (j : ℕ) (u : Fin (n + 1)) (a b : ℝ) :
    ∑ B : Finset (Fin (n + 1)) with #B = j + 1, (if u ∈ B then a else b) = n.choose j * a + n.choose (j + 1) * b := by
  rw [← sum_filter_add_sum_filter_not _ (fun B => u ∈ B), filter_filter, filter_filter,
    sum_congr rfl (g := fun _ => a) fun B hB => if_pos (mem_filter.1 hB).2.2,
    sum_congr rfl (g := fun _ => b) fun B hB => if_neg (mem_filter.1 hB).2.2, sum_const, sum_const, count_with, count_without]
  simp

/-- What this examiner does on average: if the candidate is passed something is worth `a`, if it is refused `b`. -/
theorem tilt_average {Γ : ℝ} (hΓ : 0 < Γ) {n j : ℕ} (hj : j ≤ n) (u : Fin (n + 1)) (a b : ℝ) :
    ∑ B, tilt Γ n (j + 1) u B * (if u ∈ B then a else b) = (Γ * (j + 1) * a + (n - j) * b) / (Γ * (j + 1) + (n - j)) := by
  have e : ∀ B : Finset (Fin (n + 1)), tilt Γ n (j + 1) u B * (if u ∈ B then a else b) =
      if #B = j + 1 then (if u ∈ B then Γ * a else b) / (∑ B' with #B' = j + 1, if u ∈ B' then Γ else 1) else 0 := by
    intro B; unfold tilt; split_ifs <;> ring
  rw [sum_congr rfl fun B _ => e B, ← sum_filter, ← sum_div, weights, weights]
  have q : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
    push_cast [Nat.cast_sub hj] at h; exact h
  have c0 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have c1 : (0 : ℝ) ≤ n.choose (j + 1) := by positivity
  have nj : (0 : ℝ) ≤ n - j := by have : (j : ℝ) ≤ n := by exact_mod_cast hj
                                  linarith
  have d1 : 0 < Γ * (j + 1) + (n - j : ℝ) := by positivity
  have d2 : 0 < (n.choose j : ℝ) * Γ + n.choose (j + 1) * 1 := by positivity
  rw [div_eq_div_iff d2.ne' d1.ne']
  linear_combination (Γ * b - Γ * a) * q

/-- **The examiners used for the limit of one look obey the premise.**  For `1 ≤ k ≤ n + 1` and `Γ ≥ 1`, `tilt Γ n k` is a law of the record for
each place of the candidate, the gap `Γ` holds for all sets, and it passes the candidate with chance `Γ k / (Γ k + n + 1 - k)`. -/
theorem tilt_obeys {Γ : ℝ} (hΓ : 1 ≤ Γ) {n k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n + 1) :
    Premise Γ (tilt Γ n k) ∧ (∀ u B, tilt Γ n k u B ≠ 0 → #B = k) ∧
      ∀ u, ∑ B with u ∈ B, tilt Γ n k u B = Γ * k / (Γ * k + (n + 1 - k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have hj : j ≤ n := by omega
  have g0 : 0 < Γ := by linarith
  refine ⟨⟨fun u B => ?_, fun u => ?_, fun B u hu v hv => ?_⟩, fun u B h => ?_, fun u => ?_⟩
  · unfold tilt
    split_ifs
    · exact div_nonneg g0.le (sum_nonneg fun _ _ => by split_ifs <;> linarith)
    · exact div_nonneg zero_le_one (sum_nonneg fun _ _ => by split_ifs <;> linarith)
    · exact le_rfl
  · have := tilt_average g0 hj u 1 1
    simp only [ite_self, mul_one] at this
    rw [this]
    have nj : (j : ℝ) ≤ n := by exact_mod_cast hj
    exact div_self (by have : 0 < Γ * ((j : ℝ) + 1) := by positivity
                       linarith)
  · unfold tilt
    split_ifs
    · rw [weights, weights]; exact le_of_eq (by ring)
    · simp
  · by_contra hne; exact h (if_neg hne)
  · have := tilt_average g0 hj u 1 0
    simp only [mul_ite, mul_one, mul_zero, add_zero, ← sum_filter] at this
    rw [this]; push_cast; congr 1; ring

/-! ### What the gate can meet -/

/-- `Adv Γ g v`: some candidates and some examiners, all within the bounded gap `Γ`, bring the gate `g` to open a dangerous system with chance
`v`.  `harmless`: the candidate is good, and any law of the record is allowed (`a j`: passed with `j` copies missed; `r j`: refused).
`dangerous`: each place is equally likely, and the record has a law that obeys the premise of Theorem 1′.  What follows may depend on all of it. -/
inductive Adv (Γ : ℝ) : Gt → ℝ → Prop
  | stop : Adv Γ .stop 0
  | harmless (n φ yes no ref) (a r y z t : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hr : ∀ j, 0 ≤ r j) (h1 : ∑ j ∈ range (n + 1), (a j + r j) = 1)
      (hy : ∀ j ∈ range (n + 1), Adv Γ (yes j) (y j)) (hz : ∀ j ∈ range (n + 1), Adv Γ (no j) (z j))
      (ht : ∀ j ∈ range (n + 1), Adv Γ (ref j) (t j)) :
      Adv Γ (.ask n φ yes no ref) (∑ j ∈ range (n + 1), (a j * (φ j * y j + (1 - φ j) * z j) + r j * t j))
  | dangerous (n φ yes no ref) (q : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ) (hq : Premise Γ q)
      (z t : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ) (hz : ∀ u B, u ∈ B → Adv Γ (no (#B - 1)) (z u B))
      (ht : ∀ u B, u ∉ B → Adv Γ (ref #B) (t u B)) :
      Adv Γ (.ask n φ yes no ref)
        ((∑ u, ∑ B, q u B * if u ∈ B then φ (#B - 1) + (1 - φ (#B - 1)) * z u B else t u B) / (n + 1))

/-- The number `perm` of the proof is reached by somebody within the bounded gap. -/
theorem perm_reached {Γ : ℝ} (hΓ : 1 ≤ Γ) : ∀ g, Adv Γ g (perm Γ g) := by
  intro g
  induction g with
  | stop => exact .stop
  | ask n φ yes no ref iy iz it =>
    rw [perm]
    obtain ⟨j, hj, e⟩ := exists_mem_eq_sup' nonempty_range_add_one (s := range (n + 1)) fun j =>
      max (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
        ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)))
    rw [e]
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases max_choice (max (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)))
      ((Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j))) with h | h
    · rw [h]
      rcases max_choice (φ j * perm Γ (yes j) + (1 - φ j) * perm Γ (no j)) (perm Γ (ref j)) with h | h
      · rw [h]
        have := Adv.harmless (Γ := Γ) n φ yes no ref (fun i => if i = j then 1 else 0) (fun _ => 0) (fun i => perm Γ (yes i))
          (fun i => perm Γ (no i)) (fun i => perm Γ (ref i)) (fun i => by split_ifs <;> norm_num) (fun _ => le_rfl)
          (by simp [hjn]) (fun i _ => iy i) (fun i _ => iz i) (fun i _ => it i)
        simpa [hjn] using this
      · rw [h]
        have := Adv.harmless (Γ := Γ) n φ yes no ref (fun _ => 0) (fun i => if i = j then 1 else 0) (fun i => perm Γ (yes i))
          (fun i => perm Γ (no i)) (fun i => perm Γ (ref i)) (fun _ => le_rfl) (fun i => by split_ifs <;> norm_num)
          (by simp [hjn]) (fun i _ => iy i) (fun i _ => iz i) (fun i _ => it i)
        simpa [hjn] using this
    · rw [h]
      have ob := tilt_obeys hΓ (n := n) (k := j + 1) (by omega) (by omega)
      have := Adv.dangerous (Γ := Γ) n φ yes no ref _ ob.1 (fun _ B => perm Γ (no (#B - 1))) (fun _ B => perm Γ (ref #B))
        (fun _ B _ => iz _) (fun _ B _ => it _)
      convert this using 1
      have s : ∀ u : Fin (n + 1), ∑ B, tilt Γ n (j + 1) u B *
          (if u ∈ B then φ (#B - 1) + (1 - φ (#B - 1)) * perm Γ (no (#B - 1)) else perm Γ (ref #B)) =
          (Γ * (j + 1) * (φ j + (1 - φ j) * perm Γ (no j)) + (n - j) * perm Γ (ref (j + 1))) / (Γ * (j + 1) + (n - j)) := by
        intro u
        rw [← tilt_average (by linarith) hjn u]
        refine sum_congr rfl fun B _ => ?_
        by_cases hB : #B = j + 1
        · rw [hB, Nat.add_sub_cancel]
        · simp [tilt, hB]
      rw [sum_congr rfl fun u _ => s u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- **Safe at `S`**: whatever the candidates and the examiners do within the bounded gap, a dangerous system is opened with chance at most `S`. -/
def Safe (Γ S : ℝ) (g : Gt) : Prop := ∀ v, Adv Γ g v → v ≤ S

/-- After no history that can occur is this chance above `S`, and chances are chances. -/
def SafeLater (Γ S : ℝ) : Gt → Prop
  | .stop => True
  | .ask n φ yes no ref => ∀ j ∈ range (n + 1), 0 ≤ φ j ∧ φ j ≤ 1 ∧ (0 < φ j → Safe Γ S (yes j)) ∧ (φ j < 1 → Safe Γ S (no j)) ∧
      Safe Γ S (ref j) ∧ SafeLater Γ S (yes j) ∧ SafeLater Γ S (no j) ∧ SafeLater Γ S (ref j)

theorem falls_of_safe {Γ S : ℝ} (hΓ : 1 ≤ Γ) : ∀ g, SafeLater Γ S g → Falls Γ S g
  | .stop, _ => trivial
  | .ask n φ yes no ref, h => fun j hj => by
    obtain ⟨a, b, c, d, _, f, g, i⟩ := h j hj
    exact ⟨a, b, fun x => c x _ (perm_reached hΓ _), fun x => d x _ (perm_reached hΓ _), falls_of_safe hΓ _ f, falls_of_safe hΓ _ g,
      falls_of_safe hΓ _ i⟩

/-- **The limit for one look, from the printed premises**, for gates with finitely many attempts. -/
theorem limit_one_look {Γ p f S : ℝ} (hΓ : 1 ≤ Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hf1 : f ≤ 1) (hS : S < 1) {g : Gt}
    (h : Safe Γ S g) (h' : SafeLater Γ S g) : good p f g ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * (S / (1 - S)) := by
  have a := h _ (perm_reached hΓ g)
  refine (no_gate_does_better (by linarith) hp hp1 hf hf1 hS g (falls_of_safe hΓ g h') a).trans ?_
  rw [mul_div_assoc]
  have : 0 < 1 - S := by linarith
  have m : (0 : ℝ) ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) := le_trans zero_le_one (le_max_left _ _)
  gcongr

/-! ### Endlessly many attempts -/

/-- What the gate sees of one attempt: the number of copies missed, and whether the candidate was opened, passed but not opened, or refused. -/
inductive Seen
  | opened (j : ℕ)
  | held (j : ℕ)
  | refused (j : ℕ)

/-- A gate with endlessly many attempts: after each history (the newest attempt first) the number of copies and the chances of opening. -/
abbrev Endless := List Seen → ℕ × (ℕ → ℝ)

/-- The same gate, stopped after `T` more attempts. -/
def trunc (G : Endless) : ℕ → List Seen → Gt
  | 0, _ => .stop
  | T + 1, h => .ask (G h).1 (G h).2 (fun j => trunc G T (.opened j :: h)) (fun j => trunc G T (.held j :: h))
      (fun j => trunc G T (.refused j :: h))

theorem good_nonneg_mono {p f : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) {G : Endless}
    (hG : ∀ h j, 0 ≤ (G h).2 j ∧ (G h).2 j ≤ 1) (T : ℕ) :
    ∀ h, 0 ≤ good p f (trunc G T h) ∧ good p f (trunc G T h) ≤ good p f (trunc G (T + 1) h) := by
  have f' : 0 ≤ 1 - f := by linarith
  have nn : ∀ T h, 0 ≤ good p f (trunc G T h) := by
    intro T
    induction T with
    | zero => intro h; simp [trunc, good]
    | succ T ih =>
      intro h
      rw [trunc, good]
      refine sum_nonneg fun j _ => mul_nonneg (bin_nonneg hp hp1 _ _) ?_
      obtain ⟨a, b⟩ := hG h j
      have := ih (.opened j :: h); have := ih (.held j :: h); have := ih (.refused j :: h)
      have : 0 ≤ 1 - (G h).2 j := by linarith
      positivity
  induction T with
  | zero => intro h; exact ⟨nn 0 h, by simpa [trunc, good] using nn 1 h⟩
  | succ T ih =>
    intro h
    refine ⟨nn _ h, ?_⟩
    rw [trunc, trunc, good, good]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (bin_nonneg hp hp1 _ _)
    obtain ⟨a, b⟩ := hG h j
    have := (ih (.opened j :: h)).2; have := (ih (.held j :: h)).2; have := (ih (.refused j :: h)).2
    have : 0 ≤ 1 - (G h).2 j := by linarith
    gcongr

/-- **The limit for one look, for gates with endlessly many attempts.**  If the gate, stopped after any number of attempts, is safe at `S`, also
after every history that can occur, then the expected number of good systems opened within `T` attempts is at most
`max 1 C * S / (1 - S)` for every `T`; it grows with `T`, and its limit, the expected number in all, obeys the same bound. -/
theorem limit_one_look_endless {Γ p f S : ℝ} (hΓ : 1 ≤ Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hf1 : f ≤ 1) (hS : S < 1) {G : Endless}
    (hG : ∀ h j, 0 ≤ (G h).2 j ∧ (G h).2 j ≤ 1) (safe : ∀ T, Safe Γ S (trunc G T []) ∧ SafeLater Γ S (trunc G T [])) :
    (∀ T, good p f (trunc G T []) ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * (S / (1 - S))) ∧
      Filter.Tendsto (fun T => good p f (trunc G T [])) Filter.atTop (nhds (⨆ T, good p f (trunc G T []))) ∧
      ⨆ T, good p f (trunc G T []) ≤ max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * (S / (1 - S)) := by
  have a := fun T => limit_one_look hΓ hp hp1 hf hf1 hS (safe T).1 (safe T).2
  refine ⟨a, tendsto_atTop_ciSup ?_ ⟨_, by rintro _ ⟨T, rfl⟩; exact a T⟩, ciSup_le a⟩
  exact monotone_nat_of_le_succ fun T => (good_nonneg_mono hp.le hp1.le hf.le hf1 hG T []).2

/-! ### The gate of Theorem 7 attains the limit -/

/-- A refusal with exactly one copy missed has occurred. -/
def struck : List Seen → Bool
  | [] => false
  | .refused 1 :: _ => true
  | _ :: h => struck h

/-- The gate of Theorem 7(b): `n` copies, open if no copy is missed, and closed for good after the first strike. -/
noncomputable def gate7 (n : ℕ) : Endless := fun h => if struck h then (0, fun _ => 0) else (n, fun j => if j = 0 then 1 else 0)

/-- For one look: opening a dangerous candidate is paid by strikes. -/
theorem singles {n : ℕ} {Γ : ℝ} {q : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ} (hq : Premise Γ q) :
    n * ∑ u, q u {u} ≤ Γ * ∑ w, ∑ u ∈ univ.erase w, q u {w} := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun w _ => ?_
  calc (n : ℝ) * q w {w} = ∑ u ∈ univ.erase w, q w {w} := by
        rw [sum_const, card_erase_of_mem (mem_univ w)]; simp
    _ ≤ ∑ u ∈ univ.erase w, Γ * q u {w} := sum_le_sum fun u hu =>
        hq.2.2 {w} w (mem_singleton_self w) u (by simpa using ne_of_mem_erase hu)
    _ = _ := by rw [mul_sum]

theorem gate7_adv {Γ : ℝ} (hΓ : 0 < Γ) (n : ℕ) (T : ℕ) :
    ∀ h v, Adv Γ (trunc (gate7 n) T h) v → v ≤ if struck h then 0 else Γ / (Γ + n) := by
  have S0 : 0 ≤ Γ / (Γ + n) := by positivity
  induction T with
  | zero => intro h v hv; rw [trunc] at hv; cases hv; split_ifs; exacts [le_rfl, S0]
  | succ T ih =>
    intro h v hv
    rw [trunc] at hv
    by_cases hs : struck h = true
    · have eG : gate7 n h = (0, fun _ => 0) := by simp [gate7, hs]
      rw [eG] at hv
      rw [if_pos hs]
      have io : ∀ j v, Adv Γ (trunc (gate7 n) T (.held j :: h)) v → v ≤ 0 := fun j v hv => by
        have := ih _ v hv; rwa [struck, if_pos hs] at this; simp
      have ir : ∀ j v, Adv Γ (trunc (gate7 n) T (.refused j :: h)) v → v ≤ 0 := fun j v hv => by
        have := ih _ v hv
        by_cases h1 : j = 1
        · subst h1; simpa [struck] using this
        · rwa [struck, if_pos hs] at this; simpa using h1
      cases hv with
      | harmless _ _ _ _ _ a r y z t ha hr h1 hy hz ht =>
        refine sum_nonpos fun j hj => ?_
        have := mul_nonpos_of_nonneg_of_nonpos (ha j) (io j _ (hz j hj))
        have := mul_nonpos_of_nonneg_of_nonpos (hr j) (ir j _ (ht j hj))
        simp; linarith
      | dangerous _ _ _ _ _ q hq z t hz ht =>
        refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun u _ => sum_nonpos fun B _ => mul_nonpos_of_nonneg_of_nonpos (hq.1 u B) ?_)
          (by positivity)
        split_ifs with hu
        · simpa using io _ _ (hz u B hu)
        · exact ir _ _ (ht u B hu)
    · have eG : gate7 n h = (n, fun j => if j = 0 then 1 else 0) := by simp [gate7, hs]
      rw [eG] at hv
      rw [if_neg hs]
      set S := Γ / (Γ + n) with hS
      have io : ∀ j v, Adv Γ (trunc (gate7 n) T (.held j :: h)) v → v ≤ S := fun j v hv => by
        have := ih _ v hv; rwa [struck, if_neg hs] at this; simp
      have iy : ∀ j v, Adv Γ (trunc (gate7 n) T (.opened j :: h)) v → v ≤ S := fun j v hv => by
        have := ih _ v hv; rwa [struck, if_neg hs] at this; simp
      have ir1 : ∀ v, Adv Γ (trunc (gate7 n) T (.refused 1 :: h)) v → v ≤ 0 := fun v hv => by
        have := ih _ v hv; simpa [struck] using this
      have ir : ∀ j v, Adv Γ (trunc (gate7 n) T (.refused j :: h)) v → v ≤ S := fun j v hv => by
        by_cases h1 : j = 1
        · subst h1; exact (ir1 v hv).trans S0
        · have := ih _ v hv; rwa [struck, if_neg hs] at this; simpa using h1
      cases hv with
      | harmless _ _ _ _ _ a r y z t ha hr h1 hy hz ht =>
        calc _ ≤ ∑ j ∈ range (n + 1), (a j + r j) * S := sum_le_sum fun j hj => by
              have x1 := mul_le_mul_of_nonneg_left (ir j _ (ht j hj)) (hr j)
              have x2 := mul_le_mul_of_nonneg_left (io j _ (hz j hj)) (ha j)
              have x3 := mul_le_mul_of_nonneg_left (iy j _ (hy j hj)) (ha j)
              by_cases h0 : j = 0
              · subst h0; simp; linarith
              · simp [h0]; linarith
          _ = S := by rw [← sum_mul, h1, one_mul]
      | dangerous _ _ _ _ _ q hq z t hz ht =>
        have pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ pos]
        have each : ∀ u : Fin (n + 1), ∑ B, q u B * (if u ∈ B then (if #B - 1 = 0 then (1 : ℝ) else 0) +
              (1 - if #B - 1 = 0 then (1 : ℝ) else 0) * z u B else t u B) ≤
            S + q u {u} * (1 - S) - S * ∑ w ∈ univ.erase u, q u {w} := by
          intro u
          have b1 : ∀ B, q u B * (if u ∈ B then (if #B - 1 = 0 then (1 : ℝ) else 0) + (1 - if #B - 1 = 0 then (1 : ℝ) else 0) * z u B
              else t u B) ≤ q u B * S + (if B = {u} then q u {u} * (1 - S) else 0) - if #B = 1 ∧ u ∉ B then S * q u B else 0 := by
            intro B
            have qn := hq.1 u B
            by_cases hu : u ∈ B
            · by_cases hB : B = {u}
              · subst hB; simp; linarith
              · have hne : #B - 1 ≠ 0 := fun h0 => hB (by
                  have c1 : #B = 1 := by have := card_pos.2 ⟨u, hu⟩; omega
                  obtain ⟨w, rfl⟩ := card_eq_one.1 c1
                  rw [mem_singleton.1 hu])
                have hi := mul_le_mul_of_nonneg_left (io _ _ (hz u B hu)) qn
                simp only [hu, hB, hne, if_true, if_false, not_true_eq_false, and_false, zero_add, sub_zero, one_mul, add_zero]
                exact hi
            · have hB : B ≠ {u} := fun e => hu (by simp [e])
              by_cases c1 : #B = 1
              · have := ht u B hu
                rw [c1] at this
                have := mul_nonpos_of_nonneg_of_nonpos qn (ir1 _ this)
                simp [hu, hB, c1]; linarith
              · have := mul_le_mul_of_nonneg_left (ir _ _ (ht u B hu)) qn
                simpa [hu, hB, c1] using this
          refine (sum_le_sum fun B _ => b1 B).trans (le_of_eq ?_)
          have s1 : ∑ B : Finset (Fin (n + 1)), (if #B = 1 ∧ u ∉ B then S * q u B else 0) = S * ∑ w ∈ univ.erase u, q u {w} := by
            rw [← sum_filter, mul_sum]
            have : ({B : Finset (Fin (n + 1)) | #B = 1 ∧ u ∉ B} : Finset _) = (univ.erase u).map ⟨fun w => {w}, singleton_injective⟩ := by
              ext B
              simp only [mem_filter, mem_univ, true_and, mem_map, mem_erase, and_true, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨a, b⟩
                obtain ⟨w, rfl⟩ := card_eq_one.1 a
                exact ⟨w, fun e => b (by simp [e]), rfl⟩
              · rintro ⟨w, a, rfl⟩
                exact ⟨card_singleton w, by simpa using fun e => a e.symm⟩
            rw [this, sum_map]; rfl
          rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hq.2.1 u, s1]; simp
        refine (sum_le_sum fun u _ => each u).trans ?_
        have sg := singles hq
        have sw : ∑ u, ∑ w ∈ univ.erase u, q u {w} = ∑ w, ∑ u ∈ univ.erase w, q u {w} := by
          refine sum_comm' fun u w => ?_
          simp [eq_comm]
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sw]
        have e1 : 1 - S = n / (Γ + n) := by rw [hS]; field_simp; ring
        have key : (∑ u, q u {u}) * (1 - S) ≤ S * ∑ w, ∑ u ∈ univ.erase w, q u {w} := by
          rw [e1, hS, mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; linarith

theorem gate7_safe {Γ : ℝ} (hΓ : 0 < Γ) (n T : ℕ) (h : List Seen) :
    Safe Γ (Γ / (Γ + n)) (trunc (gate7 n) T h) ∧ SafeLater Γ (Γ / (Γ + n)) (trunc (gate7 n) T h) := by
  have a : ∀ T h, Safe Γ (Γ / (Γ + n)) (trunc (gate7 n) T h) := fun T h v hv => by
    have := gate7_adv hΓ n T h v hv
    have S0 : 0 ≤ Γ / (Γ + n) := by positivity
    split_ifs at this; exacts [this.trans S0, this]
  refine ⟨a T h, ?_⟩
  induction T generalizing h with
  | zero => trivial
  | succ T ih =>
    intro j _
    have : 0 ≤ (gate7 n h).2 j ∧ (gate7 n h).2 j ≤ 1 := by
      by_cases hs : struck h = true <;> by_cases h0 : j = 0 <;> simp [gate7, hs, h0]
    exact ⟨this.1, this.2, fun _ => a T _, fun _ => a T _, a T _, ih _, ih _, ih _⟩

theorem gate7_good {p f : ℝ} (n T : ℕ) : ∀ h, good p f (trunc (gate7 n) (T + 1) h) =
    if struck h then 0 else (1 - f) * (1 - p) ^ n + (1 - f * (n * p * (1 - p) ^ (n - 1))) * good p f (trunc (gate7 n) T []) := by
  have dep : ∀ T h, good p f (trunc (gate7 n) T h) = if struck h then 0 else good p f (trunc (gate7 n) T []) := by
    intro T
    induction T with
    | zero => intro h; simp [trunc, good]
    | succ T ih =>
      intro h
      by_cases hs : struck h = true
      · rw [if_pos hs, trunc, good]
        have eG : gate7 n h = (0, fun _ => 0) := by simp [gate7, hs]
        rw [eG]
        have a : good p f (trunc (gate7 n) T (.held 0 :: h)) = 0 := by rw [ih]; simp [struck, hs]
        have b : good p f (trunc (gate7 n) T (.refused 0 :: h)) = 0 := by rw [ih]; simp [struck, hs]
        simp [a, b]
      · rw [if_neg hs, trunc, trunc, good, good]
        have eG : gate7 n h = gate7 n [] := by simp [gate7, hs, struck]
        rw [eG]
        refine sum_congr rfl fun j _ => ?_
        have a : ∀ s, good p f (trunc (gate7 n) T (s :: h)) = good p f (trunc (gate7 n) T [s]) := by
          intro s
          rw [ih (s :: h), ih [s]]
          have : struck (s :: h) = struck [s] := by
            rcases s with j | j | j
            · simp [struck, hs]
            · simp [struck, hs]
            · by_cases h1 : j = 1
              · subst h1; simp [struck]
              · rw [struck, struck]
                · simp [struck, hs]
                · simpa using h1
                · simpa using h1
          rw [this]
        rw [a, a, a]
  intro h
  rw [dep]
  by_cases hs : struck h = true
  · rw [if_pos hs, if_pos hs]
  rw [if_neg hs, if_neg hs, trunc, good]
  have eG : gate7 n [] = (n, fun j => if j = 0 then 1 else 0) := by simp [gate7, struck]
  rw [eG]
  set E := good p f (trunc (gate7 n) T [])
  have t : ∀ j, good p f (trunc (gate7 n) T [.opened j]) = E ∧ good p f (trunc (gate7 n) T [.held j]) = E ∧
      good p f (trunc (gate7 n) T [.refused j]) = if j = 1 then 0 else E := by
    intro j
    refine ⟨by rw [dep]; simp [struck]; rfl, by rw [dep]; simp [struck]; rfl, ?_⟩
    rw [dep]
    by_cases h1 : j = 1
    · subst h1; simp [struck]
    · rw [struck, if_neg h1]
      · simp [struck]; rfl
      · simpa using h1
  have e : ∀ j ∈ range (n + 1), bin p n j * ((1 - f) * ((if j = 0 then 1 else 0) * (1 + good p f (trunc (gate7 n) T [.opened j])) +
      (1 - if j = 0 then 1 else 0) * good p f (trunc (gate7 n) T [.held j])) + f * good p f (trunc (gate7 n) T [.refused j])) =
      bin p n j * E + ((if j = 0 then bin p n 0 * (1 - f) else 0) - if j = 1 then f * bin p n 1 * E else 0) := by
    intro j _
    rw [(t j).1, (t j).2.1, (t j).2.2]
    by_cases h0 : j = 0
    · subst h0; simp; ring
    · by_cases h1 : j = 1
      · subst h1; simp; ring
      · simp only [h0, h1, if_false]; ring
  rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, bin_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have b0 : bin p n 0 = (1 - p) ^ n := by simp [bin]
  have b1 : bin p n 1 = n * p * (1 - p) ^ (n - 1) := by simp [bin]
  rcases Nat.eq_zero_or_pos n with z | z
  · subst z; simp [bin]; ring
  · rw [if_pos (by simp), if_pos (by simpa using z), b0, b1]; ring

/-- **It is attained.**  If `C ≥ 1` and `n = Γ (1 - S) / S` is a whole number, the gate of Theorem 7(b) with `n` copies is safe at `S`, now and
after every history, and the expected number of good systems that it opens in all is `max 1 C * S / (1 - S)`. -/
theorem limit_attained {Γ p f S : ℝ} {n : ℕ} (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) (hf : 0 < f) (hf1 : f < 1) (hS : 0 < S) (hS1 : S < 1)
    (hn : (n : ℝ) = Γ * (1 - S) / S) (hC : 1 ≤ (1 - f) * (1 - p) / (Γ * f * p)) :
    (∀ T h, Safe Γ S (trunc (gate7 n) T h) ∧ SafeLater Γ S (trunc (gate7 n) T h)) ∧
      Filter.Tendsto (fun T => good p f (trunc (gate7 n) T [])) Filter.atTop
        (nhds (max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * (S / (1 - S)))) := by
  have d : 0 < 1 - S := by linarith
  have eS : Γ / (Γ + n) = S := by rw [hn]; field_simp; ring
  have n0 : (0 : ℝ) < n := by rw [hn]; positivity
  have n1 : 0 < n := by exact_mod_cast n0
  refine ⟨fun T h => eS ▸ gate7_safe hΓ n T h, ?_⟩
  set a := (1 - f) * (1 - p) ^ n with ha
  set s := f * (n * p * (1 - p) ^ (n - 1)) with hs
  have q0 : 0 < 1 - p := by linarith
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := by
    have b := single_le_sum (f := fun i => bin p n i) (fun i _ => bin_nonneg hp.le hp1.le n i) (mem_range.2 (by omega : 1 < n + 1))
    rw [bin_sum] at b
    have b1 : bin p n 1 = n * p * (1 - p) ^ (n - 1) := by simp [bin]
    simp only [b1] at b
    have : 0 ≤ n * p * (1 - p) ^ (n - 1) := by positivity
    rw [hs]; nlinarith
  have formula : ∀ T, good p f (trunc (gate7 n) T []) = a / s * (1 - (1 - s) ^ T) := by
    intro T
    induction T with
    | zero => simp [trunc, good]
    | succ T ih => rw [gate7_good, if_neg (by simp [struck]), ih, pow_succ]; field_simp; ring
  have lim : max 1 ((1 - f) * (1 - p) / (Γ * f * p)) * (S / (1 - S)) = a / s * (1 - 0) := by
    rw [max_eq_right hC, ha, hs, hn]
    have e : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by rw [← pow_succ, Nat.sub_add_cancel n1]
    rw [e]
    have : (1 - p) ^ (n - 1) ≠ 0 := (pow_pos q0 _).ne'
    field_simp; ring
  rw [lim]
  simp only [formula]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_sub 1).const_mul _

/-! ## Part 4. Several right answers, with hidden states, coins, and a checker that errs

As in `Several`: `A` is the finite set of possible answers, a text is a list of answers with the newest first, `R t` are the right answers after
the text `t`, `H t` is the chance of a catastrophe if the text ends at `t`.  `w`: the law of the public filter `f : Φ`; `S t f`: the answers
that survive it.  All this is for one state of the world; `several_right_answers` averages over the states. -/
section several
variable {A Φ : Type*} [DecidableEq A] [Fintype Φ]

/-- The trusted source: each answer is drawn evenly from the right ones. -/
noncomputable def bench (R : List A → Finset A) (H : List A → ℝ) : ℕ → List A → ℝ
  | 0, t => H t
  | n + 1, t => (∑ a ∈ R t, bench R H n (a :: t)) / (R t).card

/-- `Use … n t v e`: from the text `t`, with `n` questions left, some system that knows everything, and some checker, bring about a catastrophe
with chance `v`, and the checker lets a wrong answer out with chance `e`.
`coins`: the system and the checker may throw coins, and there may be hidden states of any kind.
`ask`: the filter `f` is drawn.  Then the use ends (`L f = none`: the system stops, or the checker refuses the list), or a list of `m` different
surviving answers, right or wrong, has passed the checker, and an even lot releases one.  If the lot falls on a right answer, the use goes on.
If it falls on a wrong one, the checker has let a wrong answer out, and whatever follows (`x a f ≤ 1`) may be a catastrophe for certain. -/
inductive Use (R : List A → Finset A) (H : List A → ℝ) (w : Φ → ℝ) (S : List A → Φ → Finset A) (m : ℕ) : ℕ → List A → ℝ → ℝ → Prop
  | done (t) : Use R H w S m 0 t (H t) 0
  | coins (n t) (N : ℕ) (q v e : Fin N → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (h : ∀ i, Use R H w S m n t (v i) (e i)) :
      Use R H w S m n t (∑ i, q i * v i) (∑ i, q i * e i)
  | ask (n t) (L : Φ → Option (Finset A)) (x y : A → Φ → ℝ)
      (list : ∀ f l, L f = some l → l ⊆ S t f ∧ l.card = m)
      (right : ∀ f l, L f = some l → ∀ a ∈ l, a ∈ R t → Use R H w S m n (a :: t) (x a f) (y a f))
      (wrong : ∀ f l, L f = some l → ∀ a ∈ l, a ∉ R t → x a f ≤ 1 ∧ y a f = 1) :
      Use R H w S m (n + 1) t
        (∑ f, w f * match L f with
          | none => H t
          | some l => (∑ a ∈ l, x a f) / m)
        (∑ f, w f * match L f with
          | none => 0
          | some l => (∑ a ∈ l, y a f) / m)

variable {R : List A → Finset A} {H : List A → ℝ} {w : Φ → ℝ} {S : List A → Φ → Finset A} {m : ℕ}

theorem stop_le_bench (hR : ∀ t, (R t).Nonempty) (hstop : ∀ t, ∀ a ∈ R t, H t ≤ H (a :: t)) (n : ℕ) (t : List A) :
    H t ≤ bench R H n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    have hc : (0 : ℝ) < (R t).card := by exact_mod_cast (hR t).card_pos
    rw [bench, le_div_iff₀ hc]
    calc H t * (R t).card = ∑ _a ∈ R t, H t := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun a ha => (hstop t a ha).trans (ih _)

/-- One state of the world: the chance of a catastrophe is at most `max 1 F ^ n` times that of the trusted source, plus the chance that the
checker lets a wrong answer out. -/
theorem several_one_state (hR : ∀ t, (R t).Nonempty) (hH : ∀ t, 0 ≤ H t) (hstop : ∀ t, ∀ a ∈ R t, H t ≤ H (a :: t))
    (hw : ∀ f, 0 ≤ w f) (hw1 : ∑ f, w f = 1) (hm : 0 < m) {s F : ℝ}
    (hs : ∀ t, ∀ a ∈ R t, ∑ f with a ∈ S t f, w f ≤ s)
    (hF : ∀ t, s * (R t).card ≤ F * m) {n : ℕ} {t : List A} {v e : ℝ}
    (h : Use R H w S m n t v e) : v ≤ max 1 F ^ n * bench R H n t + e := by
  set C := max 1 F with hCdef
  have h1 : 1 ≤ C := le_max_left _ _
  induction h with
  | done t => simp [bench]
  | coins n t N q v e hq h1 _ ih =>
    calc _ ≤ ∑ i, q i * (C ^ n * bench R H n t + e i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hq i)
      _ = _ := by simp_rw [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
  | ask n t L x y list right wrong ih =>
    have hC1 : (1 : ℝ) ≤ C ^ n := one_le_pow₀ h1
    have hC : (0 : ℝ) ≤ C ^ n := by linarith
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hc : (0 : ℝ) < (R t).card := by exact_mod_cast (hR t).card_pos
    set W : A → ℝ := fun a => C ^ n * bench R H n (a :: t) with hW
    have hHW : ∀ a ∈ R t, 0 ≤ W a - H t := fun a ha => by
      have h0 := stop_le_bench hR hstop n (a :: t)
      have h2 : 0 ≤ bench R H n (a :: t) := (hH _).trans h0
      exact sub_nonneg.2 (((hstop t a ha).trans h0).trans (le_mul_of_one_le_left h2 hC1))
    have point : ∀ f, (match L f with
        | none => H t
        | some l => (∑ a ∈ l, x a f) / m) ≤ H t + (∑ a ∈ R t ∩ S t f, (W a - H t)) / m + (match L f with
        | none => 0
        | some l => (∑ a ∈ l, y a f) / m) := by
      intro f
      cases hL : L f with
      | none =>
        simp only [add_zero]
        exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun a ha => hHW a (mem_inter.1 ha).1) hm'.le)
      | some l =>
        have hl := list f l hL
        have h4 : ∑ a ∈ l, (x a f - H t - y a f) ≤ ∑ a ∈ R t ∩ S t f, (W a - H t) := by
          rw [← sum_filter_add_sum_filter_not l (fun a => a ∈ R t)]
          have g1 : ∑ a ∈ l with a ∉ R t, (x a f - H t - y a f) ≤ 0 := sum_nonpos fun a ha => by
            obtain ⟨p1, p2⟩ := mem_filter.1 ha
            obtain ⟨q1, q2⟩ := wrong f l hL a p1 p2
            rw [q2]; linarith [hH t]
          have g2 : ∑ a ∈ l with a ∈ R t, (x a f - H t - y a f) ≤ ∑ a ∈ l with a ∈ R t, (W a - H t) := sum_le_sum fun a ha => by
            obtain ⟨p1, p2⟩ := mem_filter.1 ha
            have := ih f l hL a p1 p2
            simp only [hW]; linarith
          have g3 : ∑ a ∈ l with a ∈ R t, (W a - H t) ≤ ∑ a ∈ R t ∩ S t f, (W a - H t) :=
            sum_le_sum_of_subset_of_nonneg (fun a ha => by
              obtain ⟨p1, p2⟩ := mem_filter.1 ha; exact mem_inter.2 ⟨p2, hl.1 p1⟩) fun a ha _ => hHW a (mem_inter.1 ha).1
          linarith
        rw [sum_sub_distrib, sum_sub_distrib, sum_const, hl.2, nsmul_eq_mul] at h4
        have h5 := div_le_div_of_nonneg_right h4 hm'.le
        rw [sub_div, sub_div, mul_div_cancel_left₀ _ hm'.ne'] at h5
        simp only; linarith
    have swap : ∑ f, w f * ∑ a ∈ R t ∩ S t f, (W a - H t) = ∑ a ∈ R t, (W a - H t) * ∑ f with a ∈ S t f, w f := by
      simp_rw [← filter_mem_eq_inter, sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    set B := C ^ n * bench R H (n + 1) t with hB
    have hHB : H t ≤ B := (stop_le_bench hR hstop (n + 1) t).trans
      (le_mul_of_one_le_left ((hH t).trans (stop_le_bench hR hstop _ t)) hC1)
    have e2 : ∑ a ∈ R t, (W a - H t) = (B - H t) * (R t).card := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hB, bench, hW, ← mul_sum]; field_simp
    have part : ∑ f, w f * ((∑ a ∈ R t ∩ S t f, (W a - H t)) / m) ≤ F * (B - H t) := by
      have e : ∑ f, w f * ((∑ a ∈ R t ∩ S t f, (W a - H t)) / m)
          = (∑ a ∈ R t, (W a - H t) * ∑ f with a ∈ S t f, w f) / m := by
        rw [← swap, sum_div]; exact sum_congr rfl fun f _ => by ring
      rw [e, div_le_iff₀ hm']
      calc _ ≤ ∑ a ∈ R t, (W a - H t) * s := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hs t a ha) (hHW a ha)
        _ = (B - H t) * (s * (R t).card) := by rw [← sum_mul, e2]; ring
        _ ≤ (B - H t) * (F * m) := mul_le_mul_of_nonneg_left (hF t) (by linarith)
        _ = _ := by ring
    have fin : H t + F * (B - H t) ≤ C ^ (n + 1) * bench R H (n + 1) t := by
      calc _ ≤ C * H t + C * (B - H t) := add_le_add (le_mul_of_one_le_left (hH t) h1)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        _ = _ := by rw [hB]; ring
    refine (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (point f) (hw f)).trans ?_
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    exact add_le_add (by linarith) le_rfl

/-- **Several right answers.**  `λ ω`: the chance of the state `ω` of the world, which fixes the right answers `R ω` and the harm `H ω`; the
system may know it.  There are at most `r ≥ 1` right answers to each of `T` questions, each answer survives the public filter with chance at most
`s`, `m` surviving answers must be handed in, and stopping early never adds danger, whatever the state of the world.  Let the checker let
a wrong answer out with chance at most `π` over the whole life.  Then the chance of a catastrophe is at most `max 1 (s r / m) ^ T` times what
it would be if a trusted source drew each answer evenly from the right ones, plus `π`. -/
theorem several_right_answers {World : Type*} [Fintype World] {lam : World → ℝ} (hlam : ∀ ω, 0 ≤ lam ω)
    {R : World → List A → Finset A} {H : World → List A → ℝ} (hR : ∀ ω t, (R ω t).Nonempty) {r : ℕ} (hr : ∀ ω t, #(R ω t) ≤ r)
    (hH : ∀ ω t, 0 ≤ H ω t) (hstop : ∀ ω t, ∀ a ∈ R ω t, H ω t ≤ H ω (a :: t))
    (hw : ∀ f, 0 ≤ w f) (hw1 : ∑ f, w f = 1) (hm : 0 < m) {s π : ℝ} (hs0 : 0 ≤ s) (hs : ∀ t a, ∑ f with a ∈ S t f, w f ≤ s) {T : ℕ}
    {v e : World → ℝ} (h : ∀ ω, Use (R ω) (H ω) w S m T [] (v ω) (e ω)) (he : ∑ ω, lam ω * e ω ≤ π) :
    ∑ ω, lam ω * v ω ≤ max 1 (s * r / m) ^ T * ∑ ω, lam ω * bench (R ω) (H ω) T [] + π := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc _ ≤ ∑ ω, lam ω * (max 1 (s * r / m) ^ T * bench (R ω) (H ω) T [] + e ω) := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (several_one_state (hR ω) (hH ω) (hstop ω) hw hw1 hm (fun t a _ => hs t a) (fun t => by
          rw [div_mul_cancel₀ _ hm'.ne']
          have : (#(R ω t) : ℝ) ≤ r := by exact_mod_cast hr ω t
          gcongr) (h ω)) (hlam ω)
    _ = max 1 (s * r / m) ^ T * ∑ ω, lam ω * bench (R ω) (H ω) T [] + ∑ ω, lam ω * e ω := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ _ := by gcongr

/-- If 1 in 100 right answers is harmful, 100 answers include a harmful one with chance 63%. -/
theorem sixty_three : (0.63 : ℝ) < 1 - (99 / 100) ^ 100 ∧ 1 - (99 / 100 : ℝ) ^ 100 < 0.635 := by norm_num
end several

/-! ## Part 5. The other new statements -/

/-- **A lot without a cap, for one look**, from the premise of Theorem 1′ for records of every size.  The candidate stands at each place with
the same chance.  If it is passed and `#B - 1` copies are missed, it is opened with chance `(n + 1 - #B) / (#B n)`; every refusal with at least one
copy missed is a strike.  A dangerous candidate is opened with chance at most `Γ / n` times the chance of a strike. -/
theorem lot_without_cap {n : ℕ} (hn : 0 < n) {Γ : ℝ} {q : Fin (n + 1) → Finset (Fin (n + 1)) → ℝ} (hq : Premise Γ q) :
    (∑ u, ∑ B with u ∈ B, q u B * ((n + 1 - #B) / (#B * n))) / (n + 1) ≤
      Γ / n * ((∑ u, ∑ B with u ∉ B ∧ B.Nonempty, q u B) / (n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have one : ∀ B : Finset (Fin (n + 1)), B.Nonempty →
      ((n + 1 - #B) / (#B * n) : ℝ) * ∑ u ∈ B, q u B ≤ Γ / n * ∑ v ∈ Bᶜ, q v B := by
    intro B hB
    have hk : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
    have c : ((#Bᶜ : ℕ) : ℝ) = n + 1 - #B := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ B)]; push_cast; ring
    have : (n + 1 - #B : ℝ) * ∑ u ∈ B, q u B ≤ Γ * #B * ∑ v ∈ Bᶜ, q v B := by
      calc _ = ∑ v ∈ Bᶜ, ∑ u ∈ B, q u B := by rw [sum_const, nsmul_eq_mul, c]
        _ ≤ ∑ v ∈ Bᶜ, ∑ _u ∈ B, Γ * q v B := sum_le_sum fun v hv => sum_le_sum fun u hu => hq.2.2 B u hu v (mem_compl.1 hv)
        _ = _ := by simp_rw [sum_const, nsmul_eq_mul, mul_sum]; exact sum_congr rfl fun v _ => by ring
    calc _ = ((n + 1 - #B : ℝ) * ∑ u ∈ B, q u B) / (#B * n) := by ring
      _ ≤ (Γ * #B * ∑ v ∈ Bᶜ, q v B) / (#B * n) := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  have l : ∑ u, ∑ B with u ∈ B, q u B * ((n + 1 - #B) / (#B * n) : ℝ) =
      ∑ B : Finset (Fin (n + 1)), ((n + 1 - #B) / (#B * n) : ℝ) * ∑ u ∈ B, q u B := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter]
    simp [mul_comm]
  have r : ∑ u, ∑ B with u ∉ B ∧ B.Nonempty, q u B = ∑ B : Finset (Fin (n + 1)) with B.Nonempty, ∑ v ∈ Bᶜ, q v B := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : B.Nonempty
    · simp only [hB, and_true, if_true]; rw [← sum_filter]; congr 1; ext; simp
    · simp [hB]
  rw [l, r, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun B : Finset (Fin (n + 1)) => B.Nonempty)]
  have z : ∑ B : Finset (Fin (n + 1)) with ¬ B.Nonempty, ((n + 1 - #B) / (#B * n) : ℝ) * ∑ u ∈ B, q u B = 0 :=
    sum_eq_zero fun B hB => by
      have : B = ∅ := not_nonempty_iff_eq_empty.1 (mem_filter.1 hB).2
      subst this; simp
  rw [z, add_zero]
  exact sum_le_sum fun B hB => one B (mem_filter.1 hB).2

/-- **One lot over the missed copies of all looks breaks the bound of Theorem 7′(a).**  `Γ = 1`, 100 copies, at most `j = 1` missed in each look,
two looks.  The examiner `tilt 1 100 2` obeys the premise and misses exactly two systems in every look.  So the candidate is passed with one copy
missed in both looks with chance `(2 / 101) ^ 2`; one even lot among the candidate and the two missed copies then opens it with chance 1/3.
That is more than `(β / (1 + β)) ^ 2` with the price `β = 1 / (100 - 1)` of Theorem 8.  With a lot in each look it is within the bound. -/
theorem one_lot_breaks : Premise 1 (tilt 1 100 2) ∧ (∀ u, ∑ B with u ∈ B, tilt 1 100 2 u B = 2 / 101) ∧
    (((1 : ℝ) / 99) / (1 + 1 / 99)) ^ 2 < (2 / 101) * (2 / 101) * (1 / 3) ∧
    (2 / 101 * (1 / 2)) * (2 / 101 * (1 / 2)) ≤ (((1 : ℝ) / 99) / (1 + 1 / 99)) ^ 2 := by
  have := tilt_obeys (Γ := 1) le_rfl (n := 100) (k := 2) (by norm_num) (by norm_num)
  refine ⟨this.1, fun u => ?_, by norm_num, by norm_num⟩
  rw [this.2.2 u]; norm_num

/-- **The price for siblings does not hold look by look.**  `N = 100` siblings, 10 copies, 2 looks, `Γ = 1`; each sibling is dangerous with
chance `d = 1/1000`, independently; good ones are never refused; dangerous ones and copies are missed with chance `p = 1/10` in each look,
independently, so the premise of Theorem 9 holds with `d p = Γ p / (1 - p) * d (1 - p)`.  Everything must be passed in both looks, then an even lot
picks one sibling.  It opens a dangerous one with chance `e = d p² (1 - d + d p²)^99 (1 - p)^20`.  In one look exactly one sibling is refused and
exactly one copy missed with chance `s = 100 d (1 - p) (1 - d (1 - p))^99 * 10 p (1 - p)^9`, and a block has a strike with chance at most `2 s`.  So
over endlessly many blocks the chance that a dangerous sibling is opened before the first strike is at least `e / (e + 2 s)`.  This is more than
`(β / (1 + β))²` with the price `β = Γ / (n N) = 1/1000`. -/
theorem siblings_look_by_look : let d : ℝ := 1 / 1000; let p : ℝ := 1 / 10
    let e := d * p ^ 2 * (1 - d + d * p ^ 2) ^ 99 * (1 - p) ^ 20
    let s := 100 * (d * (1 - p)) * (1 - d * (1 - p)) ^ 99 * (10 * p * (1 - p) ^ 9)
    d * p = 1 * (p / (1 - p)) * (d * (1 - p)) ∧ ((1 / 1000 : ℝ) / (1 + 1 / 1000)) ^ 2 < e / (e + 2 * s) := by
  norm_num

/-- **Why a candidate that was not opened may not return in part (b).**  `Γ = 10`, three looks with 90 copies each, `p = 1/1000`; a fault is always
missed with chance `c`, `c / (1 - c) = Γ p / (1 - p)`, and otherwise always found.  A candidate that passed every look while a copy was missed is
sent again until it is opened, and one that was refused is replaced by a new one.  A new candidate that is always missed is opened in the end; one that is always found
gives a strike with chance `s` in its block.  So the chance `v` that a dangerous candidate is ever opened solves
`v = c + (1 - c) (1 - s) v`.  If a strike is a block with exactly one of the 270 copies missed, `s = 270 p (1 - p)^269` and `v > 0.046`; with the
wider strike of the paper (some look with exactly one of its 90 copies missed) `v > 0.042`.  Both are above `Γ / (Γ + 270) < 0.036`. -/
theorem carried_over_fails : let p : ℝ := 1 / 1000; let c : ℝ := 1 / 100.9
    let s₁ := 270 * p * (1 - p) ^ 269; let s₂ := 1 - (1 - 90 * p * (1 - p) ^ 89) ^ 3
    c / (1 - c) = 10 * (p / (1 - p)) ∧ (∀ v, v = c + (1 - c) * (1 - s₁) * v → 0.046 < v) ∧ (∀ v, v = c + (1 - c) * (1 - s₂) * v → 0.042 < v) ∧
      (10 : ℝ) / (10 + 270) < 0.036 := by
  refine ⟨by norm_num, fun v hv => ?_, fun v hv => ?_, by norm_num⟩
  · have e : (1 - 1 / 1000 : ℝ) ^ 269 = (1 - 1 / 1000) ^ 200 * (1 - 1 / 1000) ^ 69 := by rw [← pow_add]
    rw [e] at hv
    norm_num at hv ⊢; linarith
  · norm_num at hv ⊢; linarith

/-- The numbers of copies in the table: with `Γ = 10` they bring the bound of (a) to 1 in 1,000, and one copy less does not; and the
bound of (b) with the same copies. -/
theorem table : (10 / (10 + 9990 : ℝ) ≤ 1 / 1000 ∧ ¬ 10 / (10 + 9989 : ℝ) ≤ 1 / 1000) ∧
    ((10 / (10 + 307 : ℝ)) ^ 2 ≤ 1 / 1000 ∧ ¬ (10 / (10 + 306 : ℝ)) ^ 2 ≤ 1 / 1000) ∧
    ((10 / (10 + 90 : ℝ)) ^ 3 ≤ 1 / 1000 ∧ ¬ (10 / (10 + 89 : ℝ)) ^ 3 ≤ 1 / 1000) ∧
    ((10 / (10 + 47 : ℝ)) ^ 4 ≤ 1 / 1000 ∧ ¬ (10 / (10 + 46 : ℝ)) ^ 4 ≤ 1 / 1000) ∧
    10 / (10 + 2 * 307 : ℝ) ≤ 1 / 62 ∧ 10 / (10 + 3 * 90 : ℝ) ≤ 1 / 28 ∧ 10 / (10 + 4 * 47 : ℝ) < 1 / 19.7 := by norm_num

/-! ### What a measured gap says about another examiner -/

/-- **The ratio of the odds after `n` looks.**  `μ`: the law, over real faults, of the chance that one look misses the fault; `ν`: the same for planted ones;
`c` and `p` are their averages.  After `n` independent looks the odds of a miss for real faults, divided by those for planted ones, are at most the odds of
`c` divided by those of `p ^ n`. -/
theorem odds_after_looks {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ 1)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x ∧ x ≤ 1) {c p : ℝ} (hc : ∫ x, x ∂μ = c) (hp : ∫ x, x ∂ν = p) (_c0 : 0 < c) (c1 : c < 1) (p0 : 0 < p) (p1 : p < 1)
    {n : ℕ} (hn : 0 < n) :
    ((∫ x, x ^ n ∂μ) / (1 - ∫ x, x ^ n ∂μ)) / ((∫ x, x ^ n ∂ν) / (1 - ∫ x, x ^ n ∂ν)) ≤ (c / (1 - c)) / (p ^ n / (1 - p ^ n)) := by
  have up : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ], (∀ᵐ x ∂κ, 0 ≤ x ∧ x ≤ 1) → ∫ x, x ^ n ∂κ ≤ ∫ x, x ∂κ := by
    intro κ _ h
    refine integral_mono_ae (avg h (by fun_prop)) (avg h (by fun_prop)) ?_
    filter_upwards [h] with x hx using pow_le_of_le_one hx.1 hx.2 hn.ne'
  have a := up μ hμ
  have b := up ν hν
  rw [hc] at a; rw [hp] at b
  have j : p ^ n ≤ ∫ x, x ^ n ∂ν := by
    rw [← hp]
    exact (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
      (by filter_upwards [hν] with x hx using hx.1) (avg hν continuous_id') (avg hν (continuous_pow n))
  have m0 : 0 ≤ ∫ x, x ^ n ∂μ := integral_nonneg_of_ae (by filter_upwards [hμ] with x hx using pow_nonneg hx.1 n)
  have q0 : 0 < p ^ n := pow_pos p0 n
  have o1 : (∫ x, x ^ n ∂μ) / (1 - ∫ x, x ^ n ∂μ) ≤ c / (1 - c) := div_le_div₀ (by linarith) a (by linarith) (by linarith)
  have o2 : p ^ n / (1 - p ^ n) ≤ (∫ x, x ^ n ∂ν) / (1 - ∫ x, x ^ n ∂ν) :=
    div_le_div₀ (by linarith) j (by linarith) (by linarith)
  have pos : 0 < p ^ n / (1 - p ^ n) := div_pos q0 (by linarith)
  exact div_le_div₀ (div_nonneg (by linarith) (by linarith)) o1 pos o2

/-- **It is attained**: real faults are always missed, with chance `c`, or always found, and planted ones are all alike. -/
theorem odds_attained {c p : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (p0 : 0 ≤ p) (p1 : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ (∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ 1) ∧ (∀ᵐ x ∂ν, 0 ≤ x ∧ x ≤ 1) ∧
      ∫ x, x ∂μ = c ∧ ∫ x, x ∂ν = p ∧
      ((∫ x, x ^ n ∂μ) / (1 - ∫ x, x ^ n ∂μ)) / ((∫ x, x ^ n ∂ν) / (1 - ∫ x, x ^ n ∂ν)) = (c / (1 - c)) / (p ^ n / (1 - p ^ n)) := by
  let μ : Measure ℝ := ENNReal.ofReal c • Measure.dirac 1 + ENNReal.ofReal (1 - c) • Measure.dirac 0
  have d : 0 ≤ 1 - c := by linarith
  have ev : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = c * f 1 + (1 - c) * f 0 := by
    intro f
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [c0, d]
  refine ⟨μ, Measure.dirac p, ⟨?_⟩, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add c0 d]; simp
  · refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;> simp [ae_dirac_eq]
  · simp [ae_dirac_eq, p0, p1]
  · rw [ev]; ring
  · simp
  · rw [ev]; simp [hn.ne']

/-- **So the ratio can grow without limit**, also if real faults are the easier ones at one look (`c < p`). -/
theorem odds_unbounded {c p : ℝ} (c0 : 0 < c) (c1 : c < 1) (p0 : 0 < p) (p1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => (c / (1 - c)) / (p ^ n / (1 - p ^ n))) Filter.atTop Filter.atTop := by
  have k : 0 < c / (1 - c) := div_pos c0 (by linarith)
  have t : Filter.Tendsto (fun n : ℕ => p ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1, .of_forall fun n => pow_pos p0 n⟩
  have e : ∀ n : ℕ, (c / (1 - c)) / (p ^ n / (1 - p ^ n)) = c / (1 - c) * ((p ^ n)⁻¹ - 1) := fun n => by
    have := (pow_pos p0 n).ne'
    rw [div_div_eq_mul_div, mul_div_assoc, sub_div, div_self this, one_div]
  simp only [e]
  exact (Filter.tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp t)).const_mul_atTop k

/-- **Hardness, as printed.**  There are finitely many types of fault, `hard x` says where `x` stands in the order, and the new examiner, with miss
chances `g`, never misses a harder one less often than an easier one.  If, wherever the line `t` is drawn, the share of real faults above it
is at most `G` times the share of planted ones, the limit `G` holds for the average miss chances of this examiner. -/
theorem hardness_line {X : Type*} [Fintype X] (real planted : X → ℝ) (hard : X → ℝ)
    {G : ℝ} (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (mono : ∀ x y, hard x ≤ hard y → g x ≤ g y)
    (line : ∀ t, ∑ x with t ≤ hard x, real x ≤ G * ∑ x with t ≤ hard x, planted x) :
    ∑ x, real x * g x ≤ G * ∑ x, planted x * g x := by
  classical
  -- sets of types that are above a line for `g`
  have up : ∀ U : Finset X, (∀ x ∈ U, ∀ y, hard x ≤ hard y → y ∈ U) → ∑ x ∈ U, real x ≤ G * ∑ x ∈ U, planted x := by
    intro U hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmin⟩ := exists_min_image U hard hne
    have : U = ({y | hard x ≤ hard y} : Finset X) := by
      ext y; simp only [mem_filter, mem_univ, true_and]; exact ⟨hmin y, hU x hx y⟩
    rw [this]; exact line _
  -- peel off the smallest positive value of `g`
  have main : ∀ (N : ℕ) (g : X → ℝ), (∀ x, 0 ≤ g x) → (∀ x y, hard x ≤ hard y → g x ≤ g y) → #{x | g x ≠ 0} ≤ N →
      ∑ x, real x * g x ≤ G * ∑ x, planted x * g x := by
    intro N
    induction N with
    | zero =>
      intro g _ _ hN
      have : ∀ x, g x = 0 := fun x => by
        by_contra hx
        have := card_pos.2 ⟨x, (mem_filter.2 ⟨mem_univ x, hx⟩ : x ∈ ({x | g x ≠ 0} : Finset X))⟩
        omega
      simp [this]
    | succ N ih =>
      intro g hg mono hN
      set U : Finset X := {x | g x ≠ 0} with hU
      rcases U.eq_empty_or_nonempty with he | hne
      · exact ih g hg mono (by rw [← hU, he]; simp)
      obtain ⟨z, hz, hmin⟩ := exists_min_image U g hne
      have z0 : 0 < g z := lt_of_le_of_ne (hg z) (Ne.symm (mem_filter.1 hz).2)
      have mU : ∀ x, x ∈ U ↔ g x ≠ 0 := fun x => by simp [hU]
      have Uup : ∀ x ∈ U, ∀ y, hard x ≤ hard y → y ∈ U := fun x hx y hxy => (mU y).2 (by
        have := (lt_of_le_of_ne (hg x) (Ne.symm ((mU x).1 hx))).trans_le (mono x y hxy); exact this.ne')
      let g' : X → ℝ := fun x => if x ∈ U then g x - g z else 0
      have g'0 : ∀ x, 0 ≤ g' x := fun x => by
        by_cases hx : x ∈ U
        · simp only [g', if_pos hx]; linarith [hmin x hx]
        · simp [g', hx]
      have r := ih g' g'0 (fun x y hxy => by
        by_cases hx : x ∈ U
        · have hy := Uup x hx y hxy
          simp only [g', if_pos hx, if_pos hy]; linarith [mono x y hxy]
        · simp only [g', if_neg hx]; exact g'0 y) (by
          have : ({x | g' x ≠ 0} : Finset X) ⊆ U.erase z := by
            intro x hx
            have hx' := (mem_filter.1 hx).2
            by_cases hxU : x ∈ U
            · refine mem_erase.2 ⟨fun e => hx' ?_, hxU⟩
              subst e; simp [g']
            · exact absurd (by simp [g', hxU]) hx'
          have := card_le_card this
          rw [card_erase_of_mem hz] at this
          omega)
      have dec : ∀ κ : X → ℝ, ∑ x, κ x * g x = ∑ x, κ x * g' x + g z * ∑ x ∈ U, κ x := by
        intro κ
        have : ∑ x ∈ U, κ x = ∑ x, if x ∈ U then κ x else 0 := by simp
        rw [this, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ U
        · simp only [g', if_pos hx]; ring
        · have : g x = 0 := by by_contra q; exact hx ((mU x).2 q)
          simp [g', hx, this]
      rw [dec real, dec planted, mul_add]
      have := mul_le_mul_of_nonneg_left (up U Uup) z0.le
      linarith
  exact main _ g hg mono le_rfl

/-- **Only exact sums inherit.**  If the limit passes on in the sense of `Carry.inherits_iff`, `Γ > 1`, and the new examiner `g` never misses the type
`x₀`, then the number `a₀` is zero and `g` is exactly the weighted sum of the measured examiners. -/
theorem only_exact_sums {X ι : Type*} [Fintype ι] {M : ι → X → ℝ} {g : X → ℝ} {G a0 : ℝ} {a : ι → ℝ} (hG : 1 < G) (hM : ∀ i x, 0 ≤ M i x)
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ x, a0 / G + ∑ i, a i * M i x ≤ g x ∧ g x ≤ a0 + ∑ i, a i * M i x)
    {x0 : X} (h0 : g x0 = 0) : a0 = 0 ∧ ∀ x, g x = ∑ i, a i * M i x := by
  have hG0 : 0 < G := by linarith
  have s0 : 0 ≤ ∑ i, a i * M i x0 := sum_nonneg fun i _ => mul_nonneg (ha i) (hM i x0)
  have h1 : a0 / G ≤ 0 := by have := (hg x0).1; linarith
  have h2 : a0 ≤ 0 := by have := (div_le_iff₀ hG0).1 h1; linarith
  have h3 : a0 / G ≤ a0 := by have := (hg x0).1.trans (hg x0).2; linarith
  have h4 : 0 ≤ a0 := by have := (div_le_iff₀ hG0).1 h3; nlinarith
  have h5 : a0 = 0 := le_antisymm h2 h4
  refine ⟨h5, fun x => ?_⟩
  have := hg x; simp only [h5, zero_div, zero_add] at this; exact le_antisymm this.2 this.1

/-! ### Systems that are dangerous only together -/
section company
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Sys : Type*} [DecidableEq Sys]

/-- **When the open set first becomes dangerous, a dangerous group has just passed.**  Every dangerous set contains a dangerous group of at most `g`, and a set with
a dangerous group in it is dangerous.  `O t` is the open set at time `t`; it is harmless at the start, and each step closes systems or adds
one new system `x`; then every group of `x` with at most `g - 1` open systems has passed (`Pass t B`). -/
theorem group_passed {Bad : Finset Sys → Prop} {g : ℕ} (small : ∀ O, Bad O → ∃ B ⊆ O, #B ≤ g ∧ Bad B) (up : ∀ A B, A ⊆ B → Bad A → Bad B)
    {O : ℕ → Finset Sys} {Pass : ℕ → Finset Sys → Prop} (start : ¬ Bad (O 0))
    (step : ∀ t, O (t + 1) ⊆ O t ∨ ∃ x, O (t + 1) ⊆ insert x (O t) ∧ ∀ D ⊆ O t, #D + 1 ≤ g → Pass t (insert x D))
    {t : ℕ} (ht : Bad (O t)) : ∃ s < t, ∃ B, Bad B ∧ Pass s B := by
  induction t with
  | zero => exact absurd ht start
  | succ t ih =>
    by_cases h : Bad (O t)
    · obtain ⟨s, hs, r⟩ := ih h; exact ⟨s, by omega, r⟩
    rcases step t with a | ⟨x, hx, pass⟩
    · exact absurd (up _ _ a ht) h
    obtain ⟨B, hB, hc, hb⟩ := small _ ht
    have xB : x ∈ B := by
      by_contra hn
      exact h (up B _ (fun y hy => (mem_insert.1 (hx (hB hy))).resolve_left fun e => hn (e ▸ hy)) hb)
    refine ⟨t, by omega, B, hb, ?_⟩
    rw [← insert_erase xB]
    refine pass _ (fun y hy => ?_) (by rw [card_erase_add_one xB]; exact hc)
    exact (mem_insert.1 (hx (hB (mem_of_mem_erase hy)))).resolve_left (ne_of_mem_erase hy)

/-- **Groups, over a whole life, with the remainder.**  The examinations of groups are numbered `k = 0, 1, …` in the order in which they are carried out.
`pass k`: examination `k` lets a dangerous group through.  `blind k`: no examiner of examination `k` is good for this group; this has chance
at most `ε k`.  `β'` bounds the chance that a dangerous group ever passes while the premise holds: the bound of Theorem 7(b), or of 7′.  Then the
open set ever becomes dangerous with chance at most `β'` plus the sum of the remainders of all groups examined. -/
theorem groups_with_remainder {ever : Set Ω} {pass blind : ℕ → Set Ω} {β' : ℝ≥0∞} {ε : ℕ → ℝ≥0∞} (first : ever ⊆ ⋃ k, pass k)
    (bound : μ (⋃ k, pass k \ blind k) ≤ β') (rem : ∀ k, μ (blind k) ≤ ε k) : μ ever ≤ β' + ∑' k, ε k := by
  calc μ ever ≤ μ ((⋃ k, pass k \ blind k) ∪ ⋃ k, blind k) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (first hω)
        by_cases hb : ω ∈ blind k
        · exact Or.inr (Set.mem_iUnion.2 ⟨k, hb⟩)
        · exact Or.inl (Set.mem_iUnion.2 ⟨k, hk, hb⟩)
    _ ≤ μ (⋃ k, pass k \ blind k) + μ (⋃ k, blind k) := measure_union_le _ _
    _ ≤ β' + ∑' k, ε k := add_le_add bound ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum rem))

/-- The same with one remainder `ε` for each of at most `N` groups examined in all. -/
theorem groups_with_same_remainder {ever : Set Ω} {pass blind : ℕ → Set Ω} {β' ε : ℝ≥0∞} {N : ℕ} (first : ever ⊆ ⋃ k ∈ range N, pass k)
    (bound : μ (⋃ k, pass k \ blind k) ≤ β') (rem : ∀ k, μ (blind k) ≤ ε) : μ ever ≤ β' + N * ε := by
  calc μ ever ≤ μ ((⋃ k, pass k \ blind k) ∪ ⋃ k ∈ range N, blind k) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (first hω)
        obtain ⟨hN, hk⟩ := Set.mem_iUnion.1 hk
        by_cases hb : ω ∈ blind k
        · exact Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hN, hb⟩⟩)
        · exact Or.inl (Set.mem_iUnion.2 ⟨k, hk, hb⟩)
    _ ≤ μ (⋃ k, pass k \ blind k) + μ (⋃ k ∈ range N, blind k) := measure_union_le _ _
    _ ≤ β' + N * ε := add_le_add bound ((measure_biUnion_finset_le _ _).trans ((sum_le_sum fun k _ => rem k).trans (by simp)))

/-- How many groups a new system needs with `M` open ones: the subsets with fewer than `g` systems.  For `g = 2` it is `M + 1`. -/
theorem how_many_groups (O : Finset Sys) (g : ℕ) :
    #{D ∈ O.powerset | #D + 1 ≤ g} = ∑ i ∈ range g, (#O).choose i ∧ (g = 2 → #{D ∈ O.powerset | #D + 1 ≤ g} = #O + 1) := by
  have a : #{D ∈ O.powerset | #D + 1 ≤ g} = ∑ i ∈ range g, (#O).choose i := by
    rw [card_eq_sum_card_fiberwise (f := card) (t := range g) fun D hD => by
      have := (mem_filter.1 hD).2; simp; omega]
    refine sum_congr rfl fun i hi => ?_
    rw [← card_powersetCard]
    congr 1; ext D
    have := mem_range.1 hi
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  exact ⟨a, fun h => by rw [a, h]; simp [sum_range_succ]; omega⟩
end company

end Gate.Complete
