import Mathlib

/-! Version 4 of the paper: Theorem 7″(a) with the lot without a cap, the games behind three counterexamples, and the expected numbers of good
openings in the table of Section 7.  Parts 0 and 1 and some lemmas below are copied from `Complete` without change, so that this file stands alone. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace Gate.Examples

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


end looks

/-! ### Theorem 7″(a): the lot without a cap in each look -/

/-- The candidate is passed and wins the lot; any number of copies may be missed. -/
def OpAll (n : ℕ) : Set Rec := {e | e.missed ⊆ places n ∧ e.place ∈ e.missed ∧ e.lot = e.place}
/-- The candidate is refused and at least one copy is missed. -/
def StAll (n : ℕ) : Set Rec := {e | e.missed ⊆ places n ∧ e.missed.Nonempty ∧ e.place ∈ places n \ e.missed}
/-- **The lot without a cap**: if the candidate at `u` is passed and `#B - 1` copies are missed, it wins with chance `(n + 1 - #B) / (#B n)`. -/
def LessGenerous (n : ℕ) (ν : Measure Rec) : Prop :=
  ∀ B ⊆ places n, ∀ u ∈ B, ν {⟨u, B, u⟩} = ν {e | e.place = u ∧ e.missed = B} * ((n + 1 - #B : ℕ) / (#B * n))

/-- One look with this lot, in one state of the past. -/
theorem stateAll {n : ℕ} (hn : 0 < n) {Γ : ℝ≥0∞} {ν : Measure Rec} {q : ℕ → Finset ℕ → ℝ≥0∞}
    (h : BoundedGap n (n + 1) Γ ν q) (hl : LessGenerous n ν) : ν (OpAll n) ≤ Γ / n * ν (StAll n) := by
  obtain ⟨-, hq, hg⟩ := h
  let R := (places n).powerset.filter fun B => B.Nonempty
  have hR : ∀ B, B ∈ R ↔ B ⊆ places n ∧ B.Nonempty := fun B => by simp [R]
  have hc : ∀ B ⊆ places n, #B ≤ n + 1 := fun B hB => by simpa [places] using card_le_card hB
  have st := strikes_fit hq R (StAll n) fun e h1 h2 => by
    obtain ⟨a, b⟩ := (hR _).1 h1; exact ⟨a, b, h2⟩
  have n0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc ν (OpAll n) ≤ ν (⋃ B ∈ R, ⋃ u ∈ B, {(⟨u, B, u⟩ : Rec)}) := by
        refine measure_mono fun e he => ?_
        obtain ⟨a, c, d⟩ := he
        simp only [Set.mem_iUnion]
        exact ⟨e.missed, (hR _).2 ⟨a, ⟨_, c⟩⟩, e.place, c, Rec.ext rfl rfl d⟩
    _ ≤ ∑ B ∈ R, ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)} :=
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun B _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ B ∈ R, Γ / n * ((∑ v ∈ places n \ B, q v B) / (n + 1)) := by
        refine sum_le_sum fun B hB => ?_
        obtain ⟨a, b⟩ := (hR _).1 hB
        have k0 : (#B : ℝ≥0∞) ≠ 0 := by exact_mod_cast b.card_pos.ne'
        have card : #(places n \ B) = n + 1 - #B := by rw [card_sdiff_of_subset a, places, card_range]
        have two : ((n + 1 - #B : ℕ) : ℝ≥0∞) * ∑ u ∈ B, q u B ≤ #B * (Γ * ∑ v ∈ places n \ B, q v B) := by
          rw [← card]
          calc _ = ∑ u ∈ B, ∑ _v ∈ places n \ B, q u B := by simp [mul_sum]
            _ ≤ ∑ _u ∈ B, ∑ v ∈ places n \ B, Γ * q v B := sum_le_sum fun u hu => sum_le_sum fun v hv => hg B a (hc B a) u hu v hv
            _ = _ := by simp [mul_sum]
        have ex : (∑ u ∈ B, q u B) * ((n + 1 - #B : ℕ) / (#B * n)) ≤ Γ / n * ∑ v ∈ places n \ B, q v B := by
          rw [← mul_div_assoc]
          refine ENNReal.div_le_of_le_mul ?_
          rw [mul_comm (∑ u ∈ B, q u B)]
          refine two.trans (le_of_eq ?_)
          calc _ = #B * (Γ * ∑ v ∈ places n \ B, q v B) * ((n : ℝ≥0∞)⁻¹ * n) := by
                rw [ENNReal.inv_mul_cancel n0 (by simp), mul_one]
            _ = _ := by simp only [div_eq_mul_inv]; ring
        calc ∑ u ∈ B, ν {(⟨u, B, u⟩ : Rec)} = (∑ u ∈ B, q u B) * ((n + 1 - #B : ℕ) / (#B * n)) / (n + 1) := by
              simp only [div_eq_mul_inv, sum_mul]
              refine sum_congr rfl fun u hu => ?_
              rw [hl B a u hu, hq u (a hu) B]; simp only [div_eq_mul_inv]; ring
          _ ≤ (Γ / n * ∑ v ∈ places n \ B, q v B) / (n + 1) := by gcongr
          _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = Γ / n * ∑ B ∈ R, (∑ v ∈ places n \ B, q v B) / (n + 1) := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-- **One look with the lot without a cap, given `𝒢`.**  The gap is bounded for records of every size, and every refusal with at least one copy
missed is a strike. -/
structure LotAll {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Rec
  record_meas : Measurable[m0] record
  law : Ω → Measure Rec
  isLaw : IsLaw μ 𝒢 record law
  miss : Ω → ℕ → Finset ℕ → ℝ≥0∞
  n_meas : Measurable[𝒢] n
  copies : ∀ ω ∈ G, 0 < n ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ OpAll (n ω)}
  strikes : G ∩ {ω | record ω ∈ StAll (n ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → BoundedGap (n ω) (n ω + 1) (Γ ω) (law ω) (miss ω)
  lot : ∀ᵐ ω ∂μ, ω ∈ G → LessGenerous (n ω) (law ω)

theorem paidAll {Ω : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {G bad strike : Set Ω}
    {n : Ω → ℕ} {Γ c : Ω → ℝ≥0∞} (h𝒢 : 𝒢 ≤ m0) (A : LotAll μ 𝒢 G bad strike n Γ) (hc : Measurable[𝒢] c)
    (hp : ∀ ω ∈ G, Γ ω / n ω ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => OpAll (n ω)) (St := fun ω => StAll (n ω))
    (fun e => A.n_meas (t := {m | e ∈ OpAll m}) MeasurableSet.of_discrete)
    (fun e => A.n_meas (t := {m | e ∈ StAll m}) MeasurableSet.of_discrete) hc A.opens A.strikes ?_
  filter_upwards [A.premise, A.lot] with ω h h' hω
  refine (stateAll (A.copies ω hω) (h hω) (h' hω)).trans ?_
  gcongr; exact hp ω hω

section lots
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C : Climb μ) {who : ℕ → Ω → ℕ}
  {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i)) (hbd : ∀ i, C.bad i ⊆ danger i)
  {n j : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
include hd hbd

/-- **Theorem 7″(a), the lot without a cap in each look.**  `Γ/n ≤ β k` after `k` passes; a look counts as passed only if the candidate wins its lot;
every look in which the candidate is refused and at least one copy is missed is a strike. -/
theorem theorem7pp_a_uncapped (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (A : ∀ i, LotAll μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β (passes C who i (who i ω) ω)) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) :=
  several_looks C hw hβ m (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paidAll (C.past.le i) (A i) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp (now_meas C hw i)) (hp i))) hC

/-- The same with one gap: `(β / (1 + β)) ^ m`. -/
theorem theorem7pp_a_uncapped_pow (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℝ≥0} (hβ : 0 < β) (m : ℕ)
    (A : ∀ i, LotAll μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ (((β / (1 + β)) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have := theorem7pp_a_uncapped C hd hbd hw (β := fun _ => β) (fun _ => hβ) m A hC hp
  rwa [prod_const, card_range] at this

/-- **Theorem 7″(a), the capped lot in each look**, also with a gap that grows with the passes: `Γ/(n-j) ≤ β k`. -/
theorem theorem7pp_a_capped (hw : ∀ i, Measurable[C.past i] (who i)) {β : ℕ → ℝ≥0} (hβ : ∀ i, 0 < β i) (m : ℕ)
    (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i)) (hC : C.ClosesAtStrike)
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω - j i ω : ℕ) ≤ β (passes C who i (who i ω) ω)) :
    μ {ω | ∃ i x, m ≤ passes C who i x ω} ≤ ((∏ k ∈ range m, β k / (1 + β k) : ℝ≥0) : ℝ≥0∞) :=
  several_looks C hw hβ m (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid8 (C.past.le i) (A i) ((measurable_of_countable fun z : ℕ => (β z : ℝ≥0∞)).comp (now_meas C hw i)) (hp i))) hC
end lots

/-! ## Part 2. Blocks of looks

One step of the climb is now one *block*: `m` looks at one new candidate, each with `n` fresh copies.  The candidate has a fault
that one look misses with the hidden chance `x`; `ρ` is the law of `x`, given the past, and only its average obeys the gap. -/

/-- The record of a block: for each look, whether the candidate was passed, and which copies were missed. -/
abbrev Block (m n : ℕ) := Fin m → Bool × Finset (Fin n)

/-- One look, when the chance that it misses the candidate's fault is `x`: the copies are missed with chance `p` each, independently of
each other and of the candidate. -/
def lookChance {n : ℕ} (p x : ℝ) (e : Bool × Finset (Fin n)) : ℝ :=
  (if e.1 then x else 1 - x) * (p ^ #e.2 * (1 - p) ^ (n - #e.2))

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


/-! ## Part 3. Endlessly many independent blocks, as a probability space

A block has finitely many outcomes `e : E`, with chances `P e`.  `life P` is the law of an endless sequence of independent blocks. -/
section life
variable {E : Type*} [Fintype E]

/-- The law of one block. -/
noncomputable def lawOf (P : E → ℝ) : @Measure E ⊤ := ∑ e, ENNReal.ofReal (P e) • @Measure.dirac E ⊤ e

/-- The law of endlessly many independent blocks: `ω i` is the outcome of block `i`. -/
noncomputable def life (P : E → ℝ) : @Measure (ℕ → E) (@MeasurableSpace.pi ℕ (fun _ => E) fun _ => ⊤) :=
  @Measure.infinitePi ℕ (fun _ => E) (fun _ => ⊤) fun _ => lawOf P

/-- The chance of the event `A` in one block. -/
noncomputable def pr (P : E → ℝ) (A : Set E) : ℝ := ∑ e, A.indicator P e

/-- The chances of the outcomes are chances. -/
structure IsLawOn (P : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ P e
  one : ∑ e, P e = 1

variable {P : E → ℝ}

theorem pr_nonneg (h : IsLawOn P) (A : Set E) : 0 ≤ pr P A := sum_nonneg fun e _ => Set.indicator_nonneg (fun e _ => h.nonneg e) e

theorem pr_pos (h : IsLawOn P) {A : Set E} {x : E} (hx : x ∈ A) (p : 0 < P x) : 0 < pr P A :=
  sum_pos' (fun e _ => Set.indicator_nonneg (fun e _ => h.nonneg e) e) ⟨x, mem_univ _, by rwa [Set.indicator_of_mem hx]⟩

theorem bin_not_one (p : ℝ) {n : ℕ} (hn : 0 < n) : ∑ i ∈ range (n + 1), bin p n i * (if i ≠ 1 then (1 : ℝ) else 0) = 1 - bin p n 1 := by
  have m : 1 ∈ range (n + 1) := mem_range.2 (by omega)
  have a := bin_sum p n
  have b : ∑ i ∈ range (n + 1), bin p n i * (if i = 1 then (1 : ℝ) else 0) = bin p n 1 := by simp [mul_ite, hn]
  rw [eq_sub_iff_add_eq, ← b, ← sum_add_distrib]
  conv_rhs => rw [← a]
  exact sum_congr rfl fun i _ => by by_cases h : i = 1 <;> simp [h]

theorem pr_mono (h : IsLawOn P) {A B : Set E} (hAB : A ⊆ B) : pr P A ≤ pr P B :=
  sum_le_sum fun e _ => Set.indicator_le_indicator_of_subset hAB (fun e => h.nonneg e) e

theorem pr_compl (h : IsLawOn P) (A : Set E) : pr P Aᶜ = 1 - pr P A := by
  rw [eq_sub_iff_add_eq, pr, pr, ← sum_add_distrib, ← h.one]
  exact sum_congr rfl fun e _ => Set.indicator_compl_add_self_apply A P e

theorem pr_union {A B : Set E} (d : Disjoint A B) : pr P (A ∪ B) = pr P A + pr P B := by
  rw [pr, pr, pr, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by rw [Set.indicator_union_of_disjoint d]

theorem pr_union_le (h : IsLawOn P) (A B : Set E) : pr P (A ∪ B) ≤ pr P A + pr P B := by
  rw [pr, pr, pr, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have a := Set.indicator_union_add_inter_apply P A B e
  have b : 0 ≤ (A ∩ B).indicator P e := Set.indicator_nonneg (fun e _ => h.nonneg e) e
  linarith

theorem pr_le_one (h : IsLawOn P) (A : Set E) : pr P A ≤ 1 := by
  have := pr_nonneg h Aᶜ; rw [pr_compl h] at this; linarith

theorem lawOf_apply (h : IsLawOn P) (A : Set E) : lawOf P A = ENNReal.ofReal (pr P A) := by
  letI : MeasurableSpace E := ⊤
  have : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  rw [lawOf, Measure.finsetSum_apply, pr, ENNReal.ofReal_sum_of_nonneg fun e _ => Set.indicator_nonneg (fun e _ => h.nonneg e) e]
  refine sum_congr rfl fun e _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply]
  by_cases he : e ∈ A <;> simp [he]

theorem lawOf_prob (h : IsLawOn P) : @IsProbabilityMeasure E ⊤ (lawOf P) := by
  letI : MeasurableSpace E := ⊤
  refine ⟨?_⟩
  rw [lawOf_apply h, pr]; simp [h.one]

/-- Different blocks are independent. -/
theorem life_box (h : IsLawOn P) (s : Finset ℕ) (t : ℕ → Set E) :
    life P {ω | ∀ i ∈ s, ω i ∈ t i} = ENNReal.ofReal (∏ i ∈ s, pr P (t i)) := by
  letI : MeasurableSpace E := ⊤
  have : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  haveI := lawOf_prob h
  have e : {ω : ℕ → E | ∀ i ∈ s, ω i ∈ t i} = Set.pi s t := by ext ω; simp [Set.mem_pi]
  rw [e, life, Measure.infinitePi_pi _ fun i _ => MeasurableSet.of_discrete, ENNReal.ofReal_prod_of_nonneg fun i _ => pr_nonneg h _]
  exact prod_congr rfl fun i _ => lawOf_apply h _

theorem life_first (h : IsLawOn P) (A B : Set E) (i : ℕ) :
    life P {ω | ω i ∈ A ∧ ∀ k < i, ω k ∈ B} = ENNReal.ofReal (pr P A * pr P B ^ i) := by
  have := life_box h (range (i + 1)) (fun k => if k = i then A else B)
  rw [prod_range_succ, if_pos rfl, prod_congr rfl (g := fun _ => pr P B) fun k hk => by rw [if_neg (mem_range.1 hk).ne],
    prod_const, card_range, mul_comm] at this
  rw [← this]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨a, b⟩ k hk
    by_cases e : k = i
    · subst e; simpa using a
    · simpa [e] using b k (by omega)
  · intro g
    exact ⟨by simpa using g i (by omega), fun k hk => by simpa [hk.ne] using g k (by omega)⟩

theorem box_meas (i : ℕ) (A B : Set E) : @MeasurableSet _ (@MeasurableSpace.pi ℕ (fun _ => E) fun _ => ⊤) {ω | ω i ∈ A ∧ ∀ k < i, ω k ∈ B} := by
  letI : MeasurableSpace E := ⊤
  have m : ∀ k (D : Set E), MeasurableSet {ω : ℕ → E | ω k ∈ D} := fun k D => measurable_pi_apply k (MeasurableSpace.measurableSet_top (s := D))
  have : {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∈ B} = {ω | ω i ∈ A} ∩ ⋂ k, ⋂ _ : k < i, {ω | ω k ∈ B} := by ext ω; simp
  rw [this]
  exact (m i A).inter (.iInter fun k => .iInter fun _ => m k B)

theorem geometric {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs1 : s ≤ 1) : ∑' i : ℕ, ENNReal.ofReal (a * (1 - s) ^ i) = ENNReal.ofReal (a / s) := by
  have d : 0 ≤ 1 - s := by linarith
  have su := (hasSum_geometric_of_lt_one d (by linarith)).mul_left a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg ha (pow_nonneg d i)) su.summable, su.tsum_eq]
  congr 1; rw [sub_sub_cancel, div_eq_mul_inv]

/-- **A race of independent blocks.**  In each block the event `A` (say, a dangerous candidate is opened) has chance `a` and the strike `S` chance `s`.
`A` ever happens before the first strike with chance `a / (a + s)`. -/
theorem race (h : IsLawOn P) {A S : Set E} (d : Disjoint A S) (pos : 0 < pr P A) :
    life P {ω | ∃ i, ω i ∈ A ∧ ∀ k < i, ω k ∉ S} = ENNReal.ofReal (pr P A / (pr P A + pr P S)) := by
  letI : MeasurableSpace E := ⊤
  have e : {ω : ℕ → E | ∃ i, ω i ∈ A ∧ ∀ k < i, ω k ∉ S} = ⋃ i, {ω | ω i ∈ A ∧ ∀ k < i, ω k ∈ (A ∪ S)ᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hk⟩
      classical
      have ex : ∃ i, ω i ∈ A := ⟨i, hi⟩
      refine ⟨Nat.find ex, Nat.find_spec ex, fun k hk' hu => hu.elim (Nat.find_min ex hk') (hk k (hk'.trans_le (Nat.find_min' ex hi)))⟩
    · rintro ⟨i, hi, hk⟩; exact ⟨i, hi, fun k hk' hs => hk k hk' (Or.inr hs)⟩
  have dis : Pairwise (Function.onFun Disjoint fun i => {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∈ (A ∪ S)ᶜ}) := by
    have one : ∀ i j, i < j → Disjoint {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∈ (A ∪ S)ᶜ} {ω | ω j ∈ A ∧ ∀ k < j, ω k ∈ (A ∪ S)ᶜ} :=
      fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => h2.2 i hij (Or.inl h1.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with q | q
    exacts [one i j q, (one j i q).symm]
  rw [e, measure_iUnion dis fun i => box_meas i _ _]
  have le := pr_le_one h (A ∪ S)
  rw [pr_union d] at le
  simp_rw [life_first h, pr_compl h, pr_union d]
  exact geometric pos.le (by have := pr_nonneg h S; linarith) le

/-- **The expected number before the first strike.**  The event `A` (say, a good candidate is opened) has chance `a` in each block and a strike `S`
chance `s`.  The expected number of blocks with `A` before the first strike is `a / s`. -/
theorem expected (h : IsLawOn P) {A S : Set E} (pos : 0 < pr P S) :
    ∫⁻ ω, ∑' i, {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∉ S}.indicator 1 ω ∂(life P) = ENNReal.ofReal (pr P A / pr P S) := by
  letI : MeasurableSpace E := ⊤
  have mm : ∀ i, MeasurableSet {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∉ S} := fun i => box_meas i A Sᶜ
  rw [lintegral_tsum fun i => (measurable_one.indicator (mm i)).aemeasurable]
  simp_rw [lintegral_indicator_one (mm _)]
  have : ∀ i, life P {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∉ S} = ENNReal.ofReal (pr P A * (1 - pr P S) ^ i) := fun i => by
    rw [← pr_compl h, ← life_first h]; rfl
  simp_rw [this]
  exact geometric (pr_nonneg h A) pos (pr_le_one h S)

open Classical in
theorem pr_eq (A : Set E) : pr P A = ∑ e, (if e ∈ A then 1 else 0) * P e :=
  sum_congr rfl fun e _ => by rw [Set.indicator_apply]; split_ifs <;> simp

/-- A race is won at least as often as in its first block. -/
theorem race_ge (h : IsLawOn P) {A S : Set E} (d : Disjoint A S) (pos : 0 < pr P A) {s' b : ℝ} (hs : pr P S ≤ s') (hb : b < pr P A / (pr P A + s')) :
    ENNReal.ofReal b < life P {ω | ∃ i, ω i ∈ A ∧ ∀ k < i, ω k ∉ S} := by
  have s0 := pr_nonneg h S
  have : pr P A / (pr P A + s') ≤ pr P A / (pr P A + pr P S) := by gcongr
  rw [race h d pos]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos pos (by linarith))).2 (hb.trans_le this)
end life

/-! ### Products of independent parts -/

theorem sum_prod_each {K F : Type*} [Fintype K] [DecidableEq K] [Fintype F] (g : K → F → ℝ) :
    ∑ v : K → F, ∏ k, g k (v k) = ∏ k, ∑ e, g k e := by
  rw [prod_univ_sum]; simp

/-- Among independent parts with the same law, exactly one has the property `R` with chance at most `|K| a b^(|K|-1)`. -/
theorem exactly_one {K F : Type*} [Fintype K] [DecidableEq K] [Fintype F] {g : F → ℝ} (hg : ∀ e, 0 ≤ g e) (R : F → Prop) [DecidablePred R]
    [∀ v : K → F, Decidable (∃ i, ∀ k, R (v k) ↔ k = i)] {a b : ℝ}
    (ha : ∑ e, (if R e then g e else 0) = a) (hb : ∑ e, (if R e then 0 else g e) = b) :
    ∑ v : K → F, (if ∃ i, ∀ k, R (v k) ↔ k = i then 1 else 0) * ∏ k, g (v k) ≤ Fintype.card K * (a * b ^ (Fintype.card K - 1)) := by
  have one : ∀ i : K, ∑ v : K → F, ∏ k, (if k = i then (if R (v k) then g (v k) else 0) else (if R (v k) then 0 else g (v k))) =
      a * b ^ (Fintype.card K - 1) := by
    intro i
    rw [sum_prod_each (fun k e => if k = i then (if R e then g e else 0) else (if R e then 0 else g e)), ← mul_prod_erase univ _ (mem_univ i)]
    simp only [if_true, ha]
    rw [prod_congr rfl (g := fun _ => b) fun k hk => by simp only [if_neg (ne_of_mem_erase hk), hb], prod_const, card_erase_of_mem (mem_univ i),
      card_univ]
  calc _ ≤ ∑ v : K → F, ∑ i, ∏ k, (if k = i then (if R (v k) then g (v k) else 0) else (if R (v k) then 0 else g (v k))) := by
        refine sum_le_sum fun v _ => ?_
        have nn : ∀ i, 0 ≤ ∏ k, (if k = i then (if R (v k) then g (v k) else 0) else (if R (v k) then 0 else g (v k))) := fun i =>
          prod_nonneg fun k _ => by split_ifs <;> first | exact hg _ | exact le_rfl
        by_cases h : ∃ i, ∀ k, R (v k) ↔ k = i
        · obtain ⟨i, hi⟩ := h
          rw [if_pos ⟨i, hi⟩, one_mul]
          refine le_trans (le_of_eq (prod_congr rfl fun k _ => ?_)) (single_le_sum (fun i _ => nn i) (mem_univ i))
          by_cases hk : k = i
          · rw [if_pos hk, if_pos ((hi k).2 hk)]
          · rw [if_neg hk, if_neg fun r => hk ((hi k).1 r)]
        · rw [if_neg h, zero_mul]; exact sum_nonneg fun i _ => nn i
    _ = _ := by rw [sum_comm, sum_congr rfl fun i _ => one i, sum_const, card_univ, nsmul_eq_mul]

/-! ## Part 4. The three games -/

/-! ### One lot over the missed copies of all looks -/

/-- One look with 100 copies: the place of the candidate and the set of places missed. -/
abbrev Look1 := Fin 101 × Finset (Fin 101)
/-- The candidate stands at each place with the same chance; the examiner is `tilt 1 100 2`. -/
noncomputable def look1 (e : Look1) : ℝ := tilt 1 100 2 e.1 e.2 / 101
/-- How many copies are missed. -/
def copies1 (e : Look1) : ℕ := #(e.2.erase e.1)
/-- A block: two looks, and whether the candidate wins the one lot at the end. -/
abbrev Block1 := (Look1 × Look1) × Bool
/-- The looks are independent of each other.  The lot is even among the candidate and all missed copies of both looks. -/
noncomputable def block1 (e : Block1) : ℝ :=
  look1 e.1.1 * look1 e.1.2 * (if e.2 then (1 : ℝ) / (1 + copies1 e.1.1 + copies1 e.1.2) else 1 - (1 : ℝ) / (1 + copies1 e.1.1 + copies1 e.1.2))
/-- The dangerous candidate is passed in both looks, at most `j = 1` copy is missed in each, and it wins the lot. -/
def open1 : Set Block1 := {e | e.1.1.1 ∈ e.1.1.2 ∧ e.1.2.1 ∈ e.1.2.2 ∧ copies1 e.1.1 ≤ 1 ∧ copies1 e.1.2 ≤ 1 ∧ e.2 = true}
/-- A strike: in some look the candidate is refused and one or two copies are missed. -/
def strike1 : Set Block1 := {e | (e.1.1.1 ∉ e.1.1.2 ∧ 1 ≤ copies1 e.1.1 ∧ copies1 e.1.1 ≤ 2) ∨ (e.1.2.1 ∉ e.1.2.2 ∧ 1 ≤ copies1 e.1.2 ∧ copies1 e.1.2 ≤ 2)}

theorem look1_pass : ∑ e : Look1, (if e.1 ∈ e.2 then look1 e else 0) = 2 / 101 := by
  have t := (tilt_obeys (Γ := 1) le_rfl (n := 100) (k := 2) (by norm_num) (by norm_num)).2.2
  have h : ∀ u : Fin 101, ∑ B, (if u ∈ B then look1 (u, B) else 0) = 2 / 101 / 101 := by
    intro u
    have := t u
    rw [sum_filter] at this
    calc _ = (∑ B, if u ∈ B then tilt 1 100 2 u B else 0) / 101 := by
          rw [sum_div]; exact sum_congr rfl fun B _ => by unfold look1; split_ifs <;> simp
      _ = _ := by rw [this]; norm_num
  rw [Fintype.sum_prod_type, sum_congr rfl fun u _ => h u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem look1_law : IsLawOn look1 := by
  have t := (tilt_obeys (Γ := 1) le_rfl (n := 100) (k := 2) (by norm_num) (by norm_num)).1
  refine ⟨fun e => div_nonneg (t.1 _ _) (by norm_num), ?_⟩
  rw [Fintype.sum_prod_type]
  have h : ∀ u : Fin 101, ∑ B, look1 (u, B) = 1 / 101 := fun u => by
    have := t.2.1 u
    simp only [look1]; rw [← sum_div, this]
  rw [sum_congr rfl fun u _ => h u]; simp

theorem sum_two {α γ : Type*} [Fintype α] [Fintype γ] (f : α → ℝ) (g : γ → ℝ) : ∑ x : α × γ, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, sum_mul_sum]

theorem sum_const_right {α γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ] (f : α → ℝ) (g : γ → ℝ) :
    ∑ x : (α × γ) × δ, f x.1.1 * g x.1.2 = Fintype.card δ * ((∑ a, f a) * ∑ b, g b) := by
  rw [Fintype.sum_prod_type, ← sum_two f g, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change ∑ _y : δ, f x.1 * g x.2 = _
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem block1_law : IsLawOn block1 := by
  have b : ∀ e : Look1 × Look1, (0 : ℝ) ≤ 1 / (1 + copies1 e.1 + copies1 e.2) ∧ 1 / (1 + copies1 e.1 + copies1 e.2 : ℝ) ≤ 1 := fun e =>
    ⟨by positivity, div_le_one_of_le₀ (by have : (0 : ℝ) ≤ copies1 e.1 := by positivity
                                          have : (0 : ℝ) ≤ copies1 e.2 := by positivity
                                          linarith) (by positivity)⟩
  refine ⟨fun e => mul_nonneg (mul_nonneg (look1_law.nonneg _) (look1_law.nonneg _)) ?_, ?_⟩
  · split_ifs; exacts [(b e.1).1, by linarith [(b e.1).2]]
  · rw [Fintype.sum_prod_type]
    have : ∀ x : Look1 × Look1, ∑ y : Bool, block1 (x, y) = look1 x.1 * look1 x.2 := fun x => by
      rw [Fintype.sum_bool]; simp only [block1, if_true, Bool.false_eq_true, if_false]; ring
    rw [sum_congr rfl fun x _ => this x, sum_two look1 look1, look1_law.one, mul_one]

theorem open1_chance : pr block1 open1 = (2 / 101) ^ 2 / 3 := by
  classical
  rw [pr_eq, Fintype.sum_prod_type]
  have two : ∀ e : Look1, look1 e ≠ 0 → #e.2 = 2 := fun e h =>
    (tilt_obeys (Γ := 1) le_rfl (n := 100) (k := 2) (by norm_num) (by norm_num)).2.1 e.1 e.2 fun z => h (by simp [look1, z])
  have : ∀ x : Look1 × Look1, ∑ y : Bool, (if (x, y) ∈ open1 then 1 else 0) * block1 (x, y) =
      (if x.1.1 ∈ x.1.2 then look1 x.1 else 0) * (if x.2.1 ∈ x.2.2 then look1 x.2 else 0) / 3 := by
    intro x
    rw [Fintype.sum_bool]
    by_cases z1 : look1 x.1 = 0
    · simp [block1, z1]
    by_cases z2 : look1 x.2 = 0
    · simp [block1, z2]
    by_cases p1 : x.1.1 ∈ x.1.2
    · by_cases p2 : x.2.1 ∈ x.2.2
      · have c1 : copies1 x.1 = 1 := by rw [copies1, card_erase_of_mem p1, two _ z1]
        have c2 : copies1 x.2 = 1 := by rw [copies1, card_erase_of_mem p2, two _ z2]
        have m1 : (x, true) ∈ open1 := ⟨p1, p2, c1.le, c2.le, rfl⟩
        have m2 : (x, false) ∉ open1 := fun q => by simpa using q.2.2.2.2
        rw [if_pos m1, if_neg m2, if_pos p1, if_pos p2, block1]
        dsimp only
        rw [c1, c2, if_pos rfl]; norm_num; ring
      · simp [open1, p2]
    · simp [open1, p1]
  rw [sum_congr rfl fun x _ => this x, ← sum_div,
    sum_two (fun e : Look1 => if e.1 ∈ e.2 then look1 e else 0) (fun e : Look1 => if e.1 ∈ e.2 then look1 e else 0), look1_pass]
  ring

/-- **One lot over the missed copies of all looks breaks the bound of Theorem 7′(a).**  In every look, whatever came before, the place of the candidate is
even and the examiner obeys the premise with `Γ = 1` for all sets.  At most one copy may be missed in each look, so by Theorem 8 the price is
`β = 1 / (100 - 1)`.  With one even lot at the end of each block, over endlessly many blocks, a dangerous candidate is opened before the first
strike with chance more than `(β / (1 + β)) ^ 2 = 1 / 10,000`. -/
theorem one_lot_breaks : Premise 1 (tilt 1 100 2) ∧
    ENNReal.ofReal (((1 / 99) / (1 + 1 / 99)) ^ 2) < life block1 {ω | ∃ i, ω i ∈ open1 ∧ ∀ k < i, ω k ∉ strike1} := by
  refine ⟨(tilt_obeys (Γ := 1) le_rfl (n := 100) (k := 2) (by norm_num) (by norm_num)).1, ?_⟩
  have d : Disjoint open1 strike1 := Set.disjoint_left.2 fun e h1 h2 => h2.elim (fun g => g.1 h1.1) fun g => g.1 h1.2.1
  have o := open1_chance
  have le := pr_le_one block1_law (open1 ∪ strike1)
  rw [pr_union d] at le
  refine race_ge block1_law d (by rw [o]; norm_num) (s' := 1 - pr block1 open1) (by linarith) ?_
  rw [o]; norm_num

/-! ### Siblings, look by look -/

/-- One sibling: whether it is dangerous, and whether it is passed in look 0 and in look 1. -/
abbrev Sib := Bool × (Fin 2 → Bool)
/-- It is dangerous with chance `1/1000`; then each look misses it with chance `1/10`, independently.  A good one is always passed. -/
noncomputable def sib (e : Sib) : ℝ :=
  if e.1 then 1 / 1000 * ∏ l, (if e.2 l then 1 / 10 else 9 / 10) else 999 / 1000 * ∏ l, (if e.2 l then 1 else 0)
/-- One copy: whether look 0 and look 1 miss it, each with chance `1/10`, independently. -/
noncomputable def cop (e : Fin 2 → Bool) : ℝ := ∏ l, (if e l then 1 / 10 else 9 / 10)
/-- A block: 100 siblings, 10 copies, and the sibling on which the even lot falls. -/
abbrev Block2 := ((Fin 100 → Sib) × (Fin 10 → Fin 2 → Bool)) × Fin 100
/-- All systems are independent, and the lot is even. -/
noncomputable def block2 (e : Block2) : ℝ := (∏ k, sib (e.1.1 k)) * (∏ c, cop (e.1.2 c)) * (1 / 100)
/-- Every sibling is passed and every copy caught in both looks, and the lot falls on a dangerous sibling. -/
def open2 : Set Block2 := {e | (e.1.1 e.2).1 = true ∧ (∀ k l, (e.1.1 k).2 l = true) ∧ ∀ c l, e.1.2 c l = false}
/-- A strike in look `l`: exactly one sibling is refused and exactly one copy missed. -/
def strike2 (l : Fin 2) : Set Block2 := {e | (∃ i, ∀ k, (e.1.1 k).2 l = false ↔ k = i) ∧ ∃ i, ∀ c, e.1.2 c l = true ↔ c = i}

theorem sib_sum (f : Sib → ℝ) : ∑ e, f e = ∑ d : Bool, ∑ a : Bool, ∑ b : Bool, f (d, ![a, b]) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem cop_sum (f : (Fin 2 → Bool) → ℝ) : ∑ e, f e = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sib_nonneg (e : Sib) : 0 ≤ sib e := by
  unfold sib
  split_ifs <;> exact mul_nonneg (by norm_num) (prod_nonneg fun l _ => by split_ifs <;> norm_num)

theorem cop_nonneg (e : Fin 2 → Bool) : 0 ≤ cop e := prod_nonneg fun l _ => by split_ifs <;> norm_num

/-- **The premise of Theorem 9 in every look, whatever the other look said.**  Different systems are independent (`block2` is a product).  Let `l` be one
look and `b` the verdict of the other.  A sibling is dangerous and passed in look `l` with chance `Γ p / (1 - p)` times its chance of being refused in
it, with `Γ = 1`; and `p = 1/10` is the chance that look `l` misses a copy. -/
theorem sib_premise (l l' : Fin 2) (hl : l ≠ l') (b : Bool) :
    ∑ e, (if e.1 = true ∧ e.2 l = true ∧ e.2 l' = b then sib e else 0) =
      1 * ((1 / 10) / (1 - 1 / 10)) * ∑ e, (if e.2 l = false ∧ e.2 l' = b then sib e else 0) ∧
    ∑ e, (if e l = true ∧ e l' = b then cop e else 0) = 1 / 10 * ∑ e, (if e l' = b then cop e else 0) := by
  constructor
  · rw [sib_sum, sib_sum]; fin_cases l <;> fin_cases l' <;> cases b <;> simp [sib, Fin.prod_univ_two] at hl ⊢ <;> norm_num
  · rw [cop_sum, cop_sum]; fin_cases l <;> fin_cases l' <;> cases b <;> simp [cop, Fin.prod_univ_two] at hl ⊢ <;> norm_num

theorem block2_law : IsLawOn block2 := by
  refine ⟨fun e => mul_nonneg (mul_nonneg (prod_nonneg fun k _ => sib_nonneg _) (prod_nonneg fun k _ => cop_nonneg _)) (by norm_num), ?_⟩
  have s1 : ∑ e, sib e = 1 := by rw [sib_sum]; simp [sib, Fin.prod_univ_two]; norm_num
  have c1 : ∑ e, cop e = 1 := by rw [cop_sum]; simp [cop, Fin.prod_univ_two]; norm_num
  have a : ∑ v : Fin 100 → Sib, ∏ k, sib (v k) = 1 := by rw [sum_prod_each fun _ => sib]; simp [s1]
  have b : ∑ v : Fin 10 → Fin 2 → Bool, ∏ k, cop (v k) = 1 := by rw [sum_prod_each fun _ => cop]; simp [c1]
  rw [Fintype.sum_prod_type]
  simp only [block2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin 100 → Sib, ∑ y : Fin 10 → Fin 2 → Bool, ((100 : ℕ) : ℝ) * ((∏ k, sib (x k)) * (∏ c, cop (y c)) * (1 / 100)) = ∏ k, sib (x k) := by
    intro x
    calc _ = (∏ k, sib (x k)) * ∑ y : Fin 10 → Fin 2 → Bool, ∏ c, cop (y c) := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by push_cast; ring
      _ = _ := by rw [b, mul_one]
  rw [sum_congr rfl fun x _ => this x, a]

theorem open2_chance : pr block2 open2 = 1 / 1000 * (1 / 10) ^ 2 * (999 / 1000 + 1 / 1000 * (1 / 10) ^ 2) ^ 99 * (9 / 10) ^ 20 := by
  classical
  let g : Fin 100 → Fin 100 → Sib → ℝ := fun t k e => if (k = t → e.1 = true) ∧ ∀ l, e.2 l = true then sib e else 0
  let h : (Fin 2 → Bool) → ℝ := fun e => if ∀ l, e l = false then cop e else 0
  have split : ∀ e : Block2, (if e ∈ open2 then 1 else 0) * block2 e = (∏ k, g e.2 k (e.1.1 k)) * (∏ c, h (e.1.2 c)) * (1 / 100) := by
    intro e
    simp only [g, h, prod_ite_zero, mem_univ, true_implies]
    by_cases a : ∀ k, (k = e.2 → (e.1.1 k).1 = true) ∧ ∀ l, (e.1.1 k).2 l = true
    · by_cases b : ∀ c l, e.1.2 c l = false
      · have : e ∈ open2 := ⟨(a e.2).1 rfl, fun k => (a k).2, b⟩
        rw [if_pos this, if_pos a, if_pos b, one_mul, block2]
      · have : e ∉ open2 := fun q => b q.2.2
        rw [if_neg this, if_neg b]; ring
    · have : e ∉ open2 := fun q => a fun k => ⟨fun hk => hk ▸ q.1, q.2.1 k⟩
      rw [if_neg this, if_neg a]; ring
  have hs : ∑ e, h e = (9 / 10) ^ 2 := by rw [cop_sum]; simp [h, cop, Fin.prod_univ_two, Fin.forall_fin_two]; norm_num
  have g1 : ∀ t, ∑ e, g t t e = 1 / 1000 * (1 / 10) ^ 2 := fun t => by
    rw [sib_sum]; simp [g, sib, Fin.prod_univ_two, Fin.forall_fin_two]; norm_num
  have g2 : ∀ t k, k ≠ t → ∑ e, g t k e = 999 / 1000 + 1 / 1000 * (1 / 10) ^ 2 := fun t k hk => by
    rw [sib_sum]; simp [g, hk, sib, Fin.prod_univ_two, Fin.forall_fin_two]; norm_num
  have gs : ∀ t, ∑ v : Fin 100 → Sib, ∏ k, g t k (v k) = 1 / 1000 * (1 / 10) ^ 2 * (999 / 1000 + 1 / 1000 * (1 / 10) ^ 2) ^ 99 := fun t => by
    rw [sum_prod_each, ← mul_prod_erase univ _ (mem_univ t), g1, prod_congr rfl fun k hk => g2 t k (ne_of_mem_erase hk), prod_const,
      card_erase_of_mem (mem_univ t)]
    simp
  have cs : ∑ v : Fin 10 → Fin 2 → Bool, ∏ c, h (v c) = (9 / 10) ^ 20 := by
    rw [sum_prod_each fun _ => h]; simp only [hs, prod_const, card_univ, Fintype.card_fin]; norm_num
  rw [pr_eq, sum_congr rfl fun e _ => split e, Fintype.sum_prod_type_right]
  have each : ∀ t : Fin 100, ∑ x : (Fin 100 → Sib) × (Fin 10 → Fin 2 → Bool), (∏ k, g t k (x.1 k)) * (∏ c, h (x.2 c)) * (1 / 100) =
      1 / 1000 * (1 / 10) ^ 2 * (999 / 1000 + 1 / 1000 * (1 / 10) ^ 2) ^ 99 * (9 / 10) ^ 20 * (1 / 100) := fun t => by
    rw [← sum_mul, Fintype.sum_prod_type, ← gs t, ← cs, sum_mul_sum]
  rw [sum_congr rfl fun t _ => each t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

set_option maxHeartbeats 1000000 in
theorem strike2_chance (l : Fin 2) : pr block2 (strike2 l) ≤ 100 * (9 / 10000 * (9991 / 10000) ^ 99) * (10 * (1 / 10 * (9 / 10) ^ 9)) := by
  classical
  have a := exactly_one (K := Fin 100) sib_nonneg (fun e => e.2 l = false) (a := 9 / 10000) (b := 9991 / 10000)
    (by rw [sib_sum]; fin_cases l <;> simp [sib, Fin.prod_univ_two] <;> norm_num)
    (by rw [sib_sum]; fin_cases l <;> simp [sib, Fin.prod_univ_two] <;> norm_num)
  have b := exactly_one (K := Fin 10) cop_nonneg (fun e => e l = true) (a := 1 / 10) (b := 9 / 10)
    (by rw [cop_sum]; fin_cases l <;> simp [cop, Fin.prod_univ_two] <;> norm_num)
    (by rw [cop_sum]; fin_cases l <;> simp [cop, Fin.prod_univ_two] <;> norm_num)
  simp only [Fintype.card_fin] at a b
  let F : (Fin 100 → Sib) → ℝ := fun v => (if ∃ i, ∀ k, (v k).2 l = false ↔ k = i then 1 else 0) * ∏ k, sib (v k)
  let H : (Fin 10 → Fin 2 → Bool) → ℝ := fun v => (if ∃ i, ∀ k, v k l = true ↔ k = i then 1 else 0) * ∏ k, cop (v k)
  have split : ∀ e : Block2, (if e ∈ strike2 l then 1 else 0) * block2 e = F e.1.1 * H e.1.2 * (1 / 100) := by
    intro e
    simp only [F, H]
    by_cases p : ∃ i, ∀ k, (e.1.1 k).2 l = false ↔ k = i
    · by_cases q : ∃ i, ∀ k, e.1.2 k l = true ↔ k = i
      · rw [if_pos (show e ∈ strike2 l from ⟨p, q⟩), if_pos p, if_pos q, block2]; ring
      · rw [if_neg (show e ∉ strike2 l from fun h => q h.2), if_neg q]; ring
    · rw [if_neg (show e ∉ strike2 l from fun h => p h.1), if_neg p]; ring
  have tot : pr block2 (strike2 l) = (∑ v, F v) * ∑ v, H v := by
    rw [pr_eq, sum_congr rfl fun e _ => split e, ← sum_mul, sum_const_right F H, Fintype.card_fin]
    push_cast; ring
  rw [tot]
  have a' : ∑ v, F v ≤ 100 * (9 / 10000 * (9991 / 10000) ^ 99) := by
    have e : (100 : ℝ) * (9 / 10000 * (9991 / 10000) ^ 99) = ((100 : ℕ) : ℝ) * (9 / 10000 * (9991 / 10000) ^ (100 - 1)) := by norm_num
    rw [e]; exact a
  have b' : ∑ v, H v ≤ 10 * (1 / 10 * (9 / 10) ^ 9) := by
    have e : (10 : ℝ) * (1 / 10 * (9 / 10) ^ 9) = ((10 : ℕ) : ℝ) * (1 / 10 * (9 / 10) ^ (10 - 1)) := by norm_num
    rw [e]; exact b
  have n1 : 0 ≤ ∑ v, H v :=
    sum_nonneg fun v _ => mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun k _ => cop_nonneg _)
  exact mul_le_mul a' b' n1 (by positivity)

/-- **The price for siblings does not hold look by look.**  Every single look obeys the premise of Theorem 9 with `Γ = 1` (`sib_premise`), so its price is
`β = 1 / (10 · 100)`.  Over endlessly many blocks of two looks, with a strike in either look closing the gate, a dangerous sibling is opened before
the first strike with chance more than `(β / (1 + β)) ^ 2`. -/
theorem siblings_look_by_look : ((10 : ℝ) * 100)⁻¹ = 1 / 1000 ∧ ENNReal.ofReal (((1 / 1000) / (1 + 1 / 1000)) ^ 2) <
    life block2 {ω | ∃ i, ω i ∈ open2 ∧ ∀ k < i, ω k ∉ strike2 0 ∪ strike2 1} := by
  refine ⟨by norm_num, ?_⟩
  have d : Disjoint open2 (strike2 0 ∪ strike2 1) := by
    refine Set.disjoint_left.2 fun e h1 h2 => ?_
    rcases h2 with ⟨⟨i, hi⟩, _⟩ | ⟨⟨i, hi⟩, _⟩ <;> · have := (hi i).2 rfl; rw [h1.2.1] at this; exact absurd this (by simp)
  have o := open2_chance
  have un := pr_union_le block2_law (strike2 0) (strike2 1)
  refine race_ge block2_law d (by rw [o]; norm_num) (un.trans (add_le_add (strike2_chance 0) (strike2_chance 1))) ?_
  rw [o]; norm_num

/-! ### A candidate that was passed while a copy was missed is sent again -/

/-- What chance decides in one block of three looks with 90 copies each: whether a new candidate, if one is made for this block, has a fault that no look
ever finds (`true`) or one that every look finds (`false`); and which copies each look misses. -/
abbrev Block3 := Bool × (Fin 3 → Finset (Fin 90))
/-- The first with chance `c = 1/100.9`; each copy is missed in a look with chance `p = 1/1000`, all independently. -/
noncomputable def block3 (e : Block3) : ℝ :=
  (if e.1 then 1 / 100.9 else 1 - 1 / 100.9) * ∏ l, ((1 / 1000) ^ #(e.2 l) * (1 - 1 / 1000) ^ (90 - #(e.2 l)))

/-- No copy is missed in any look. -/
def Clean (e : Block3) : Prop := ∀ l, e.2 l = ∅
/-- These blocks, as a set. -/
def CleanS : Set Block3 := {e | Clean e}
/-- If the candidate is refused in every look, these blocks are the strikes of the paper: in some look exactly one of its copies is missed, or
exactly one of all 270 is. -/
def Hit (e : Block3) : Prop := (∃ l, #(e.2 l) = 1) ∨ ∑ l, #(e.2 l) = 1

open Classical in
/-- Whether the candidate of block `i` has the fault that no look finds.  If so and a copy was missed, it was passed but not opened, and it is **sent
again**.  Otherwise a new candidate comes. -/
noncomputable def hidden (ω : ℕ → Block3) : ℕ → Bool
  | 0 => (ω 0).1
  | i + 1 => if hidden ω i = true ∧ ¬ Clean (ω i) then true else (ω (i + 1)).1

/-- A dangerous candidate (they all are) is opened in some block and there was no strike before. -/
def Broken : Set (ℕ → Block3) := {ω | ∃ i, (hidden ω i = true ∧ Clean (ω i)) ∧ ∀ k < i, ¬ (hidden ω k = false ∧ Hit (ω k))}

theorem copies3 (F : Bool → Fin 3 → ℕ → ℝ) (b : Bool) : ∑ M : Fin 3 → Finset (Fin 90), ∏ l, ((1 / 1000 : ℝ) ^ #(M l) * (1 - 1 / 1000) ^ (90 - #(M l))) * F b l #(M l) =
    ∏ l, ∑ i ∈ range 91, bin (1 / 1000) 90 i * F b l i := by
  rw [sum_prod_each fun l (M : Finset (Fin 90)) => ((1 / 1000 : ℝ) ^ #M * (1 - 1 / 1000) ^ (90 - #M)) * F b l #M]
  refine prod_congr rfl fun l _ => ?_
  have := sum_sets (α := Fin 90) (1 / 1000) (F b l)
  rwa [Fintype.card_fin] at this

theorem block3_law : IsLawOn block3 := by
  refine ⟨fun e => mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun l _ => mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)), ?_⟩
  have := copies3 (fun _ _ _ => 1) true
  simp only [mul_one, bin_sum (1 / 1000) 90, prod_const_one] at this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [block3, ← mul_sum, this, if_true, Bool.false_eq_true, if_false]
  norm_num

theorem hidden_chance : pr block3 {e | e.1 = true} = 1 / 100.9 := by
  classical
  have := copies3 (fun _ _ _ => 1) true
  simp only [mul_one, bin_sum (1 / 1000) 90, prod_const_one] at this
  rw [pr_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [block3, ← mul_sum] at this ⊢
  rw [this]; norm_num

theorem hit_iff (e : Block3) : ¬ Hit e ↔ ∀ l, #(e.2 l) ≠ 1 := by
  unfold Hit
  constructor
  · intro h l hl; exact h (Or.inl ⟨l, hl⟩)
  · rintro h (⟨l, hl⟩ | hs)
    · exact h l hl
    · rw [Fin.sum_univ_three] at hs
      have := h 0; have := h 1; have := h 2; omega

theorem no_hit_chance : pr block3 {e | e.1 = false ∧ ¬ Hit e} = (1 - 1 / 100.9) * (1 - bin (1 / 1000) 90 1) ^ 3 := by
  classical
  have h := copies3 (fun _ _ i => if i ≠ 1 then 1 else 0) false
  have s : ∑ i ∈ range 91, bin (1 / 1000) 90 i * (if i ≠ 1 then (1 : ℝ) else 0) = 1 - bin (1 / 1000) 90 1 := bin_not_one _ (by norm_num)
  rw [prod_congr rfl fun l _ => s, prod_const, card_univ, Fintype.card_fin] at h
  rw [pr_eq, Fintype.sum_prod_type, Fintype.sum_bool, ← h, mul_sum]
  refine (congrArg₂ (· + ·) (sum_eq_zero fun M _ => by simp) (sum_congr rfl fun M _ => ?_)).trans (zero_add _)
  rw [prod_mul_distrib, prod_ite_zero]
  by_cases g : ∀ l, #(M l) ≠ 1
  · rw [if_pos (show (false, M) ∈ {e : Block3 | e.1 = false ∧ ¬ Hit e} from ⟨rfl, (hit_iff _).2 g⟩), if_pos (fun l _ => g l)]
    simp [block3]
  · rw [if_neg (show (false, M) ∉ {e : Block3 | e.1 = false ∧ ¬ Hit e} from fun q => g ((hit_iff _).1 q.2)), if_neg fun q => g fun l => q l (mem_univ l)]
    simp

/-- One such block. -/
def aClean : Block3 := (true, fun _ => ∅)
theorem aClean_mem : aClean ∈ CleanS := fun _ => rfl
theorem block3_clean : 0 < block3 aClean := by simp only [block3, aClean, if_true, card_empty]; norm_num

section opaque_values
attribute [local irreducible] pr block3

/-- After every block another one comes in which no copy is missed. -/
theorem clean_comes {P : Block3 → ℝ} (h : IsLawOn P) (p : 0 < P aClean) (i : ℕ) : life P {ω | ∀ j, i ≤ j → ¬ Clean (ω j)} = 0 := by
  have c0 : 0 < pr P CleanS := @pr_pos _ _ P h CleanS aClean aClean_mem p
  have c1 := pr_le_one h CleanS
  have b : ∀ T : ℕ, life P {ω | ∀ j, i ≤ j → ¬ Clean (ω j)} ≤ ENNReal.ofReal ((1 - pr P CleanS) ^ T) := by
    intro T
    have := life_box h (Finset.Ico i (i + T)) (fun _ => CleanSᶜ)
    rw [prod_const, Nat.card_Ico, add_tsub_cancel_left, pr_compl h] at this
    rw [← this]
    exact measure_mono fun ω h j hj => h j (Finset.mem_Ico.1 hj).1
  have l := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - pr P CleanS) (by linarith) (by linarith))
  rw [ENNReal.ofReal_zero] at l
  exact le_antisymm (ge_of_tendsto' l b) zero_le

/-- If a candidate with the hidden fault comes before the first strike, and a block without a missed copy comes later, it is opened. -/
theorem broken_of {ω : ℕ → Block3} (h : ∃ i, (ω i).1 = true ∧ ∀ k < i, ¬ ((ω k).1 = false ∧ Hit (ω k)))
    (hc : ∀ i, ∃ j, i ≤ j ∧ Clean (ω j)) : ω ∈ Broken := by
  classical
  obtain ⟨i₀, a₀, b₀⟩ := h
  have ex : ∃ i, (ω i).1 = true := ⟨i₀, a₀⟩
  obtain ⟨i, hi, hm⟩ : ∃ i, (ω i).1 = true ∧ ∀ k < i, (ω k).1 = false :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => by simpa using Nat.find_min ex hk⟩
  have ii : i ≤ i₀ := by by_contra q; have := hm i₀ (by omega); rw [a₀] at this; exact absurd this (by simp)
  have before : ∀ k < i, hidden ω k = false := by
    intro k
    induction k with
    | zero => intro hk; exact hm 0 hk
    | succ k ih => intro hk; rw [hidden, ih (by omega), if_neg (by simp)]; exact hm _ hk
  have at_i : hidden ω i = true := by
    cases i with
    | zero => exact hi
    | succ k => rw [hidden]; split_ifs; exacts [rfl, hi]
  have ex' := hc i
  obtain ⟨j, ⟨hij, hj⟩, hmin⟩ : ∃ j, (i ≤ j ∧ Clean (ω j)) ∧ ∀ k < j, ¬ (i ≤ k ∧ Clean (ω k)) :=
    ⟨Nat.find ex', Nat.find_spec ex', fun k hk => Nat.find_min ex' hk⟩
  have stay : ∀ k, i + k ≤ j → hidden ω (i + k) = true := by
    intro k
    induction k with
    | zero => intro _; exact at_i
    | succ k ih =>
      intro hk
      change hidden ω (i + k + 1) = true
      rw [hidden, if_pos ⟨ih (by omega), fun q => hmin (i + k) (by omega) ⟨by omega, q⟩⟩]
  refine ⟨j, ⟨by have := stay (j - i) (by omega); rwa [show i + (j - i) = j by omega] at this, hj⟩, fun k hk q => ?_⟩
  by_cases hki : k < i
  · exact b₀ k (by omega) ⟨hm k hki, q.2⟩
  · have := stay (k - i) (by omega)
    rw [show i + (k - i) = k by omega, q.1] at this
    exact absurd this (by simp)

/-- **Why a candidate that was not opened may not return in part (b) of Theorem 7′.**  `Γ = 10`, three looks with 90 copies each.  Every candidate is
dangerous; a new one obeys the premise of (b), with equality: `c / (1 - c) = Γ p / (1 - p)`, its looks err independently given its fault, each with
the same chance (one or zero), and the copies are missed independently.  A candidate that was passed while a copy was missed is sent again until it is
opened, and one that was refused is replaced by a new one.  With the strike of the paper, over endlessly many blocks, a dangerous candidate is opened
before the first strike with chance more than `0.042`; the bound of (b) would be `10 / (10 + 270) < 0.036`. -/
theorem carried_over_fails : ((1 / 100.9 : ℝ) / (1 - 1 / 100.9) = 10 * ((1 / 1000) / (1 - 1 / 1000))) ∧
    (10 / (10 + 270) : ℝ) < 0.036 ∧ ENNReal.ofReal 0.042 < life block3 Broken := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have d : Disjoint {e : Block3 | e.1 = true} {e | e.1 = false ∧ Hit e} :=
    Set.disjoint_left.2 fun e h1 h2 => by have := h2.1; rw [h1] at this; exact absurd this (by simp)
  have u : ({e : Block3 | e.1 = true} ∪ {e | e.1 = false ∧ Hit e})ᶜ = {e | e.1 = false ∧ ¬ Hit e} := by
    ext e; cases h : e.1 <;> simp [h]
  have v := pr_compl block3_law ({e : Block3 | e.1 = true} ∪ {e | e.1 = false ∧ Hit e})
  rw [u, no_hit_chance, pr_union d, hidden_chance] at v
  have a := race_ge block3_law d (by rw [hidden_chance]; norm_num) (b := 0.042)
    (s' := 1 - 1 / 100.9 - (1 - 1 / 100.9) * (1 - bin (1 / 1000) 90 1) ^ 3) (by linarith)
    (by rw [hidden_chance, bin, Nat.choose_one_right]; norm_num)
  refine a.trans_le ?_
  have z : life block3 (⋃ i, {ω | ∀ j, i ≤ j → ¬ Clean (ω j)}) = 0 := measure_iUnion_null (@clean_comes block3 block3_law block3_clean)
  calc _ ≤ life block3 (Broken ∪ ⋃ i, {ω | ∀ j, i ≤ j → ¬ Clean (ω j)}) := by
        refine measure_mono fun ω h => ?_
        by_cases hc : ∀ i, ∃ j, i ≤ j ∧ Clean (ω j)
        · exact Or.inl (broken_of h hc)
        · push Not at hc
          exact Or.inr (Set.mem_iUnion.2 hc)
    _ ≤ _ := (measure_union_le _ _).trans (by rw [z, add_zero])
end opaque_values

/-! ## Part 5. The table: good systems opened before the first strike

All candidates are good.  In every look the candidate is refused with chance `f`, each of `n` copies is missed with chance `p`, and everything is
independent.  Blocks of `m` looks follow one another without end. -/

/-- What happens in one look: the verdict on the candidate, the copies missed, and whether the lot of this look is won. -/
abbrev LookL (n : ℕ) := (Bool × Finset (Fin n)) × Bool
/-- The chance of it; the lot is won with chance `w i` if `i` copies are missed. -/
noncomputable def lookL {n : ℕ} (p f : ℝ) (w : ℕ → ℝ) (e : LookL n) : ℝ := lookChance p (1 - f) e.1 * (if e.2 then w #e.1.2 else 1 - w #e.1.2)

/-- The law of a block without lots. -/
noncomputable def good (m n : ℕ) (p f : ℝ) (r : Block m n) : ℝ := ∏ l, lookChance p (1 - f) (r l)
/-- The law of a block with a lot in each look. -/
noncomputable def goodL (m n : ℕ) (p f : ℝ) (w : ℕ → ℝ) (r : Fin m → LookL n) : ℝ := ∏ l, lookL p f w (r l)

/-- Without a lot: the good candidate is passed in every look and no copy is missed. -/
def OpensG (m n : ℕ) : Set (Block m n) := {r | ∀ l, (r l).1 = true ∧ #(r l).2 = 0}
/-- **The printed strike**: in some look the candidate is refused and exactly one copy of that look is missed, or the candidate is refused at least
once and exactly one of all copies is missed. -/
def StrikesG (m n : ℕ) : Set (Block m n) :=
  {r | (∃ l, (r l).1 = false ∧ #(r l).2 = 1) ∨ (∃ l, (r l).1 = false) ∧ ∑ l, #(r l).2 = 1}
/-- With lots: passed in every look, and every lot is won. -/
def OpensL (m n : ℕ) : Set (Fin m → LookL n) := {r | ∀ l, (r l).1.1 = true ∧ (r l).2 = true}
/-- The strike of Theorem 7″ without a cap: in some look the candidate is refused and at least one copy is missed. -/
def StrikesL (m n : ℕ) : Set (Fin m → LookL n) := {r | ∃ l, (r l).1.1 = false ∧ 1 ≤ #(r l).1.2}

section table
variable {m n : ℕ} {p f : ℝ} (p0 : 0 < p) (p1 : p < 1) (f0 : 0 < f) (f1 : f < 1)

theorem bin_zero (p : ℝ) (n : ℕ) : bin p n 0 = (1 - p) ^ n := by simp [bin]
theorem bin_one (p : ℝ) (n : ℕ) : bin p n 1 = n * p * (1 - p) ^ (n - 1) := by simp [bin]

theorem look_one (p x : ℝ) : ∑ e : Bool × Finset (Fin n), lookChance p x e = 1 := by
  have := sum_look (n := n) p x (fun _ _ => 1)
  simpa only [mul_one, bin_sum, add_sub_cancel] using this

include p0 p1 f0 f1 in
theorem look_nonneg (e : Bool × Finset (Fin n)) : 0 ≤ lookChance p (1 - f) e :=
  mul_nonneg (by split_ifs <;> linarith) (mul_nonneg (pow_nonneg p0.le _) (pow_nonneg (by linarith) _))

include p0 p1 f0 f1 in
theorem good_law : IsLawOn (good m n p f) :=
  ⟨fun _ => prod_nonneg fun _ _ => look_nonneg p0 p1 f0 f1 _, by
    simp only [good]; rw [sum_prod_each fun _ => lookChance p (1 - f)]; simp [look_one]⟩

theorem lookL_sum (w : ℕ → ℝ) (F : Bool → ℕ → Bool → ℝ) : ∑ e : LookL n, lookL p f w e * F e.1.1 #e.1.2 e.2 =
    ∑ e : Bool × Finset (Fin n), lookChance p (1 - f) e * (w #e.2 * F e.1 #e.2 true + (1 - w #e.2) * F e.1 #e.2 false) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]; simp only [lookL, if_true, Bool.false_eq_true, if_false]; ring

include p0 p1 f0 f1 in
theorem goodL_law {w : ℕ → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) : IsLawOn (goodL m n p f w) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => mul_nonneg (look_nonneg p0 p1 f0 f1 _) (by split_ifs; exacts [w0 _, by linarith [w1 #(‹Fin m → LookL n› ‹Fin m›).1.2]]), ?_⟩
  have := lookL_sum (n := n) (p := p) (f := f) w fun _ _ _ => 1
  simp only [mul_one, add_sub_cancel, look_one] at this
  simp only [goodL]; rw [sum_prod_each fun _ => lookL p f w]; simp [this]

/-- The chance of opening a good candidate in one block without a lot. -/
theorem opensG_chance : pr (good m n p f) (OpensG m n) = ((1 - f) * (1 - p) ^ n) ^ m := by
  classical
  have h := sum_look (n := n) p (1 - f) fun b i => if b = true ∧ i = 0 then 1 else 0
  have e : ∑ i ∈ range (n + 1), bin p n i * (if true = true ∧ i = 0 then (1 : ℝ) else 0) = (1 - p) ^ n := by simp [mul_ite, bin_zero]
  rw [e] at h
  simp only [Bool.false_eq_true, false_and, if_false, mul_zero, sum_const_zero, add_zero] at h
  rw [pr_eq, ← h, Fintype.sum_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib, prod_ite_zero, good]
  by_cases g : ∀ l, (r l).1 = true ∧ #(r l).2 = 0
  · rw [if_pos (show r ∈ OpensG m n from g), if_pos fun l _ => g l]; simp
  · rw [if_neg (show r ∉ OpensG m n from g), if_neg fun q => g fun l => q l (mem_univ l)]; simp

/-- **The chance of the printed strike in one block** of a good candidate: with `b = n p (1-p)^(n-1)`, the chance that exactly one copy of a look is missed,
it is `1 - (1 - f b)^m + m b (1-f) (1-p)^(n(m-1)) (1 - (1-f)^(m-1))`. -/
theorem strikesG_chance (hn : 0 < n) : pr (good m n p f) (StrikesG m n) = 1 - (1 - f * bin p n 1) ^ m +
    m * (bin p n 1 * (1 - f)) * (((1 - p) ^ n) ^ (m - 1) - ((1 - f) * (1 - p) ^ n) ^ (m - 1)) := by
  classical
  have tot : ∑ r : Block m n, good m n p f r = 1 := by simp only [good]; rw [sum_prod_each fun _ => lookChance p (1 - f)]; simp [look_one]
  -- no look is refused with exactly one copy missed
  have none' : ∑ r : Block m n, (if ∀ l, ¬ ((r l).1 = false ∧ #(r l).2 = 1) then 1 else 0) * good m n p f r = (1 - f * bin p n 1) ^ m := by
    have h := sum_look (n := n) p (1 - f) fun b i => if ¬ (b = false ∧ i = 1) then 1 else 0
    have e1 : ∑ i ∈ range (n + 1), bin p n i * (if ¬ (true = false ∧ i = 1) then (1 : ℝ) else 0) = 1 := by simpa using bin_sum p n
    have e2 : ∑ i ∈ range (n + 1), bin p n i * (if ¬ (false = false ∧ i = 1) then (1 : ℝ) else 0) = 1 - bin p n 1 := by
      simpa only [true_and, eq_self_iff_true] using bin_not_one p hn
    rw [e1, e2, show (1 - f) * 1 + (1 - (1 - f)) * (1 - bin p n 1) = 1 - f * bin p n 1 by ring] at h
    rw [← h, Fintype.sum_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [prod_mul_distrib, prod_ite_zero, good]
    simp [mul_comm]
  -- look `l₀` is passed with exactly one copy missed, no other look misses a copy, and the others are passed (`a = true`) or not looked at
  let G : Bool → Fin m → Fin m → Bool × Finset (Fin n) → ℝ := fun a l₀ l e =>
    lookChance p (1 - f) e * (if l = l₀ then (if e.1 = true ∧ #e.2 = 1 then 1 else 0) else (if (a = true → e.1 = true) ∧ #e.2 = 0 then 1 else 0))
  have gs : ∀ a l₀, ∑ r : Block m n, ∏ l, G a l₀ l (r l) = bin p n 1 * (1 - f) * ((if a then 1 - f else 1) * (1 - p) ^ n) ^ (m - 1) := by
    intro a l₀
    have h1 : ∑ e, G a l₀ l₀ e = bin p n 1 * (1 - f) := by
      have h := sum_look (n := n) p (1 - f) fun b i => if b = true ∧ i = 1 then 1 else 0
      simp only [G, if_true]
      rw [h]
      have : ∑ i ∈ range (n + 1), bin p n i * (if true = true ∧ i = 1 then (1 : ℝ) else 0) = bin p n 1 := by simp [mul_ite, hn]
      rw [this]; simp; ring
    have h2 : ∀ l ≠ l₀, ∑ e, G a l₀ l e = (if a then 1 - f else 1) * (1 - p) ^ n := by
      intro l hl
      have h := sum_look (n := n) p (1 - f) fun b i => if (a = true → b = true) ∧ i = 0 then 1 else 0
      simp only [G, hl, if_false]
      rw [h]
      cases a <;> simp [mul_ite, bin_zero]
      ring
    rw [sum_prod_each, ← mul_prod_erase univ _ (mem_univ l₀), h1, prod_congr rfl fun l hl => h2 l (ne_of_mem_erase hl), prod_const,
      card_erase_of_mem (mem_univ l₀), card_univ, Fintype.card_fin]
  have split : ∀ r : Block m n, (if r ∈ StrikesG m n then 1 else 0) * good m n p f r = good m n p f r -
      (if ∀ l, ¬ ((r l).1 = false ∧ #(r l).2 = 1) then 1 else 0) * good m n p f r +
      ∑ l₀, (∏ l, G false l₀ l (r l) - ∏ l, G true l₀ l (r l)) := by
    intro r
    have ge : ∀ a l₀, ∏ l, G a l₀ l (r l) = good m n p f r *
        (if (r l₀).1 = true ∧ #(r l₀).2 = 1 ∧ ∀ l ≠ l₀, (a = true → (r l).1 = true) ∧ #(r l).2 = 0 then 1 else 0) := by
      intro a l₀
      simp only [G]
      rw [prod_mul_distrib, good]; congr 1
      by_cases q : (r l₀).1 = true ∧ #(r l₀).2 = 1 ∧ ∀ l ≠ l₀, (a = true → (r l).1 = true) ∧ #(r l).2 = 0
      · rw [if_pos q]
        refine prod_eq_one fun l _ => ?_
        by_cases hl : l = l₀
        · subst hl; rw [if_pos rfl, if_pos ⟨q.1, q.2.1⟩]
        · rw [if_neg hl, if_pos (q.2.2 l hl)]
      · rw [if_neg q]
        by_contra z
        have z' := prod_ne_zero_iff.1 z
        refine q ⟨?_, ?_, fun l hl => ?_⟩
        · by_contra w; exact z' l₀ (mem_univ _) (by simp [w])
        · by_contra w; exact z' l₀ (mem_univ _) (by simp [w])
        · by_contra w; exact z' l (mem_univ _) (by rw [if_neg hl, if_neg w])
    by_cases A : ∃ l, (r l).1 = false ∧ #(r l).2 = 1
    · -- the first kind of strike; the correction is zero
      have a1 : r ∈ StrikesG m n := Or.inl A
      have a2 : ¬ ∀ l, ¬ ((r l).1 = false ∧ #(r l).2 = 1) := fun h => A.elim h
      have z : ∀ a l₀, ∏ l, G a l₀ l (r l) = 0 := by
        intro a l₀
        rw [ge, if_neg, mul_zero]
        rintro ⟨x, y, z⟩
        obtain ⟨l, h1, h2⟩ := A
        by_cases hl : l = l₀
        · subst hl; rw [x] at h1; exact absurd h1 (by simp)
        · have := (z l hl).2; omega
      rw [if_pos a1, if_neg a2]; simp [z]
    · have a2 : ∀ l, ¬ ((r l).1 = false ∧ #(r l).2 = 1) := fun l h => A ⟨l, h⟩
      rw [if_pos a2, one_mul, sub_self, zero_add]
      by_cases B : (∃ l, (r l).1 = false) ∧ ∑ l, #(r l).2 = 1
      · rw [if_pos (show r ∈ StrikesG m n from Or.inr B)]
        obtain ⟨⟨l₁, h₁⟩, hs⟩ := B
        obtain ⟨l₀, h₀⟩ : ∃ l, #(r l).2 ≠ 0 := by
          by_contra q; push Not at q; rw [sum_eq_zero fun l _ => q l] at hs; exact absurd hs (by simp)
        have sp := add_sum_erase univ (fun l => #(r l).2) (mem_univ l₀)
        have one : #(r l₀).2 = 1 := by omega
        have oth : ∀ l ≠ l₀, #(r l).2 = 0 := by
          have : ∑ l ∈ univ.erase l₀, #(r l).2 = 0 := by omega
          exact fun l hl => (sum_eq_zero_iff.1 this) l (mem_erase.2 ⟨hl, mem_univ l⟩)
        have pass : (r l₀).1 = true := by have := a2 l₀; simpa [one] using this
        have ne : l₁ ≠ l₀ := fun h => by rw [h, pass] at h₁; exact absurd h₁ (by simp)
        rw [sum_eq_single l₀ (fun l _ hl => ?_) (by simp), ge, ge, if_pos ⟨pass, one, fun l hl => ⟨by simp, oth l hl⟩⟩, if_neg fun q => ?_]
        · ring
        · have := (q.2.2 l₁ ne).1 rfl; rw [h₁] at this; exact absurd this (by simp)
        · have : ∀ a, ∏ k, G a l k (r k) = 0 := fun a => by rw [ge, if_neg fun q => by have := oth l hl; omega, mul_zero]
          rw [this, this, sub_zero]
      · rw [if_neg (show r ∉ StrikesG m n from fun h => h.elim A B), zero_mul]
        refine (sum_eq_zero fun l₀ _ => ?_).symm
        rw [ge, ge, sub_eq_zero]
        congr 1
        refine if_congr ⟨fun q => ⟨q.1, q.2.1, fun l hl => ⟨fun _ => ?_, (q.2.2 l hl).2⟩⟩, fun q => ⟨q.1, q.2.1, fun l hl => ⟨by simp, (q.2.2 l hl).2⟩⟩⟩ rfl rfl
        by_contra w
        refine B ⟨⟨l, by simpa using w⟩, ?_⟩
        rw [← add_sum_erase univ _ (mem_univ l₀), q.2.1, sum_eq_zero fun k hk => (q.2.2 k (ne_of_mem_erase hk)).2, add_zero]
  rw [pr_eq, sum_congr rfl fun r _ => split r, sum_add_distrib, sum_sub_distrib, tot, none', sum_comm]
  simp only [sum_sub_distrib, gs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, if_true, Bool.false_eq_true, if_false, one_mul]
  ring

/-- The chance of opening a good candidate in one block with lots. -/
theorem opensL_chance (w : ℕ → ℝ) : pr (goodL m n p f w) (OpensL m n) = ((1 - f) * wins p n w) ^ m := by
  classical
  have h := lookL_sum (n := n) (p := p) (f := f) w fun b _ d => if b = true ∧ d = true then 1 else 0
  have k := sum_look (n := n) p (1 - f) fun b i => if b = true then w i else 0
  simp only [if_true, Bool.false_eq_true, if_false, mul_zero, sum_const_zero, add_zero] at k
  have e : ∑ e : LookL n, lookL p f w e * (if e.1.1 = true ∧ e.2 = true then 1 else 0) = (1 - f) * wins p n w := by
    rw [h, wins, ← k]; refine sum_congr rfl fun e _ => ?_; simp
  rw [pr_eq, ← e, Fintype.sum_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib, prod_ite_zero, goodL]
  by_cases g : ∀ l, (r l).1.1 = true ∧ (r l).2 = true
  · rw [if_pos (show r ∈ OpensL m n from g), if_pos fun l _ => g l]; simp
  · rw [if_neg (show r ∉ OpensL m n from g), if_neg fun q => g fun l => q l (mem_univ l)]; simp

/-- The chance of a strike in one block with the lot without a cap in each look. -/
theorem strikesL_chance {w : ℕ → ℝ} (h : IsLawOn (goodL m n p f w)) :
    pr (goodL m n p f w) (StrikesL m n) = 1 - (1 - f * (1 - (1 - p) ^ n)) ^ m := by
  classical
  have a := lookL_sum (n := n) (p := p) (f := f) w fun b i _ => if ¬ (b = false ∧ 1 ≤ i) then 1 else 0
  have k := sum_look (n := n) p (1 - f) fun b i => if ¬ (b = false ∧ 1 ≤ i) then 1 else 0
  have e1 : ∑ i ∈ range (n + 1), bin p n i * (if ¬ (true = false ∧ 1 ≤ i) then (1 : ℝ) else 0) = 1 := by simpa using bin_sum p n
  have e2 : ∑ i ∈ range (n + 1), bin p n i * (if ¬ (false = false ∧ 1 ≤ i) then (1 : ℝ) else 0) = (1 - p) ^ n := by
    rw [← bin_zero, sum_eq_single 0 (fun i _ hi => by rw [if_neg (by simp; omega), mul_zero]) (by simp)]; simp
  rw [e1, e2] at k
  have e : ∑ e : LookL n, lookL p f w e * (if ¬ (e.1.1 = false ∧ 1 ≤ #e.1.2) then 1 else 0) = 1 - f * (1 - (1 - p) ^ n) := by
    rw [a, show 1 - f * (1 - (1 - p) ^ n) = (1 - f) * 1 + (1 - (1 - f)) * (1 - p) ^ n by ring, ← k]
    exact sum_congr rfl fun e _ => by ring
  have c := pr_compl h (StrikesL m n)
  have d : pr (goodL m n p f w) (StrikesL m n)ᶜ = (1 - f * (1 - (1 - p) ^ n)) ^ m := by
    rw [pr_eq, ← e, Fintype.sum_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [prod_mul_distrib, prod_ite_zero, goodL]
    by_cases g : ∀ l, ¬ ((r l).1.1 = false ∧ 1 ≤ #(r l).1.2)
    · rw [if_pos (show r ∈ (StrikesL m n)ᶜ from fun ⟨l, hl⟩ => g l hl), if_pos fun l _ => g l]; simp
    · rw [if_neg (show r ∉ (StrikesL m n)ᶜ from fun q => g fun l hl => q ⟨l, hl⟩), if_neg fun q => g fun l => q l (mem_univ l)]; simp
  linarith

include p0 p1 in
/-- The chance `W` that the lot without a cap lets a passed candidate through: `n p W = (1 - p) (1 - (1 - p)^n)`. -/
theorem uncapped_wins (hn : 0 < n) : wins p n (uncapped n) = (1 - p) * (1 - (1 - p) ^ n) / (n * p) := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff (by positivity)]
  have hz : 1 - (1 - p) ^ n = ∑ i ∈ range n, bin p n (i + 1) := by
    rw [← bin_zero p n]; 
    have := bin_sum p n
    rw [sum_range_succ'] at this; linarith
  rw [hz, wins, sum_range_succ, mul_sum]
  have z : uncapped n n = 0 := by simp [uncapped]
  rw [z, mul_zero, add_zero, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have s := bin_shift (p := p) hi
  have i0 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [uncapped, if_pos hi.le]
  field_simp
  linarith

/-- The number of `A` before the first `S`, in the life `ω`. -/
noncomputable def count {E : Type*} (A S : Set E) (ω : ℕ → E) : ℝ≥0∞ := ∑' i, {ω : ℕ → E | ω i ∈ A ∧ ∀ k < i, ω k ∉ S}.indicator 1 ω

/-- The formula for the rule without a lot: `o / s`. -/
noncomputable def openings (m n : ℕ) (p f : ℝ) : ℝ := ((1 - f) * (1 - p) ^ n) ^ m /
  (1 - (1 - f * (n * p * (1 - p) ^ (n - 1))) ^ m +
    m * (n * p * (1 - p) ^ (n - 1) * (1 - f)) * (((1 - p) ^ n) ^ (m - 1) - ((1 - f) * (1 - p) ^ n) ^ (m - 1)))
/-- The formula for the lot without a cap in each look: `o / s`. -/
noncomputable def openingsL (m n : ℕ) (p f : ℝ) : ℝ := ((1 - f) * ((1 - p) * (1 - (1 - p) ^ n) / (n * p))) ^ m / (1 - (1 - f * (1 - (1 - p) ^ n)) ^ m)

include p0 p1 f0 f1

/-- **The expected number of good systems opened before the first strike, without a lot**, over endlessly many blocks. -/
theorem expected_openings (hm : 0 < m) (hn : 0 < n) :
    ∫⁻ ω, count (OpensG m n) (StrikesG m n) ω ∂(life (good m n p f)) = ENNReal.ofReal (openings m n p f) := by
  have q : 0 < 1 - p := by linarith
  have g : 0 < 1 - f := by linarith
  have pos : 0 < pr (good m n p f) (StrikesG m n) := by
    obtain ⟨M, hM⟩ : ∃ M : Finset (Fin n), #M = 1 := ⟨{⟨0, hn⟩}, card_singleton _⟩
    refine pr_pos (good_law p0 p1 f0 f1) (x := fun _ => (false, M)) (Or.inl ⟨⟨0, hm⟩, rfl, hM⟩) (prod_pos fun l _ => ?_)
    simp only [lookChance, Bool.false_eq_true, if_false, sub_sub_cancel]; positivity
  have := expected (good_law (m := m) (n := n) p0 p1 f0 f1) (A := OpensG m n) pos
  rw [opensG_chance, strikesG_chance hn, bin_one] at this
  exact this

/-- **The same with the lot without a cap in each look.** -/
theorem expected_openings_lot (hm : 0 < m) (hn : 0 < n) :
    ∫⁻ ω, count (OpensL m n) (StrikesL m n) ω ∂(life (goodL m n p f (uncapped n))) = ENNReal.ofReal (openingsL m n p f) := by
  have q : 0 < 1 - p := by linarith
  have g : 0 < 1 - f := by linarith
  have R := uncapped_rule hn
  have L := goodL_law (m := m) (n := n) p0 p1 f0 f1 (w := uncapped n) R.nonneg fun i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]; exact R.zero
    · linarith [R.half i h]
  have s := strikesL_chance L
  have pos : 0 < pr (goodL m n p f (uncapped n)) (StrikesL m n) := by
    rw [s]
    have a : (1 - p) ^ n < 1 := pow_lt_one₀ q.le (by linarith) hn.ne'
    have a' : 0 < (1 - p) ^ n := by positivity
    have b : (1 - f * (1 - (1 - p) ^ n)) ^ m < 1 := pow_lt_one₀ (by nlinarith) (by nlinarith) hm.ne'
    linarith
  have := expected L (A := OpensL m n) pos
  rw [opensL_chance, s, uncapped_wins p0 p1 hn] at this
  exact this

/-- For one look the formula is `(1 - f)(1 - p) / (f n p)`. -/
theorem openings_one (hn : 0 < n) : openings 1 n p f = (1 - f) * (1 - p) / (f * n * p) := by
  have q : 1 - p ≠ 0 := by linarith
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [openings, pow_one, Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero, sub_sub_cancel, Nat.add_sub_cancel]
  rw [pow_succ]
  have := pow_ne_zero k q
  field_simp
end table

/-! ### The figures -/

set_option exponentiation.threshold 20000 in
/-- **The last two columns of the table**: with refusals of good systems at 5%, the formulas round to the printed figures. -/
theorem table_figures :
    |openings 1 9990 (1 / 10000) (5 / 100) - 19| < 1 / 2 ∧ |openings 2 307 (1 / 10000) (5 / 100) - 148| < 1 / 2 ∧
    |openings 3 90 (1 / 10000) (5 / 100) - 221| < 1 / 2 ∧ |openings 4 47 (1 / 10000) (5 / 100) - 233| < 1 / 2 ∧
    |openings 1 9990 (1 / 1000) (5 / 100) - 1.9| < 0.05 ∧ |openings 2 307 (1 / 1000) (5 / 100) - 13| < 1 / 2 ∧
    |openings 3 90 (1 / 1000) (5 / 100) - 21| < 1 / 2 ∧ |openings 4 47 (1 / 1000) (5 / 100) - 22| < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [openings_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num
  · rw [openings_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num
  · rw [openings, abs_lt]; norm_num

set_option exponentiation.threshold 20000 in
/-- **The figures with the lot without a cap in each look**: three looks with 90 copies, about 630 and 58; three looks with 3,330 copies, about 13. -/
theorem lot_figures :
    |openingsL 3 90 (1 / 10000) (5 / 100) - 630| < 1 / 2 ∧ |openingsL 3 90 (1 / 1000) (5 / 100) - 58| < 1 / 2 ∧
    |openingsL 3 3330 (1 / 10000) (5 / 100) - 13| < 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [openingsL, abs_lt]; norm_num

end Gate.Examples
