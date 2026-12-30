import Mathlib

/-! Failures pay, over a whole climb (Theorems 7 to 10, the remainder at refusals, and prices that fall from strike
to strike), from the premises given the past.

The model. `Ω` is any probability space. `past i` is a sigma-algebra: everything that is fixed before the order of attempt
`i` is drawn, hidden states included (what earlier attempts really did, whether the candidate is dangerous, blind spots
of the examiners, which member of the panel is good). Whether attempt `i` begins, how many copies it uses, its gap and
its price are measurable for `past i`, so all of them may depend on the past in any way. There are infinitely many
attempts; a climb that ends is one in which later attempts do not begin. "Given the past" is the conditional
probability `condP μ (past i)`. Left out: what an opened system then does (every dangerous opening counts as harm), and
attempts that overlap in time. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace Gate.Race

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

/-! ### The theorems of the paper -/

section theorems
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
  (hbd : ∀ i, C.bad i ⊆ danger i) {n j K : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
include hd

/-- **Theorem 7, one attempt.** Given the past, hidden states included, a dangerous candidate is opened with chance at most
`Γ/n` times the chance of a strike. -/
theorem theorem7a (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i))
    (hΓ : ∀ i, Measurable[C.past i] (Γ i)) (i : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      condP μ (C.past i) (C.bad i) ω ≤ Γ i ω / (n i ω : ℕ) * condP μ (C.past i) (C.strike i) ω := by
  have hc : Measurable[C.past i] fun ω => Γ i ω / (n i ω : ℕ) :=
    (hΓ i).div ((measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp (A i).n_meas)
  exact paid_cond (C.past.le i) hc ((C.begun_meas i).inter (hd i)) (C.past.le _ _ (C.bad_meas i))
    (C.past.le _ _ (C.strike_meas i)) (paid7 (C.past.le i) (A i) hc fun _ _ => le_rfl)

/-- **Theorem 8, one attempt.** Given the past, hidden states included, a dangerous candidate is opened with chance at most
`Γ/(n-j)` times the chance of a strike. -/
theorem theorem8a (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i))
    (hΓ : ∀ i, Measurable[C.past i] (Γ i)) (i : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      condP μ (C.past i) (C.bad i) ω ≤ Γ i ω / (n i ω - j i ω : ℕ) * condP μ (C.past i) (C.strike i) ω := by
  have hc : Measurable[C.past i] fun ω => Γ i ω / (n i ω - j i ω : ℕ) :=
    (hΓ i).div ((measurable_of_countable (fun m : ℕ × ℕ => ((m.1 - m.2 : ℕ) : ℝ≥0∞))).comp
      ((A i).n_meas.prodMk (A i).j_meas))
  exact paid_cond (C.past.le i) hc ((C.begun_meas i).inter (hd i)) (C.past.le _ _ (C.bad_meas i))
    (C.past.le _ _ (C.strike_meas i)) (paid8 (C.past.le i) (A i) hc fun _ _ => le_rfl)

/-- **Theorem 10, one attempt.** Given the past, hidden states included, a dangerous candidate is opened with chance at most
`Γ/(nK-j)` times the chance of a strike. -/
theorem theorem10a (A : ∀ i, Plants10 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i))
    (hΓ : ∀ i, Measurable[C.past i] (Γ i)) (i : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      condP μ (C.past i) (C.bad i) ω ≤ Γ i ω / (n i ω * K i ω - j i ω : ℕ) * condP μ (C.past i) (C.strike i) ω := by
  have hm : Measurable[C.past i] fun ω => ((n i ω, K i ω), j i ω) :=
    ((A i).n_meas.prodMk (A i).K_meas).prodMk (A i).j_meas
  have hf : Measurable fun m : (ℕ × ℕ) × ℕ => ((m.1.1 * m.1.2 - m.2 : ℕ) : ℝ≥0∞) := measurable_of_countable _
  have hc : Measurable[C.past i] fun ω => Γ i ω / (n i ω * K i ω - j i ω : ℕ) := (hΓ i).div (hf.comp hm)
  exact paid_cond (C.past.le i) hc ((C.begun_meas i).inter (hd i)) (C.past.le _ _ (C.bad_meas i))
    (C.past.le _ _ (C.strike_meas i)) (paid10 (C.past.le i) (A i) hc fun _ _ => le_rfl)

include hbd

/-- **Theorem 7 over a climb that closes for good at the first strike**, with `Γ/n ≤ β` in every attempt: a dangerous
candidate is ever opened with chance at most `β/(1+β)`, however many attempts there are. -/
theorem theorem7b (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i))
    (hC : C.ClosesAtStrike) (β : ℝ≥0) (hβ : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ β) :
    μ (⋃ i, C.bad i) ≤ β / (1 + β) :=
  climb_first_strike C β (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid7 (C.past.le i) (A i) measurable_const (hβ i))) hC

/-- **The same with all attempts alike:** `Γ/(Γ+n)`. -/
theorem theorem7b_alike (g : ℝ≥0) (N : ℕ) (hN : 0 < N)
    (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (fun _ => N)
      (fun _ => g)) (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ g / (g + (N : ℕ)) := by
  rw [← sharp_form g hN]
  refine theorem7b C hd hbd A hC (g / (N : ℕ)) fun i ω _ => ?_
  rw [ENNReal.coe_div (by exact_mod_cast hN.ne')]; simp

/-- **Theorem 7 over a climb with prices.** A strike in attempt `i` costs `c i ≥ Γ i / n`, fixed before the attempt, and
an attempt begins only if the total `S` still covers this price. Then a dangerous candidate is ever opened with chance at
most `S`. -/
theorem theorem7c (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C c hc (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid7 (C.past.le i) (A i) (hc i) (hp i))) S hS

/-- **Theorem 8 over a climb that closes for good at the first strike**, with `Γ/(n-j) ≤ β` in every attempt: a dangerous
candidate is ever opened with chance at most `β/(1+β)`, however many attempts there are. -/
theorem theorem8b (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i))
    (hC : C.ClosesAtStrike) (β : ℝ≥0) (hβ : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω - j i ω : ℕ) ≤ β) :
    μ (⋃ i, C.bad i) ≤ β / (1 + β) :=
  climb_first_strike C β (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid8 (C.past.le i) (A i) measurable_const (hβ i))) hC

/-- **The same with all attempts alike:** `Γ/(Γ+n-j)`. -/
theorem theorem8b_alike (g : ℝ≥0) (N J : ℕ) (hJ : J < N)
    (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (fun _ => N) (fun _ => J)
      (fun _ => g)) (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ g / (g + (N - J : ℕ)) := by
  have hN := Nat.sub_pos_of_lt hJ
  rw [← sharp_form g hN]
  refine theorem8b C hd hbd A hC (g / (N - J : ℕ)) fun i ω _ => ?_
  rw [ENNReal.coe_div (by exact_mod_cast hN.ne')]; simp

/-- **Theorem 8 over a climb with prices.** A strike in attempt `i` costs `c i ≥ Γ i / (n-j)`, fixed before the attempt, and
an attempt begins only if the total `S` still covers this price. Then a dangerous candidate is ever opened with chance at
most `S`. -/
theorem theorem8c (A : ∀ i, Lot8 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (j i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω - j i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C c hc (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid8 (C.past.le i) (A i) (hc i) (hp i))) S hS

/-- **Theorem 10 over a climb that closes for good at the first strike**, with `Γ/(nK-j) ≤ β` in every attempt: a dangerous
candidate is ever opened with chance at most `β/(1+β)`, however many attempts there are. -/
theorem theorem10b (A : ∀ i, Plants10 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i))
    (hC : C.ClosesAtStrike) (β : ℝ≥0) (hβ : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω * K i ω - j i ω : ℕ) ≤ β) :
    μ (⋃ i, C.bad i) ≤ β / (1 + β) :=
  climb_first_strike C β (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid10 (C.past.le i) (A i) measurable_const (hβ i))) hC

/-- **The same with all attempts alike:** `Γ/(Γ+nK-j)`. -/
theorem theorem10b_alike (g : ℝ≥0) (N k J : ℕ) (hJ : J < N * k)
    (A : ∀ i, Plants10 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (fun _ => N) (fun _ => k) (fun _ => J)
      (fun _ => g)) (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ g / (g + (N * k - J : ℕ)) := by
  have hN := Nat.sub_pos_of_lt hJ
  rw [← sharp_form g hN]
  refine theorem10b C hd hbd A hC (g / (N * k - J : ℕ)) fun i ω _ => ?_
  rw [ENNReal.coe_div (by exact_mod_cast hN.ne')]; simp

/-- **Theorem 10 over a climb with prices.** A strike in attempt `i` costs `c i ≥ Γ i / (nK-j)`, fixed before the attempt, and
an attempt begins only if the total `S` still covers this price. Then a dangerous candidate is ever opened with chance at
most `S`. -/
theorem theorem10c (A : ∀ i, Plants10 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ C.begun i ∩ danger i, Γ i ω / (n i ω * K i ω - j i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C c hc (fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid10 (C.past.le i) (A i) (hc i) (hp i))) S hS

end theorems

/-! ### Theorem 9: siblings and copies -/

/-- What an attempt with siblings leaves: the siblings that are dangerous (their danger is made by the coin of their run), the
siblings that were refused, the copies that were missed, and the sibling on which the later lot falls. -/
@[ext] structure Sibs where
  dangerous : Finset ℕ
  refused : Finset ℕ
  missed : Finset ℕ
  lot : ℕ

instance : MeasurableSpace Sibs := ⊤
instance : DiscreteMeasurableSpace Sibs := ⟨fun _ => trivial⟩
instance : Nonempty Sibs := ⟨⟨∅, ∅, ∅, 0⟩⟩
instance : Countable Sibs := by
  have : Function.Injective fun r : Sibs => (r.dangerous, r.refused, r.missed, r.lot) := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; simpa using h
  exact this.countable

/-- A sibling with its danger and its verdict: `0` refused, `1` dangerous and passed, `2` harmless and passed. -/
def verdict (k : ℕ) (e : Sibs) : ℕ := if k ∈ e.refused then 0 else if k ∈ e.dangerous then 1 else 2
/-- A copy: `1` missed, `0` caught. -/
def copyMissed (l : ℕ) (e : Sibs) : ℕ := if l ∈ e.missed then 1 else 0

/-- All systems of an attempt and the lot, as random variables on the record. -/
def comp (N n : ℕ) : Option (Fin N ⊕ Fin n) → Sibs → ℕ
  | none => Sibs.lot
  | some (.inl k) => verdict k
  | some (.inr l) => copyMissed l

/-- No sibling is refused, no copy is missed, and the lot falls on a dangerous sibling. -/
def Op9 (N n : ℕ) : Set Sibs :=
  {e | ∃ i : Fin N, e.lot = i ∧ verdict i e = 1 ∧ (∀ k : Fin N, verdict k e ≠ 0) ∧ ∀ l : Fin n, copyMissed l e = 0}
/-- Exactly one sibling is refused and exactly one copy is missed. -/
def St9 (N n : ℕ) : Set Sibs :=
  {e | (∃ i : Fin N, ∀ k : Fin N, verdict k e = 0 ↔ k = i) ∧ ∃ l : Fin n, ∀ m : Fin n, copyMissed m e = 1 ↔ m = l}

/-- **The premise of Theorem 9** when everything that the runs and the examiners share is fixed: different systems, each with
its danger and its verdict, and the lot are independent; the lot is fair; and each sibling is dangerous and passed with
chance at most `Γ p/(1-p)` times its chance of being refused, `p < 1` the chance that a copy is missed, for each copy. -/
def SibGap (N n : ℕ) (Γ : ℝ≥0∞) (ν : Measure Sibs) : Prop :=
  iIndepFun (comp N n) ν ∧ (∀ i : Fin N, ν {e | e.lot = i} = 1 / N) ∧
  ∀ (i : Fin N) (l : Fin n), ν {e | copyMissed l e = 1} < 1 ∧
    ν {e | verdict i e = 1} ≤ Γ * (ν {e | copyMissed l e = 1} / (1 - ν {e | copyMissed l e = 1})) * ν {e | verdict i e = 0}

/-- Theorem 9 in one state of the past and of all that is shared. -/
theorem state9 {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {Γ : ℝ≥0∞} {ν : Measure Sibs} [IsProbabilityMeasure ν]
    (h : SibGap N n Γ ν) : ν (Op9 N n) ≤ Γ / (n * N : ℕ) * ν (St9 N n) := by
  classical
  obtain ⟨hi, hlot, hg⟩ := h
  have ind : ∀ t : Option (Fin N ⊕ Fin n) → Set ℕ,
      ν (⋂ x, comp N n x ⁻¹' t x) = ∏ x, ν (comp N n x ⁻¹' t x) := fun t =>
    hi.meas_iInter fun x => ⟨t x, MeasurableSet.of_discrete, rfl⟩
  let tO : Fin N → Option (Fin N ⊕ Fin n) → Set ℕ := fun i x => match x with
    | none => {(i : ℕ)}
    | some (.inl k) => if k = i then {1} else {0}ᶜ
    | some (.inr _) => {0}
  let tS : Fin N → Fin n → Option (Fin N ⊕ Fin n) → Set ℕ := fun i l x => match x with
    | none => Set.univ
    | some (.inl k) => if k = i then {0} else {0}ᶜ
    | some (.inr m) => if m = l then {1} else {0}
  let O : Fin N → Set Sibs := fun i => ⋂ x, comp N n x ⁻¹' tO i x
  let Z : Fin N → Fin n → Set Sibs := fun i l => ⋂ x, comp N n x ⁻¹' tS i l x
  let R : Fin N → ℝ≥0∞ := fun i => ∏ k ∈ univ.erase i, ν (verdict k ⁻¹' {0}ᶜ)
  let Q : Fin n → ℝ≥0∞ := fun l => ∏ m ∈ univ.erase l, ν (copyMissed m ⁻¹' {0})
  have pO : ∀ (i : Fin N) (l : Fin n), ν (O i) = 1 / N * (ν {e | verdict i e = 1} * R i * ((1 - ν {e | copyMissed l e = 1}) * Q l)) := by
    intro i l
    have e1 : ∏ k : Fin N, ν (verdict k ⁻¹' (if k = i then {1} else {0}ᶜ)) = ν {e | verdict i e = 1} * R i := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp only [ite_true]; rfl
      · exact prod_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk)]
    have e2 : ν (copyMissed (l : ℕ) ⁻¹' {0}) = 1 - ν {e | copyMissed l e = 1} := by
      rw [← prob_compl_eq_one_sub MeasurableSet.of_discrete]
      congr 1; ext e; simp only [copyMissed, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs <;> simp
    have e3 : ∏ m : Fin n, ν (copyMissed (m : ℕ) ⁻¹' {0}) = (1 - ν {e | copyMissed l e = 1}) * Q l := by
      rw [← mul_prod_erase univ _ (mem_univ l), e2]
    calc ν (O i) = ∏ x, ν (comp N n x ⁻¹' tO i x) := ind _
      _ = ν {e | e.lot = i} * ((∏ k : Fin N, ν (verdict k ⁻¹' (if k = i then {1} else {0}ᶜ)))
            * ∏ m : Fin n, ν (copyMissed (m : ℕ) ⁻¹' {0})) := by
          rw [Fintype.prod_option, Fintype.prod_sum_type]; rfl
      _ = _ := by rw [hlot, e1, e3]
  have pZ : ∀ (i : Fin N) (l : Fin n), ν (Z i l) = ν {e | verdict i e = 0} * R i * (ν {e | copyMissed l e = 1} * Q l) := by
    intro i l
    have e1 : ∏ k : Fin N, ν (verdict k ⁻¹' (if k = i then {0} else {0}ᶜ)) = ν {e | verdict i e = 0} * R i := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp only [ite_true]; rfl
      · exact prod_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk)]
    have e3 : ∏ m : Fin n, ν (copyMissed (m : ℕ) ⁻¹' (if m = l then {1} else {0})) = ν {e | copyMissed l e = 1} * Q l := by
      rw [← mul_prod_erase univ _ (mem_univ l)]
      congr 1
      · simp only [ite_true]; rfl
      · exact prod_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk)]
    calc ν (Z i l) = ∏ x, ν (comp N n x ⁻¹' tS i l x) := ind _
      _ = ν Set.univ * ((∏ k : Fin N, ν (verdict k ⁻¹' (if k = i then {0} else {0}ᶜ)))
            * ∏ m : Fin n, ν (copyMissed (m : ℕ) ⁻¹' (if m = l then {1} else {0}))) := by
          rw [Fintype.prod_option, Fintype.prod_sum_type]; rfl
      _ = _ := by rw [measure_univ, one_mul, e1, e3]
  have swap : ∀ i l, ν (O i) ≤ Γ / N * ν (Z i l) := by
    intro i l
    obtain ⟨hp1, hgap⟩ := hg i l
    rw [pO i l, pZ i l]
    set p := ν {e | copyMissed l e = 1}
    set a := ν {e | verdict i e = 1}
    set b := ν {e | verdict i e = 0}
    have k0 : 1 - p ≠ 0 := (tsub_pos_of_lt hp1).ne'
    have k1 : 1 - p ≠ ⊤ := by finiteness
    have k : a * (1 - p) ≤ Γ * p * b := by
      calc a * (1 - p) ≤ Γ * (p / (1 - p)) * b * (1 - p) := by gcongr
        _ = Γ * (p / (1 - p) * (1 - p)) * b := by ring
        _ = Γ * p * b := by rw [ENNReal.div_mul_cancel k0 k1]
    calc 1 / N * (a * R i * ((1 - p) * Q l)) = 1 / N * (R i * Q l) * (a * (1 - p)) := by ring
      _ ≤ 1 / N * (R i * Q l) * (Γ * p * b) := by gcongr
      _ = Γ / N * (b * R i * (p * Q l)) := by simp only [div_eq_mul_inv]; ring
  have sub1 : Op9 N n ⊆ ⋃ i, O i := by
    rintro e ⟨i, h1, h2, h3, h4⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iInter.2 fun x => ?_⟩
    rcases x with _ | k | l
    · exact h1
    · by_cases hk : k = i
      · subst hk; simpa [tO, comp] using h2
      · simpa [tO, comp, hk] using h3 k
    · exact h4 l
  have sub2 : ∑ x : Fin N × Fin n, ν (Z x.1 x.2) ≤ ν (St9 N n) := by
    have mem : ∀ i l e, e ∈ Z i l → (∀ k : Fin N, verdict k e = 0 ↔ k = i) ∧ ∀ m : Fin n, copyMissed m e = 1 ↔ m = l := by
      intro i l e he
      have he := Set.mem_iInter.1 he
      refine ⟨fun k => ?_, fun m => ?_⟩
      · have := he (some (.inl k))
        by_cases hk : k = i <;> simp_all [tS, comp]
      · have := he (some (.inr m))
        by_cases hk : m = l <;> simp_all [tS, comp]
    rw [← measure_biUnion_finset _ fun _ _ => MeasurableSet.of_discrete]
    · refine measure_mono fun e he => ?_
      simp only [Set.mem_iUnion] at he
      obtain ⟨⟨i, l⟩, -, he⟩ := he
      exact ⟨⟨i, (mem i l e he).1⟩, l, (mem i l e he).2⟩
    · rintro ⟨i, l⟩ _ ⟨i', l'⟩ _ hne
      refine Set.disjoint_left.2 fun e h1 h2 => hne ?_
      have a := ((mem i' l' e h2).1 i).1 (((mem i l e h1).1 i).2 rfl)
      have b := ((mem i' l' e h2).2 l).1 (((mem i l e h1).2 l).2 rfl)
      rw [a, b]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have main : ν (Op9 N n) * n ≤ Γ / N * ν (St9 N n) := by
    calc ν (Op9 N n) * n ≤ (∑ i, ν (O i)) * n := by
          gcongr; exact (measure_mono sub1).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ i, ∑ _l : Fin n, ν (O i) := by
          rw [sum_mul]; exact sum_congr rfl fun i _ => by simp [mul_comm]
      _ ≤ ∑ i, ∑ l, Γ / N * ν (Z i l) := sum_le_sum fun i _ => sum_le_sum fun l _ => swap i l
      _ = Γ / N * ∑ x : Fin N × Fin n, ν (Z x.1 x.2) := by rw [mul_sum, Fintype.sum_prod_type]
      _ ≤ _ := by gcongr
  calc ν (Op9 N n) ≤ Γ / N * ν (St9 N n) / n := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (by simp))]; exact main
    _ = Γ / (n * N : ℕ) * ν (St9 N n) := by
        push_cast
        simp only [div_eq_mul_inv]
        rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl (by simp))]; ring

/-- **One attempt with `N` siblings and `n` copies, given `𝒢`**, which holds the past and everything that the runs and the
examiners share. `G`: the attempt began. -/
structure Sibs9 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (G bad strike : Set Ω)
    (n N : Ω → ℕ) (Γ : Ω → ℝ≥0∞) where
  record : Ω → Sibs
  record_meas : Measurable[m0] record
  law : Ω → Measure Sibs
  isLaw : IsLaw μ 𝒢 record law
  n_meas : Measurable[𝒢] n
  N_meas : Measurable[𝒢] N
  copies : ∀ ω ∈ G, 0 < n ω
  siblings : ∀ ω ∈ G, 0 < N ω
  opens : G ∩ bad ⊆ {ω | record ω ∈ Op9 (N ω) (n ω)}
  strikes : G ∩ {ω | record ω ∈ St9 (N ω) (n ω)} ⊆ strike
  premise : ∀ᵐ ω ∂μ, ω ∈ G → SibGap (N ω) (n ω) (Γ ω) (law ω)

theorem paid9 {Ω : Type*} {𝒢 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G bad strike : Set Ω} {n N : Ω → ℕ} {Γ c : Ω → ℝ≥0∞} (h𝒢 : 𝒢 ≤ m0) (A : Sibs9 μ 𝒢 G bad strike n N Γ)
    (hc : Measurable[𝒢] c) (hp : ∀ ω ∈ G, Γ ω / (n ω * N ω : ℕ) ≤ c ω) : PaidOn μ 𝒢 G bad strike c := by
  have hm : Measurable[𝒢] fun ω => (N ω, n ω) := A.N_meas.prodMk A.n_meas
  refine paid_of_law h𝒢 A.record_meas A.isLaw (Op := fun ω => Op9 (N ω) (n ω)) (St := fun ω => St9 (N ω) (n ω))
    (fun e => hm (t := {m | e ∈ Op9 m.1 m.2}) MeasurableSet.of_discrete)
    (fun e => hm (t := {m | e ∈ St9 m.1 m.2}) MeasurableSet.of_discrete) hc A.opens A.strikes ?_
  filter_upwards [A.premise] with ω h hω
  have := A.isLaw.prob ω
  refine (state9 (A.siblings ω hω) (A.copies ω hω) (h hω)).trans ?_
  gcongr; exact hp ω hω

section theorem9
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (C : Climb μ) {n N : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}

/-- **Theorem 9, one attempt.** Given the past and all that is shared, a dangerous sibling is opened with chance at most
`Γ/(nN)` times the chance of a strike: exactly one sibling refused and exactly one copy missed. -/
theorem theorem9a (A : ∀ i, Sibs9 μ (C.past i) (C.begun i) (C.bad i) (C.strike i) (n i) (N i) (Γ i))
    (hΓ : ∀ i, Measurable[C.past i] (Γ i)) (i : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ C.begun i →
      condP μ (C.past i) (C.bad i) ω ≤ Γ i ω / (n i ω * N i ω : ℕ) * condP μ (C.past i) (C.strike i) ω := by
  have hf : Measurable fun m : ℕ × ℕ => ((m.1 * m.2 : ℕ) : ℝ≥0∞) := measurable_of_countable _
  have hc : Measurable[C.past i] fun ω => Γ i ω / (n i ω * N i ω : ℕ) :=
    (hΓ i).div (hf.comp ((A i).n_meas.prodMk (A i).N_meas))
  exact paid_cond (C.past.le i) hc (C.begun_meas i) (C.past.le _ _ (C.bad_meas i))
    (C.past.le _ _ (C.strike_meas i)) (paid9 (C.past.le i) (A i) hc fun _ _ => le_rfl)

/-- **Theorem 9 over a climb that closes for good at the first strike.** -/
theorem theorem9b (A : ∀ i, Sibs9 μ (C.past i) (C.begun i) (C.bad i) (C.strike i) (n i) (N i) (Γ i))
    (hC : C.ClosesAtStrike) (β : ℝ≥0) (hβ : ∀ i, ∀ ω ∈ C.begun i, Γ i ω / (n i ω * N i ω : ℕ) ≤ β) :
    μ (⋃ i, C.bad i) ≤ β / (1 + β) :=
  climb_first_strike C β (fun i => paid_univ (C.begun_meas i) (C.bad_begun i)
    (paid9 (C.past.le i) (A i) measurable_const (hβ i))) hC

/-- **The same with all attempts alike:** `Γ/(Γ+nN)`. -/
theorem theorem9b_alike (g : ℝ≥0) (k M : ℕ) (hN : 0 < k * M)
    (A : ∀ i, Sibs9 μ (C.past i) (C.begun i) (C.bad i) (C.strike i) (fun _ => k) (fun _ => M) (fun _ => g))
    (hC : C.ClosesAtStrike) : μ (⋃ i, C.bad i) ≤ g / (g + (k * M : ℕ)) := by
  rw [← sharp_form g hN]
  refine theorem9b C A hC (g / (k * M : ℕ)) fun i ω _ => ?_
  rw [ENNReal.coe_div (by exact_mod_cast hN.ne')]; simp

/-- **Theorem 9 over a climb with prices.** -/
theorem theorem9c (A : ∀ i, Sibs9 μ (C.past i) (C.begun i) (C.bad i) (C.strike i) (n i) (N i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ C.begun i, Γ i ω / (n i ω * N i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞) (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  climb_price C c hc (fun i => paid_univ (C.begun_meas i) (C.bad_begun i) (paid9 (C.past.le i) (A i) (hc i) (hp i))) S hS

end theorem9

/-! ### The remainder can be charged to refusals -/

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

/-! The rule with the real premises: given the panel, the premise of the theorem holds whenever some member is good. -/

section instances
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The remainder charged to refusals, with Theorem 7. -/
theorem remainder7 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n j K : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Blind7 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i, Γ i ω / (n i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞)
    (hS : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, remCost C c (surcharge ε r) A ref k ω
      + remCost C c (surcharge ε r) A ref i ω ≤ S) : μ (⋃ i, C.bad i) ≤ S :=
  remainder_climb C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov c
    (fun i => (hc i).mono (C.past.le i) le_rfl)
    (fun i => paid7 (h2 i) (P i) ((hc i).mono (h1 i) le_rfl) (hp i)) S hS

/-- The remainder charged to refusals, with Theorem 8. -/
theorem remainder8 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n j K : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Lot8 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (j i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i, Γ i ω / (n i ω - j i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞)
    (hS : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, remCost C c (surcharge ε r) A ref k ω
      + remCost C c (surcharge ε r) A ref i ω ≤ S) : μ (⋃ i, C.bad i) ≤ S :=
  remainder_climb C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov c
    (fun i => (hc i).mono (C.past.le i) le_rfl)
    (fun i => paid8 (h2 i) (P i) ((hc i).mono (h1 i) le_rfl) (hp i)) S hS

/-- The remainder charged to refusals, with Theorem 10. -/
theorem remainder10 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) (after : ℕ → MeasurableSpace Ω) (h1 : ∀ i, C.past i ≤ after i)
    (h2 : ∀ i, after i ≤ m0) {T A ref : ℕ → Set Ω} (hT : ∀ i, MeasurableSet[after i] (T i))
    (hA : ∀ i, MeasurableSet[m0] (A i)) (hR : ∀ i, MeasurableSet[m0] (ref i)) (hRb : ∀ i, ref i ⊆ C.begun i)
    {ε r : ℝ≥0∞} (hε : ε < 1) (hr : r ≠ 0) (hr' : r ≠ ⊤)
    (hεT : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i → condP μ (C.past i) (T i) ω ≤ ε)
    (hrA : ∀ i, ∀ᵐ ω ∂μ, ω ∈ C.begun i ∩ danger i →
      r * condP μ (C.past i) (T i)ᶜ ω ≤ condP μ (C.past i) (A i ∩ (T i)ᶜ) ω)
    (hcov : ∀ i, C.begun i ∩ danger i ∩ A i ⊆ C.bad i ∪ ref i) {n j K : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (P : ∀ i, Plants10 μ (after i) ((C.begun i ∩ danger i) \ T i) (C.bad i) (C.strike i) (n i) (K i) (j i) (Γ i))
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ i, Measurable[C.past i] (c i))
    (hp : ∀ i, ∀ ω ∈ (C.begun i ∩ danger i) \ T i, Γ i ω / (n i ω * K i ω - j i ω : ℕ) ≤ c i ω) (S : ℝ≥0∞)
    (hS : ∀ i, ∀ ω ∈ C.begun i, ∑ k ∈ range i, remCost C c (surcharge ε r) A ref k ω
      + remCost C c (surcharge ε r) A ref i ω ≤ S) : μ (⋃ i, C.bad i) ≤ S :=
  remainder_climb C hd hbd after h1 h2 hT hA hR hRb hε hr hr' hεT hrA hcov c
    (fun i => (hc i).mono (C.past.le i) le_rfl)
    (fun i => paid10 (h2 i) (P i) ((hc i).mono (h1 i) le_rfl) (hp i)) S hS

end instances

/-! ### Falling prices: strikes cost `S/2`, `S/6`, `S/12`, and so on -/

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

/-- The same from the premise of Theorem 7, with the number of copies that the next price asks for. -/
theorem falling_climb7 (C : Climb μ) {danger : ℕ → Set Ω} (hd : ∀ i, MeasurableSet[C.past i] (danger i))
    (hbd : ∀ i, C.bad i ⊆ danger i) {n : ℕ → Ω → ℕ} {Γ : ℕ → Ω → ℝ≥0∞}
    (A : ∀ i, Blind7 μ (C.past i) (C.begun i ∩ danger i) (C.bad i) (C.strike i) (n i) (Γ i)) (S : ℝ≥0∞) (h0 : S ≠ 0)
    (h1 : S ≠ ⊤) (hn : ∀ i, ∀ ω ∈ C.begun i ∩ danger i,
      Γ i ω * ((strikesBefore C i ω + 1) * (strikesBefore C i ω + 2) : ℕ) / S ≤ n i ω) : μ (⋃ i, C.bad i) ≤ S :=
  falling_climb C S fun i => paid_univ ((C.begun_meas i).inter (hd i)) (Set.subset_inter (C.bad_begun i) (hbd i))
    (paid7 (C.past.le i) (A i) ((measurable_of_countable (falling S)).comp (strikesBefore_meas C i))
      fun ω hω => falling_copies h0 h1 ((A i).copies ω hω) (hn i ω hω))

end schedule

/-! ### The premises can be met, and the sharp bound is attained -/

section attained

/-- The chance, when the candidate stands at `u`, that exactly the place `v` is missed. -/
noncomputable def tiltRow (g : ℝ≥0) (N u v : ℕ) : ℝ≥0∞ := (if v = u then (g : ℝ≥0∞) else 1) / (g + N)

/-- One examination in which exactly one place is missed, the candidate's with `g` times the weight of any other. -/
noncomputable def tilt (g : ℝ≥0) (N : ℕ) : Measure Rec :=
  ∑ u ∈ places N, ∑ v ∈ places N, (tiltRow g N u v / (N + 1)) • Measure.dirac ⟨u, {v}, 0⟩

theorem tilt_apply (g : ℝ≥0) (N : ℕ) (s : Set Rec) :
    tilt g N s = ∑ u ∈ places N, ∑ v ∈ places N, tiltRow g N u v / (N + 1) * s.indicator 1 (⟨u, {v}, 0⟩ : Rec) := by
  simp [tilt, Measure.finsetSum_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

theorem tiltRow_sum (g : ℝ≥0) {N : ℕ} (hN : 0 < N) {u : ℕ} (hu : u ∈ places N) :
    ∑ v ∈ places N, tiltRow g N u v = 1 := by
  have e : ∑ v ∈ places N, (if v = u then (g : ℝ≥0∞) else 1) = g + N := by
    rw [← add_sum_erase _ _ hu]
    have : ∑ v ∈ (places N).erase u, (if v = u then (g : ℝ≥0∞) else 1) = ∑ _v ∈ (places N).erase u, 1 :=
      sum_congr rfl fun v hv => by simp [ne_of_mem_erase hv]
    rw [this, sum_const, card_erase_of_mem hu]
    simp [places]
  have h0 : (g : ℝ≥0∞) + N ≠ 0 := by
    have : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
    simp [this]
  simp only [tiltRow, div_eq_mul_inv, ← sum_mul]
  rw [e, ENNReal.mul_inv_cancel h0 (by finiteness)]

theorem tilt_prob (g : ℝ≥0) {N : ℕ} (hN : 0 < N) : IsProbabilityMeasure (tilt g N) := by
  refine ⟨?_⟩
  rw [tilt_apply]
  have : ∀ u ∈ places N, ∑ v ∈ places N, tiltRow g N u v / (N + 1) * (Set.univ : Set Rec).indicator 1 (⟨u, {v}, 0⟩ : Rec)
      = ((N : ℝ≥0∞) + 1)⁻¹ := fun u hu => by
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    rw [tiltRow_sum g hN hu, one_div]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  simp only [places, card_range]; push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by finiteness)

theorem tilt_gap (g : ℝ≥0) {N : ℕ} (hN : 0 < N) (J : ℕ) :
    BoundedGap N J g (tilt g N) fun u B => ∑ v ∈ places N, if B = {v} then tiltRow g N u v else 0 := by
  classical
  refine ⟨fun u hu => ?_, fun u hu B => ?_, fun B _ _ u hu v hv => ?_⟩
  · rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    simp only [tsum_ite_eq]
    exact tiltRow_sum g hN hu
  · rw [tilt_apply, sum_eq_single u]
    · simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : B = {v}
      · simp [h]
      · simp [h, Ne.symm h]
    · intro w _ hw
      exact sum_eq_zero fun v _ => by simp [hw]
    · exact fun h => absurd hu h
  · dsimp only
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : B = {x}
    · subst h
      have e1 : x = u := (mem_singleton.1 hu).symm
      have e2 : x ≠ v := fun e => (mem_sdiff.1 hv).2 (by simp [e])
      simp only [ite_true, tiltRow, e1]
      rw [e1] at e2
      simp [e2, div_eq_mul_inv]
    · simp [h]

/-- **The premises can all be met at once, and the bound of `theorem7b_alike` is attained** (here by the first attempt): no
smaller number than `Γ/(Γ+n)` holds for all climbs of this kind. -/
theorem theorem7b_attained (g : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    ∃ (μ : Measure Rec) (_ : IsProbabilityMeasure μ) (C : Climb μ), C.ClosesAtStrike ∧
      (∀ i, Nonempty (Blind7 μ (C.past i) (C.begun i ∩ Set.univ) (C.bad i) (C.strike i) (fun _ => N) fun _ => g)) ∧
      μ (⋃ i, C.bad i) = g / (g + N) := by
  classical
  have := tilt_prob g hN
  let P : Filtration ℕ (inferInstance : MeasurableSpace Rec) :=
    { seq := fun i => if i = 0 then ⊥ else ⊤
      mono' := fun i j hij => by
        by_cases h : i = 0
        · simp [h]
        · have : j ≠ 0 := by omega
          simp [h, this]
      le' := fun i => le_top }
  have P0 : P 0 = ⊥ := by change (if (0 : ℕ) = 0 then (⊥ : MeasurableSpace Rec) else ⊤) = ⊥; simp
  have PS : ∀ i, P (i + 1) = ⊤ := fun i => by
    change (if i + 1 = 0 then (⊥ : MeasurableSpace Rec) else ⊤) = ⊤; simp
  let C : Climb (tilt g N) :=
    { past := P
      begun := fun i => if i = 0 then Set.univ else ∅
      bad := fun i => if i = 0 then Op7 N else ∅
      strike := fun i => if i = 0 then St7 N else ∅
      begun_meas := fun i => by by_cases h : i = 0 <;> simp [h]
      bad_meas := fun i => by rw [PS]; exact MeasurableSpace.measurableSet_top
      strike_meas := fun i => by rw [PS]; exact MeasurableSpace.measurableSet_top
      bad_begun := fun i => by by_cases h : i = 0 <;> simp [h]
      strike_begun := fun i => by by_cases h : i = 0 <;> simp [h]
      strike_closed := fun i => by
        by_cases h : i = 0
        · simp only [h, ite_true]
          refine Set.disjoint_left.2 fun e h1 h2 => ?_
          obtain ⟨-, v, -, hv, h3⟩ := h2
          exact hv (singleton_injective (h3.symm.trans h1.2))
        · simp [h] }
  refine ⟨tilt g N, inferInstance, C, ?_, ?_, ?_⟩
  · intro i k hk
    have : i ≠ 0 := by omega
    simp [C, this]
  · intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hL : IsLaw (tilt g N) (P 0) (id : Rec → Rec) fun _ => tilt g N := by
        refine ⟨fun _ => inferInstance, fun e => Filter.Eventually.of_forall fun ω => ?_⟩
        change tilt g N {e} = condLExp (P 0) (tilt g N) _ ω
        rw [P0, condLExp_bot]
        exact (lintegral_indicator_one (MeasurableSet.of_discrete (s := ({e} : Set Rec)))).symm
      exact ⟨
        { record := id
          record_meas := measurable_id
          law := fun _ => tilt g N
          isLaw := hL
          miss := fun _ u B => ∑ v ∈ places N, if B = {v} then tiltRow g N u v else 0
          n_meas := measurable_const
          copies := fun _ _ => hN
          opens := fun e he => by simpa [C] using he.2
          strikes := fun e he => by simpa [C] using he.2
          premise := Filter.Eventually.of_forall fun _ _ J => tilt_gap g hN J }⟩
    · obtain ⟨κ, hκ⟩ := exists_law (μ := tilt g N) (P.le i) (X := (id : Rec → Rec)) measurable_id
      have hb : C.begun i = ∅ := by simp [C, hi.ne']
      exact ⟨
        { record := id
          record_meas := measurable_id
          law := κ
          isLaw := hκ
          miss := fun _ _ _ => 0
          n_meas := measurable_const
          copies := fun _ _ => hN
          opens := by simp [hb]
          strikes := by simp [hb]
          premise := Filter.Eventually.of_forall fun ω h => by simp [hb] at h }⟩
  · have hU : (⋃ i, C.bad i) = Op7 N := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) fun e he => Set.mem_iUnion.2 ⟨0, by simpa [C] using he⟩
      by_cases h : i = 0 <;> simp [C, h]
    rw [hU, tilt_apply]
    have : ∀ u ∈ places N, ∑ v ∈ places N, tiltRow g N u v / (N + 1) * (Op7 N).indicator 1 (⟨u, {v}, 0⟩ : Rec)
        = (g : ℝ≥0∞) / (g + N) * ((N : ℝ≥0∞) + 1)⁻¹ := fun u hu => by
      rw [sum_eq_single u]
      · have : (⟨u, {u}, 0⟩ : Rec) ∈ Op7 N := ⟨hu, rfl⟩
        simp [this, tiltRow, div_eq_mul_inv]
      · intro v _ hv
        have : (⟨u, {v}, 0⟩ : Rec) ∉ Op7 N := fun h => hv (singleton_injective h.2)
        simp [this]
      · exact fun h => absurd hu h
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    simp only [places, card_range]; push_cast
    rw [mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by finiteness), mul_one]

end attained

end Gate.Race
