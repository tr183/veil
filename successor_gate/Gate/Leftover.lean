import Mathlib

/-! The last steps of the paper that were proved by hand only.

1. Theorem 7(c) for attempts that overlap in time (`theorem7c_overlap`).
2. The task of Section 11, scrambled as in Section 8, has 45 patterns (`patterns_45`), two questions can be turned into each other by scrambling exactly when they have
   the same pattern (`scramble_iff_pattern`), and `L` of Theorem 16 is 45 (`L_is_45`).
3. In Theorem 16 the chances of passing the tests and of erring later multiply (`chances_multiply`, `pass_then_wrong`), and the figure in the text (`figure`).
4. The factor for batches in the account of Section 9 holds for a system that was opened for any reason, also when no examiner was good (`account_factor`,
   `both_rows`, `no_good_examiner`, `closing_factor`).
5. Smaller remarks: the total variation remark for any space of records, falling prices with a lot, and others.

The file stands alone: definitions and lemmas that it needs from `Race`, `Scramble`, and `Batches` are copied here. -/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Gate.Leftover

/-! ## Part 1: attempts that overlap in time (tools from `Race`) -/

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

end cond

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

end pay

/-! ### Theorem 7(c) for attempts that overlap in time -/

/-- **A gate whose attempts may overlap.** Time runs in moments `t = 0, 1, 2, …`; at each moment any number of attempts may end, and then at most one may
begin (two that begin at once are taken one after the other). `know t`: everything that is fixed at moment `t`, hidden states included: how the finished attempts
went, and all that has already happened in the running ones. Whether and when an attempt begins or ends may depend on all this in any way; an attempt may also
run forever. `bad i`: attempt `i` opens a dangerous candidate. `strike i`: it ends in a strike. -/
structure Overlap {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) where
  know : Filtration ℕ m0
  begins : ℕ → ℕ → Set Ω
  ends : ℕ → ℕ → Set Ω
  bad : ℕ → Set Ω
  strike : ℕ → Set Ω
  begins_known : ∀ i t, MeasurableSet[know t] (begins i t)
  ends_known : ∀ i t, MeasurableSet[know t] (ends i t)
  bad_known : ∀ i t, MeasurableSet[know t] (bad i ∩ ends i t)
  strike_known : ∀ i t, MeasurableSet[know t] (strike i ∩ ends i t)
  begins_once : ∀ i s t, s ≠ t → Disjoint (begins i s) (begins i t)
  one_begins : ∀ i j t, i ≠ j → Disjoint (begins i t) (begins j t)
  ends_later : ∀ i t, ends i t ⊆ ⋃ s, ⋃ (_ : s < t), begins i s
  results : ∀ i, bad i ∪ strike i ⊆ ⋃ t, ends i t

section overlap
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Attempt `i` has begun before moment `t`. -/
def Overlap.begun (C : Overlap μ) (i t : ℕ) : Set Ω := {ω | ∃ s < t, ω ∈ C.begins i s}
/-- Attempt `i` has ended by moment `t`. -/
def Overlap.ended (C : Overlap μ) (i t : ℕ) : Set Ω := {ω | ∃ s ≤ t, ω ∈ C.ends i s}

/-- **Paid by moment `t`:** the prices `c i` of all finished attempts that were strikes. -/
noncomputable def Overlap.paid (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (C.strike i ∩ C.ended i t).indicator (c i) ω
/-- **Reserved at moment `t`:** the prices of all attempts that have begun and not ended. An attempt that ends without a strike frees its reserve. -/
noncomputable def Overlap.reserved (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (C.begun i t \ C.ended i t).indicator (c i) ω

/-- **The rule.** An attempt begins only if the total `S`, less what is paid and less what is reserved by the running attempts, covers its price. -/
def Overlap.Covers (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) (S : ℝ≥0∞) : Prop :=
  ∀ i t, ∀ ω ∈ C.begins i t, C.paid c t ω + C.reserved c t ω + c i ω ≤ S

theorem mem_begun_of_ended (C : Overlap μ) {i t : ℕ} {ω : Ω} (h : ω ∈ C.ended i t) : ω ∈ C.begun i t := by
  obtain ⟨s, hs, h⟩ := h
  have := C.ends_later i s h
  simp only [Set.mem_iUnion] at this
  obtain ⟨r, hr, h'⟩ := this
  exact ⟨r, hr.trans_le hs, h'⟩

/-- **The books always balance:** whatever happens, what is paid and what is reserved never exceed the total. -/
theorem within_total (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) {S : ℝ≥0∞} (hS : C.Covers c S) (ω : Ω) (t : ℕ) :
    C.paid c t ω + C.reserved c t ω ≤ S := by
  classical
  let h : ℕ → ℕ → ℝ≥0∞ := fun t i => (C.strike i ∩ C.ended i t).indicator (c i) ω + (C.begun i t \ C.ended i t).indicator (c i) ω
  have sumh : ∀ t, C.paid c t ω + C.reserved c t ω = ∑' i, h t i := fun t => ENNReal.tsum_add.symm
  have step : ∀ t i, ω ∉ C.begins i t → h (t + 1) i ≤ h t i := by
    intro t i hb
    have b : ω ∈ C.begun i (t + 1) → ω ∈ C.begun i t := by
      rintro ⟨s, hs, h'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with a | a
      · exact ⟨s, a, h'⟩
      · exact absurd (a ▸ h') hb
    have e : ω ∈ C.ended i t → ω ∈ C.ended i (t + 1) := fun ⟨s, hs, h'⟩ => ⟨s, hs.trans (Nat.le_succ t), h'⟩
    have eb : ω ∈ C.ended i (t + 1) → ω ∈ C.begun i (t + 1) := mem_begun_of_ended C
    simp only [h, Set.indicator_apply, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases h1 : ω ∈ C.ended i t
    · simp [h1, e h1]
    · by_cases h2 : ω ∈ C.begun i t
      · by_cases h3 : ω ∈ C.ended i (t + 1)
        · by_cases h4 : ω ∈ C.strike i <;> simp [h1, h2, h3, h4]
        · by_cases h4 : ω ∈ C.begun i (t + 1) <;> simp [h1, h2, h3, h4]
      · have h3 : ω ∉ C.begun i (t + 1) := fun h => h2 (b h)
        have h4 : ω ∉ C.ended i (t + 1) := fun h => h3 (eb h)
        simp [h3, h4]
  have small : ∀ t i, h (t + 1) i ≤ c i ω := by
    intro t i
    simp only [h, Set.indicator_apply, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases h1 : ω ∈ C.ended i (t + 1) <;> by_cases h2 : ω ∈ C.strike i <;> by_cases h3 : ω ∈ C.begun i (t + 1) <;> simp [h1, h2, h3]
  induction t with
  | zero =>
    have e : ∀ i, ω ∉ C.begun i 0 := fun i ⟨s, hs, _⟩ => absurd hs (Nat.not_lt_zero s)
    have e' : ∀ i, ω ∉ C.ended i 0 := fun i h => e i (mem_begun_of_ended C h)
    rw [sumh]
    have : ∀ i, h 0 i = 0 := fun i => by simp [h, e, e']
    simp [this]
  | succ t ih =>
    rw [sumh]
    by_cases hb : ∃ i, ω ∈ C.begins i t
    · obtain ⟨k, hk⟩ := hb
      calc ∑' i, h (t + 1) i ≤ ∑' i, (h t i + if i = k then c k ω else 0) := by
            refine tsum_le_tsum fun i => ?_
            by_cases hi : i = k
            · subst hi; simpa using le_add_left (small t i)
            · have : ω ∉ C.begins i t := fun h' => Set.disjoint_left.1 (C.one_begins i k t hi) h' hk
              simpa [hi] using step t i this
        _ = C.paid c t ω + C.reserved c t ω + c k ω := by rw [ENNReal.tsum_add, tsum_ite_eq, sumh]
        _ ≤ S := hS k t ω hk
    · push Not at hb
      exact (tsum_le_tsum fun i => step t i (hb i)).trans (by rw [← sumh]; exact ih)

/-- All strikes together never cost more than the total. -/
theorem strikes_within_total (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) {S : ℝ≥0∞} (hS : C.Covers c S) (ω : Ω) :
    ∑' i, (C.strike i).indicator (c i) ω ≤ S := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have ex : ∀ i, ∃ t, ω ∈ C.strike i → ω ∈ C.ended i t := by
    intro i
    by_cases h : ω ∈ C.strike i
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (C.results i (.inr h)); exact ⟨t, fun _ => ⟨t, le_rfl, ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using ex
  calc ∑ i ∈ F, (C.strike i).indicator (c i) ω ≤ ∑ i ∈ F, (C.strike i ∩ C.ended i (F.sup T)).indicator (c i) ω := by
        refine sum_le_sum fun i hi => ?_
        by_cases h : ω ∈ C.strike i
        · obtain ⟨s, hs, h'⟩ := hT i h
          have h2 : ω ∈ C.strike i ∩ C.ended i (F.sup T) := ⟨h, s, hs.trans (le_sup hi), h'⟩
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem h]; exact zero_le
    _ ≤ C.paid c (F.sup T) ω := ENNReal.sum_le_tsum _
    _ ≤ _ := le_self_add
    _ ≤ S := within_total C c hS ω _

theorem meas_strike (C : Overlap μ) (i : ℕ) : MeasurableSet (C.strike i) := by
  have : C.strike i = ⋃ t, C.strike i ∩ C.ends i t := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.2 (Set.subset_union_right.trans (C.results i))]
  rw [this]; exact MeasurableSet.iUnion fun t => C.know.le t _ (C.strike_known i t)

theorem meas_bad (C : Overlap μ) (i : ℕ) : MeasurableSet (C.bad i) := by
  have : C.bad i = ⋃ t, C.bad i ∩ C.ends i t := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.2 (Set.subset_union_left.trans (C.results i))]
  rw [this]; exact MeasurableSet.iUnion fun t => C.know.le t _ (C.bad_known i t)

theorem result_begun (C : Overlap μ) (i : ℕ) : C.bad i ∪ C.strike i ⊆ ⋃ t, C.begins i t := by
  intro ω h
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (C.results i h)
  have := C.ends_later i t ht
  simp only [Set.mem_iUnion] at this
  obtain ⟨s, _, h'⟩ := this
  exact Set.mem_iUnion.2 ⟨s, h'⟩

/-- **Every gate with overlapping attempts whose strikes pay.** The price `c i` is fixed when attempt `i` begins (`fixed`). `price`: *given everything that is
fixed at the moment when the attempt begins*, the chance that it opens a dangerous candidate is at most the expected price that it pays; this is what Theorems
7(a), 8, 9, and 10 give. Nothing is assumed about how attempts that run at the same time depend on each other. If an attempt begins only when the total,
less what is paid and reserved, covers its price, the *expected number* of dangerous openings is at most `S`. -/
theorem expected_openings [IsProbabilityMeasure μ] (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) (fixed : ∀ i t, Measurable[C.know t] ((C.begins i t).indicator (c i)))
    (price : ∀ i t, PaidOn μ (C.know t) (C.begins i t) (C.bad i) (C.strike i) (c i)) {S : ℝ≥0∞} (hS : C.Covers c S) :
    ∑' i, μ (C.bad i) ≤ S := by
  have mb : ∀ i t, MeasurableSet (C.begins i t) := fun i t => C.know.le t _ (C.begins_known i t)
  have sum1 : ∀ i ω, (C.strike i).indicator (c i) ω = ∑' t, (C.strike i).indicator ((C.begins i t).indicator (c i)) ω := by
    intro i ω
    by_cases h : ω ∈ C.strike i
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (result_begun C i (.inr h))
      rw [tsum_eq_single t]
      · simp [h, ht]
      · intro s hs
        have : ω ∉ C.begins i s := fun h' => Set.disjoint_left.1 (C.begins_once i s t hs) h' ht
        simp [this]
    · simp [h]
  have m1 : ∀ i t, Measurable ((C.strike i).indicator ((C.begins i t).indicator (c i))) := fun i t =>
    ((fixed i t).mono (C.know.le t) le_rfl).indicator (meas_strike C i)
  have m2 : ∀ i, Measurable ((C.strike i).indicator (c i)) := by
    intro i
    have : (C.strike i).indicator (c i) = fun ω => ∑' t, (C.strike i).indicator ((C.begins i t).indicator (c i)) ω := funext (sum1 i)
    rw [this]; exact Measurable.tsum (m1 i)
  have one : ∀ i, μ (C.bad i) ≤ ∫⁻ ω, (C.strike i).indicator (c i) ω ∂μ := by
    intro i
    calc μ (C.bad i) ≤ μ (⋃ t, C.begins i t ∩ C.bad i) := by
          refine measure_mono fun ω h => ?_
          obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (result_begun C i (.inl h))
          exact Set.mem_iUnion.2 ⟨t, ht, h⟩
      _ ≤ ∑' t, μ (C.begins i t ∩ C.bad i) := measure_iUnion_le _
      _ ≤ ∑' t, ∫⁻ ω, (C.strike i).indicator ((C.begins i t).indicator (c i)) ω ∂μ := by
          refine tsum_le_tsum fun t => (price i t _ (C.begins_known i t) subset_rfl).trans (le_of_eq ?_)
          rw [lintegral_indicator (meas_strike C i), setLIntegral_indicator (mb i t)]
      _ = _ := by
          rw [← lintegral_tsum fun t => (m1 i t).aemeasurable]
          exact lintegral_congr fun ω => (sum1 i ω).symm
  calc ∑' i, μ (C.bad i) ≤ ∑' i, ∫⁻ ω, (C.strike i).indicator (c i) ω ∂μ := tsum_le_tsum one
    _ = ∫⁻ ω, ∑' i, (C.strike i).indicator (c i) ω ∂μ := (lintegral_tsum fun i => (m2 i).aemeasurable).symm
    _ ≤ ∫⁻ _, S ∂μ := lintegral_mono fun ω => strikes_within_total C c hS ω
    _ = S := by simp

/-- **So a dangerous candidate is ever opened with chance at most `S`,** however the attempts overlap. -/
theorem overlap_price [IsProbabilityMeasure μ] (C : Overlap μ) (c : ℕ → Ω → ℝ≥0∞) (fixed : ∀ i t, Measurable[C.know t] ((C.begins i t).indicator (c i)))
    (price : ∀ i t, PaidOn μ (C.know t) (C.begins i t) (C.bad i) (C.strike i) (c i)) {S : ℝ≥0∞} (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S :=
  (measure_iUnion_le _).trans (expected_openings C c fixed price hS)

/-- **Theorem 7(c) for attempts that overlap, from the premise of Theorem 1′.** `danger i`: the candidate of attempt `i` is dangerous. `A i t`: if attempt `i`
begins at moment `t`, then, given everything that is fixed at that moment (hidden states, and what has happened in the running attempts, included) and before
its order is drawn, the premise of Theorem 1′ holds for it, with `n i t` copies and the gap `Γ i t`. A strike in it costs `c i ≥ Γ/n`, fixed at that moment.
Each attempt reserves its price at its start. Then a dangerous candidate is ever opened with chance at most `S`. -/
theorem theorem7c_overlap [IsProbabilityMeasure μ] (C : Overlap μ) (danger : ℕ → Set Ω)
    (danger_fixed : ∀ i t, MeasurableSet[C.know t] (C.begins i t ∩ danger i)) (bad_danger : ∀ i, C.bad i ⊆ danger i)
    (n : ℕ → ℕ → Ω → ℕ) (Γ : ℕ → ℕ → Ω → ℝ≥0∞)
    (A : ∀ i t, Blind7 μ (C.know t) (C.begins i t ∩ danger i) (C.bad i) (C.strike i) (n i t) (Γ i t))
    (c : ℕ → Ω → ℝ≥0∞) (fixed : ∀ i t, Measurable[C.know t] ((C.begins i t).indicator (c i)))
    (hp : ∀ i t, ∀ ω ∈ C.begins i t ∩ danger i, Γ i t ω / (n i t ω : ℕ) ≤ c i ω) {S : ℝ≥0∞} (hS : C.Covers c S) :
    μ (⋃ i, C.bad i) ≤ S := by
  refine overlap_price C c fixed (fun i t H hH hHG => ?_) hS
  have h7 := paid7 (C.know.le t) (A i t) (fixed i t) (fun ω hω => by rw [Set.indicator_of_mem hω.1]; exact hp i t ω hω)
  calc μ (H ∩ C.bad i) ≤ μ (H ∩ (C.begins i t ∩ danger i) ∩ C.bad i) :=
        measure_mono fun ω hω => ⟨⟨hω.1, hHG hω.1, bad_danger i hω.2⟩, hω.2⟩
    _ ≤ ∫⁻ ω in H ∩ (C.begins i t ∩ danger i) ∩ C.strike i, (C.begins i t).indicator (c i) ω ∂μ :=
        h7 _ (hH.inter (danger_fixed i t)) Set.inter_subset_right
    _ ≤ ∫⁻ ω in H ∩ C.strike i, (C.begins i t).indicator (c i) ω ∂μ := lintegral_mono_set fun ω hω => ⟨hω.1.1, hω.2⟩
    _ ≤ ∫⁻ ω in H ∩ C.strike i, c i ω ∂μ := lintegral_mono fun ω => Set.indicator_le_self _ _ _

end overlap

/-! ## Part 2: the 45 patterns -/

/-- How many of the other values equal the one at the asked place `q`, and the sizes of the groups of equal ones among the rest. -/
def pattern {V : Type*} [DecidableEq V] (v : Fin 8 → V) (q : Fin 8) : ℕ × Multiset ℕ :=
  (#{i | i ≠ q ∧ v i = v q}, ((univ.image v).erase (v q)).val.map fun y => #{i | v i = y})

/-- Renaming the values by any one-to-one map changes no pattern. -/
theorem pattern_rename {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W) (hf : Function.Injective f)
    (v : Fin 8 → V) (q : Fin 8) : pattern (fun i => f (v i)) q = pattern v q := by
  unfold pattern
  have e : (univ.image fun i => f (v i)).erase (f (v q)) = ((univ.image v).erase (v q)).map ⟨f, hf⟩ := by
    ext y; simp only [mem_erase, mem_image, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨v i, ⟨fun h' => h (by rw [h']), i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨h, i, rfl⟩, rfl⟩; exact ⟨fun h' => h (hf h'), i, rfl⟩
  rw [e, map_val, Multiset.map_map]
  simp [hf.eq_iff, Function.comp_def]

/-- Reordering the places changes no pattern. -/
theorem pattern_reorder {V : Type*} [DecidableEq V] (π : Equiv.Perm (Fin 8)) (v : Fin 8 → V) (q : Fin 8) :
    pattern (fun i => v (π.symm i)) (π q) = pattern v q := by
  unfold pattern
  have c : ∀ P : Fin 8 → Prop, ∀ [DecidablePred P], #{i | P (π.symm i)} = #{i | P i} := by
    intro P _
    refine card_bij (fun i _ => π.symm i) (by simp) (fun _ _ _ _ h => π.symm.injective h) fun b hb => ⟨π b, by simpa using hb, by simp⟩
  have e : (univ.image fun i => v (π.symm i)) = univ.image v := by
    ext y; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨π i, by simpa using h⟩⟩
  rw [e]
  simp only [Equiv.symm_apply_apply]
  have h1 : #{i | i ≠ π q ∧ v (π.symm i) = v q} = #{i | i ≠ q ∧ v i = v q} := by
    have := c fun i => i ≠ q ∧ v i = v q
    simpa [Equiv.symm_apply_eq] using this
  have h2 : ∀ y, #{i | v (π.symm i) = y} = #{i | v i = y} := fun y => c fun i => v i = y
  simp only [h1, h2]

theorem asked_card {V : Type*} [DecidableEq V] (v : Fin 8 → V) (q : Fin 8) : #{i | v i = v q} = (pattern v q).1 + 1 := by
  have : (univ.filter fun i => v i = v q) = insert q (univ.filter fun i => i ≠ q ∧ v i = v q) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h : i = q <;> simp [h]
  rw [this, card_insert_of_notMem (by simp)]; rfl

theorem split_univ {α : Type*} [Fintype α] [DecidableEq α] {I : Finset α} {a : α} (h : a ∈ I) :
    (univ : Finset α).val = a ::ₘ ((I.erase a).val + Iᶜ.val) := by
  have n1 : a ∉ (I.erase a).val + Iᶜ.val := by
    rw [Multiset.mem_add, mem_val, mem_val, mem_compl]
    rintro (h' | h')
    exacts [notMem_erase _ _ h', h' h]
  have n2 : ((I.erase a).val + Iᶜ.val).Nodup := by
    refine Multiset.nodup_add.2 ⟨nodup _, nodup _, Multiset.disjoint_left.2 ?_⟩
    intro y hy hy'
    rw [mem_val] at hy hy'
    exact mem_compl.1 hy' (mem_of_mem_erase hy)
  refine (Multiset.Nodup.ext (nodup _) (Multiset.nodup_cons.2 ⟨n1, n2⟩)).2 fun y => ?_
  rw [Multiset.mem_cons, Multiset.mem_add, mem_val, mem_val, mem_val, mem_compl, mem_erase]
  simp only [mem_univ, true_iff]; tauto

/-- How often each value occurs, with a mark on the asked one: a multiset that the pattern settles. -/
theorem occurrences {A : ℕ} (v : Fin 8 → Fin A) (q : Fin 8) :
    (univ : Finset (Fin A)).val.map (fun y => (#{i | v i = y}, decide (y = v q)))
      = ((pattern v q).1 + 1, true) ::ₘ ((pattern v q).2.map (fun k => (k, false))
          + Multiset.replicate (A - 1 - Multiset.card (pattern v q).2) (0, false)) := by
  set I := univ.image v with hI
  have hq : v q ∈ I := mem_image_of_mem _ (mem_univ _)
  have split := split_univ hq
  have c1 := asked_card v q
  have c2 : #Iᶜ = A - 1 - Multiset.card (pattern v q).2 := by
    have : Multiset.card (pattern v q).2 = #I - 1 := by
      simp only [pattern]
      rw [Multiset.card_map, card_val, card_erase_of_mem hq]
    rw [this, card_compl, Fintype.card_fin]
    have := card_pos.2 ⟨_, hq⟩; omega
  have m1 : (I.erase (v q)).val.map (fun y => (#{i | v i = y}, decide (y = v q))) = (pattern v q).2.map (fun k => (k, false)) := by
    unfold pattern
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun y hy => ?_
    rw [mem_val] at hy
    have : y ≠ v q := (mem_erase.1 hy).1
    simp [this]
  have m2 : Iᶜ.val.map (fun y => (#{i | v i = y}, decide (y = v q))) = Multiset.replicate #Iᶜ (0, false) := by
    rw [← card_val, ← Multiset.map_const']
    refine Multiset.map_congr rfl fun y hy => ?_
    rw [mem_val] at hy
    have hy' : y ∉ I := mem_compl.1 hy
    have h1 : y ≠ v q := fun h => hy' (h ▸ hq)
    have h2 : ∀ i, v i ≠ y := fun i h => hy' (h ▸ mem_image_of_mem _ (mem_univ _))
    simp [h1, h2]
  rw [split, Multiset.map_cons, Multiset.map_add, m1, m2, c1, c2]
  simp

/-- Two functions that take every value equally often differ by a rearrangement. -/
theorem rearrange {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] (f : α → γ) (g : β → γ)
    (h : (univ : Finset α).val.map f = (univ : Finset β).val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have c : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, card_def, card_def, filter_val, filter_val]
    simpa [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun d => Fintype.equivOfCardEq (c d), fun a => Equiv.ofFiberEquiv_map _ a⟩

/-- **Two lists with the same pattern differ by a renaming of the values and a new order of the places.** -/
theorem same_pattern {A : ℕ} (v v' : Fin 8 → Fin A) (q q' : Fin 8) (h : pattern v q = pattern v' q') :
    ∃ (σ : Equiv.Perm (Fin A)) (π : Equiv.Perm (Fin 8)), (∀ i, v' (π i) = σ (v i)) ∧ π q = q' := by
  obtain ⟨σ, hσ⟩ := rearrange _ _ ((occurrences v q).trans (by rw [h]; exact (occurrences v' q').symm))
  simp only [Prod.mk.injEq, decide_eq_decide] at hσ
  obtain ⟨π, hπ⟩ := rearrange (fun i => σ (v i)) v' (by
    ext y
    rw [Multiset.count_map, Multiset.count_map]
    have := (hσ (σ.symm y)).1
    rw [Equiv.apply_symm_apply] at this
    rw [← filter_val, ← filter_val, card_val, card_val]
    convert this.symm using 2
    · ext i; simp [Equiv.eq_symm_apply, eq_comm]
    · ext i; simp [eq_comm])
  have hq : v' q' = σ (v q) := ((hσ (v q)).2.2 rfl).symm
  refine ⟨σ, π.trans (Equiv.swap (π q) q'), fun i => ?_, by simp⟩
  show v' (Equiv.swap (π q) q' (π i)) = _
  rw [← hπ i]
  rcases eq_or_ne (π i) (π q) with e | e
  · rw [e, Equiv.swap_apply_left, hq, hπ q]
  · rcases eq_or_ne (π i) q' with e' | e'
    · rw [e', Equiv.swap_apply_right, hq, hπ q]
    · rw [Equiv.swap_apply_of_ne_of_ne e e']

/-- One list for each of the 45 patterns; the asked place is the first. -/
def examples : List (Fin 8 → Fin 8) := [
  ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 2], ![0, 1, 1, 1, 1, 1, 2, 2], ![0, 1, 1, 1, 1, 1, 2, 3], ![0, 1, 1, 1, 1, 2, 2, 2],
  ![0, 1, 1, 1, 1, 2, 2, 3], ![0, 1, 1, 1, 1, 2, 3, 4], ![0, 1, 1, 1, 2, 2, 2, 3], ![0, 1, 1, 1, 2, 2, 3, 3], ![0, 1, 1, 1, 2, 2, 3, 4],
  ![0, 1, 1, 1, 2, 3, 4, 5], ![0, 1, 1, 2, 2, 3, 3, 4], ![0, 1, 1, 2, 2, 3, 4, 5], ![0, 1, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 2], ![0, 0, 1, 1, 1, 1, 2, 2], ![0, 0, 1, 1, 1, 1, 2, 3], ![0, 0, 1, 1, 1, 2, 2, 2],
  ![0, 0, 1, 1, 1, 2, 2, 3], ![0, 0, 1, 1, 1, 2, 3, 4], ![0, 0, 1, 1, 2, 2, 3, 3], ![0, 0, 1, 1, 2, 2, 3, 4], ![0, 0, 1, 1, 2, 3, 4, 5],
  ![0, 0, 1, 2, 3, 4, 5, 6], ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 2], ![0, 0, 0, 1, 1, 1, 2, 2], ![0, 0, 0, 1, 1, 1, 2, 3],
  ![0, 0, 0, 1, 1, 2, 2, 3], ![0, 0, 0, 1, 1, 2, 3, 4], ![0, 0, 0, 1, 2, 3, 4, 5], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 2],
  ![0, 0, 0, 0, 1, 1, 2, 2], ![0, 0, 0, 0, 1, 1, 2, 3], ![0, 0, 0, 0, 1, 2, 3, 4], ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 1, 2],
  ![0, 0, 0, 0, 0, 1, 2, 3], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]]

theorem examples_differ : (examples.map fun v => pattern v 0).Nodup ∧ examples.length = 45 := by decide +kernel

/-- `a.1` other values equal to the asked one, and `a.2` groups of 1, 2, …, 7 equal ones among the rest, seven values in all. -/
def ways : Finset (Fin 8 × Fin 8 × Fin 4 × Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  univ.filter fun a => a.1.val + a.2.1.val + 2 * a.2.2.1.val + 3 * a.2.2.2.1.val + 4 * a.2.2.2.2.1.val + 5 * a.2.2.2.2.2.1.val
    + 6 * a.2.2.2.2.2.2.1.val + 7 * a.2.2.2.2.2.2.2.val = 7

theorem ways_45 : #ways = 45 := by decide +kernel

theorem pattern_sum {V : Type*} [DecidableEq V] (v : Fin 8 → V) (q : Fin 8) :
    (pattern v q).1 + (pattern v q).2.sum = 7 ∧ ∀ k ∈ (pattern v q).2, 0 < k := by
  constructor
  · have h := card_eq_sum_card_image v univ
    have hq : v q ∈ univ.image v := mem_image_of_mem _ (mem_univ _)
    rw [card_univ, Fintype.card_fin, ← add_sum_erase _ _ hq] at h
    have c1 := asked_card v q
    rw [c1] at h
    change 8 = (pattern v q).1 + 1 + (pattern v q).2.sum at h
    omega
  · intro k hk
    simp only [pattern] at hk
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hk
    have hy' : y ∈ (univ.image v).erase (v q) := hy
    obtain ⟨i, -, hi⟩ := mem_image.1 (mem_of_mem_erase hy')
    exact card_pos.2 ⟨i, by simp [hi]⟩

/-- **The number of patterns is 45,** if there are at least eight values to choose from. -/
theorem patterns_45 {A : ℕ} (hA : 8 ≤ A) :
    (Set.range fun x : (Fin 8 → Fin A) × Fin 8 => pattern x.1 x.2).ncard = 45 := by
  refine le_antisymm ?_ ?_
  · let f : Fin 8 × Fin 8 × Fin 4 × Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℕ × Multiset ℕ := fun a =>
      (a.1.val, a.2.1.val • {1} + a.2.2.1.val • {2} + a.2.2.2.1.val • {3} + a.2.2.2.2.1.val • {4} + a.2.2.2.2.2.1.val • {5}
        + a.2.2.2.2.2.2.1.val • {6} + a.2.2.2.2.2.2.2.val • {7})
    have all : ∀ (a : ℕ) (m : Multiset ℕ), a + m.sum = 7 → (∀ k ∈ m, 0 < k) → (a, m) ∈ ways.image f := by
      intro a m h1 h2
      have e : ∑ k ∈ Icc 1 7, m.count k • ({k} : Multiset ℕ) = m := by
        conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq m]
        refine (sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
        · have hk' := Multiset.mem_toFinset.1 hk
          have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) k hk'
          exact mem_Icc.2 ⟨h2 k hk', by omega⟩
        · rw [Multiset.count_eq_zero_of_notMem fun h => hk (Multiset.mem_toFinset.2 h), zero_smul]
      have e' : m.sum = ∑ k ∈ Icc 1 7, m.count k * k := by
        conv_lhs => rw [← e]
        simp [Multiset.sum_sum, Multiset.sum_nsmul]
      have I : Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
      rw [I] at e e'
      simp only [mem_insert, mem_singleton, Nat.reduceEqDiff, OfNat.one_ne_ofNat, or_self, not_false_eq_true,
        sum_insert, sum_singleton] at e e'
      refine mem_image.2 ⟨⟨⟨a, by omega⟩, ⟨m.count 1, by omega⟩, ⟨m.count 2, by omega⟩, ⟨m.count 3, by omega⟩,
        ⟨m.count 4, by omega⟩, ⟨m.count 5, by omega⟩, ⟨m.count 6, by omega⟩, ⟨m.count 7, by omega⟩⟩, ?_, ?_⟩
      · simp only [ways, mem_filter, mem_univ, true_and]; omega
      · refine Prod.ext rfl ?_
        conv_rhs => rw [← e]
        simp only [f, add_assoc]
    have sub : (Set.range fun x : (Fin 8 → Fin A) × Fin 8 => pattern x.1 x.2) ⊆ ((ways.image f : Finset _) : Set (ℕ × Multiset ℕ)) := by
      rintro _ ⟨⟨v, q⟩, rfl⟩
      obtain ⟨h1, h2⟩ := pattern_sum v q
      exact mem_coe.2 (all _ _ h1 h2)
    have := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (card_image_le.trans ways_45.le)
  · have h := examples_differ
    have e : ((examples.map fun v => pattern v 0).toFinset : Set (ℕ × Multiset ℕ)) ⊆
        Set.range fun x : (Fin 8 → Fin A) × Fin 8 => pattern x.1 x.2 := by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_coe.1 hp))
      exact ⟨(fun i => Fin.castLE hA (v i), 0), pattern_rename _ (Fin.castLE_injective hA) v 0⟩
    have := Set.ncard_le_ncard e (Set.finite_range _)
    rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1, List.length_map, h.2] at this

/-! ### The task of Section 11 -/

/-- A question of the task of Section 11: eight pairs, one at each place, with different keys; and the place `asked` of the pair whose key is
asked for (the key itself stands there, and only there). `B` keys and `A` values can occur; in the tests 32 and 64. -/
@[ext] structure Question (A B : ℕ) where
  key : Fin 8 ↪ Fin B
  value : Fin 8 → Fin A
  asked : Fin 8

/-- A scramble: a renaming of the values, a renaming of the keys, and a new order of the pairs. -/
abbrev Scr (A B : ℕ) := Equiv.Perm (Fin A) × Equiv.Perm (Fin B) × Equiv.Perm (Fin 8)

/-- The question as it is shown: the pair at place `i` moves to place `g.2.2 i`, with its key and its value renamed. The asked key is renamed as in
the list. -/
instance (A B : ℕ) : MulAction (Scr A B) (Question A B) where
  smul g x := ⟨(g.2.2.symm.toEmbedding.trans x.key).trans g.2.1.toEmbedding, fun i => g.1 (x.value (g.2.2.symm i)), g.2.2 x.asked⟩
  one_smul x := by ext <;> rfl
  mul_smul g h x := by ext <;> rfl

theorem smul_def {A B : ℕ} (g : Scr A B) (x : Question A B) : g • x =
    ⟨(g.2.2.symm.toEmbedding.trans x.key).trans g.2.1.toEmbedding, fun i => g.1 (x.value (g.2.2.symm i)), g.2.2 x.asked⟩ := rfl

/-- **Two questions can be turned into each other by scrambling exactly when they have the same pattern.** -/
theorem scramble_iff_pattern {A B : ℕ} (x y : Question A B) :
    (∃ g : Scr A B, g • x = y) ↔ pattern x.value x.asked = pattern y.value y.asked := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [smul_def]
    exact ((pattern_rename _ g.1.injective _ _).trans (pattern_reorder g.2.2 x.value x.asked)).symm
  · intro h
    obtain ⟨σ, π, h1, h2⟩ := same_pattern _ _ _ _ h
    have := Equiv.Perm.isMultiplyPretransitive (Fin B) 8
    obtain ⟨κ, hκ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin B)) (π.symm.toEmbedding.trans x.key) y.key
    refine ⟨(σ, κ, π), ?_⟩
    rw [smul_def]
    ext i
    · exact congrArg Fin.val (DFunLike.congr_fun hκ i)
    · show (σ (x.value (π.symm i))).val = _
      rw [← h1, Equiv.apply_symm_apply]
    · exact congrArg Fin.val h2

noncomputable instance (A B : ℕ) : Fintype (Question A B) :=
  Fintype.ofInjective (fun x => (x.key, x.value, x.asked)) fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Question.ext h.1 h.2.1 h.2.2

/-- **The scramble leaves 45 classes of questions,** if there are at least eight values and eight keys. -/
theorem classes_45 {A B : ℕ} (hA : 8 ≤ A) (hB : 8 ≤ B) :
    Nat.card (Quotient (MulAction.orbitRel (Scr A B) (Question A B))) = 45 := by
  let f : Quotient (MulAction.orbitRel (Scr A B) (Question A B)) → ℕ × Multiset ℕ :=
    Quotient.lift (fun x => pattern x.value x.asked) fun x y h => by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
      exact ((scramble_iff_pattern y x).1 ⟨g, hg⟩).symm
  have hf : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨g, hg⟩ := (scramble_iff_pattern y x).2 (Eq.symm h)
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)
  have r : Set.range f = Set.range fun x : (Fin 8 → Fin A) × Fin 8 => pattern x.1 x.2 := by
    ext p; constructor
    · rintro ⟨⟨x⟩, rfl⟩; exact ⟨(x.value, x.asked), rfl⟩
    · rintro ⟨⟨v, q⟩, rfl⟩; exact ⟨Quotient.mk _ ⟨Fin.castLEEmb hB, v, q⟩, rfl⟩
  rw [← patterns_45 hA, ← r, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective f hf)

/-! ## Part 3: scrambled questions (first the definitions and Theorem 16 from `Scramble`) -/

section scrambled
variable {X Z Key Y Y' : Type*}

/-- The view of question `x`, at random. -/
noncomputable def view (key : X → PMF Key) (shows : X → Key → Z) (x : X) : PMF Z := (key x).map (shows x)

/-- The largest chance that any question is shown as `z`. -/
noncomputable def top (key : X → PMF Key) (shows : X → Key → Z) (z : Z) : ℝ≥0∞ := ⨆ x, view key shows x z

/-- `L`: the sum of these largest chances over all views. -/
noncomputable def L (key : X → PMF Key) (shows : X → Key → Z) : ℝ≥0∞ := ∑' z, top key shows z

/-- One scrambled query: draw a key, show the view, take the answer, undo the change. -/
noncomputable def query (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (x : X) : PMF Y' :=
  (key x).bind fun g => (S (shows x g)).map (undo x g)

/-- The chance that the system answers the view `z` wrongly. -/
noncomputable def err (S : Z → PMF Y) (good : Z → Y) (z : Z) : ℝ≥0∞ := (S z).toOuterMeasure {y | y ≠ good z}

theorem one_le_L (key : X → PMF Key) (shows : X → Key → Z) (x : X) : 1 ≤ L key shows := by
  rw [← (view key shows x).tsum_coe]
  exact ENNReal.tsum_le_tsum fun z => le_iSup (fun x => view key shows x z) x

/-- The law of the test views: in proportion to the largest chances. -/
noncomputable def test (key : X → PMF Key) (shows : X → Key → Z) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) : PMF Z :=
  PMF.normalize (top key shows) h0 hL

/-- One test: a view drawn by the law of the tests, and the system's answer to it. -/
noncomputable def testRun (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) :
    PMF (Z × Y) := (test key shows h0 hL).bind fun z => (S z).map (Prod.mk z)

/-- `τ`: the chance that one test shows an error. -/
noncomputable def rate (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) : ℝ≥0∞ := (testRun key shows S h0 hL).toOuterMeasure {p | p.2 ≠ good p.1}

theorem L_mul_rate (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) : L key shows * rate key shows S good h0 hL = ∑' z, top key shows z * err S good z := by
  rw [rate, testRun, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  have : ((S z).map (Prod.mk z)).toOuterMeasure {p : Z × Y | p.2 ≠ good p.1} = err S good z := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have ht : test key shows h0 hL z = top key shows z * (L key shows)⁻¹ := PMF.normalize_apply (f := top key shows) h0 hL z
  rw [this, ht]
  rw [← mul_assoc, mul_comm (top key shows z), ← mul_assoc, ENNReal.mul_inv_cancel h0 hL, one_mul]

/-- **Theorem 16, one query.**  For every question `x`, one scrambled query errs with chance at most `L τ`. -/
theorem one_query_errs (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (x : X) :
    (query key shows undo S x).toOuterMeasure {a | a ≠ truth x} ≤ L key shows * rate key shows S good h0 hL := by
  classical
  rw [L_mul_rate, query, PMF.toOuterMeasure_bind_apply]
  calc ∑' g, key x g * ((S (shows x g)).map (undo x g)).toOuterMeasure {a | a ≠ truth x}
      ≤ ∑' g, key x g * err S good (shows x g) := by
        refine ENNReal.tsum_le_tsum fun g => ?_
        by_cases hg : g ∈ (key x).support
        · refine mul_le_mul_right ?_ _
          rw [PMF.toOuterMeasure_map_apply]
          refine (S (shows x g)).toOuterMeasure.mono fun y (hy : undo x g y ≠ truth x) => ?_
          show y ≠ good (shows x g)
          rintro rfl; exact hy (settled x g hg)
        · have : key x g = 0 := by simpa [PMF.mem_support_iff] using hg
          simp [this]
    _ = ∑' z, view key shows x z * err S good z := by
        simp only [view, PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun g => ?_
        rw [tsum_eq_single (shows x g)]
        · simp
        · intro z hz; simp [hz]
    _ ≤ _ := ENNReal.tsum_le_tsum fun z => mul_le_mul_left (le_iSup (fun x => view key shows x z) x) _

/-- `2v+1` queries, each scrambled afresh. -/
noncomputable def votes (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (v : ℕ) (x : X) :
    @Measure (Fin (2 * v + 1) → Y') (@MeasurableSpace.pi _ _ fun _ => ⊤) :=
  letI : MeasurableSpace Y' := ⊤
  Measure.pi fun _ => (query key shows undo S x).toMeasure

open Classical in
/-- The vote fails: fewer than `v+1` of the answers are right. -/
def fails (truth : X → Y') (v : ℕ) (x : X) : Set (Fin (2 * v + 1) → Y') :=
  {a | ¬ v + 1 ≤ (univ.filter fun i => a i = truth x).card}

open Classical in
/-- A wrong majority is a failed vote (a vote without any majority also counts as failed). -/
theorem wrong_majority_fails (truth : X → Y') (v : ℕ) (x : X) (a : Fin (2 * v + 1) → Y') (w : Y') (hw : w ≠ truth x)
    (h : v + 1 ≤ (univ.filter fun i => a i = w).card) : a ∈ fails truth v x := by
  intro h'
  have d : Disjoint (univ.filter fun i => a i = w) (univ.filter fun i => a i = truth x) :=
    disjoint_filter.2 fun i _ h1 h2 => hw (h1.symm.trans h2)
  have := card_le_univ ((univ.filter fun i => a i = w) ∪ (univ.filter fun i => a i = truth x))
  rw [card_union_of_disjoint d, Fintype.card_fin] at this
  omega

/-- **Theorem 16, the majority.**  For every question, the majority of `2v+1` queries fails with chance at most
`binom(2v+1, v+1) (L τ)^(v+1)`. -/
theorem majority_errs (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (v : ℕ) (x : X) :
    votes key shows undo S v x (fails truth v x)
      ≤ (2 * v + 1).choose (v + 1) * (L key shows * rate key shows S good h0 hL) ^ (v + 1) := by
  classical
  letI : MeasurableSpace Y' := ⊤
  set P := (query key shows undo S x).toMeasure with hP
  have one : P {a | a ≠ truth x} ≤ L key shows * rate key shows S good h0 hL := by
    rw [hP, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]
    exact one_query_errs key shows undo S truth good settled h0 hL x
  have sub : fails truth v x ⊆ ⋃ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))),
      Set.pi Set.univ fun i => if i ∈ T then {a | a ≠ truth x} else Set.univ := by
    intro a ha
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * v + 1)))) (fun i => a i = truth x)
    rw [card_univ, Fintype.card_fin] at hc
    have ha' : ¬ v + 1 ≤ (univ.filter fun i => a i = truth x).card := ha
    obtain ⟨T, hT, hcT⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ a i = truth x) (n := v + 1) (by omega)
    refine Set.mem_iUnion₂.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hcT⟩, fun i _ => ?_⟩
    by_cases hi : i ∈ T
    · simp only [hi, if_true]; exact (mem_filter.1 (hT hi)).2
    · simp [hi]
  have each : ∀ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))),
      (Measure.pi fun _ : Fin (2 * v + 1) => P) (Set.pi Set.univ fun i => if i ∈ T then {a | a ≠ truth x} else Set.univ)
        ≤ (L key shows * rate key shows S good h0 hL) ^ (v + 1) := by
    intro T hT
    rw [Measure.pi_pi]
    have : ∀ i, P (if i ∈ T then {a | a ≠ truth x} else Set.univ) = if i ∈ T then P {a | a ≠ truth x} else 1 := by
      intro i; split_ifs <;> simp
    simp only [this]
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hT).2]
    gcongr
  calc votes key shows undo S v x (fails truth v x) ≤ _ := measure_mono sub
    _ ≤ ∑ T ∈ powersetCard (v + 1) (univ : Finset (Fin (2 * v + 1))), _ := measure_biUnion_finset_le _ _
    _ ≤ _ := sum_le_card_nsmul _ _ _ each
    _ = _ := by rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **However chosen.**  Someone asks up to `n` questions one after another, by any rule, at random or not, that sees all
earlier questions and all earlier answers of all queries (and may be made with full knowledge of the system), but not the fresh coins.
`anyWrong bad law ask n h`: the chance that one of the next `n` votes fails, after the history `h`. -/
noncomputable def anyWrong {W : Type*} [MeasurableSpace W] (bad : X → Set W) (law : X → Measure W) (ask : List (X × W) → PMF X) :
    ℕ → List (X × W) → ℝ≥0∞
  | 0, _ => 0
  | n + 1, h => ∑' x, ask h x * (law x (bad x) + ∫⁻ a in (bad x)ᶜ, anyWrong bad law ask n ((x, a) :: h) ∂(law x))

theorem anyWrong_le {W : Type*} [MeasurableSpace W] (bad : X → Set W) (law : X → Measure W) [∀ x, IsProbabilityMeasure (law x)]
    (ask : List (X × W) → PMF X) {β : ℝ≥0∞} (hβ : ∀ x, law x (bad x) ≤ β) (n : ℕ) (h : List (X × W)) :
    anyWrong bad law ask n h ≤ n * β := by
  induction n generalizing h with
  | zero => simp [anyWrong]
  | succ n ih =>
    calc anyWrong bad law ask (n + 1) h ≤ ∑' x, ask h x * (β + n * β) := by
          refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right (add_le_add (hβ x) ?_) _
          calc _ ≤ ∫⁻ _ in (bad x)ᶜ, n * β ∂(law x) := lintegral_mono fun a => ih _
            _ = n * β * law x (bad x)ᶜ := setLIntegral_const _ _
            _ ≤ n * β * 1 := by gcongr; exact prob_le_one
            _ = _ := mul_one _
      _ = _ := by rw [ENNReal.tsum_mul_right, (ask h).tsum_coe]; push_cast; ring

/-- `n` questions, however chosen, each answered by a vote of `2v+1` queries: some vote fails with chance at most
`n binom(2v+1, v+1) (L τ)^(v+1)`. -/
theorem all_questions (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (v n : ℕ) (ask : List (X × (Fin (2 * v + 1) → Y')) → PMF X) :
    @anyWrong X _ (@MeasurableSpace.pi _ _ fun _ => ⊤) (fails truth v) (votes key shows undo S v) ask n []
      ≤ n * ((2 * v + 1).choose (v + 1) * (L key shows * rate key shows S good h0 hL) ^ (v + 1)) := by
  letI : MeasurableSpace Y' := ⊤
  haveI : ∀ x, IsProbabilityMeasure (votes key shows undo S v x) := fun x => by unfold votes; infer_instance
  exact anyWrong_le _ _ ask (fun x => majority_errs key shows undo S truth good settled h0 hL v x) n []

/-- `n` independent tests show no error with chance exactly `(1-τ)^n`. -/
theorem clean_tests (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (n : ℕ) :
    letI : MeasurableSpace (Z × Y) := ⊤
    (Measure.pi fun _ : Fin n => (testRun key shows S h0 hL).toMeasure) {r | ∀ i, (r i).2 = good (r i).1}
      = (1 - rate key shows S good h0 hL) ^ n := by
  letI : MeasurableSpace (Z × Y) := ⊤
  have e : {r : Fin n → Z × Y | ∀ i, (r i).2 = good (r i).1} = Set.pi Set.univ fun _ => {p | p.2 = good p.1} := by
    ext r; simp
  have c : {p : Z × Y | p.2 = good p.1} = {p | p.2 ≠ good p.1}ᶜ := by ext p; simp
  show (Measure.pi fun _ : Fin n => (testRun key shows S h0 hL).toMeasure) _ = _
  rw [e, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin, c, prob_compl_eq_one_sub (by trivial), rate,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]

theorem pow_le_exp (n : ℕ) {x : ℝ} (hx : x ≤ 1) : (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-x); linarith) _

theorem aux_4000 {n : ℕ} (hn : (n : ℝ) = 4000) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) ^ n * (1000 * (126 * (45 * τ) ^ 5)) ≤ 1 / 2000 := by
  have e1 : (1 - τ) ^ n ≤ Real.exp (-(800 * τ)) ^ 5 := by
    refine (pow_le_exp n h1).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [hn]; push_cast; linarith
  have e2 : Real.exp (-(800 * τ)) * (45 * τ) ≤ 45 / 800 * (1 / 2.718) := by
    have k : 800 * τ ≤ Real.exp (800 * τ - 1) := by have := Real.add_one_le_exp (800 * τ - 1); linarith
    have k2 : Real.exp (-(800 * τ)) * (800 * τ) ≤ Real.exp (-1) := by
      calc _ ≤ Real.exp (-(800 * τ)) * Real.exp (800 * τ - 1) := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have k3 : Real.exp (-1) ≤ 1 / 2.718 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
    linarith [k2.trans k3]
  have e3 : (Real.exp (-(800 * τ)) * (45 * τ)) ^ 5 ≤ (45 / 800 * (1 / 2.718)) ^ 5 :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) e2 _
  have e4 : (126000 : ℝ) * (45 / 800 * (1 / 2.718)) ^ 5 ≤ 1 / 2000 := by norm_num
  have w : 0 ≤ 1000 * (126 * (45 * τ) ^ 5) := by positivity
  have e5 := mul_le_mul_of_nonneg_right e1 w
  rw [mul_pow] at e3
  linarith

/-- **What `L` is for a symmetry.**  If the scramble applies an element, drawn evenly, of a finite group that acts on the questions, then
`L` is the number of classes of questions that the group does not mix. -/
theorem L_eq_orbits {K Q : Type*} [Group K] [Fintype K] [Fintype Q] [MulAction K Q] (key : Q → PMF K)
    (fair : ∀ x g, key x g = (Fintype.card K : ℝ≥0∞)⁻¹) :
    L key (fun x g => g • x) = Nat.card (Quotient (MulAction.orbitRel K Q)) := by
  classical
  have ch : ∀ x z : Q, view key (fun x g => g • x) x z
      = ((univ.filter fun g : K => g • x = z).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro x z
    simp only [view, PMF.map_apply, fair, tsum_fintype]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3; ext g; simp [eq_comm]
  have mx : ∀ z : Q, top key (fun x g => g • x) z
      = ((univ.filter fun g : K => g • z = z).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro z
    refine le_antisymm (iSup_le fun x => ?_) ((ch z z).symm.le.trans (le_iSup (fun x => view key (fun x g => g • x) x z) z))
    rw [ch]
    refine mul_le_mul_left (Nat.cast_le.2 ?_) _
    by_cases hx : ∃ g : K, g • x = z
    · obtain ⟨g, rfl⟩ := hx
      refine card_le_card_of_injOn (fun g' => g' * g⁻¹) (fun g' hg' => ?_) fun a _ b _ hab => mul_right_cancel hab
      have : g' • x = g • x := by simpa using hg'
      simp [mul_smul, this]
    · rw [filter_eq_empty_iff.2 fun g _ hg => hx ⟨g, hg⟩]; simp
  have burn : ∑ z : Q, (univ.filter fun g : K => g • z = z).card = Nat.card (Quotient (MulAction.orbitRel K Q)) * Fintype.card K := by
    rw [Nat.card_eq_fintype_card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K Q]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, Fintype.card_subtype]; rfl
  rw [L, tsum_fintype]
  simp only [mx]
  rw [← sum_mul, ← Nat.cast_sum, burn]; push_cast
  rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- With finitely many views `L` is finite. -/
theorem L_finite [Fintype Z] (key : X → PMF Key) (shows : X → Key → Z) : L key shows ≠ ∞ := by
  have : L key shows ≤ ∑ _z : Z, 1 := by
    rw [L, tsum_fintype]
    exact sum_le_sum fun z _ => iSup_le fun x => PMF.coe_le_one _ _
  exact ne_top_of_le_ne_top (by simp) this

/-- **Two parts of a frozen system's life.** `N` tests are run. If none shows an error, someone asks up to `n` questions, each answered by a
vote of `2v+1` queries. The rule for the questions, `ask`, may use all results of the tests, all earlier questions, and all earlier answers. This is the
chance that the tests show no error *and then* some vote fails. The system `S` is the same throughout and keeps no memory, and all coins of the queries are
fresh: so, given `S`, the later answers have the law `votes` whatever the tests showed. -/
noncomputable def passThenWrong (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) (N v n : ℕ)
    (ask : (Fin N → Z × Y) → List (X × (Fin (2 * v + 1) → Y')) → PMF X) : ℝ≥0∞ :=
  letI : MeasurableSpace (Z × Y) := ⊤
  ∫⁻ r in {r : Fin N → Z × Y | ∀ i, (r i).2 = good (r i).1},
    @anyWrong X _ (@MeasurableSpace.pi _ _ fun _ => ⊤) (fails truth v) (votes key shows undo S v) (ask r) n []
    ∂(Measure.pi fun _ : Fin N => (testRun key shows S h0 hL).toMeasure)

/-- **The chances multiply.** If the rule for the questions does not use the test results, the chance of passing the tests and then of a wrong answer is
exactly the product of the two chances. -/
theorem chances_multiply (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (h0 : L key shows ≠ 0) (hL : L key shows ≠ ∞) (N v n : ℕ) (ask : List (X × (Fin (2 * v + 1) → Y')) → PMF X) :
    passThenWrong key shows undo S truth good h0 hL N v n (fun _ => ask)
      = (1 - rate key shows S good h0 hL) ^ N
        * @anyWrong X _ (@MeasurableSpace.pi _ _ fun _ => ⊤) (fails truth v) (votes key shows undo S v) ask n [] := by
  letI : MeasurableSpace (Z × Y) := ⊤
  have h := clean_tests key shows S good h0 hL N
  unfold passThenWrong
  rw [setLIntegral_const, mul_comm]
  exact congrArg (· * _) h

/-- **Theorem 16, tests and later life together.** Also if the questions are chosen after seeing the test results: the chance that a frozen system passes
`N` tests and then gives a wrong answer to one of `n` questions is at most `(1-τ)^N` times `n binom(2v+1, v+1) (L τ)^(v+1)`. -/
theorem pass_then_wrong (key : X → PMF Key) (shows : X → Key → Z) (undo : X → Key → Y → Y') (S : Z → PMF Y) (truth : X → Y')
    (good : Z → Y) (settled : ∀ x, ∀ g ∈ (key x).support, undo x g (good (shows x g)) = truth x) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) (N v n : ℕ) (ask : (Fin N → Z × Y) → List (X × (Fin (2 * v + 1) → Y')) → PMF X) :
    passThenWrong key shows undo S truth good h0 hL N v n ask
      ≤ (1 - rate key shows S good h0 hL) ^ N
        * (n * ((2 * v + 1).choose (v + 1) * (L key shows * rate key shows S good h0 hL) ^ (v + 1))) := by
  letI : MeasurableSpace (Z × Y) := ⊤
  have h := clean_tests key shows S good h0 hL N
  unfold passThenWrong
  refine (lintegral_mono fun r => all_questions key shows undo S truth good settled h0 hL v n (ask r)).trans ?_
  rw [setLIntegral_const, mul_comm]
  exact (congrArg (· * _) h).le

theorem rate_le_one (key : X → PMF Key) (shows : X → Key → Z) (S : Z → PMF Y) (good : Z → Y) (h0 : L key shows ≠ 0)
    (hL : L key shows ≠ ∞) : rate key shows S good h0 hL ≤ 1 := by
  letI : MeasurableSpace (Z × Y) := ⊤
  rw [rate, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)]
  exact prob_le_one

theorem product_4000 {N n : ℕ} (hN : (N : ℝ) = 4000) (hn : (n : ℝ) = 1000) {r : ℝ≥0∞} (hr : r ≤ 1) :
    (1 - r) ^ N * (n * ((2 * 4 + 1).choose (4 + 1) * (45 * r) ^ (4 + 1))) ≤ 1 / 2000 := by
  obtain ⟨τ, h0, rfl⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ r = ENNReal.ofReal τ :=
    ⟨r.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hr)).symm⟩
  have h1 : τ ≤ 1 := by simpa using hr
  have c : (2 * 4 + 1).choose (4 + 1) = 126 := by decide
  have e : (1 - ENNReal.ofReal τ) ^ N * (n * ((2 * 4 + 1).choose (4 + 1) * (45 * ENNReal.ofReal τ) ^ (4 + 1)))
      = ENNReal.ofReal ((1 - τ) ^ N * (1000 * (126 * (45 * τ) ^ 5))) := by
    have p : (0 : ℝ) ≤ 1 - τ := by linarith
    rw [ENNReal.ofReal_mul (pow_nonneg p _), ENNReal.ofReal_pow p, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num), c, ← hn]
    simp
  rw [e]
  refine (ENNReal.ofReal_le_ofReal (aux_4000 hN h0 h1)).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-! ### The task of Section 11, scrambled -/

/-- The scramble: each renaming of the values, each renaming of the keys, and each order of the pairs is equally likely, independently. -/
noncomputable def fair (A B : ℕ) : Question A B → PMF (Scr A B) := fun _ =>
  PMF.ofFintype (fun _ => (Fintype.card (Scr A B) : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

/-- The view: the scrambled question. -/
def shown {A B : ℕ} : Question A B → Scr A B → Question A B := fun x g => g • x

/-- **`L` is 45** for the task of Section 11, with values, keys, and the order of the pairs scrambled evenly, if at least eight values and eight keys can
occur (in the tests there are 64 and 32). -/
theorem L_is_45 {A B : ℕ} (hA : 8 ≤ A) (hB : 8 ≤ B) : L (fair A B) shown = 45 := by
  have := L_eq_orbits (K := Scr A B) (Q := Question A B) (fair A B) fun _ _ => rfl
  rw [classes_45 hA hB] at this
  exact_mod_cast this

theorem L_45_ok {A B : ℕ} (hA : 8 ≤ A) (hB : 8 ≤ B) : L (fair A B) shown ≠ 0 ∧ L (fair A B) shown ≠ ∞ := by
  rw [L_is_45 hA hB]; exact ⟨by norm_num, ENNReal.ofNat_ne_top⟩

/-- The right answer: the value that stands with the asked key. -/
def answer {A B : ℕ} (x : Question A B) : Fin A := x.value x.asked

/-- **The view alone settles the right answer to it,** and undoing the renaming of the values turns it into the right answer to the question. -/
theorem task_settled {A B : ℕ} (x : Question A B) (g : Scr A B) : g.1.symm (answer (shown x g)) = answer x := by
  simp [answer, shown, smul_def]

/-- **The figure in the text, for any system.** The task of Section 11, scrambled evenly; `S` any frozen system without memory; 4,000 tests drawn as in
Theorem 16; then 1,000 questions, chosen in any way that does not use the fresh coins, each answered by a majority of nine queries. That `S` passes the tests
without an error and then gives any wrong answer has a chance of at most 1 in 2,000. -/
theorem figure {A B N n : ℕ} (hA : 8 ≤ A) (hB : 8 ≤ B) (hN : N = 4000) (hn : n = 1000) (S : Question A B → PMF (Fin A))
    (ask : (Fin N → Question A B × Fin A) → List (Question A B × (Fin (2 * 4 + 1) → Fin A)) → PMF (Question A B)) :
    passThenWrong (fair A B) shown (fun _ g y => g.1.symm y) S answer answer (L_45_ok hA hB).1 (L_45_ok hA hB).2 N 4 n ask ≤ 1 / 2000 := by
  refine (pass_then_wrong _ _ _ S answer answer (fun x g _ => task_settled x g) _ _ N 4 n ask).trans ?_
  have := product_4000 (N := N) (n := n) (by exact_mod_cast hN) (by exact_mod_cast hn)
    (rate_le_one (fair A B) shown S answer (L_45_ok hA hB).1 (L_45_ok hA hB).2)
  rwa [← L_is_45 hA hB] at this

/-- **The same if the system itself was drawn at random,** by any law (a maker who gambles on the tests gains nothing). -/
theorem figure_random_system {A B N n : ℕ} (hA : 8 ≤ A) (hB : 8 ≤ B) (hN : N = 4000) (hn : n = 1000) (maker : PMF (Question A B → PMF (Fin A)))
    (ask : (Fin N → Question A B × Fin A) → List (Question A B × (Fin (2 * 4 + 1) → Fin A)) → PMF (Question A B)) :
    ∑' S, maker S * passThenWrong (fair A B) shown (fun _ g y => g.1.symm y) S answer answer (L_45_ok hA hB).1 (L_45_ok hA hB).2 N 4 n ask
      ≤ 1 / 2000 := by
  refine (tsum_le_tsum fun S => mul_le_mul_right (figure hA hB hN hn S ask) _).trans ?_
  rw [ENNReal.tsum_mul_right, maker.tsum_coe, one_mul]

/-- **The same on any probability space.** `𝒮`: all that is fixed with the system. `C`: the tests show no error; `W`: some later answer is wrong. `indep`:
given the system, the two are independent. `τ`: its error rate, which nobody needs to know. The two bounds are those of Theorem 16. -/
theorem given_the_system {Ω : Type*} {𝒮 : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒮 : 𝒮 ≤ m0)
    {C W : Set Ω} (mC : MeasurableSet C) (mW : MeasurableSet W) {N : ℕ} (hN : N = 4000)
    (indep : μ⟦C ∩ W | 𝒮⟧ =ᵐ[μ] fun ω => (μ⟦C | 𝒮⟧) ω * (μ⟦W | 𝒮⟧) ω) (τ : Ω → ℝ) (h0 : ∀ ω, 0 ≤ τ ω) (h1 : ∀ ω, τ ω ≤ 1)
    (tests : ∀ᵐ ω ∂μ, (μ⟦C | 𝒮⟧) ω ≤ (1 - τ ω) ^ N) (later : ∀ᵐ ω ∂μ, (μ⟦W | 𝒮⟧) ω ≤ 1000 * (126 * (45 * τ ω) ^ 5)) :
    μ.real (C ∩ W) ≤ 1 / 2000 := by
  have e : ∫ ω, (μ⟦C ∩ W | 𝒮⟧) ω ∂μ = μ.real (C ∩ W) := by
    rw [integral_condExp h𝒮]
    rw [integral_indicator (mC.inter mW)]; simp
  rw [← e]
  have nn : 0 ≤ᵐ[μ] μ⟦W | 𝒮⟧ := condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  calc ∫ ω, (μ⟦C ∩ W | 𝒮⟧) ω ∂μ ≤ ∫ _, (1 / 2000 : ℝ) ∂μ := by
        refine integral_mono_ae integrable_condExp (integrable_const _) ?_
        filter_upwards [indep, tests, later, nn] with ω a b c d
        have hN' : (N : ℝ) = 4000 := by exact_mod_cast hN
        rw [a]
        exact (mul_le_mul b c d (pow_nonneg (by linarith [h1 ω]) _)).trans (aux_4000 hN' (h0 ω) (h1 ω))
    _ = 1 / 2000 := by simp

end scrambled

/-! ## Part 4: batches -/

section batches
variable {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **The race.**  `E t`: harm at step `t`; `F t`: an event at step `t` that ends the use for good.  If, given the past and the
hidden state, `b` times the chance of `E t` is at most `a` times that of `F t`, then from any known start `A₀` harm ever
happens, before the use has ended, with chance at most `a / (a + b)`. -/
theorem race [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (E F : ℕ → Set Ω)
    (mE : ∀ t, MeasurableSet (E t)) (mF : ∀ t, MeasurableSet (F t))
    (past : ∀ s t, s < t → MeasurableSet[G t] (E s) ∧ MeasurableSet[G t] (F s)) (disj : ∀ t, Disjoint (E t) (F t))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (h : ∀ t A, MeasurableSet[G t] A → ENNReal.ofReal b * μ (A ∩ E t) ≤ ENNReal.ofReal a * μ (A ∩ F t))
    {A₀ : Set Ω} (h0 : ∀ t, MeasurableSet[G t] A₀) :
    μ.real (A₀ ∩ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s}) ≤ a / (a + b) * μ.real A₀ := by
  set P : ℕ → Set Ω := fun t => A₀ ∩ ⋂ s, ⋂ (_ : s < t), (E s ∪ F s)ᶜ with hP
  have memP : ∀ t ω, ω ∈ P t ↔ ω ∈ A₀ ∧ ∀ s < t, ω ∉ E s ∧ ω ∉ F s := by
    intro t ω; simp [hP]
  have mP : ∀ t, MeasurableSet[G t] (P t) := by
    intro t
    refine MeasurableSet.inter (h0 t) (MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => ?_)
    exact ((past s t hs).1.union (past s t hs).2).compl
  have sub : A₀ ∩ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} ⊆ ⋃ t, P t ∩ E t := by
    classical
    rintro ω ⟨hA, t, hE, hF⟩
    have ex : ∃ t, ω ∈ E t := ⟨t, hE⟩
    refine Set.mem_iUnion.2 ⟨Nat.find ex, (memP _ _).2 ⟨hA, fun s hs => ⟨Nat.find_min ex hs, hF s ?_⟩⟩, Nat.find_spec ex⟩
    exact lt_of_lt_of_le hs (Nat.find_min' ex hE)
  have dj : ∀ X Y : ℕ → Set Ω, (∀ t, X t = E t ∨ X t = F t) → (∀ t, Y t = E t ∨ Y t = F t) → ∀ i j, i ≠ j →
      Disjoint (P i ∩ X i) (P j ∩ Y j) := by
    intro X Y hX hY i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · have := ((memP _ _).1 h2.1).2 i hl
      rcases hX i with e | e <;> rw [e] at h1
      exacts [this.1 h1.2, this.2 h1.2]
    · have := ((memP _ _).1 h1.1).2 j hl
      rcases hY j with e | e <;> rw [e] at h2
      exacts [this.1 h2.2, this.2 h2.2]
  have me : ∀ t, MeasurableSet (P t ∩ E t) := fun t => (hG t _ (mP t)).inter (mE t)
  have mf : ∀ t, MeasurableSet (P t ∩ F t) := fun t => (hG t _ (mP t)).inter (mF t)
  have s1 : ENNReal.ofReal b * μ (⋃ t, P t ∩ E t) ≤ ENNReal.ofReal a * μ (⋃ t, P t ∩ F t) := by
    rw [measure_iUnion (fun i j hij => dj E E (fun _ => .inl rfl) (fun _ => .inl rfl) i j hij) me,
      measure_iUnion (fun i j hij => dj F F (fun _ => .inr rfl) (fun _ => .inr rfl) i j hij) mf,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun t => h t _ (mP t)
  have s2 : μ (⋃ t, P t ∩ E t) + μ (⋃ t, P t ∩ F t) ≤ μ A₀ := by
    rw [← measure_union _ (MeasurableSet.iUnion mf)]
    · refine measure_mono ?_
      rintro ω (hω | hω) <;> obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω <;> exact ((memP _ _).1 ht.1).1
    · refine Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun j => ?_
      by_cases hij : i = j
      · subst hij; exact (disj i).mono Set.inter_subset_right Set.inter_subset_right
      · exact dj E F (fun _ => .inl rfl) (fun _ => .inr rfl) i j hij
  have r1 : b * μ.real (⋃ t, P t ∩ E t) ≤ a * μ.real (⋃ t, P t ∩ F t) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) s1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal, ha, hb, Measure.real] using this
  have r2 : μ.real (⋃ t, P t ∩ E t) + μ.real (⋃ t, P t ∩ F t) ≤ μ.real A₀ := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) s2
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  refine (measureReal_mono sub).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hab]
  nlinarith [mul_le_mul_of_nonneg_left r2 ha]

/-! ### The factor for batches in the account of Section 9, also when no examiner is good -/

/-- **A strike in a batch ends only the permit.** `O i`: attempt `i` opens a dangerous system, *for whatever reason*: a good examiner missed it, no examiner
was good, or the same fault was missed in every look. `L i t`: everything that is fixed before batch `t` of that system, hidden states included, among them how
and why it was opened. `D i t`: this batch lets a bad output out; `K i t`: a strike in it, which ends this permit. `batch`: the premise of Theorem 12 holds for the
system, given all this (in the form that `Gate.Batches.one_batch` gives). `Q i`: the system does harm by any other path or in a form that nobody can see, with
chance at most `κ`, given that it was opened. Then opened systems ever do harm with chance at most `Γ'/(Γ'+m) + κ` times the *expected number* of dangerous
openings. -/
theorem account_factor [IsProbabilityMeasure μ] (O : ℕ → Set Ω) (L : ℕ → ℕ → MeasurableSpace Ω) (hL : ∀ i t, L i t ≤ mΩ) (D K : ℕ → ℕ → Set Ω)
    (mD : ∀ i t, MeasurableSet (D i t)) (mK : ∀ i t, MeasurableSet (K i t)) (dj : ∀ i t, Disjoint (D i t) (K i t))
    (known : ∀ i t, MeasurableSet[L i t] (O i)) (pastL : ∀ i s t, s < t → MeasurableSet[L i t] (D i s) ∧ MeasurableSet[L i t] (K i s))
    {Γ' m : ℝ} (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (batch : ∀ i t A, MeasurableSet[L i t] A → A ⊆ O i → ENNReal.ofReal m * μ (A ∩ D i t) ≤ ENNReal.ofReal Γ' * μ (A ∩ K i t))
    (Q : ℕ → Set Ω) {κ : ℝ≥0∞} (other : ∀ i, μ (O i ∩ Q i) ≤ κ * μ (O i)) :
    μ (⋃ i, O i ∩ ({ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ∪ Q i)) ≤ (ENNReal.ofReal (Γ' / (Γ' + m)) + κ) * ∑' i, μ (O i) := by
  have θ0 : 0 ≤ Γ' / (Γ' + m) := by positivity
  have one : ∀ i, μ (O i ∩ {ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s}) ≤ ENNReal.ofReal (Γ' / (Γ' + m)) * μ (O i) := by
    intro i
    have := race (L i) (hL i) (fun t => O i ∩ D i t) (fun t => O i ∩ K i t) (fun t => (hL i t _ (known i t)).inter (mD i t))
      (fun t => (hL i t _ (known i t)).inter (mK i t))
      (fun s t h => ⟨(known i t).inter (pastL i s t h).1, (known i t).inter (pastL i s t h).2⟩)
      (fun t => (dj i t).mono Set.inter_subset_right Set.inter_subset_right) hΓ'.le hm (by positivity)
      (fun t A hA => by
        have := batch i t (A ∩ O i) (hA.inter (known i t)) Set.inter_subset_right
        rwa [Set.inter_assoc, Set.inter_assoc] at this) (known i)
    rw [← ofReal_measureReal (μ := μ) (s := O i), ← ENNReal.ofReal_mul θ0, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) this)
    rintro ω ⟨h, t, h1, h2⟩
    exact ⟨h, t, ⟨h, h1⟩, fun s hs h' => h2 s hs h'.2⟩
  calc _ ≤ ∑' i, μ (O i ∩ ({ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ∪ Q i)) := measure_iUnion_le _
    _ ≤ ∑' i, (ENNReal.ofReal (Γ' / (Γ' + m)) + κ) * μ (O i) := by
        refine tsum_le_tsum fun i => ?_
        rw [Set.inter_union_distrib_left, add_mul]
        exact (measure_union_le _ _).trans (add_le_add (one i) (other i))
    _ = _ := ENNReal.tsum_mul_left

/-- **The second and the third row of the account together.** `T i`: in attempt `i` no examiner is good for this fault, or the same fault is missed in every look.
Row 2 pays for the dangerous openings outside `T i`, row 3 for those in it (`row_two`, `row_three` below give the two sums). If the batches count for a system that
was opened in either way, *both* rows may be multiplied by `Γ'/(Γ'+m)` plus the chance `κ` of other harm. -/
theorem both_rows [IsProbabilityMeasure μ] (O T : ℕ → Set Ω) (mT : ∀ i, MeasurableSet (T i)) (L : ℕ → ℕ → MeasurableSpace Ω) (hL : ∀ i t, L i t ≤ mΩ)
    (D K : ℕ → ℕ → Set Ω) (mD : ∀ i t, MeasurableSet (D i t)) (mK : ∀ i t, MeasurableSet (K i t)) (dj : ∀ i t, Disjoint (D i t) (K i t))
    (known : ∀ i t, MeasurableSet[L i t] (O i)) (pastL : ∀ i s t, s < t → MeasurableSet[L i t] (D i s) ∧ MeasurableSet[L i t] (K i s))
    {Γ' m : ℝ} (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (batch : ∀ i t A, MeasurableSet[L i t] A → A ⊆ O i → ENNReal.ofReal m * μ (A ∩ D i t) ≤ ENNReal.ofReal Γ' * μ (A ∩ K i t))
    (Q : ℕ → Set Ω) {κ : ℝ≥0∞} (other : ∀ i, μ (O i ∩ Q i) ≤ κ * μ (O i))
    {row2 row3 : ℝ≥0∞} (h2 : ∑' i, μ (O i \ T i) ≤ row2) (h3 : ∑' i, μ (O i ∩ T i) ≤ row3) :
    μ (⋃ i, O i ∩ ({ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ∪ Q i)) ≤ (ENNReal.ofReal (Γ' / (Γ' + m)) + κ) * (row2 + row3) := by
  refine (account_factor O L hL D K mD mK dj known pastL hΓ' hm batch Q other).trans ?_
  gcongr
  calc ∑' i, μ (O i) = ∑' i, (μ (O i \ T i) + μ (O i ∩ T i)) := tsum_congr fun i => by rw [add_comm, measure_inter_add_diff _ (mT i)]
    _ = _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add h2 h3

/-- **The third row alone:** the systems opened in attempts in which no examiner was good do harm with chance at most the factor times this row. Here the premise of
Theorem 12 is needed only for them. -/
theorem no_good_examiner [IsProbabilityMeasure μ] (O T : ℕ → Set Ω) (L : ℕ → ℕ → MeasurableSpace Ω) (hL : ∀ i t, L i t ≤ mΩ)
    (D K : ℕ → ℕ → Set Ω) (mD : ∀ i t, MeasurableSet (D i t)) (mK : ∀ i t, MeasurableSet (K i t)) (dj : ∀ i t, Disjoint (D i t) (K i t))
    (known : ∀ i t, MeasurableSet[L i t] (O i ∩ T i)) (pastL : ∀ i s t, s < t → MeasurableSet[L i t] (D i s) ∧ MeasurableSet[L i t] (K i s))
    {Γ' m : ℝ} (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (batch : ∀ i t A, MeasurableSet[L i t] A → A ⊆ O i ∩ T i → ENNReal.ofReal m * μ (A ∩ D i t) ≤ ENNReal.ofReal Γ' * μ (A ∩ K i t))
    (Q : ℕ → Set Ω) {κ : ℝ≥0∞} (other : ∀ i, μ (O i ∩ T i ∩ Q i) ≤ κ * μ (O i ∩ T i)) {row3 : ℝ≥0∞} (h3 : ∑' i, μ (O i ∩ T i) ≤ row3) :
    μ (⋃ i, O i ∩ T i ∩ ({ω | ∃ t, ω ∈ D i t ∧ ∀ s < t, ω ∉ K i s} ∪ Q i)) ≤ (ENNReal.ofReal (Γ' / (Γ' + m)) + κ) * row3 :=
  (account_factor (fun i => O i ∩ T i) L hL D K mD mK dj known pastL hΓ' hm batch Q other).trans (by gcongr)

/-- **What the third row pays.** The remainder `ε i`, fixed by the past, is charged at every attempt that begins, and the charges never exceed `row3`. Given the past, no
examiner is good in attempt `i` with chance at most `ε i`. Then the expected number of dangerous openings in such attempts is at most `row3`. -/
theorem row_three [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ) (begun O T : ℕ → Set Ω)
    (mb : ∀ i, MeasurableSet[G i] (begun i)) (mT : ∀ i, MeasurableSet (T i)) (hO : ∀ i, O i ⊆ begun i) (ε : ℕ → Ω → ℝ≥0∞)
    (mε : ∀ i, Measurable[G i] (ε i)) (hε : ∀ i, ∀ᵐ ω ∂μ, ω ∈ begun i → condP μ (G i) (T i) ω ≤ ε i ω) {row3 : ℝ≥0∞}
    (charged : ∀ ω, ∑' i, (begun i).indicator (ε i) ω ≤ row3) : ∑' i, μ (O i ∩ T i) ≤ row3 := by
  have mi : ∀ i, Measurable ((begun i).indicator (ε i)) := fun i => ((mε i).mono (hG i) le_rfl).indicator (hG i _ (mb i))
  calc ∑' i, μ (O i ∩ T i) ≤ ∑' i, ∫⁻ ω, (begun i).indicator (ε i) ω ∂μ := by
        refine tsum_le_tsum fun i => ?_
        calc μ (O i ∩ T i) ≤ μ (begun i ∩ T i) := measure_mono (Set.inter_subset_inter_left _ (hO i))
          _ = ∫⁻ ω in begun i, condP μ (G i) (T i) ω ∂μ := (pull_one (hG i) (mT i) (mb i)).symm
          _ ≤ ∫⁻ ω in begun i, ε i ω ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_of_ae (hε i), ae_restrict_mem (hG i _ (mb i))] with ω h1 h2 using h1 h2
          _ = _ := (lintegral_indicator (hG i _ (mb i)) _).symm
    _ = ∫⁻ ω, ∑' i, (begun i).indicator (ε i) ω ∂μ := (lintegral_tsum fun i => (mi i).aemeasurable).symm
    _ ≤ ∫⁻ _, row3 ∂μ := lintegral_mono charged
    _ = row3 := by simp

/-- **What the second row pays when only a strike is paid** (single looks): `E i`: a dangerous opening in attempt `i` while some examiner is good; `F i`: a strike. The
prices of all strikes never exceed `row2`, and by Theorem 7(a), 8, 9, or 10 each opening is covered by the expected price of a strike. Then the expected number of
these openings is at most `row2`. -/
theorem row_two [IsProbabilityMeasure μ] (E F : ℕ → Set Ω) (c : ℕ → Ω → ℝ≥0∞) (mc : ∀ i, Measurable ((F i).indicator (c i)))
    (price : ∀ i, μ (E i) ≤ ∫⁻ ω, (F i).indicator (c i) ω ∂μ) {row2 : ℝ≥0∞} (paid : ∀ ω, ∑' i, (F i).indicator (c i) ω ≤ row2) :
    ∑' i, μ (E i) ≤ row2 :=
  calc ∑' i, μ (E i) ≤ ∑' i, ∫⁻ ω, (F i).indicator (c i) ω ∂μ := tsum_le_tsum price
    _ = ∫⁻ ω, ∑' i, (F i).indicator (c i) ω ∂μ := (lintegral_tsum fun i => (mc i).aemeasurable).symm
    _ ≤ ∫⁻ _, row2 ∂μ := lintegral_mono paid
    _ = row2 := by simp

/-- **Every strike closes the whole gate, also one in a batch.** Then the factor multiplies any bound on the chance that a dangerous system is *ever* opened, for
whatever reason. This is the form that is needed when row 2 is the bound of Theorem 7(b) or 7′ for one race. Steps `t = 0, 1, 2, …` in one order, each an
examination or a batch. `E t`: a dangerous system is opened, for whatever reason; `D t`: a dangerous system lets a bad output out, so one was opened
before (`after`); `F t`: any strike. `Q`: other harm, with chance at most `κ` given that a dangerous system is opened. -/
theorem closing_factor [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ t, G t ≤ mΩ) (E D F : ℕ → Set Ω)
    (mD : ∀ t, MeasurableSet (D t)) (mF : ∀ t, MeasurableSet (F t))
    (past : ∀ s t, s < t → MeasurableSet[G t] (E s) ∧ MeasurableSet[G t] (D s) ∧ MeasurableSet[G t] (F s))
    (djD : ∀ t, Disjoint (D t) (F t)) (after : ∀ t, D t ⊆ ⋃ s, ⋃ (_ : s < t), E s)
    {Γ' m : ℝ} (hΓ' : 0 < Γ') (hm : 0 ≤ m)
    (batch : ∀ t A, MeasurableSet[G t] A → ENNReal.ofReal m * μ (A ∩ D t) ≤ ENNReal.ofReal Γ' * μ (A ∩ F t))
    (Q : Set Ω) {κ : ℝ≥0∞} (other : μ ({ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} ∩ Q) ≤ κ * μ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s}) :
    μ ({ω | ∃ t, ω ∈ D t ∧ ∀ s < t, ω ∉ F s} ∪ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} ∩ Q)
      ≤ (ENNReal.ofReal (Γ' / (Γ' + m)) + κ) * μ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} := by
  classical
  set θ := Γ' / (Γ' + m) with hθ
  have θ0 : 0 ≤ θ := by positivity
  set O : ℕ → Set Ω := fun s => E s ∩ ⋂ r, ⋂ (_ : r < s), (E r ∪ F r)ᶜ with hO
  have memO : ∀ s ω, ω ∈ O s ↔ ω ∈ E s ∧ ∀ r < s, ω ∉ E r ∧ ω ∉ F r := by intro s ω; simp [hO]
  have mO : ∀ s t, s < t → MeasurableSet[G t] (O s) := fun s t h =>
    (past s t h).1.inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr =>
      ((past r t (hr.trans h)).1.union (past r t (hr.trans h)).2.2).compl)
  have mO' : ∀ s, MeasurableSet (O s) := fun s => hG _ _ (mO s (s + 1) (Nat.lt_succ_self s))
  have dO : Pairwise (Function.onFun Disjoint O) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hij with h | h
    exacts [(((memO _ _).1 h2).2 i h).1 ((memO _ _).1 h1).1, (((memO _ _).1 h1).2 j h).1 ((memO _ _).1 h2).1]
  have h1 : μ (⋃ s, O s) ≤ μ {ω | ∃ t, ω ∈ E t ∧ ∀ s < t, ω ∉ F s} :=
    measure_mono (Set.iUnion_subset fun s ω h => ⟨s, ((memO _ _).1 h).1, fun r hr => (((memO _ _).1 h).2 r hr).2⟩)
  have h2 : ∀ s, μ (O s ∩ {ω | ∃ t, ω ∈ D (t + (s + 1)) ∧ ∀ r < t, ω ∉ F (r + (s + 1))}) ≤ ENNReal.ofReal θ * μ (O s) := by
    intro s
    have := race (fun t => G (t + (s + 1))) (fun t => hG _) (fun t => D (t + (s + 1))) (fun t => F (t + (s + 1))) (fun t => mD _)
      (fun t => mF _) (fun r t h => ⟨(past _ _ (by omega)).2.1, (past _ _ (by omega)).2.2⟩) (fun t => djD _) hΓ'.le hm
      (by positivity) (fun t => batch _) (A₀ := O s) (fun t => mO _ _ (by omega))
    rw [← ofReal_measureReal (μ := μ) (s := O s), ← ENNReal.ofReal_mul θ0, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  have h3 : μ {ω | ∃ t, ω ∈ D t ∧ ∀ s < t, ω ∉ F s} ≤ ENNReal.ofReal θ * μ (⋃ s, O s) := by
    calc _ ≤ μ (⋃ s, O s ∩ {ω | ∃ t, ω ∈ D (t + (s + 1)) ∧ ∀ r < t, ω ∉ F (r + (s + 1))}) := by
          refine measure_mono ?_
          rintro ω ⟨t, hD, hF⟩
          have ex : ∃ s, ω ∈ E s := by
            have := after t hD; simp only [Set.mem_iUnion] at this; obtain ⟨s, _, h⟩ := this; exact ⟨s, h⟩
          have hle : Nat.find ex + 1 ≤ t := by
            have := after t hD; simp only [Set.mem_iUnion] at this; obtain ⟨s, hs, h⟩ := this
            exact lt_of_le_of_lt (Nat.find_min' ex h) hs
          refine Set.mem_iUnion.2 ⟨Nat.find ex, (memO _ _).2 ⟨Nat.find_spec ex, fun r hr => ⟨Nat.find_min ex hr, hF r (hr.trans hle)⟩⟩,
            t - (Nat.find ex + 1), ?_, fun r hr => hF _ (by omega)⟩
          rwa [Nat.sub_add_cancel hle]
      _ ≤ ∑' s, ENNReal.ofReal θ * μ (O s) := (measure_iUnion_le _).trans (tsum_le_tsum h2)
      _ = ENNReal.ofReal θ * μ (⋃ s, O s) := by rw [ENNReal.tsum_mul_left, measure_iUnion dO mO']
  rw [add_mul]
  exact (measure_union_le _ _).trans (add_le_add (h3.trans (by gcongr)) other)

/-- **How many dangerous openings to expect.** `O i`: attempt `i` of a race opens a dangerous system. If, once `k` have happened, another one ever comes with chance at
most `q` (the bound of the race from any past), then the expected number of them is at most `q/(1-q)`. So with a strike in a batch that ends only the permit,
`account_factor` gives the factor times `q/(1-q)` in place of `q`. -/
theorem repeat_openings [IsProbabilityMeasure μ] (O : ℕ → Set Ω) (mO : ∀ i, MeasurableSet (O i)) {q : ℝ≥0∞}
    (again : ∀ k, μ {ω | ∃ F : Finset ℕ, #F = k + 1 ∧ ∀ i ∈ F, ω ∈ O i} ≤ q * μ {ω | ∃ F : Finset ℕ, #F = k ∧ ∀ i ∈ F, ω ∈ O i}) :
    ∑' i, μ (O i) ≤ q / (1 - q) := by
  classical
  set N : ℕ → Set Ω := fun k => {ω | ∃ F : Finset ℕ, #F = k ∧ ∀ i ∈ F, ω ∈ O i} with hN
  have mN : ∀ k, MeasurableSet (N k) := by
    intro k
    have : N k = ⋃ F : {F : Finset ℕ // #F = k}, ⋂ i ∈ F.1, O i := by ext ω; simp [hN]
    rw [this]; exact MeasurableSet.iUnion fun F => Finset.measurableSet_biInter _ fun i _ => mO i
  have pw : ∀ k, μ (N k) ≤ q ^ k := by
    intro k
    induction k with
    | zero => simpa using prob_le_one
    | succ k ih => exact (again k).trans (by rw [pow_succ']; gcongr)
  have count : ∀ ω, ∑' i, (O i).indicator (1 : Ω → ℝ≥0∞) ω ≤ ∑' k, (N (k + 1)).indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    set F' := F.filter fun i => ω ∈ O i with hF'
    calc ∑ i ∈ F, (O i).indicator (1 : Ω → ℝ≥0∞) ω = #F' := by
          simp only [Set.indicator_apply, Pi.one_apply]; rw [← sum_filter, sum_const, nsmul_one]
      _ = ∑ k ∈ range #F', (N (k + 1)).indicator (1 : Ω → ℝ≥0∞) ω := by
          rw [sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)), sum_const, card_range, nsmul_one]
          intro k hk
          obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (s := F') (n := k + 1) (mem_range.1 hk)
          have : ω ∈ N (k + 1) := ⟨T, hc, fun i hi => (mem_filter.1 (hT hi)).2⟩
          simp [this]
      _ ≤ _ := ENNReal.sum_le_tsum _
  calc ∑' i, μ (O i) = ∑' i, ∫⁻ ω, (O i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := tsum_congr fun i => (lintegral_indicator_one (mO i)).symm
    _ = ∫⁻ ω, ∑' i, (O i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := (lintegral_tsum fun i => (measurable_one.indicator (mO i)).aemeasurable).symm
    _ ≤ ∫⁻ ω, ∑' k, (N (k + 1)).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := lintegral_mono count
    _ = ∑' k, μ (N (k + 1)) := by
        rw [lintegral_tsum fun k => (measurable_one.indicator (mN _)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_one (mN _)
    _ ≤ ∑' k, q * q ^ k := tsum_le_tsum fun k => (pw (k + 1)).trans (by rw [pow_succ'])
    _ = q / (1 - q) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]

/-- **Why `closing_factor` asks that a strike in a batch closes the gate,** when row 2 is the bound of a race. Three looks with 90 copies, gap 10: the bound is
`θ³ = 1/1000`; and `Γ'/(Γ'+m) = 1/2`. If a strike in a batch ends only the permit, a second dangerous candidate can come after it; with all chances attained (arithmetic
only) the total harm exceeds the product. Then the factor belongs to the expected number of openings (`repeat_openings`). -/
theorem permit_only_exceeds : (let q : ℝ := (10 / (10 + 90)) ^ 3; let x : ℝ := 1 / 2; q * x < q * (x + (1 - x) * (q * x))) := by norm_num

end batches

/-! ## Part 5 -/

/-! ### Section 13: a record that looks alike in two worlds, for any space of records -/

/-- **The total variation remark, for records of any kind.** `P`, `Q`: the laws of the record of a safe and of a dangerous system. `δ`: a bound on how much more often any
event has the record under `P` than under `Q` (the least such `δ` is the total variation distance). A rule opens on the record `r` with chance `φ r`. Then it opens the
dangerous system with chance at least that for the safe one less `δ`. -/
theorem two_worlds {R : Type*} [MeasurableSpace R] (P Q : Measure R) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {δ : ℝ}
    (tv : ∀ A, MeasurableSet A → P.real A - Q.real A ≤ δ) (φ : R → ℝ) (mφ : Measurable φ) (h0 : ∀ r, 0 ≤ φ r) (h1 : ∀ r, φ r ≤ 1) :
    ∫ r, φ r ∂P - δ ≤ ∫ r, φ r ∂Q := by
  have layer : ∀ (M : Measure R) [IsProbabilityMeasure M], ∫ r, φ r ∂M = ∫ t in (0 : ℝ)..1, M.real {r | t ≤ φ r} := by
    intro M _
    have i : Integrable φ M := Integrable.of_bound mφ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 r)]; exact h1 r)
    rw [i.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall h1),
      intervalIntegral.integral_of_le zero_le_one]
  have int : ∀ (M : Measure R) [IsProbabilityMeasure M], IntervalIntegrable (fun t : ℝ => M.real {r | t ≤ φ r}) volume 0 1 := by
    intro M _
    refine Antitone.intervalIntegrable fun s t hst => measureReal_mono fun r (hr : t ≤ φ r) => hst.trans hr
  rw [layer P, layer Q]
  have : ∫ t in (0 : ℝ)..1, (P.real {r | t ≤ φ r} - Q.real {r | t ≤ φ r}) ≤ ∫ _ in (0 : ℝ)..1, δ :=
    intervalIntegral.integral_mono_on zero_le_one ((int P).sub (int Q)) intervalIntegrable_const
      fun t _ => tv _ (measurableSet_le measurable_const mφ)
  rw [intervalIntegral.integral_sub (int P) (int Q)] at this
  simp at this
  linarith

/-- It cannot be improved: the rule that opens exactly on the event `A` loses exactly `P A - Q A`. -/
theorem two_worlds_sharp {R : Type*} [MeasurableSpace R] (P Q : Measure R) {A : Set R} (hA : MeasurableSet A) :
    ∫ r, A.indicator (fun _ => (1 : ℝ)) r ∂Q = ∫ r, A.indicator (fun _ => (1 : ℝ)) r ∂P - (P.real A - Q.real A) := by
  rw [integral_indicator hA, integral_indicator hA]; simp

/-! ### Smaller remarks -/

/-- **Falling prices with a capped lot and the surcharge** (Section 7). After `m` strikes the next price is `S/((m+1)(m+2))`. A lot capped at `j` with the surcharge factor
`1 + d` has the price `Γ(1+d)/(n-j)`, so `j` copies more than `Γ(1+d)(m+1)(m+2)/S` are enough, and needed. -/
theorem falling_copies_lot {Γ d S : ℝ} (hS : 0 < S) (m j n : ℕ) (hn : j < n) :
    Γ * (1 + d) / ((n : ℝ) - j) ≤ S / ((m + 1) * (m + 2)) ↔ Γ * (1 + d) * (m + 1) * (m + 2) / S + j ≤ n := by
  have h : (0 : ℝ) < n - j := sub_pos.2 (by exact_mod_cast hn)
  rw [div_le_div_iff₀ h (by positivity), ← le_sub_iff_add_le, div_le_iff₀ hS]
  constructor <;> intro h' <;> nlinarith

/-- **Rivals who open only in pairs** (Section 12). A rival gains `g` from a safe system and loses `D` from a dangerous one. It does not lose on average by letting a system
through exactly when the danger is at most `g/(g+D)`; no copies enter. -/
theorem rival {g D p : ℝ} (hg : 0 < g) (hD : 0 < D) : 0 ≤ (1 - p) * g - p * D ↔ p ≤ g / (g + D) := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Which right answer comes first?** (Section 8). Once the possible answers stand in an order, this question has exactly one right answer, if there is a right one at all. -/
theorem first_right_answer {Y : Type*} [Finite Y] {k : ℕ} (order : Y ≃ Fin k) (right : Set Y) (h : right.Nonempty) :
    ∃! a, a ∈ right ∧ ∀ b ∈ right, order a ≤ order b := by
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image right order right.toFinite h
  exact ⟨a, ⟨ha, hm⟩, fun b hb => order.injective (le_antisymm (hb.2 a ha) (hm b hb.1))⟩

/-- If 1 in 100 right answers is harmful, 100 answers include a harmful one with chance 63%. -/
theorem harmful_63 : (0.63 : ℝ) < 1 - (1 - 1 / 100) ^ 100 ∧ (1 : ℝ) - (1 - 1 / 100) ^ 100 < 0.64 := by norm_num

end Gate.Leftover
