/-
veil: release 57, the harmful units present are a Poisson count, and removal bounds a unit's harm on any probability
space (Propositions 10.18, 10.21(b), 10.22(d), and 10.24(b) and (e)). PROOFS, 23 December 2026.
The statements are those of statements/PresentCount_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.CaptureHorizon
import Veil.BlindRace
import Veil.RegimeIIB

/-!
# Veil.PresentCount: how many harmful units hold seats at once, and what removal makes of their number

A function is captured once `m` harmful units hold seats at once. Units enter as they come, and each unit's seats end
by lot in each round. The number present before each round is then a Poisson count, so the chance that a capture ever
comes is at most a sum over the rounds. For units that attempt and can be found out, the chance that any of them ever
harms is a small number for each unit that ever enters, times the expected number of such units.

Letters: `F t` is what is known before round `t` (rounds are counted from 0). `U t` is the set of harmful units
present before round `t`, `K t` those of them that keep their seats in round `t`, `B t` the number of harmful units
that enter in round `t`, `b t` its mean, `τ` the chance that a unit's seats end in a round, `m` the captured level
(the paper's `m*`), and `present τ b t` the mean `μ_t` (`μ_0 = 0`, `μ_{t+1} = (1 − τ) μ_t + b_t`). `poissonTail r k`
is the chance that a Poisson count of mean `r` is at least `k`. After round `t` the units present are `U (t + 1)`.

1. `TermsEnd` states the premise of Proposition 10.21(b) unit by unit: no harmful unit at the start; given the past,
   each unit present keeps its seats with chance `1 − τ`, independently; the entries are Poisson and independent of
   the past and of who keeps seats. `count_poisson`: the number present before round `t` is then Poisson with mean
   `μ_t`, by induction on the rounds (thinning, then superposition).
2. Proposition 10.21(b): `capture_within_le` and `capture_ever_le` (the chance of a capture, by round `T` and ever, at
   most the sum over the rounds, with the two inequalities that follow it), `no_capture_le` (the bound below),
   `capture_after_tendsto` (a capture after round `a` has a chance that tends to zero when `∑ b_t ^ m` is finite), and
   `capture_after_every_round` (it is certain, after every round, when that sum is infinite and the `b_t` are
   bounded).
3. `lots_terms_end`: independent Poisson entries and independent lots, one for each unit in each round, give a process
   that meets `TermsEnd`, and `terms_end_exists`: there is one for every `τ ≤ 1` and every sequence of means.
4. Proposition 10.24: `terms_charge_ever` (b) and `terms_charge_over_horizon` (e) for terms that end;
   `batches_add_ever` and `batches_add` for batches that come on top of the other entries.
5. Proposition 10.18, the clause on removal: `one_unit_le` for one unit, `given_entry` for its chance given the
   history at its entry, `removal_clause` for all units, with `units_entered` for the count; Proposition 10.22(d):
   `lines_multiply_dose`.

The premise of a round is asked given all that `F t` holds, so it may hold in one state of the world and with one
conduct of the units as in another. Nothing is assumed of the units' conduct in part 2. In part 5 the premise is asked
only while the unit is present, is not yet removed, and has not yet harmed.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.PresentCount

open CaptureHorizon

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The count of units present is Poisson -/

/-- (definition) **Terms that end by lot (Proposition 10.21(b)).** There is no harmful unit at the start (`start`).
What is known before round `t` includes the units present, and after it who kept their seats and how many entered
(`known`, `kept_known`, `entries_known`). Given the past, each unit present keeps its seats with chance `1 − τ`,
independently of the others: the set that keeps them is `A` with chance `(1 − τ) ^ #A · τ ^ (#U − #A)` (`kept_sub`,
`kept_law`). The number that enter is Poisson with mean `b t` and independent of the past and of who keeps seats
(`entries_law`, `entries_indep`). After the round those who kept their seats and those who entered are present
(`next`). -/
structure TermsEnd (μ : Measure Ω) (F : Filtration ℕ mΩ) (τ : ℝ≥0) (b : ℕ → ℝ≥0) (U K : ℕ → Ω → Finset ℕ)
    (B : ℕ → Ω → ℕ) : Prop where
  start : ∀ᵐ ω ∂μ, U 0 ω = ∅
  known : ∀ t A, MeasurableSet[F t] {ω | U t ω = A}
  kept_known : ∀ t A, MeasurableSet[F (t + 1)] {ω | K t ω = A}
  kept_sub : ∀ t, ∀ᵐ ω ∂μ, K t ω ⊆ U t ω
  kept_law : ∀ t A, ∀ᵐ ω ∂μ, A ⊆ U t ω → (μ⟦{ω | K t ω = A}|F t⟧) ω = (1 - τ) ^ #A * τ ^ (#(U t ω) - #A)
  entries_known : ∀ t, Measurable[F (t + 1)] (B t)
  entries_law : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ
  entries_indep : ∀ t, Indep (F t ⊔ MeasurableSpace.comap (K t) ⊤) (MeasurableSpace.comap (B t) ⊤) μ
  next : ∀ t, ∀ᵐ ω ∂μ, #(U (t + 1) ω) = #(K t ω) + B t ω

omit mΩ in
/-- (helper) The size of a random set is measurable when each value of the set is. -/
theorem measurable_card {m : MeasurableSpace Ω} (V : Ω → Finset ℕ) (hV : ∀ A, MeasurableSet[m] {ω | V ω = A}) :
    Measurable[m] fun ω => #(V ω) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun ω => #(V ω)) ⁻¹' {k} = ⋃ A ∈ {A : Finset ℕ | #A = k}, {ω | V ω = A} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun A _ => hV A

/-- (helper) The chance that `V` is present and `A ⊆ V` keeps its seats. -/
theorem kept_joint [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t : ℕ) (A V : Finset ℕ) (hAV : A ⊆ V) :
    μ.real ({ω | K t ω = A} ∩ {ω | U t ω = V}) = (1 - τ) ^ #A * τ ^ (#V - #A) * μ.real {ω | U t ω = V} := by
  have hK : MeasurableSet {ω | K t ω = A} := F.le _ _ (h.kept_known t A)
  have hV : MeasurableSet {ω | U t ω = V} := F.le _ _ (h.known t V)
  rw [← ThreeLinesII.setIntegral_condChance μ (F.le t) hK (h.known t V)]
  have h1 : ∫ ω in {ω | U t ω = V}, (μ⟦{ω | K t ω = A}|F t⟧) ω ∂μ =
      ∫ _ω in {ω | U t ω = V}, ((1 - τ) ^ #A * τ ^ (#V - #A) : ℝ) ∂μ := by
    refine setIntegral_congr_ae hV ?_
    filter_upwards [h.kept_law t A] with ω h2 (h3 : U t ω = V)
    rw [h2 (h3 ▸ hAV), h3]
  rw [h1, setIntegral_const, smul_eq_mul, mul_comm]

/-- (helper) The binomial chance that `k` of `n` units keep their seats. -/
noncomputable def keepChance (τ : ℝ≥0) (k n : ℕ) : ℝ := (n.choose k : ℝ) * ((1 - τ) ^ k * τ ^ (n - k))

/-- (helper) The binomial chance is not negative. -/
theorem keepChance_nonneg (τ : ℝ≥0) (hτ : τ ≤ 1) (k n : ℕ) : 0 ≤ keepChance τ k n := by
  have : (0 : ℝ) ≤ 1 - τ := sub_nonneg.2 (by exact_mod_cast hτ)
  unfold keepChance; positivity

/-- (helper) The number that keep their seats is binomial given the set present. -/
theorem kept_card_joint [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t k : ℕ) (V : Finset ℕ) :
    μ ({ω | #(K t ω) = k} ∩ {ω | U t ω = V}) = ENNReal.ofReal (keepChance τ k #V) * μ {ω | U t ω = V} := by
  classical
  have hK : ∀ A, MeasurableSet {ω | K t ω = A} := fun A => F.le _ _ (h.kept_known t A)
  have hV : MeasurableSet {ω | U t ω = V} := F.le _ _ (h.known t V)
  have h1 : ({ω | #(K t ω) = k} ∩ {ω | U t ω = V} : Set Ω) =ᵐ[μ]
      ⋃ A ∈ V.powersetCard k, {ω | K t ω = A} ∩ {ω | U t ω = V} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [h.kept_sub t] with ω h2
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, exists_prop]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨K t ω, ⟨h4 ▸ h2, h3⟩, rfl, h4⟩
    · rintro ⟨A, ⟨_, h4⟩, h5, h6⟩; exact ⟨h5 ▸ h4, h6⟩
  have h2 : ∀ A ∈ V.powersetCard k, μ ({ω | K t ω = A} ∩ {ω | U t ω = V}) =
      ENNReal.ofReal ((1 - τ) ^ k * τ ^ (#V - k)) * μ {ω | U t ω = V} := by
    intro A hA
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hA
    have h5 := kept_joint h t A V h3
    rw [h4] at h5
    have : (0 : ℝ) ≤ 1 - τ := sub_nonneg.2 (by exact_mod_cast hτ)
    rw [← ofReal_measureReal, h5, ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
  rw [measure_congr h1, measure_biUnion_finset ?_ fun A _ => (hK A).inter hV, sum_congr rfl h2, sum_const,
    card_powersetCard, nsmul_eq_mul, ← mul_assoc, keepChance, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  intro A _ A' _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨h3, _⟩ ⟨h4, _⟩
  exact hne (h3.symm.trans h4)

/-- (helper) `k` units keep their seats: the average of the binomial chance over the number present. -/
theorem kept_card [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t k : ℕ) :
    μ {ω | #(K t ω) = k} = ∫⁻ ω, ENNReal.ofReal (keepChance τ k #(U t ω)) ∂μ := by
  have hV : ∀ V, MeasurableSet {ω | U t ω = V} := fun V => F.le _ _ (h.known t V)
  have hdisj : Pairwise (Function.onFun Disjoint fun V : Finset ℕ => {ω | U t ω = V}) := by
    intro V V' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun ω h3 h4 => hne (h3.symm.trans h4)
  have huniv : (⋃ V : Finset ℕ, {ω | U t ω = V}) = Set.univ := by ext ω; simp
  have hKm : MeasurableSet {ω | #(K t ω) = k} :=
    measurable_card (K t) (fun A => F.le _ _ (h.kept_known t A)) (measurableSet_singleton k)
  calc μ {ω | #(K t ω) = k} = ∑' V : Finset ℕ, μ ({ω | #(K t ω) = k} ∩ {ω | U t ω = V}) := by
        rw [← measure_iUnion (fun V V' hne => (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right)
          fun V => hKm.inter (hV V), ← Set.inter_iUnion, huniv, Set.inter_univ]
    _ = ∑' V : Finset ℕ, ∫⁻ ω in {ω | U t ω = V}, ENNReal.ofReal (keepChance τ k #(U t ω)) ∂μ := by
        refine tsum_congr fun V => ?_
        rw [kept_card_joint hτ h t k V, setLIntegral_congr_fun (hV V) (g := fun _ => ENNReal.ofReal (keepChance τ k #V))
          (fun ω (h3 : U t ω = V) => by simp only [h3]), setLIntegral_const]
    _ = _ := by rw [← lintegral_iUnion hV hdisj, huniv, setLIntegral_univ]

/-- (helper) Thinning, with chances in `[0, ∞]`. -/
theorem thinned (τ ν : ℝ≥0) (hτ : τ ≤ 1) (k : ℕ) :
    ∫⁻ n, ENNReal.ofReal (keepChance τ k n) ∂poissonMeasure ν = poissonMeasure ((1 - τ) * ν) {k} := by
  have hτ' : ((1 - τ : ℝ≥0) : ℝ) = 1 - τ := by rw [NNReal.coe_sub hτ, NNReal.coe_one]
  have hterm : ∀ n, ENNReal.ofReal (keepChance τ k n) * poissonMeasure ν {n} =
      ENNReal.ofReal (keepChance τ k n * ThreeLinesII.poi ν n) := by
    intro n
    rw [ENNReal.ofReal_mul (keepChance_nonneg τ hτ k n), poissonMeasure_singleton]; rfl
  have h0 : ∀ n, 0 ≤ keepChance τ k n * ThreeLinesII.poi ν n := fun n =>
    mul_nonneg (keepChance_nonneg τ hτ k n) (RegimeIIB.poi_nonneg _ ν.2 _)
  have h1 := ThreeLinesII.poi_thinning ν (1 - τ) k
  rw [sub_sub_cancel] at h1
  have h2 : HasSum (fun n => keepChance τ k n * ThreeLinesII.poi ν n) (ThreeLinesII.poi ((1 - τ) * ν) k) := by
    rw [← hasSum_nat_add_iff' k]
    have h3 : ∑ i ∈ range k, keepChance τ k i * ThreeLinesII.poi ν i = 0 := sum_eq_zero fun i hi => by
      rw [keepChance, Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
    rw [h3, sub_zero]
    refine h1.congr_fun fun j => ?_
    rw [keepChance, add_comm j k, Nat.add_sub_cancel_left]; ring
  rw [lintegral_countable']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h2.summable, h2.tsum_eq, poissonMeasure_singleton]
  simp only [ThreeLinesII.poi, NNReal.coe_mul, hτ']

/-- **The number of harmful units present is Poisson (Proposition 10.21(b)).** Under `TermsEnd` with `τ ≤ 1`, the
number of harmful units present before round `t` is Poisson with mean `μ_t`, the number that keep their seats in round
`t` is Poisson with mean `(1 − τ) μ_t` (thinning), and that number is independent of the round's entries, so that
their sum is Poisson with mean `μ_{t+1}` (superposition). By induction on the rounds. -/
theorem count_poisson [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t : ℕ) :
    HasLaw (fun ω => #(U t ω)) (poissonMeasure (CaptureHorizon.present τ b t)) μ ∧
      HasLaw (fun ω => #(K t ω)) (poissonMeasure ((1 - τ) * CaptureHorizon.present τ b t)) μ ∧
      IndepFun (fun ω => #(K t ω)) (B t) μ := by
  have hKm : ∀ t, Measurable fun ω => #(K t ω) := fun t => measurable_card _ fun A => F.le _ _ (h.kept_known t A)
  have hind : ∀ t, IndepFun (fun ω => #(K t ω)) (B t) μ := by
    intro t
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left ?_ (?_ : _ ≤ F t ⊔ MeasurableSpace.comap (K t) ⊤))
    · exact h.entries_indep t
    · refine le_sup_of_le_right ?_
      rintro _ ⟨s, _, rfl⟩
      exact ⟨{A | #A ∈ s}, trivial, rfl⟩
  have hkept : ∀ t, HasLaw (fun ω => #(U t ω)) (poissonMeasure (CaptureHorizon.present τ b t)) μ →
      HasLaw (fun ω => #(K t ω)) (poissonMeasure ((1 - τ) * CaptureHorizon.present τ b t)) μ := by
    intro t ht
    refine ⟨(hKm t).aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
    rw [Measure.map_apply (hKm t) (measurableSet_singleton k), ← thinned τ _ hτ k, ← ht.map_eq,
      lintegral_map' (measurable_from_top.aemeasurable) ht.aemeasurable]
    exact kept_card hτ h t k
  suffices h1 : HasLaw (fun ω => #(U t ω)) (poissonMeasure (CaptureHorizon.present τ b t)) μ from
    ⟨h1, hkept t h1, hind t⟩
  induction t with
  | zero =>
    have h2 : poissonMeasure (CaptureHorizon.present τ b 0) = Measure.dirac 0 := by
      refine Measure.ext_of_singleton fun k => ?_
      rw [poissonMeasure_singleton]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [CaptureHorizon.present]
      · simp [CaptureHorizon.present, hk.ne']
    rw [h2]
    refine hasLaw_dirac_of_ae_eq ?_
    filter_upwards [h.start] with ω h3
    simp [h3]
  | succ t ih =>
    have h2 := (hind t).hasLaw_add_poissonMeasure (hkept t ih) (h.entries_law t)
    exact h2.congr (h.next t)



/-! ### 2. The chance of a capture (Proposition 10.21(b)) -/

/-- (helper) The mean number present, as a real number. -/
theorem present_coe (τ : ℝ≥0) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) (t : ℕ) :
    (present τ b t : ℝ) = ThreeLines.meanPresent τ (fun s => b s) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [present, ThreeLines.meanPresent, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hτ,
      NNReal.coe_one, ih]

/-- (helper) A round's own term in the first inequality of Proposition 10.21(b): a round in which a unit enters and
`m` units or more then hold seats has chance at most `b_t Pr(Poisson(μ_{t+1}) ≥ m − 1)`. -/
theorem round_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m t : ℕ) :
    μ.real {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω} ≤ b t * poissonTail (present τ b (t + 1)) (m - 1) := by
  obtain ⟨-, hK, hind⟩ := count_poisson hτ h t
  have hKm : Measurable fun ω => #(K t ω) := measurable_card _ fun A => F.le _ _ (h.kept_known t A)
  have hBm : Measurable (B t) := (h.entries_known t).mono (F.le _) le_rfl
  set x : ℝ≥0 := (1 - τ) * present τ b t with hx
  have h1 : {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω} =
      ⋃ j : ℕ, (fun ω => #(K t ω)) ⁻¹' Set.Ici (m - (j + 1)) ∩ (B t) ⁻¹' {j + 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨B t ω - 1, by omega, by omega⟩
    · rintro ⟨j, h2, h3⟩; omega
  have h2 : ∀ j : ℕ, μ ((fun ω => #(K t ω)) ⁻¹' Set.Ici (m - (j + 1)) ∩ (B t) ⁻¹' {j + 1}) =
      ENNReal.ofReal (ThreeLinesII.poi (b t) (j + 1) * poissonTail x (m - (j + 1))) := by
    intro j
    rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ici (measurableSet_singleton _),
      ← Measure.map_apply hKm measurableSet_Ici, ← Measure.map_apply hBm (measurableSet_singleton _), hK.map_eq,
      (h.entries_law t).map_eq, mul_comm, ENNReal.ofReal_mul (RegimeIIB.poi_nonneg _ (NNReal.coe_nonneg _) _),
      poissonTail, ofReal_measureReal, poissonMeasure_singleton]
    rfl
  have hnn : ∀ j, 0 ≤ ThreeLinesII.poi (b t) (j + 1) * poissonTail x (m - (j + 1)) := fun j =>
    mul_nonneg (RegimeIIB.poi_nonneg _ (b t).2 _) (poissonTail_mem _ _).1
  have hsum : Summable fun j => ThreeLinesII.poi (b t) (j + 1) * poissonTail x (m - (j + 1)) := by
    refine Summable.of_nonneg_of_le hnn (fun j => ?_)
      ((summable_nat_add_iff 1).2 (ThreeLinesII.poi_hasSum (b t : ℝ)).summable)
    exact mul_le_of_le_one_right (RegimeIIB.poi_nonneg _ (b t).2 _) (poissonTail_mem _ _).2
  have h3 : μ.real {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω} =
      ∑' j, ThreeLinesII.poi (b t) (j + 1) * poissonTail x (m - (j + 1)) := by
    rw [measureReal_def, h1, measure_iUnion ?_ fun j => (hKm measurableSet_Ici).inter (hBm (measurableSet_singleton _)),
      tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h4⟩ ⟨_, h5⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h4 h5
    omega
  rw [h3]
  have h4 := RegimeIIB.capture_round_le x (b t) x.2 (b t).2 m
  have h5 : ∀ (r : ℝ≥0) k, poissonTail r k = ∑' i, ThreeLinesII.poi r (k + i) := fun r k => poissonTail_eq_tsum r k
  simp only [h5]
  refine h4.trans (le_of_eq ?_)
  rw [show (x : ℝ) + b t = (present τ b (t + 1) : ℝ≥0) by rw [hx]; push_cast [present]; rfl]

/-- (helper) If `m` units are present after round `t`, then `m` were present before round `a ≤ t`, or a unit entered
in some round from `a` to `t` after which `m` were present. -/
theorem capture_needs_entry {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ a t, a ≤ t → m ≤ #(U (t + 1) ω) →
      m ≤ #(U a ω) ∨ ∃ s, a ≤ s ∧ s ≤ t ∧ 1 ≤ B s ω ∧ m ≤ #(K s ω) + B s ω := by
  filter_upwards [ae_all_iff.2 h.kept_sub, ae_all_iff.2 h.next] with ω h2 h3 a t hat ht
  induction t, hat using Nat.le_induction with
  | base =>
    rcases Nat.eq_zero_or_pos (B a ω) with h4 | h4
    · left; rw [h3 a, h4, add_zero] at ht; exact ht.trans (card_le_card (h2 a))
    · exact Or.inr ⟨a, le_rfl, le_rfl, h4, h3 a ▸ ht⟩
  | succ t hat ih =>
    rcases Nat.eq_zero_or_pos (B (t + 1) ω) with h4 | h4
    · rw [h3 (t + 1), h4, add_zero] at ht
      rcases ih (ht.trans (card_le_card (h2 _))) with h5 | ⟨s, h5, h6, h7⟩
      · exact Or.inl h5
      · exact Or.inr ⟨s, h5, h6.trans (Nat.le_succ t), h7⟩
    · exact Or.inr ⟨t + 1, hat.trans (Nat.le_succ t), le_rfl, h4, h3 (t + 1) ▸ ht⟩

/-- (helper) From no harmful unit at the start, a capture has a round in which a unit entered and `m` were then
present. -/
theorem capture_from_none {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t, m ≤ #(U (t + 1) ω) → ∃ s ≤ t, 1 ≤ B s ω ∧ m ≤ #(K s ω) + B s ω := by
  filter_upwards [h.start, capture_needs_entry h m] with ω h1 h2 t ht
  rcases h2 0 t (Nat.zero_le t) ht with h3 | ⟨s, _, h3⟩
  · rw [h1] at h3; simp at h3; omega
  · exact ⟨s, h3⟩

/-- (helper) A Poisson tail is at most its power bound, `Pr(Poisson(r) ≥ k) ≤ r ^ k / k!`. -/
theorem poissonTail_le (r : ℝ≥0) (k : ℕ) : poissonTail r k ≤ (r : ℝ) ^ k / k.factorial := by
  rw [poissonTail_eq_tsum]
  exact ThreeLinesII.poi_tail_le r r.2 k

/-- (helper) The second and the third inequality of Proposition 10.21(b), over the first `T` rounds. -/
theorem terms_bounds {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) (m : ℕ) (hm : 1 ≤ m) (T : ℕ) :
    termsCharge τ b m T ≤ ∑ t ∈ range T, (b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial ∧
      ∑ t ∈ range T, (b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial ≤
        (∑ t ∈ range T, (b t : ℝ) ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := by
  constructor
  · refine sum_le_sum fun t _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (poissonTail_le _ _) (b t).2
  · have h1 := ThreeLines.threshold_closed_form τ (by exact_mod_cast hτ0) (by exact_mod_cast hτ) (fun s => (b s : ℝ))
      (fun s => (b s).2) m T hm
    rw [← sum_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div, ← div_mul_eq_mul_div,
      mul_comm ((m - 1).factorial : ℝ), ← div_div, div_mul_cancel₀ _ (by positivity)]
    simpa only [present_coe τ hτ b] using h1

/-- **The first inequality of Proposition 10.21(b), over a horizon (Proposition 10.24(e)).** Under `TermsEnd` with
`τ ≤ 1` and `m ≥ 1`, the chance that `m` harmful units hold seats at once after one of the first `T` rounds is at most
`termsCharge τ b m T = ∑_{t<T} b_t Pr(Poisson(μ_{t+1}) ≥ m − 1)`. -/
theorem capture_within_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1)
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m) (T : ℕ) :
    μ.real {ω | ∃ t < T, m ≤ #(U (t + 1) ω)} ≤ termsCharge τ b m T := by
  have h1 : μ.real {ω | ∃ t < T, m ≤ #(U (t + 1) ω)} ≤
      μ.real {ω | ∃ t < T, ω ∈ {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω}} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [capture_from_none h m hm] with ω h2
    rintro ⟨t, ht, h3⟩
    obtain ⟨s, hs, h4⟩ := h2 t h3
    exact ⟨s, hs.trans_lt ht, h4⟩
  exact h1.trans (within_le_sum _ _ (fun t => round_le hτ h m t) T)

/-- **Proposition 10.21(b), the chance of a capture ever.** Under `TermsEnd` with `0 < τ ≤ 1` and `m ≥ 1`, `Pr(capture
ever) ≤ ∑_t b_t Pr(Poisson(μ_{t+1}) ≥ m − 1) ≤ ∑_t b_t μ_{t+1} ^ (m − 1) / (m − 1)! ≤ ∑_t b_t ^ m / ((m − 1)! τ ^ (m −
1))`. The sums are over all rounds and may be infinite. -/
theorem capture_ever_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1)
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m) :
    μ {ω | ∃ t, m ≤ #(U (t + 1) ω)} ≤ ∑' t, ENNReal.ofReal (b t * poissonTail (present τ b (t + 1)) (m - 1)) ∧
      ∑' t, ENNReal.ofReal (b t * poissonTail (present τ b (t + 1)) (m - 1)) ≤
        ∑' t, ENNReal.ofReal ((b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial) ∧
      ∑' t, ENNReal.ofReal ((b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial) ≤
        (∑' t, (b t : ℝ≥0∞) ^ m) / ENNReal.ofReal ((m - 1).factorial * τ ^ (m - 1)) := by
  refine ⟨?_, tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · have h1 : μ {ω | ∃ t, m ≤ #(U (t + 1) ω)} ≤ μ (⋃ t, {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω}) := by
      refine measure_mono_ae ?_
      filter_upwards [capture_from_none h m hm] with ω h2
      rintro ⟨t, h3⟩
      obtain ⟨s, _, h4⟩ := h2 t h3
      exact Set.mem_iUnion.2 ⟨s, h4⟩
    refine h1.trans ((measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_))
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (round_le hτ h m t)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (poissonTail_le _ _) (b t).2
  · refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]
    refine (ENNReal.ofReal_le_ofReal (terms_bounds hτ0 hτ b m hm T).2).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_div_right ?_ _
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]
    refine (le_of_eq (sum_congr rfl fun t _ => ?_)).trans (sum_le_tsum (range T))
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]


/-- (helper) When the means of the entries tend to zero, so does the mean number present. -/
theorem present_tendsto {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0)
    (hb : Tendsto (fun t => (b t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t => (present τ b t : ℝ)) atTop (𝓝 0) := by
  have hτ0' : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hτ' : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb (ε / 2 * τ) (by positivity)
  have h1 : ∀ k, (present τ b (N + k) : ℝ) ≤ (1 - τ) ^ k * present τ b N + ε / 2 := by
    intro k
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      have h2 := hN (N + k) (Nat.le_add_right _ _)
      rw [Real.dist_eq, sub_zero, NNReal.abs_eq] at h2
      rw [← add_assoc]
      simp only [present, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hτ, NNReal.coe_one]
      have h3 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hτ')
      calc (1 - τ : ℝ) * present τ b (N + k) + b (N + k)
          ≤ (1 - τ) * ((1 - τ) ^ k * present τ b N + ε / 2) + ε / 2 * τ := add_le_add h3 h2.le
        _ = _ := by ring
  have h4 : Tendsto (fun k => (1 - τ : ℝ) ^ k * present τ b N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hτ') (sub_lt_self 1 hτ0')).mul_const
      (present τ b N : ℝ)
    rwa [zero_mul] at this
  obtain ⟨M, hM⟩ := (h4.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N + M, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M) ht)
  rw [Real.dist_eq, sub_zero, NNReal.abs_eq]
  linarith [h1 k, hM k (by omega)]

/-- (helper) A round's own entries, `m` or more of them, whatever the past. -/
theorem entries_given_past [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m t : ℕ) (S : Set Ω)
    (hS : MeasurableSet[F t] S) :
    μ.real ({ω | m ≤ B t ω} ∩ S) = poissonTail (b t) m * μ.real S := by
  have hBm : Measurable (B t) := (h.entries_known t).mono (F.le _) le_rfl
  have h1 := (Indep_iff _ _ _).1 (h.entries_indep t) S {ω | m ≤ B t ω} (le_sup_left (a := F t) _ hS)
    ⟨Set.Ici m, trivial, rfl⟩
  rw [Set.inter_comm, measureReal_def, h1, ENNReal.toReal_mul, mul_comm]
  congr 1
  rw [poissonTail, measureReal_def, ← (h.entries_law t).map_eq, Measure.map_apply hBm measurableSet_Ici]; rfl

/-- (helper) Entries of `m` or more units capture at once. -/
theorem enough_entries {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, m ≤ B t ω → m ≤ #(U (t + 1) ω) := by
  filter_upwards [ae_all_iff.2 h.next] with ω h1 t ht
  rw [h1 t]; omega

/-- **Proposition 10.21(b), the bound below.** Under `TermsEnd`, the chance that no capture comes in the first `T`
rounds is at most `∏_{t<T} (1 − Pr(Poisson(b_t) ≥ m))`: `m` entries in one round capture by themselves. -/
theorem no_capture_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m T : ℕ) :
    μ.real {ω | ∀ t < T, #(U (t + 1) ω) < m} ≤ ∏ t ∈ range T, (1 - poissonTail (b t) m) := by
  have hG : ∀ t, MeasurableSet[F (t + 1)] {ω | m ≤ B t ω} := fun t => h.entries_known t measurableSet_Ici
  have h1 := ThreeLinesII.survival_from μ (fun t => {ω | m ≤ B t ω}) (fun t => F.le _ _ (hG t)) 0
    (fun t => poissonTail (b t) m) (fun t => (poissonTail_mem _ _).2)
    (fun t _ => (entries_given_past h m t _ (ThreeLinesII.measurableSet_freeFrom F _ hG 0 t)).ge) T
  rw [Nat.Ico_zero_eq_range] at h1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  filter_upwards [enough_entries h m] with ω h2 h3 t _ ht h4
  exact absurd (h2 t h4) (not_le.2 (h3 t ht))

/-- **Proposition 10.21(b), where capture is certain.** Under `TermsEnd` with bounded means `b_t` and `∑ b_t ^ m = ∞`,
almost surely there is, after every round, a later round in which `m` harmful units or more enter, and so hold seats
at once. A constant `b > 0` is a case. -/
theorem capture_after_every_round [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (bbar : ℝ≥0)
    (hb : ∀ t, b t ≤ bbar) (hdiv : ¬ Summable fun t => (b t : ℝ) ^ m) :
    ∀ᵐ ω ∂μ, ∀ a, ∃ t, a ≤ t ∧ m ≤ B t ω ∧ m ≤ #(U (t + 1) ω) := by
  have hG : ∀ t, MeasurableSet[F (t + 1)] {ω | m ≤ B t ω} := fun t => h.entries_known t measurableSet_Ici
  obtain ⟨h1, h2⟩ := ThreeLines.pow_floor_not_summable (fun t => (b t : ℝ)) bbar (fun t => (b t).2)
    (fun t => by exact_mod_cast hb t) m hdiv
  have h3 : ¬ Summable fun t => poissonTail (b t) m := by
    refine fun hs => h2 (Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hs)
    refine (h1 t 0).trans ?_
    rw [poissonTail_eq_tsum]
    have h4 : Summable fun i => Real.exp (-(b t : ℝ)) * (b t : ℝ) ^ (m + i) / ((m + i).factorial : ℝ) := by
      have := (summable_nat_add_iff m).2 (ThreeLinesII.poi_hasSum (b t : ℝ)).summable
      simpa only [add_comm m, ThreeLinesII.poi] using this
    exact h4.sum_le_tsum (range 1) fun i _ => by positivity
  have h5 : ∀ a, ∀ᵐ ω ∂μ, ∃ t, a ≤ t ∧ m ≤ B t ω := by
    intro a
    have h6 := ThreeLinesII.certain_from μ (fun t => {ω | m ≤ B t ω}) (fun t => F.le _ _ (hG t)) a
      (fun t => poissonTail (b t) m) (fun t => (poissonTail_mem _ _).1) (fun t => (poissonTail_mem _ _).2) h3
      (fun t _ => (entries_given_past h m t _ (ThreeLinesII.measurableSet_freeFrom F _ hG a t)).ge)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6] with ω h7
    simpa only [Set.mem_ofPred_eq, not_forall, exists_prop, not_not] using h7
  filter_upwards [ae_all_iff.2 h5, enough_entries h m] with ω h6 h7 a
  obtain ⟨t, h8, h9⟩ := h6 a
  exact ⟨t, h8, h9, h7 t h9⟩

/-- **Proposition 10.21(b), where captures end.** Under `TermsEnd` with `0 < τ ≤ 1`, `m ≥ 1`, and `∑ b_t ^ m` finite,
the chance that `m` harmful units or more are present before round `a` or before any later one tends to zero as `a`
grows. -/
theorem capture_after_tendsto [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1)
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m)
    (hs : Summable fun t => (b t : ℝ) ^ m) :
    Tendsto (fun a => μ {ω | ∃ t, a ≤ t ∧ m ≤ #(U t ω)}) atTop (𝓝 0) := by
  set c : ℕ → ℝ≥0∞ := fun t => ENNReal.ofReal (b t * poissonTail (present τ b (t + 1)) (m - 1)) with hc
  have hUm : ∀ t, Measurable fun ω => #(U t ω) := fun t => measurable_card _ fun A => F.le _ _ (h.known t A)
  have hbound : ∀ a, μ {ω | ∃ t, a ≤ t ∧ m ≤ #(U t ω)} ≤
      ENNReal.ofReal ((present τ b a : ℝ) ^ m / m.factorial) + ∑' t, c (t + a) := by
    intro a
    have h1 : μ {ω | ∃ t, a ≤ t ∧ m ≤ #(U t ω)} ≤
        μ ({ω | m ≤ #(U a ω)} ∪ ⋃ t, {ω | 1 ≤ B (t + a) ω ∧ m ≤ #(K (t + a) ω) + B (t + a) ω}) := by
      refine measure_mono_ae ?_
      filter_upwards [capture_needs_entry h m] with ω h2
      rintro ⟨t, hat, h3⟩
      rcases hat.eq_or_lt with rfl | h4
      · exact Or.inl h3
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rcases h2 a t' (by omega) h3 with h5 | ⟨s, h5, _, h6⟩
        · exact Or.inl h5
        · refine Or.inr (Set.mem_iUnion.2 ⟨s - a, ?_⟩)
          rwa [Nat.sub_add_cancel h5]
    refine h1.trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · have h2 := (count_poisson hτ h a).1
      have h3 : μ {ω | m ≤ #(U a ω)} = ENNReal.ofReal (poissonTail (present τ b a) m) := by
        rw [poissonTail, ofReal_measureReal, ← h2.map_eq, Measure.map_apply (hUm a) measurableSet_Ici]; rfl
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (poissonTail_le _ _)
    · refine (measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (round_le hτ h m (t + a))
  have hfin : ∑' t, c t ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((capture_ever_le hτ0 hτ h m hm).2.1.trans (capture_ever_le hτ0 hτ h m hm).2.2)
    refine ENNReal.div_ne_top ?_ (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h1 : ∀ t, (b t : ℝ≥0∞) ^ m = ENNReal.ofReal ((b t : ℝ) ^ m) := fun t => by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    simp_rw [h1]
    exact hs.tsum_ofReal_ne_top
  have hbz : Tendsto (fun t => (b t : ℝ)) atTop (𝓝 0) := by
    have h1 := hs.tendsto_atTop_zero
    have h2 := h1.rpow_const (p := (m : ℝ)⁻¹) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h2
    refine h2.congr fun t => ?_
    exact Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) (by omega)
  have h1 : Tendsto (fun a => ENNReal.ofReal ((present τ b a : ℝ) ^ m / m.factorial)) atTop (𝓝 0) := by
    have h2 := ((present_tendsto hτ0 hτ b hbz).pow m).div_const (m.factorial : ℝ)
    rw [zero_pow (by omega), zero_div] at h2
    simpa using ENNReal.tendsto_ofReal h2
  have h2 := h1.add (ENNReal.tendsto_sum_nat_add c hfin)
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hbound

/-! ### 3. The process exists: units that draw lots -/

/-- (definition) The number of harmful units that entered before round `t`. Units are numbered in the order of entry.
-/
def enteredBefore (B : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ := ∑ s ∈ range t, B s ω

/-- (definition) The units present before round `t`: those present a round earlier whose lot `L t j` keeps them, and
the round's entrants, who take the next numbers. -/
def seated (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) : ℕ → Ω → Finset ℕ
  | 0, _ => ∅
  | t + 1, ω => (seated B L t ω).filter (fun j => L t j ω = true) ∪
      Ico (enteredBefore B t ω) (enteredBefore B (t + 1) ω)

/-- (definition) The units present before round `t` whose lots of round `t` keep them. -/
def keepers (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : Finset ℕ :=
  (seated B L t ω).filter fun j => L t j ω = true

/-- (definition) What each draw shows: the entries of round `t` (`inl t`), and unit `j`'s lot in round `t`
(`inr (t, j)`). -/
@[instance_reducible] def drawAlg (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) : ℕ ⊕ ℕ × ℕ → MeasurableSpace Ω :=
  Sum.elim (fun t => MeasurableSpace.comap (B t) ⊤) fun p => MeasurableSpace.comap (L p.1 p.2) ⊤

/-- (definition) The round in which a draw is made. -/
def drawRound : ℕ ⊕ ℕ × ℕ → ℕ := Sum.elim id Prod.fst

/-- (helper) Each draw is measurable. -/
theorem drawAlg_le (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (i : ℕ ⊕ ℕ × ℕ) : drawAlg B L i ≤ mΩ := by
  rcases i with t | ⟨t, j⟩
  · exact (hB t).comap_le
  · exact (hL t j).comap_le

/-- (definition) The past: all draws of the rounds before round `t`. -/
def drawPast (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t)) (hL : ∀ t j, Measurable (L t j)) :
    Filtration ℕ mΩ where
  seq t := ⨆ i ∈ {i | drawRound i < t}, drawAlg B L i
  mono' _ _ hst := biSup_mono fun _ hi => lt_of_lt_of_le hi hst
  le' _ := iSup₂_le fun i _ => drawAlg_le B L hB hL i

/-- (helper) A draw of a round before `t` belongs to the past at `t`. -/
theorem drawAlg_le_past (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (i : ℕ ⊕ ℕ × ℕ) (t : ℕ) (h : drawRound i < t) :
    drawAlg B L i ≤ drawPast B L hB hL t := by
  exact le_biSup (drawAlg B L) (show i ∈ {i | drawRound i < t} from h)

/-- (helper) The number that entered before round `t` is known before round `t`. -/
theorem entered_known (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (t : ℕ) : Measurable[drawPast B L hB hL t] (enteredBefore B t) := by
  refine Finset.measurable_sum _ fun s hs => ?_
  exact (comap_measurable (m := ⊤) (B s)).mono (drawAlg_le_past B L hB hL (Sum.inl s) t (mem_range.1 hs)) le_rfl

omit mΩ in
/-- (helper) Which units of a fixed set `V` are kept is known from their lots. -/
theorem lot_set {m : MeasurableSpace Ω} (L : ℕ → Ω → Bool) (hL : ∀ j, Measurable[m] (L j)) (V A : Finset ℕ) :
    MeasurableSet[m] {ω | V.filter (fun j => L j ω = true) = A} := by
  have : {ω | V.filter (fun j => L j ω = true) = A} = ⋂ j : ℕ, {ω | (j ∈ V ∧ L j ω = true) ↔ j ∈ A} := by
    ext ω; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  have h1 : MeasurableSet[m] {ω | L j ω = true} := hL j (measurableSet_singleton true)
  by_cases h2 : j ∈ V <;> by_cases h3 : j ∈ A <;> simp only [h2, h3, true_and, false_and, iff_true, iff_false, 
    Set.ofPred_true, Set.ofPred_false, MeasurableSet.univ, MeasurableSet.empty, h1]
  exact h1.compl

/-- (helper) The units present before round `t` are known then, and those that keep their seats a round later. -/
theorem seated_known (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (t : ℕ) :
    (∀ A, MeasurableSet[drawPast B L hB hL t] {ω | seated B L t ω = A}) ∧
      ∀ A, MeasurableSet[drawPast B L hB hL (t + 1)] {ω | keepers B L t ω = A} := by
  have hstep : ∀ t, (∀ A, MeasurableSet[drawPast B L hB hL t] {ω | seated B L t ω = A}) →
      ∀ A, MeasurableSet[drawPast B L hB hL (t + 1)] {ω | keepers B L t ω = A} := by
    intro t ht A
    have h1 : {ω | keepers B L t ω = A} =
        ⋃ V : Finset ℕ, {ω | seated B L t ω = V} ∩ {ω | V.filter (fun j => L t j ω = true) = A} := by
      ext ω; simp [keepers]
    rw [h1]
    refine MeasurableSet.iUnion fun V => ((drawPast B L hB hL).mono (Nat.le_succ t) _ (ht V)).inter ?_
    exact lot_set (L t) (fun j => (comap_measurable (m := ⊤) (L t j)).mono
      (drawAlg_le_past B L hB hL (Sum.inr (t, j)) (t + 1) (Nat.lt_succ_self t)) le_rfl) V A
  suffices h : ∀ A, MeasurableSet[drawPast B L hB hL t] {ω | seated B L t ω = A} from ⟨h, hstep t h⟩
  induction t with
  | zero =>
    intro A
    by_cases h : A = ∅ <;> simp [seated, h, eq_comm]
  | succ t ih =>
    intro A
    have h1 : {ω | seated B L (t + 1) ω = A} = ⋃ x : Finset ℕ × ℕ × ℕ, ⋃ _ : x.1 ∪ Ico x.2.1 x.2.2 = A,
        {ω | keepers B L t ω = x.1} ∩
          ({ω | enteredBefore B t ω = x.2.1} ∩ {ω | enteredBefore B (t + 1) ω = x.2.2}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h; exact ⟨(_, _, _), h, rfl, rfl, rfl⟩
      · rintro ⟨x, h2, h3, h4, h5⟩
        rw [← h2, ← h3, ← h4, ← h5]; rfl
    rw [h1]
    refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => (hstep t ih _).inter (MeasurableSet.inter ?_ ?_)
    · exact (drawPast B L hB hL).mono (Nat.le_succ t) _ (entered_known B L hB hL t (measurableSet_singleton _))
    · exact entered_known B L hB hL (t + 1) (measurableSet_singleton _)

omit mΩ in
/-- (helper) The units present before round `t` have numbers below the number that entered. -/
theorem seated_sub (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    seated B L t ω ⊆ range (enteredBefore B t ω) := by
  have hle : ∀ t, enteredBefore B t ω ≤ enteredBefore B (t + 1) ω := fun t => by
    rw [enteredBefore, enteredBefore, sum_range_succ]; omega
  induction t with
  | zero => simp [seated]
  | succ t ih =>
    intro j hj
    rw [seated, mem_union, mem_filter, mem_Ico] at hj
    rw [mem_range]
    rcases hj with h | h
    · exact (mem_range.1 (ih h.1)).trans_le (hle t)
    · exact h.2

/-- **Lots give terms that end (Proposition 10.21(b)).** Let the entries `B t` be Poisson with means `b t`, let the
lot `L t j` keep unit `j` in its seats in round `t` with chance `1 − τ`, and let all these draws be independent.
Number the units in the order of entry. The units present then meet `TermsEnd`, given the draws of all earlier rounds.
-/
theorem lots_terms_end [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (τ : ℝ≥0) (b : ℕ → ℝ≥0)
    (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (hkeep : ∀ t j, μ.real {ω | L t j ω = true} = 1 - τ)
    (hind : iIndep (drawAlg B L) μ) :
    TermsEnd μ (drawPast B L hB hL) τ b (seated B L) (keepers B L) B := by
  exact {
    start := Eventually.of_forall fun _ => rfl
    known t := (seated_known B L hB hL t).1
    kept_known t := (seated_known B L hB hL t).2
    kept_sub t := Eventually.of_forall fun _ => filter_subset _ _
    kept_law t A := by
      have hlot : ∀ V A : Finset ℕ, MeasurableSet[⨆ i ∈ Set.range fun j => Sum.inr (t, j), drawAlg B L i]
          {ω | V.filter (fun j => L t j ω = true) = A} := fun V A =>
        lot_set (L t) (fun j => (comap_measurable (m := ⊤) (L t j)).mono
          (le_biSup (drawAlg B L) (show Sum.inr (t, j) ∈ Set.range fun j => (Sum.inr (t, j) : ℕ ⊕ ℕ × ℕ) from
            Set.mem_range_self j)) le_rfl) V A
      have hle : (⨆ i ∈ Set.range fun j => Sum.inr (t, j), drawAlg B L i) ≤ mΩ :=
        iSup₂_le fun i _ => drawAlg_le B L hB hL i
      have h1 : ∀ V, A ⊆ V → μ.real {ω | V.filter (fun j => L t j ω = true) = A} = (1 - τ) ^ #A * τ ^ (#V - #A) := by
        intro V hAV
        have h2 : {ω | V.filter (fun j => L t j ω = true) = A} = ⋂ j ∈ V, {ω | L t j ω = decide (j ∈ A)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_filter, Set.mem_iInter]
          constructor
          · intro h j hj
            have := h j
            by_cases h3 : j ∈ A
            · simpa [h3] using (this.2 h3).2
            · simpa [h3, hj] using this
          · intro h j
            constructor
            · rintro ⟨h3, h4⟩
              have := h j h3
              rw [h4] at this
              exact of_decide_eq_true this.symm
            · intro h3
              have := h j (hAV h3)
              exact ⟨hAV h3, by rw [this]; exact decide_eq_true h3⟩
        have h3 : ∀ j, μ.real {ω | L t j ω = decide (j ∈ A)} = if j ∈ A then (1 - τ : ℝ) else τ := by
          intro j
          by_cases h4 : j ∈ A
          · simp only [h4, decide_true, ite_true]; exact hkeep t j
          · simp only [h4, decide_false, ite_false]
            have h5 : {ω | L t j ω = false} = {ω | L t j ω = true}ᶜ := by ext ω; simp
            have h6 : MeasurableSet {ω | L t j ω = true} := hL t j (measurableSet_singleton true)
            rw [h5, probReal_compl_eq_one_sub h6, hkeep t j, sub_sub_cancel]
        have hinj : Function.Injective fun j => (Sum.inr (t, j) : ℕ ⊕ ℕ × ℕ) := fun a b h => by simpa using h
        have h4 : ∀ j ∈ V, (μ {ω | L t j ω = decide (j ∈ A)}).toReal = if j ∈ A then (1 - τ : ℝ) else τ :=
          fun j _ => h3 j
        have h5 : μ (⋂ j ∈ V, {ω | L t j ω = decide (j ∈ A)}) = ∏ j ∈ V, μ {ω | L t j ω = decide (j ∈ A)} :=
          (hind.precomp hinj).meas_biInter (S := V) (s := fun j => {ω | L t j ω = decide (j ∈ A)})
            fun j _ => ⟨{decide (j ∈ A)}, trivial, rfl⟩
        rw [h2, measureReal_def, h5,
          ENNReal.toReal_prod, prod_congr rfl h4, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
          inter_eq_right.2 hAV, filter_notMem_eq_sdiff, card_sdiff_of_subset hAV]
      have h2 : ∀ V : Finset ℕ, ∀ᵐ ω ∂μ, A ⊆ V → seated B L t ω = V →
          (μ⟦{ω | keepers B L t ω = A}|drawPast B L hB hL t⟧) ω = (1 - τ) ^ #A * τ ^ (#V - #A) := by
        intro V
        by_cases hAV : A ⊆ V
        swap; · exact Eventually.of_forall fun _ h => absurd h hAV
        have h3 := BlindRace.cond_local (μ := μ) {ω | keepers B L t ω = A} {ω | V.filter (fun j => L t j ω = true) = A}
          {ω | seated B L t ω = V} ((drawPast B L hB hL).le _ _ ((seated_known B L hB hL t).2 A)) (hle _ (hlot V A))
          ((seated_known B L hB hL t).1 V) (by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, keepers]
            constructor
            · rintro ⟨h3, h4⟩; exact ⟨h4 ▸ h3, h4⟩
            · rintro ⟨h3, h4⟩; exact ⟨h4 ▸ h3, h4⟩)
        have hdis : Indep (⨆ i ∈ Set.range fun j => Sum.inr (t, j), drawAlg B L i) (drawPast B L hB hL t) μ := by
          refine indep_iSup_of_disjoint (drawAlg_le B L hB hL) hind ?_
          rw [Set.disjoint_left]
          rintro _ ⟨j, rfl⟩ h4
          exact lt_irrefl t h4
        have h4 := condExp_indep_eq (μ := μ) hle ((drawPast B L hB hL).le t)
          (f := {ω | V.filter (fun j => L t j ω = true) = A}.indicator fun _ => (1 : ℝ))
          (stronglyMeasurable_const.indicator (hlot V A)) hdis
        filter_upwards [h3, h4] with ω h5 h6 _ h7
        rw [h5 h7, h6, integral_indicator (hle _ (hlot V A)), setIntegral_const, smul_eq_mul, mul_one, h1 V hAV]
      filter_upwards [ae_all_iff.2 h2] with ω h3 h4
      exact h3 _ h4 rfl
    entries_known t := (comap_measurable (m := ⊤) (B t)).mono
      (drawAlg_le_past B L hB hL (Sum.inl t) (t + 1) (Nat.lt_succ_self t)) le_rfl
    entries_law := hlaw
    entries_indep t := by
      have h1 : Indep (⨆ i ∈ {i | drawRound i < t} ∪ Set.range fun j => Sum.inr (t, j), drawAlg B L i)
          (⨆ i ∈ ({Sum.inl t} : Set (ℕ ⊕ ℕ × ℕ)), drawAlg B L i) μ := by
        refine indep_iSup_of_disjoint (drawAlg_le B L hB hL) hind ?_
        rw [Set.disjoint_singleton_right]
        rintro (h2 | ⟨j, h2⟩)
        · exact lt_irrefl t h2
        · cases h2
      refine indep_of_indep_of_le h1 (sup_le ?_ ?_) (le_biSup (drawAlg B L) (Set.mem_singleton (Sum.inl t)))
      · exact biSup_mono fun _ hi => Or.inl hi
      · rintro _ ⟨s, _, rfl⟩
        have h2 : keepers B L t ⁻¹' s = ⋃ A ∈ s, ⋃ V : Finset ℕ,
            {ω | seated B L t ω = V} ∩ {ω | V.filter (fun j => L t j ω = true) = A} := by
          ext ω; simp [keepers]
        rw [h2]
        refine MeasurableSet.biUnion (Set.to_countable _) fun A _ => MeasurableSet.iUnion fun V => ?_
        refine MeasurableSet.inter ?_ ?_
        · exact (biSup_mono fun _ hi => Or.inl hi : (drawPast B L hB hL t : MeasurableSpace Ω) ≤ _) _
            ((seated_known B L hB hL t).1 V)
        · refine lot_set (L t) (fun j => (comap_measurable (m := ⊤) (L t j)).mono ?_ le_rfl) V A
          exact le_biSup (drawAlg B L) (show (Sum.inr (t, j) : ℕ ⊕ ℕ × ℕ) ∈
            {i | drawRound i < t} ∪ Set.range fun j => Sum.inr (t, j) from Or.inr (Set.mem_range_self j))
    next t := Eventually.of_forall fun ω => by
      have h1 : enteredBefore B (t + 1) ω = enteredBefore B t ω + B t ω := sum_range_succ _ _
      rw [seated, card_union_of_disjoint, Nat.card_Ico, h1, Nat.add_sub_cancel_left]
      · rfl
      refine Finset.disjoint_left.2 fun j hj hj' => ?_
      have h2 := mem_range.1 (seated_sub B L t ω (mem_filter.1 hj).1)
      exact absurd (mem_Ico.1 hj').1 (not_le.2 h2) }

/-- **Such a process exists.** For every `τ ≤ 1` and all means `b t` there is a probability space with a process that
meets `TermsEnd`, so the theorems above are about something. -/
theorem terms_end_exists (τ : ℝ≥0) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ ‹_›)
      (U K : ℕ → Ω → Finset ℕ) (B : ℕ → Ω → ℕ), TermsEnd μ F τ b U K B := by
  have hτ' : (1 - τ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (by exact_mod_cast hτ), sub_le_self _ τ.2⟩
  let p : unitInterval := ⟨1 - τ, hτ'⟩
  obtain ⟨Ω, _, μ, X, hX, hXl, hXi, hP⟩ := exists_hasLaw_indepFun (ι := ℕ ⊕ ℕ × ℕ) (fun _ => ℕ)
    (Sum.elim (fun t => poissonMeasure (b t)) fun _ => binomial 1 p)
    (hμ := by rintro (t | q) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance)
  have hL : ∀ t j, Measurable fun ω => decide (X (Sum.inr (t, j)) ω = 1) := fun t j =>
    (measurable_of_countable fun n : ℕ => decide (n = 1)).comp (hX _)
  refine ⟨Ω, _, μ, hP, _, _, _, _, lots_terms_end (fun t => X (Sum.inl t))
    (fun t j ω => decide (X (Sum.inr (t, j)) ω = 1)) (fun t => hX _) hL τ b (fun t => hXl (Sum.inl t))
    (fun t j => ?_) ?_⟩
  · have h1 := (hXl (Sum.inr (t, j))).map_eq
    simp only [Sum.elim_inr] at h1
    have h2 : {ω | decide (X (Sum.inr (t, j)) ω = 1) = true} = X (Sum.inr (t, j)) ⁻¹' {1} := by ext ω; simp
    rw [h2, measureReal_def, ← Measure.map_apply (hX _) (measurableSet_singleton 1), h1, ← measureReal_def,
      binomial_real_singleton]
    simp [p]
  · rw [iIndepFun_iff_iIndep] at hXi
    refine (iIndep_iff _ _).2 fun S f hf => (iIndep_iff _ _).1 hXi S fun i hi => ?_
    have h1 := hf i hi
    rcases i with t | ⟨t, j⟩
    · exact h1
    · obtain ⟨s, _, h2⟩ := h1
      exact ⟨{n | decide (n = 1) ∈ s}, trivial, h2⟩

/-! ### 4. The capture charge (Proposition 10.24(b) and (e)) -/

/-- **Batches on top of other entries, over a horizon (Proposition 10.24(b) and (e)).** `Cap t` is a capture in round
`t`, `Bt t` a batch that one cause sends in round `t`, whose chance given a past without a capture is at most `β t`,
and `Ot t` a capture that the other entries bring by themselves: where no batch has come up to round `t`, a capture in
round `t` is one of those. Then the chance of a capture in the first `T` rounds is at most `∑_{t<T} β_t` plus that of
one by the other entries. -/
theorem batches_add [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Cap Bt Ot : ℕ → Set Ω)
    (hCap : ∀ t, MeasurableSet[F (t + 1)] (Cap t)) (hBt : ∀ t, MeasurableSet (Bt t)) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ Cap s) → (μ⟦Bt t|F t⟧) ω ≤ β t)
    (hother : ∀ t, ∀ ω ∈ Cap t, (∀ s ≤ t, ω ∉ Bt s) → ω ∈ Ot t) (T : ℕ) :
    μ {ω | ∃ t < T, ω ∈ Cap t} ≤ ENNReal.ofReal (∑ t ∈ range T, β t) + μ {ω | ∃ t < T, ω ∈ Ot t} := by
  classical
  have hJ : ∀ t, MeasurableSet[F t] {ω | ∀ s < t, ω ∉ Cap s} := fun t => by
    have : {ω | ∀ s < t, ω ∉ Cap s} = ⋂ s ∈ Set.Iio t, (Cap s)ᶜ := by ext ω; simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun s hs => (F.mono (Nat.succ_le_of_lt hs) _ (hCap s)).compl
  have h1 : {ω | ∃ t < T, ω ∈ Cap t} ⊆
      (⋃ t ∈ range T, Bt t ∩ {ω | ∀ s < t, ω ∉ Cap s}) ∪ {ω | ∃ t < T, ω ∈ Ot t} := by
    rintro ω ⟨t, ht, h2⟩
    have hex : ∃ t, ω ∈ Cap t := ⟨t, h2⟩
    have hlt : Nat.find hex < T := (Nat.find_min' hex h2).trans_lt ht
    by_cases h3 : ∃ s ≤ Nat.find hex, ω ∈ Bt s
    · obtain ⟨s, h4, h5⟩ := h3
      refine Or.inl (Set.mem_iUnion₂.2 ⟨s, mem_range.2 (h4.trans_lt hlt), h5, fun r hr => ?_⟩)
      exact Nat.find_min hex (hr.trans_le h4)
    · push Not at h3
      exact Or.inr ⟨_, hlt, hother _ ω (Nat.find_spec hex) h3⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hβ0 t]
  refine sum_le_sum fun t _ => ?_
  have h2 := ThreeLinesII.ceiling_set μ (F.le t) (hBt t) (hJ t) (β t) (hβ t)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h2.trans (mul_le_of_le_one_right (hβ0 t) measureReal_le_one))


/-- **Batches on top of other entries, over all time (Proposition 10.24(b)).** As `batches_add`, with the sum over all
rounds. -/
theorem batches_add_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Cap Bt Ot : ℕ → Set Ω)
    (hCap : ∀ t, MeasurableSet[F (t + 1)] (Cap t)) (hBt : ∀ t, MeasurableSet (Bt t)) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ Cap s) → (μ⟦Bt t|F t⟧) ω ≤ β t)
    (hother : ∀ t, ∀ ω ∈ Cap t, (∀ s ≤ t, ω ∉ Bt s) → ω ∈ Ot t) :
    μ {ω | ∃ t, ω ∈ Cap t} ≤ ∑' t, ENNReal.ofReal (β t) + μ {ω | ∃ t, ω ∈ Ot t} := by
  have h1 : {ω | ∃ t, ω ∈ Cap t} = ⋃ T : ℕ, {ω | ∃ t < T, ω ∈ Cap t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨t, h⟩ => ⟨t + 1, t, Nat.lt_succ_self t, h⟩, fun ⟨_, t, _, h⟩ => ⟨t, h⟩⟩
  have h2 : Monotone fun T : ℕ => {ω | ∃ t < T, ω ∈ Cap t} := fun T T' h ω ⟨t, h3, h4⟩ => ⟨t, h3.trans_le h, h4⟩
  rw [h1, h2.measure_iUnion]
  refine iSup_le fun T => (batches_add F Cap Bt Ot hCap hBt β hβ0 hβ hother T).trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hβ0 t]
    exact sum_le_tsum (range T)
  · exact measure_mono fun ω ⟨t, _, h⟩ => ⟨t, h⟩

/-- **Terms that end, the charge over a horizon (Proposition 10.24(e)).** Function `f` is captured at the round `σ f`
(`⊤`: never), after which `m f` harmful units hold seats at once; the units that seek it meet `TermsEnd`, with entries
of means `b f t` and terms that end with chance `τ f`; and given every history at its capture it causes a severe harm,
ever, with chance at most `h f`. Then the chance of a severe harm, ever, through a function captured in the first `T`
rounds is at most `∑_f π_f(T) h_f` with `π_f(T) = ∑_{t<T} b_t Pr(Poisson(μ_{t+1}) ≥ m − 1)`, which is at most
`∑_{t<T} b_t ^ m / ((m − 1)! τ ^ (m − 1))`. The functions' processes may depend on each other in any way. -/
theorem terms_charge_over_horizon [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (h : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (P : ι → Filtration ℕ mΩ) (τ : ι → ℝ≥0) (hτ0 : ∀ f, 0 < τ f) (hτ : ∀ f, τ f ≤ 1) (b : ι → ℕ → ℝ≥0)
    (U K : ι → ℕ → Ω → Finset ℕ) (B : ι → ℕ → Ω → ℕ) (hU : ∀ f, TermsEnd μ (P f) (τ f) (b f) (U f) (K f) (B f))
    (m : ι → ℕ) (hm : ∀ f, 1 ≤ m f) (hcap : ∀ f ω, ∀ t : ℕ, σ f ω = t → m f ≤ #(U f (t + 1) ω)) (T : ℕ) :
    μ (⋃ f ∈ S, H f ∩ {ω | σ f ω < T}) ≤ ENNReal.ofReal (∑ f ∈ S, termsCharge (τ f) (b f) (m f) T * h f) ∧
      ∑ f ∈ S, termsCharge (τ f) (b f) (m f) T * h f ≤
        ∑ f ∈ S, (∑ t ∈ range T, (b f t : ℝ) ^ m f) / ((m f - 1).factorial * τ f ^ (m f - 1)) * h f := by
  constructor
  · refine capture_charge_over_horizon S F σ hσ H hH h T _ h0 (fun f _ => ?_) hharm fun f _ => ?_
    · exact sum_nonneg fun t _ => mul_nonneg (NNReal.coe_nonneg _) (poissonTail_mem _ _).1
    · refine le_trans (measure_mono fun ω hω => ?_) ((ofReal_measureReal (measure_ne_top _ _)).ge.trans
        (ENNReal.ofReal_le_ofReal (capture_within_le (hτ f) (hU f) (m f) (hm f) T)))
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show σ f ω < T from hω))
      refine ⟨t, ?_, hcap f ω t ht.symm⟩
      have h1 : σ f ω < T := hω
      rw [← ht] at h1
      exact WithTop.coe_lt_coe.1 h1
  · refine sum_le_sum fun f hf => mul_le_mul_of_nonneg_right ?_ (h0 f hf)
    have h1 := terms_bounds (hτ0 f) (hτ f) (b f) (m f) (hm f) T
    exact h1.1.trans h1.2

/-- **Terms that end, the charge for all time (Proposition 10.24(b) with (a)).** As `terms_charge_over_horizon`, for a
capture at any time, with the sums over all rounds. The premise that `∑_t b_t ^ m` is finite makes the charge finite.
-/
theorem terms_charge_ever [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (F : Filtration ℕ mΩ)
    (σ : ι → Ω → WithTop ℕ) (hσ : ∀ f, IsStoppingTime F (σ f)) (H : ι → Set Ω) (hH : ∀ f, MeasurableSet (H f))
    (h : ι → ℝ) (h0 : ∀ f ∈ S, 0 ≤ h f) (hcapH : ∀ f, ∀ ω ∈ H f, σ f ω ≠ ⊤)
    (hharm : ∀ f, ∀ᵐ ω ∂μ, σ f ω ≠ ⊤ → (μ⟦H f|(hσ f).measurableSpace⟧) ω ≤ h f)
    (P : ι → Filtration ℕ mΩ) (τ : ι → ℝ≥0) (hτ0 : ∀ f, 0 < τ f) (hτ : ∀ f, τ f ≤ 1) (b : ι → ℕ → ℝ≥0)
    (U K : ι → ℕ → Ω → Finset ℕ) (B : ι → ℕ → Ω → ℕ) (hU : ∀ f, TermsEnd μ (P f) (τ f) (b f) (U f) (K f) (B f))
    (m : ι → ℕ) (hm : ∀ f, 1 ≤ m f) (hcap : ∀ f ω, ∀ t : ℕ, σ f ω = t → m f ≤ #(U f (t + 1) ω))
    (hsum : ∀ f, Summable fun t => (b f t : ℝ) ^ m f) :
    μ (⋃ f ∈ S, H f) ≤ ENNReal.ofReal
        (∑ f ∈ S, (∑' t, b f t * poissonTail (present (τ f) (b f) (t + 1)) (m f - 1)) * h f) ∧
      ∑ f ∈ S, (∑' t, b f t * poissonTail (present (τ f) (b f) (t + 1)) (m f - 1)) * h f ≤
        ∑ f ∈ S, (∑' t, (b f t : ℝ) ^ m f) / ((m f - 1).factorial * τ f ^ (m f - 1)) * h f := by
  have key : ∀ f, Summable (fun t => (b f t : ℝ) * poissonTail (present (τ f) (b f) (t + 1)) (m f - 1)) ∧
      ∑' t, (b f t : ℝ) * poissonTail (present (τ f) (b f) (t + 1)) (m f - 1) ≤
        (∑' t, (b f t : ℝ) ^ m f) / ((m f - 1).factorial * τ f ^ (m f - 1)) := by
    intro f
    have h1 := (ThreeLinesII.threshold_bound_assembled (τ f) (by exact_mod_cast hτ0 f) (by exact_mod_cast hτ f)
      (fun t => (b f t : ℝ)) (fun t => (b f t).2) (m f) (hm f)).2 (hsum f)
    have h2 : ∀ t,
        (∑' i, ThreeLinesII.poi (ThreeLines.meanPresent (τ f) (fun t => (b f t : ℝ)) (t + 1)) (m f - 1 + i)) =
          poissonTail (present (τ f) (b f) (t + 1)) (m f - 1) := fun t => by
      rw [poissonTail_eq_tsum, ← present_coe (τ f) (hτ f)]; rfl
    simp only [h2] at h1
    exact ⟨h1.1, h1.2.1⟩
  have hnn : ∀ f t, 0 ≤ (b f t : ℝ) * poissonTail (present (τ f) (b f) (t + 1)) (m f - 1) := fun f t =>
    mul_nonneg (NNReal.coe_nonneg _) (poissonTail_mem _ _).1
  constructor
  · refine capture_charge S F σ hσ H hH hcapH h _ h0 (fun f _ => tsum_nonneg (hnn f)) hharm fun f _ => ?_
    refine le_trans (measure_mono fun ω hω => ?_) ((capture_ever_le (hτ0 f) (hτ f) (hU f) (m f) (hm f)).1.trans ?_)
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show σ f ω < ⊤ from hω))
      exact ⟨t, hcap f ω t ht.symm⟩
    · rw [ENNReal.ofReal_tsum_of_nonneg (hnn f) (key f).1]
  · exact sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (key f).2 (h0 f hf)

/-! ### 5. The removal clause of Proposition 10.18 on any probability space -/


/-- (definition) A unit ever harms while it is not yet removed: it harms in some round `t` (`H t`), and no finding
removed it in an earlier round (`C s`, `s < t`). -/
def harmsUnremoved (H C : ℕ → Set Ω) : Set Ω := {ω | ∃ t, ω ∈ H t ∧ ∀ s < t, ω ∉ C s}

/-- **One unit and its removal (Propositions 7.19 and 10.18), on any probability space.** The unit has entered by
round `t` on `ent t`, which is known before the round; it harms in round `t` on `H t`, only once it has entered; and
it is found in round `t` on `C t`, which removes it. In every round in which it is present, not yet removed, and has
not yet harmed, let the chance `H` of a harm and the chance `C` of a removal without a harm, given the past, meet
`κ_t H ≤ η_t C`. If `η_t / (η_t + κ_t) ≤ ρ` in every round, the chance that it ever harms before its removal is at
most `ρ` times the chance that it ever enters. -/
theorem one_unit_le [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → Set Ω)
    (hent : ∀ t, MeasurableSet[F t] (ent t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t))
    (hC : ∀ t, MeasurableSet[F (t + 1)] (C t)) (hHE : ∀ t, H t ⊆ ent t) (η κ : ℕ → ℝ) (ρ : ℝ) (hη : ∀ t, 0 ≤ η t)
    (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hrace : ∀ t, ∀ᵐ ω ∂μ, ω ∈ ent t → (∀ s < t, ω ∉ C s ∧ ω ∉ H s) →
      κ t * (μ⟦H t|F t⟧) ω ≤ η t * (μ⟦C t \ H t|F t⟧) ω) :
    μ (harmsUnremoved H C) ≤ ENNReal.ofReal ρ * μ (⋃ t, ent t) := by
  have hρ0 : 0 ≤ ρ := (div_nonneg (hη 0) (add_nonneg (hη 0) (hκ 0).le)).trans (hρ 0)
  have hH' : ∀ t, MeasurableSet (H t) := fun t => F.le _ _ (hH t)
  have hC' : ∀ t, MeasurableSet (C t) := fun t => F.le _ _ (hC t)
  -- the histories on which the unit is in and has neither harmed nor been removed
  set J : ℕ → Set Ω := fun t => ent t ∩ ⋂ s ∈ Set.Iio t, (C s)ᶜ ∩ (H s)ᶜ with hJd
  have hJ : ∀ t, MeasurableSet[F t] (J t) := fun t => (hent t).inter <|
    MeasurableSet.biInter (Set.to_countable _) fun s hs =>
      (F.mono (Nat.succ_le_of_lt hs) _ (hC s)).compl.inter (F.mono (Nat.succ_le_of_lt hs) _ (hH s)).compl
  have hJmem : ∀ t ω, ω ∈ J t ↔ ω ∈ ent t ∧ ∀ s < t, ω ∉ C s ∧ ω ∉ H s := fun t ω => by simp [hJd]
  have hJ' : ∀ t, MeasurableSet (J t) := fun t => F.le t _ (hJ t)
  set E : ℕ → Set Ω := fun t => (H t ∪ C t) ∩ J t with hEd
  have hE : ∀ t, MeasurableSet (E t) := fun t => ((hH' t).union (hC' t)).inter (hJ' t)
  -- one round
  have h1 : ∀ t, μ (H t ∩ J t) ≤ ENNReal.ofReal ρ * μ (E t) := by
    intro t
    have hpos : 0 < η t + κ t := by linarith [hη t, hκ t]
    have h2 := BlindRace.inter_le_of_cond (μ := μ) (F.le t) (H t) (H t ∪ C t) (J t) (hH' t) ((hH' t).union (hC' t))
      (hJ t) ρ hρ0
    refine h2 ?_
    have h3 : (μ⟦H t ∪ C t|F t⟧) =ᵐ[μ] (μ⟦H t|F t⟧) + (μ⟦C t \ H t|F t⟧) := by
      have h4 : (H t ∪ C t).indicator (fun _ => (1 : ℝ)) =
          (H t).indicator (fun _ => (1 : ℝ)) + (C t \ H t).indicator (fun _ => (1 : ℝ)) := by
        rw [← Set.union_sdiff_self, Set.indicator_union_of_disjoint disjoint_sdiff_self_right]; rfl
      rw [h4]
      exact condExp_add ((integrable_const _).indicator (hH' t))
        ((integrable_const _).indicator ((hC' t).diff (hH' t))) _
    have h5 : 0 ≤ᵐ[μ] (μ⟦H t|F t⟧) := condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (by simp) _)
    have h6 : 0 ≤ᵐ[μ] (μ⟦C t \ H t|F t⟧) :=
      condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (by simp) _)
    filter_upwards [hrace t, h3, h5, h6] with ω h7 h8 h9 h10 hω
    have h11 := h7 ((hJmem t ω).1 hω).1 ((hJmem t ω).1 hω).2
    rw [h8, Pi.add_apply]
    set x := (μ⟦H t|F t⟧) ω
    set y := (μ⟦C t \ H t|F t⟧) ω
    have h12 : x ≤ η t / (η t + κ t) * (x + y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; nlinarith
    exact h12.trans (mul_le_mul_of_nonneg_right (hρ t) (add_nonneg h9 h10))
  -- the unit's life ends once
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    refine BlindRace.disjoint_rounds E fun s t hst => ?_
    rw [Set.disjoint_left]
    rintro ω ⟨h2, _⟩ ⟨_, h3⟩
    have h4 := ((hJmem t ω).1 h3).2 s hst
    exact h2.elim h4.2 h4.1
  have h2 : harmsUnremoved H C ⊆ ⋃ t, H t ∩ J t := by
    classical
    rintro ω ⟨t, ht, hCt⟩
    have hex : ∃ t, ω ∈ H t := ⟨t, ht⟩
    have hle : Nat.find hex ≤ t := Nat.find_min' hex ht
    refine Set.mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, (hJmem _ ω).2 ⟨hHE _ (Nat.find_spec hex), fun s hs => ?_⟩⟩
    exact ⟨hCt s (hs.trans_le hle), Nat.find_min hex hs⟩
  calc μ (harmsUnremoved H C) ≤ ∑' t, μ (H t ∩ J t) := (measure_mono h2).trans (measure_iUnion_le _)
    _ ≤ ∑' t, ENNReal.ofReal ρ * μ (E t) := tsum_le_tsum h1
    _ = ENNReal.ofReal ρ * μ (⋃ t, E t) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hE]
    _ ≤ ENNReal.ofReal ρ * μ (⋃ t, ent t) := by
        gcongr
        exact fun ω hω => ((hJmem _ ω).1 hω.2).1

/-- (helper) If on every part `S` of a known event `E` an event has chance at most `r` times that of `S`, its chance
given the past is at most `r` on `E`. -/
theorem cond_le_of_sets {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (A E : Set Ω)
    (hA : MeasurableSet A) (hE : MeasurableSet[m] E) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ S, MeasurableSet[m] S → S ⊆ E → μ (A ∩ S) ≤ ENNReal.ofReal r * μ S) :
    ∀ᵐ ω ∂μ, ω ∈ E → (μ⟦A|m⟧) ω ≤ r := by
  set S : Set Ω := E ∩ {ω | r < (μ⟦A|m⟧) ω} with hS
  have hSm : MeasurableSet[m] S := hE.inter (measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable)
  have h1 : μ.real (A ∩ S) ≤ r * μ.real S := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (h S hSm Set.inter_subset_left)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at this
  rw [← ThreeLinesII.setIntegral_condChance μ hm hA hSm] at h1
  have h2 : ∫ ω in S, ((μ⟦A|m⟧) ω - r) ∂μ ≤ 0 := by
    rw [integral_sub integrable_condExp.integrableOn (integrable_const r), setIntegral_const, smul_eq_mul]
    linarith
  have h3 : μ S = 0 := by
    by_contra hne
    refine absurd h2 (not_le.2 ?_)
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine (pos_iff_ne_zero.2 hne).trans_le (measure_mono fun ω hω => ⟨?_, hω⟩)
      exact (sub_pos.2 hω.2).ne'
    · filter_upwards [ae_restrict_mem (hm _ hSm)] with ω hω
      exact (sub_pos.2 hω.2).le
    · exact (integrable_condExp.sub (integrable_const r)).integrableOn
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω h4 h5
  exact not_lt.1 fun h6 => h4 ⟨h5, h6⟩

/-- **The same given the history at the entry (Proposition 10.18).** For a unit that enters at round `r`, the chance
that it ever harms before its removal, given all that is known before round `r`, is at most `ρ`. This is the premise
of Proposition 10.18, with `ρ = max_t η_t / (η_t + κ_t)`, derived from Proposition 7.19's. -/
theorem given_entry [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → Set Ω)
    (hent : ∀ t, MeasurableSet[F t] (ent t)) (hmono : Monotone ent) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t))
    (hC : ∀ t, MeasurableSet[F (t + 1)] (C t)) (hHE : ∀ t, H t ⊆ ent t) (η κ : ℕ → ℝ) (ρ : ℝ) (hη : ∀ t, 0 ≤ η t)
    (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hrace : ∀ t, ∀ᵐ ω ∂μ, ω ∈ ent t → (∀ s < t, ω ∉ C s ∧ ω ∉ H s) →
      κ t * (μ⟦H t|F t⟧) ω ≤ η t * (μ⟦C t \ H t|F t⟧) ω) (r : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ ent r → (∀ s < r, ω ∉ ent s) → (μ⟦harmsUnremoved H C|F r⟧) ω ≤ ρ := by
  have hρ0 : 0 ≤ ρ := (div_nonneg (hη 0) (add_nonneg (hη 0) (hκ 0).le)).trans (hρ 0)
  have hH' : ∀ t, MeasurableSet (H t) := fun t => F.le _ _ (hH t)
  have hC' : ∀ t, MeasurableSet (C t) := fun t => F.le _ _ (hC t)
  have hE : MeasurableSet[F r] (ent r ∩ ⋂ s ∈ Set.Iio r, (ent s)ᶜ) := (hent r).inter <|
    MeasurableSet.biInter (Set.to_countable _) fun s hs => (F.mono (le_of_lt hs) _ (hent s)).compl
  have hA : MeasurableSet (harmsUnremoved H C) := by
    have : harmsUnremoved H C = ⋃ t, H t ∩ ⋂ s ∈ Set.Iio t, (C s)ᶜ := by ext ω; simp [harmsUnremoved]
    rw [this]
    exact MeasurableSet.iUnion fun t => (hH' t).inter <|
      MeasurableSet.biInter (Set.to_countable _) fun s _ => (hC' s).compl
  have key := cond_le_of_sets (μ := μ) (F.le r) (harmsUnremoved H C) _ hA hE ρ hρ0 ?_
  · filter_upwards [key] with ω h1 h2 h3
    exact h1 ⟨h2, by simpa using h3⟩
  intro S hS hSE
  classical
  set ent' : ℕ → Set Ω := fun t => if r ≤ t then S else ∅ with hent'
  have hS' : ∀ t, MeasurableSet[F t] (ent' t) := fun t => by
    by_cases h : r ≤ t
    · simpa only [hent', h, ite_true] using F.mono h _ hS
    · simp only [hent', h, ite_false]; exact @MeasurableSet.empty Ω (F t)
  have h1 := one_unit_le (μ := μ) F ent' (fun t => H t ∩ ent' t) C hS'
    (fun t => (hH t).inter (F.mono (Nat.le_succ t) _ (hS' t))) hC (fun t => Set.inter_subset_right) η κ ρ hη hκ hρ ?_
  · refine (measure_mono ?_).trans (h1.trans ?_)
    · rintro ω ⟨⟨t, h2, h3⟩, h4⟩
      have h5 : r ≤ t := by
        by_contra h6
        exact (by simpa using (hSE h4).2 : ∀ s < r, ω ∉ ent s) t (not_le.1 h6) (hHE t h2)
      exact ⟨t, ⟨h2, by simpa only [hent', h5, ite_true] using h4⟩, h3⟩
    · gcongr
      refine Set.iUnion_subset fun t ω h2 => ?_
      by_cases h : r ≤ t
      · simpa only [hent', h, ite_true] using h2
      · simp [hent', h] at h2
  · intro t
    have h2 := BlindRace.cond_local (μ := μ) (H t ∩ ent' t) (H t) (ent' t) ((hH' t).inter (F.le _ _ (hS' t))) (hH' t)
      (hS' t) (by rw [Set.inter_assoc, Set.inter_self])
    have h3 := BlindRace.cond_local (μ := μ) (C t \ (H t ∩ ent' t)) (C t \ H t) (ent' t)
      ((hC' t).diff ((hH' t).inter (F.le _ _ (hS' t)))) ((hC' t).diff (hH' t)) (hS' t) (by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto)
    filter_upwards [hrace t, h2, h3] with ω h4 h5 h6 h7 h8
    rw [h5 h7, h6 h7]
    have h9 : r ≤ t := by by_contra h; simp [hent', h] at h7
    have h10 : ω ∈ S := by simpa only [hent', h9, ite_true] using h7
    refine h4 (hmono h9 (hSE h10).1) fun s hs => ⟨(h8 s hs).1, fun h11 => ?_⟩
    by_cases h12 : r ≤ s
    · exact (h8 s hs).2 ⟨h11, by simpa only [hent', h12, ite_true] using h10⟩
    · exact (by simpa using (hSE h10).2 : ∀ s < r, ω ∉ ent s) s (not_le.1 h12) (hHE s h11)

/-- (helper) The clause on removal with the units that ever enter counted one by one. -/
theorem removal_units [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → ℕ → Set Ω)
    (hent : ∀ j t, MeasurableSet[F t] (ent j t)) (hH : ∀ j t, MeasurableSet[F (t + 1)] (H j t))
    (hC : ∀ j t, MeasurableSet[F (t + 1)] (C j t)) (hHE : ∀ j t, H j t ⊆ ent j t) (η κ : ℕ → ℝ) (ρ : ℝ)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hrace : ∀ j t, ∀ᵐ ω ∂μ, ω ∈ ent j t → (∀ s < t, ω ∉ C j s ∧ ω ∉ H j s) →
      κ t * (μ⟦H j t|F t⟧) ω ≤ η t * (μ⟦C j t \ H j t|F t⟧) ω) :
    μ (⋃ j, harmsUnremoved (H j) (C j)) ≤ ENNReal.ofReal ρ * ∫⁻ ω, ∑' j, (⋃ t, ent j t).indicator 1 ω ∂μ := by
  have h1 : ∀ j, MeasurableSet (⋃ t, ent j t) := fun j => MeasurableSet.iUnion fun t => F.le _ _ (hent j t)
  rw [lintegral_tsum fun j => (measurable_one.indicator (h1 j)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  rw [lintegral_indicator_one (h1 j)]
  exact one_unit_le F (ent j) (H j) (C j) (hent j) (hH j) (hC j) (hHE j) η κ ρ hη hκ hρ (hrace j)

omit mΩ in
/-- **The number of units that ever enter (Proposition 10.18).** It is `N_0 + ∑_t B_t`: those in before round `0`, and
in each round `t` those that enter in it. -/
theorem units_entered (ent : ℕ → ℕ → Set Ω) (hmono : ∀ j, Monotone (ent j)) (ω : Ω) :
    ∑' j, (⋃ t, ent j t).indicator (1 : Ω → ℝ≥0∞) ω =
      ∑' j, (ent j 0).indicator 1 ω + ∑' t, ∑' j, (ent j (t + 1) \ ent j t).indicator 1 ω := by
  rw [tsum_comm (f := fun t j => (ent j (t + 1) \ ent j t).indicator (1 : Ω → ℝ≥0∞) ω), ← tsum_add]
  refine tsum_congr fun j => ?_
  by_cases h : ∃ t, ω ∈ ent j t
  · classical
    have h1 : ω ∈ ⋃ t, ent j t := Set.mem_iUnion.2 h
    rw [Set.indicator_of_mem h1]
    rcases Nat.eq_zero_or_pos (Nat.find h) with h2 | h2
    · have h3 : ω ∈ ent j 0 := h2 ▸ Nat.find_spec h
      have h4 : ∀ t, (ent j (t + 1) \ ent j t).indicator (1 : Ω → ℝ≥0∞) ω = 0 := fun t =>
        Set.indicator_of_notMem (fun h5 : ω ∈ ent j (t + 1) \ ent j t => h5.2 (hmono j (Nat.zero_le t) h3)) _
      simp [h4, h3]
    · have h3 : ω ∉ ent j 0 := Nat.find_min h h2
      rw [Set.indicator_of_notMem h3, zero_add, tsum_eq_single (Nat.find h - 1), Set.indicator_of_mem]
      · refine ⟨?_, Nat.find_min h (Nat.sub_lt h2 one_pos)⟩
        rw [Nat.sub_add_cancel h2]; exact Nat.find_spec h
      · intro t ht
        refine Set.indicator_of_notMem (fun h5 : ω ∈ ent j (t + 1) \ ent j t => ht ?_) _
        have h6 : Nat.find h ≤ t + 1 := Nat.find_min' h h5.1
        have h7 : t < Nat.find h := by
          by_contra h8
          exact h5.2 (hmono j (not_lt.1 h8) (Nat.find_spec h))
        omega
  · have h1 : ω ∉ ⋃ t, ent j t := fun h2 => h (Set.mem_iUnion.1 h2)
    push Not at h
    simp [h]

/-- **Units times the chance of each, with removal (Proposition 10.18), on any probability space.** Units are numbered
in any order. Unit `j` has entered by round `t` on `ent j t`, known before the round, and stays entered; `H j t` is a
harm by it in round `t` and `C j t` a finding that removes it. In every round in which unit `j` is present, not yet
removed, and has not yet harmed, its next attempt meets the premise of Proposition 7.19 given the whole past, other
units' outcomes included: `κ_t H ≤ η_t C`. If `η_t / (η_t + κ_t) ≤ ρ` for every `t`, the chance that any unit ever
harms before its removal is at most `ρ · E[N_0 + ∑_t B_t]`, with `N_0` the units in before round `0` and `B_t` those
that enter in round `t`. The number of units may be infinite, and nothing is asked of the dependence among them. -/
theorem removal_clause [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → ℕ → Set Ω)
    (hent : ∀ j t, MeasurableSet[F t] (ent j t)) (hmono : ∀ j, Monotone (ent j))
    (hH : ∀ j t, MeasurableSet[F (t + 1)] (H j t))
    (hC : ∀ j t, MeasurableSet[F (t + 1)] (C j t)) (hHE : ∀ j t, H j t ⊆ ent j t) (η κ : ℕ → ℝ) (ρ : ℝ)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hrace : ∀ j t, ∀ᵐ ω ∂μ, ω ∈ ent j t → (∀ s < t, ω ∉ C j s ∧ ω ∉ H j s) →
      κ t * (μ⟦H j t|F t⟧) ω ≤ η t * (μ⟦C j t \ H j t|F t⟧) ω) :
    μ (⋃ j, harmsUnremoved (H j) (C j)) ≤ ENNReal.ofReal ρ *
      ∫⁻ ω, ∑' j, (ent j 0).indicator 1 ω + ∑' t, ∑' j, (ent j (t + 1) \ ent j t).indicator 1 ω ∂μ := by
  simpa only [units_entered ent hmono] using removal_units F ent H C hent hH hC hHE η κ ρ hη hκ hρ hrace

/-- **The lines multiply in the dose channel, with removal (Proposition 10.22(d)).** Line 2 bounds a round's dose:
given the past, unit `j` harms in round `t` with chance at most `η_t = γ_t ι θ_t` times the chance `a j t` that it
attempts (`γ` the potency, `ι` the bound on the chance that an attempt escapes the checks, `θ` the exposure limit).
Line 3 catches: given the past, the unit is removed without a harm with chance at least `κ_t` times that of an
attempt. Both are asked given every history in which the unit is present, not removed, and has not harmed, so also
where the other lines have failed; nothing else is asked of the dependence. The chance that any unit ever harms before
its removal is then at most `ρ · E[N_0 + ∑_t B_t]`, the expected number of entries (line 1) times the bound for each
unit, `ρ ≥ η_t / (η_t + κ_t)`. -/
theorem lines_multiply_dose [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → ℕ → Set Ω)
    (hent : ∀ j t, MeasurableSet[F t] (ent j t)) (hmono : ∀ j, Monotone (ent j))
    (hH : ∀ j t, MeasurableSet[F (t + 1)] (H j t))
    (hC : ∀ j t, MeasurableSet[F (t + 1)] (C j t)) (hHE : ∀ j t, H j t ⊆ ent j t) (γ θ κ : ℕ → ℝ) (ι ρ : ℝ)
    (hγ : ∀ t, 0 ≤ γ t * ι * θ t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, γ t * ι * θ t / (γ t * ι * θ t + κ t) ≤ ρ)
    (a : ℕ → ℕ → Ω → ℝ)
    (hexp : ∀ j t, ∀ᵐ ω ∂μ, ω ∈ ent j t → (∀ s < t, ω ∉ C j s ∧ ω ∉ H j s) →
      (μ⟦H j t|F t⟧) ω ≤ γ t * ι * θ t * a j t ω)
    (hcatch : ∀ j t, ∀ᵐ ω ∂μ, ω ∈ ent j t → (∀ s < t, ω ∉ C j s ∧ ω ∉ H j s) →
      κ t * a j t ω ≤ (μ⟦C j t \ H j t|F t⟧) ω) :
    μ (⋃ j, harmsUnremoved (H j) (C j)) ≤ ENNReal.ofReal ρ *
      ∫⁻ ω, ∑' j, (ent j 0).indicator 1 ω + ∑' t, ∑' j, (ent j (t + 1) \ ent j t).indicator 1 ω ∂μ := by
  refine removal_clause F ent H C hent hmono hH hC hHE (fun t => γ t * ι * θ t) κ ρ hγ hκ hρ fun j t => ?_
  filter_upwards [hexp j t, hcatch j t] with ω h1 h2 h3 h4
  calc κ t * (μ⟦H j t|F t⟧) ω ≤ κ t * (γ t * ι * θ t * a j t ω) := mul_le_mul_of_nonneg_left (h1 h3 h4) (hκ t).le
    _ = γ t * ι * θ t * (κ t * a j t ω) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 h3 h4) (hγ t)


end Veil.PresentCount
