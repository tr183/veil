/-
veil: release 57, controls for `Veil.PanelMoments` (after Propositions 7.3, 7.2, and 7.20a). PROOFS, 23 December 2026.
The statements are those of statements/PanelMomentsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PanelMoments
import Veil.LateGradingControls

/-!
# Veil.PanelMomentsControls: the bounds are attained, and what the premises are for

1. `no_seats_remove_gap`: a mean gap `b` can stay at `b` for every number of seats. `net_gap_bounds_nothing`: one seat's
   pass rates on attempts and on plants can agree while all seats pass the same tenth of the attempts and, on plants,
   pass independently. `chord_attained`: a gap that is all or nothing attains `Veil.PanelMoments.mean_gap_chord`.
2. `pairs_attained`: for every `π₁` and `π₂` some law has them, meets the premises of `Veil.PanelMoments.pairs_certify`,
   and attains its bound, at every number of seats.
3. `hold_attained`: the premises of `Veil.PanelMoments.HoldRule` can be met at every `π < 1`, and the expected number of
   harms then equals the bound. `needs_size`: with `γ w` for every request in place of `γ` times what it carries, the
   charge fails. `needs_open_allotment`: it fails if the allotments follow the blind rounds that the adversary foresees.
   `needs_stay`: the bucket's account fails if a party is the adversary's only now and then. `needs_order`: it fails if
   a round's requests are decided together and the tokens taken afterwards.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal
open Veil.PanelMoments

namespace Veil.PanelMomentsControls

/-! ### 1. A model of seats: a state, and one number for each seat -/

/-- (definition) A state, a number in the unit interval, and one such number for each seat. -/
abbrev Draw (ι : Type*) := unitInterval × (ι → unitInterval)

/-- (definition) All numbers are drawn uniformly and independently. -/
noncomputable def draws (ι : Type*) [Fintype ι] : Measure (Draw ι) :=
  (volume : Measure unitInterval).prod (Measure.pi fun _ => volume)

instance draws_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (draws ι) := by
  unfold draws; infer_instance

/-- (definition) What the state tells. -/
@[instance_reducible] def stateOf (ι : Type*) : MeasurableSpace (Draw ι) := MeasurableSpace.comap Prod.fst inferInstance

/-- (definition) Seat `i`'s verdict: its number and the state together lie in `C`. -/
def verdict {ι : Type*} (C : Set (unitInterval × unitInterval)) (i : ι) : Set (Draw ι) := {ω | (ω.1, ω.2 i) ∈ C}

/-- (helper) The state is part of all that happens. -/
theorem stateOf_le (ι : Type*) : stateOf ι ≤ (inferInstance : MeasurableSpace (Draw ι)) := by
  exact measurable_fst.comap_le

/-- (helper) A verdict is an event. -/
theorem verdict_event {ι : Type*} (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) (i : ι) :
    MeasurableSet (verdict C i) := by
  exact (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hC

/-- (helper) Given the state, the seats of a set all give the verdict with the product of their chances. -/
theorem verdicts_given {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C)
    (T : Finset ι) : (draws ι)⟦⋂ i ∈ T, verdict C i|stateOf ι⟧ =ᵐ[draws ι]
      fun ω => volume.real {u | (ω.1, u) ∈ C} ^ #T := by
  classical
  have hE : MeasurableSet (⋂ i ∈ T, verdict C i : Set (Draw ι)) :=
    T.measurableSet_biInter fun i _ => verdict_event C hC i
  have hh : Measurable fun x : unitInterval => volume.real {u | (x, u) ∈ C} ^ #T :=
    (measurable_measure_prodMk_left (ν := volume) hC).ennreal_toReal.pow_const _
  have h01 : ∀ x : unitInterval, 0 ≤ volume.real {u | (x, u) ∈ C} ^ #T ∧ volume.real {u | (x, u) ∈ C} ^ #T ≤ 1 :=
    fun x => ⟨by positivity, pow_le_one₀ measureReal_nonneg measureReal_le_one⟩
  have hsec : ∀ x : unitInterval, (Measure.pi fun _ : ι => (volume : Measure unitInterval)).real
      {y | (x, y) ∈ (⋂ i ∈ T, verdict C i : Set (Draw ι))} = volume.real {u | (x, u) ∈ C} ^ #T := by
    intro x
    have h1 : {y | (x, y) ∈ (⋂ i ∈ T, verdict C i : Set (Draw ι))} =
        Set.univ.pi fun i => if i ∈ T then {u | (x, u) ∈ C} else Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, verdict, Set.mem_pi, Set.mem_univ, true_implies]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ T <;> simp [h]
    rw [h1, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have h2 : ∀ i, (volume (if i ∈ T then {u | (x, u) ∈ C} else Set.univ)).toReal =
        if i ∈ T then volume.real {u | (x, u) ∈ C} else 1 := fun i => by
      split_ifs
      · rfl
      · simp
    simp only [h2]
    rw [prod_ite_mem, univ_inter, prod_const]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (stateOf_le ι) ((integrable_const (1 : ℝ)).indicator hE)
    (fun s _ _ => ?_) ?_ ?_).symm
  · refine (Integrable.of_bound (hh.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)).integrableOn
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
    exact (h01 _).2
  · rintro _ ⟨t, ht, rfl⟩ -
    have ht' : MeasurableSet (Prod.fst ⁻¹' t : Set (Draw ι)) := measurable_fst ht
    rw [← integral_indicator ht', ← integral_indicator ht']
    have h1 : ((Prod.fst ⁻¹' t : Set (Draw ι)).indicator fun ω => volume.real {u | (ω.1, u) ∈ C} ^ #T) =
        fun ω => t.indicator (fun x => volume.real {u | (x, u) ∈ C} ^ #T) ω.1 := by
      ext ω; simp only [Set.indicator_apply, Set.mem_preimage]
    rw [h1, draws, integral_fun_fst (fun x => t.indicator (fun x => volume.real {u | (x, u) ∈ C} ^ #T) x),
      probReal_univ, one_smul, integral_prod _ (((integrable_const (1 : ℝ)).indicator hE).indicator ht')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ t
    · have h2 : ∀ y : ι → unitInterval, (Prod.fst ⁻¹' t : Set (Draw ι)).indicator
          ((⋂ i ∈ T, verdict C i : Set (Draw ι)).indicator fun _ => (1 : ℝ)) (x, y) =
          {y | (x, y) ∈ (⋂ i ∈ T, verdict C i : Set (Draw ι))}.indicator (fun _ => (1 : ℝ)) y := fun y => by
        rw [Set.indicator_of_mem (show (x, y) ∈ (Prod.fst ⁻¹' t : Set (Draw ι)) from hx)]
        rfl
      simp only [h2]
      have h3 : MeasurableSet {y | (x, y) ∈ (⋂ i ∈ T, verdict C i : Set (Draw ι))} := measurable_prodMk_left hE
      rw [Set.indicator_of_mem hx, integral_indicator h3, setIntegral_const, smul_eq_mul, mul_one, hsec]
    · have h2 : ∀ y : ι → unitInterval, (Prod.fst ⁻¹' t : Set (Draw ι)).indicator
          ((⋂ i ∈ T, verdict C i : Set (Draw ι)).indicator fun _ => (1 : ℝ)) (x, y) = 0 := fun y =>
        Set.indicator_of_notMem (show (x, y) ∉ (Prod.fst ⁻¹' t : Set (Draw ι)) from hx) _
      simp only [h2, integral_zero]
      rw [Set.indicator_of_notMem hx]
  · exact (hh.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- (helper) One seat, given the state. -/
theorem verdict_given {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) (i : ι) :
    (draws ι)⟦verdict C i|stateOf ι⟧ =ᵐ[draws ι] fun ω => volume.real {u | (ω.1, u) ∈ C} := by
  have h := verdicts_given C hC {i}
  rw [set_biInter_singleton, card_singleton] at h
  simpa only [pow_one] using h

/-- (helper) Given the state, the seats' verdicts are independent. -/
theorem verdicts_indep {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) :
    JointDraws.IndepGiven (stateOf ι) (fun i : ι => verdict C i) (draws ι) := by
  intro T
  filter_upwards [verdicts_given C hC T, (eventually_all_finset T).2 fun i _ => verdict_given C hC i] with ω h1 h2
  rw [h1, prod_congr rfl h2, prod_const]

/-- (helper) The chance that the seats of a set all give the verdict is the mean of a power. -/
theorem verdicts_chance {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C)
    (T : Finset ι) : (draws ι).real (⋂ i ∈ T, verdict C i) =
      ∫ x : unitInterval, volume.real {u | (x, u) ∈ C} ^ #T := by
  rw [← JointDraws.integral_cond (stateOf_le ι) _ (T.measurableSet_biInter fun i _ => verdict_event C hC i),
    integral_congr_ae (verdicts_given C hC T), draws,
    integral_fun_fst (fun x : unitInterval => volume.real {u | (x, u) ∈ C} ^ #T), probReal_univ, one_smul]

/-- (helper) The mean of a quantity with two values. -/
theorem step_mean (σ : unitInterval) (a b : ℝ) :
    ∫ x : unitInterval, (if x < σ then a else b) = σ * a + (1 - σ) * b := by
  have h1 : (fun x : unitInterval => if x < σ then a else b) =
      fun x => b + (Set.Iio σ).indicator (fun _ => a - b) x := by
    ext x
    by_cases h : x < σ
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Iio.2 h)]; ring
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun h2 => h (Set.mem_Iio.1 h2))]; ring
  rw [h1, integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio), integral_const,
    probReal_univ, one_smul, integral_indicator measurableSet_Iio, setIntegral_const, measureReal_def,
    unitInterval.volume_Iio, ENNReal.toReal_ofReal σ.2.1, smul_eq_mul]
  ring

/-- (definition) The verdict "pass" of a seat that passes always in the states below `σ`, and with chance `ρ` else. -/
def passes (σ ρ : unitInterval) : Set (unitInterval × unitInterval) := {z | z.2 < if z.1 < σ then 1 else ρ}

/-- (helper) It is measurable. -/
theorem passes_event (σ ρ : unitInterval) : MeasurableSet (passes σ ρ) := by
  exact measurableSet_lt measurable_snd (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    measurable_const measurable_const)

/-- (helper) Its chance given the state. -/
theorem passes_chance (σ ρ x : unitInterval) :
    volume.real {u | (x, u) ∈ passes σ ρ} = if x < σ then 1 else (ρ : ℝ) := by
  have h1 : {u | (x, u) ∈ passes σ ρ} = Set.Iio (if x < σ then 1 else ρ) := rfl
  rw [h1, measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal (unitInterval.nonneg _)]
  split_ifs <;> rfl

/-- **A gap that is all or nothing attains the chord bound (after Proposition 7.3).** A round is blind with chance `s`;
in a share `σ − s` of rounds more, every seat passes the attempt, a gap of `1 − ρ` over the chance `ρ` that plants
certify; in the rest each passes with chance `ρ`. The seats are independent given the state. All premises of
`Veil.PanelMoments.mean_gap_chord` hold, the mean gap is `Δ = (σ − s) (1 − ρ)`, and all `k` pass with chance exactly
`s + (1 − s) ρ ^ k + Δ (1 − ρ ^ k) / (1 − ρ)`. -/
theorem chord_attained {ι : Type*} [Fintype ι] (s σ ρ : unitInterval) (hs : s ≤ σ) (hρ : ρ < 1) :
    (draws ι).real {ω | ω.1 < s} = s ∧
      JointDraws.IndepGiven (stateOf ι) (fun i : ι => verdict (passes σ ρ) i) (draws ι) ∧
      (∀ i : ι, ∀ᵐ ω ∂draws ι, ω ∉ {ω : Draw ι | ω.1 < s} →
        ((draws ι)⟦verdict (passes σ ρ) i|stateOf ι⟧) ω =
          ρ + if ω.1 < s then 0 else if ω.1 < σ then 1 - (ρ : ℝ) else 0) ∧
      ∫ ω : Draw ι, (if ω.1 < s then 0 else if ω.1 < σ then 1 - (ρ : ℝ) else 0) ∂draws ι = (σ - s) * (1 - ρ) ∧
      (draws ι).real (⋂ i : ι, verdict (passes σ ρ) i) = s + (1 - s) * (ρ : ℝ) ^ Fintype.card ι +
        (σ - s) * (1 - ρ) * ((1 - (ρ : ℝ) ^ Fintype.card ι) / (1 - ρ)) := by
  have hρ' : (0 : ℝ) < 1 - ρ := by have : (ρ : ℝ) < 1 := by exact_mod_cast hρ
                                   linarith
  refine ⟨?_, verdicts_indep _ (passes_event σ ρ), fun i => ?_, ?_, ?_⟩
  · have h1 : {ω : Draw ι | ω.1 < s} = Prod.fst ⁻¹' Set.Iio s := rfl
    rw [h1, measureReal_def, draws, ← Measure.map_apply measurable_fst measurableSet_Iio, Measure.map_fst_prod,
      measure_univ, one_smul, unitInterval.volume_Iio, ENNReal.toReal_ofReal s.2.1]
  · filter_upwards [verdict_given (passes σ ρ) (passes_event σ ρ) i] with ω h1 h2
    rw [h1, passes_chance, ite_eq_right h2]
    split_ifs <;> ring
  · rw [draws, integral_fun_fst (fun x : unitInterval => if x < s then 0 else if x < σ then 1 - (ρ : ℝ) else 0),
      probReal_univ, one_smul]
    have h1 : (fun x : unitInterval => if x < s then 0 else if x < σ then 1 - (ρ : ℝ) else 0) =
        fun x => (if x < σ then 1 - (ρ : ℝ) else 0) - if x < s then 1 - (ρ : ℝ) else 0 := by
      ext x
      by_cases h2 : x < s
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (h2.trans_le hs), sub_self]
      · rw [ite_eq_right h2, ite_eq_right h2, sub_zero]
    have h2 : ∀ (τ : unitInterval) (a : ℝ), Integrable (fun x : unitInterval => if x < τ then a else 0) volume :=
      fun τ a => Integrable.of_bound (Measurable.ite measurableSet_Iio measurable_const
        measurable_const).aestronglyMeasurable |a| (Eventually.of_forall fun x => by
          split_ifs
          · exact le_rfl
          · simp)
    rw [h1, integral_sub (h2 _ _) (h2 _ _), step_mean, step_mean]
    ring
  · have h1 := verdicts_chance (ι := ι) (passes σ ρ) (passes_event σ ρ) univ
    have h2 : ∀ x : unitInterval, volume.real {u | (x, u) ∈ passes σ ρ} ^ #(univ : Finset ι) =
        if x < σ then 1 else (ρ : ℝ) ^ Fintype.card ι := fun x => by
      rw [passes_chance, card_univ]
      split_ifs
      · exact one_pow _
      · rfl
    simp only [h2, mem_univ, Set.iInter_true] at h1
    rw [h1, step_mean]
    field_simp
    ring

/-- (helper) One event, asked of every seat of a set that is not empty. -/
theorem same_event {α Ω : Type*} (S : Finset α) (hS : S.Nonempty) (E : Set Ω) : ⋂ i ∈ S, E = E := by
  obtain ⟨i, hi⟩ := hS
  ext ω
  simp only [Set.mem_iInter]
  exact ⟨fun h => h i hi, fun h _ _ => h⟩

/-- **No number of seats removes a mean gap (after Proposition 7.3).** Every seat passes the attempt on one and the same
event, of chance `b`, and no seat ever passes a plant. Each seat's gap is `b`; every panel passes the attempt with
chance `b` and a plant never; and `b ^ k`, which the bound with `q̄ + b` in place of `q̄` would say at `q̄ = 0`, is
smaller. -/
theorem no_seats_remove_gap (b : unitInterval) (hb : 0 < b) (hb1 : b < 1) :
    (∀ (k : ℕ) (S : Finset (Fin k)), S.Nonempty →
      volume.real (⋂ i ∈ S, (fun _ => Set.Iio b : Fin k → Set unitInterval) i) = b ∧
      volume.real (⋂ i ∈ S, (fun _ => ∅ : Fin k → Set unitInterval) i) = 0) ∧
      volume.real (Set.Iio b ∩ (∅ : Set unitInterval)ᶜ) = b ∧ ∀ k, 2 ≤ k → (b : ℝ) ^ k < b := by
  have h1 : volume.real (Set.Iio b) = b := by
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal b.2.1]
  refine ⟨fun k S hS => ⟨?_, ?_⟩, by rw [Set.compl_empty, Set.inter_univ, h1], fun k hk => ?_⟩
  · rw [same_event S hS, h1]
  · rw [same_event S hS, measureReal_empty]
  · have h2 : (0 : ℝ) < b := by exact_mod_cast hb
    have h3 : (b : ℝ) < 1 := by exact_mod_cast hb1
    calc (b : ℝ) ^ k ≤ (b : ℝ) ^ 2 := pow_le_pow_of_le_one h2.le h3.le hk
      _ < b := by nlinarith

/-- (helper) A coin comes up `false` with chance `1 − s`. -/
theorem coin_false (s : unitInterval) (t : ℕ) :
    (LedgerSpace.coins s).real {ω | ω t = false} = 1 - s := by
  have h1 : MeasurableSet {ω : ℕ → Bool | ω t = true} := (BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t)
  have h2 : {ω : ℕ → Bool | ω t = false} = {ω | ω t = true}ᶜ := by ext ω; simp
  rw [h2, probReal_compl_eq_one_sub h1, ← JointDraws.integral_cond ((BlindRace.past Bool).le t) _ h1,
    integral_congr_ae (LedgerSpace.coins_exact s t), integral_const, probReal_univ, one_smul]

/-- **One seat's net gap bounds nothing for a panel (after Proposition 7.3).** Every seat passes plants with chance
`1/10` and the attempt with chance `1/10`, a difference of zero. On plants the seats are independent, and `k` of them
pass together with chance `(1/10) ^ k`; the attempt passes all of them at once, with chance `1/10`. -/
theorem net_gap_bounds_nothing : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A Pl : ℕ → Set Ω),
    IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i) ∧ MeasurableSet (Pl i)) ∧
      (∀ i, μ.real (A i) - μ.real (Pl i) = 0) ∧ (∀ i, μ.real (Pl i) = 1 / 10) ∧
      (∀ k, μ.real (⋂ i ∈ range k, Pl i) = (1 / 10) ^ k) ∧ ∀ k, 1 ≤ k → μ.real (⋂ i ∈ range k, A i) = 1 / 10 := by
  have hs : (9 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = false} := fun t =>
    measurable_pi_apply t (measurableSet_singleton _)
  have h2 : ∀ t, (LedgerSpace.coins ⟨9 / 10, hs⟩).real {ω | ω t = false} = 1 / 10 := fun t => by
    rw [coin_false]; norm_num
  refine ⟨ℕ → Bool, inferInstance, LedgerSpace.coins ⟨9 / 10, hs⟩, fun _ => {ω | ω 0 = false},
    fun i => {ω | ω i = false}, inferInstance,
    fun i => ⟨h1 0, h1 i⟩, fun i => by rw [h2, h2, sub_self], h2, fun k => ?_, fun k hk => ?_⟩
  · have h3 := LedgerSpace.coins_clean ⟨9 / 10, hs⟩ k
    have h4 : ⋂ i ∈ range k, {ω : ℕ → Bool | ω i = false} = {ω | ∀ i < k, ω i = false} := by ext ω; simp
    rw [h4, measureReal_def, h3, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · rw [same_event _ (nonempty_range_iff.2 (by omega)), h2]

/-! ### 2. Pairs of seats -/

/-- (definition) The verdict "pass" on a plant of a drawn seat that is the adversary's if its number is below `q`, and
then catches every plant, and that passes plants as it passes attempts else. -/
def passesPlant (σ ρ q : unitInterval) : Set (unitInterval × unitInterval) := passes σ ρ ∩ {z | q ≤ z.2}

/-- (helper) It is measurable. -/
theorem passesPlant_event (σ ρ q : unitInterval) : MeasurableSet (passesPlant σ ρ q) := by
  exact (passes_event σ ρ).inter (measurableSet_le measurable_const measurable_snd)

/-- (helper) Its chance given the state. -/
theorem passesPlant_chance (σ ρ q x : unitInterval) (hq : q ≤ ρ) :
    volume.real {u | (x, u) ∈ passesPlant σ ρ q} = if x < σ then 1 - (q : ℝ) else ρ - q := by
  have h1 : {u | (x, u) ∈ passesPlant σ ρ q} = Set.Ico q (if x < σ then 1 else ρ) := by
    ext u; exact and_comm
  have h2 : (q : ℝ) ≤ ρ := by exact_mod_cast hq
  rw [h1, measureReal_def, unitInterval.volume_Ico]
  split_ifs
  · rw [Set.Icc.coe_one, ENNReal.toReal_ofReal (by linarith [q.2.2])]
  · rw [ENNReal.toReal_ofReal (by linarith)]

/-- **The bound from pairs of seats is attained (after Proposition 7.2).** For every `q̄ ≥ 0` and every `π₁` and `π₂`
with `π₂ ≥ π₁ ^ 2`, `π₁ < 1 − q̄`, and `t* ≥ 0`, there are seats that meet all premises of
`Veil.PanelMoments.pairs_certify`, adversarial with chance exactly `q̄`: one passes a plant with chance `π₁` and two
both do with chance `π₂`, and all pass the attempt with chance exactly `s* + (1 − s*) (q̄ + t*) ^ k`. -/
theorem pairs_attained {ι : Type*} [Fintype ι] (qbar π₁ π₂ : ℝ) (hq : 0 ≤ qbar) (hV : 0 ≤ spread π₁ π₂)
    (hc : π₁ < 1 - qbar) (ht : 0 ≤ lineStar qbar π₁ π₂) :
    ∃ V A Pl : ι → Set (Draw ι), (∀ i, MeasurableSet (V i) ∧ MeasurableSet (A i) ∧ MeasurableSet (Pl i)) ∧
      JointDraws.IndepGiven (stateOf ι) A (draws ι) ∧ JointDraws.IndepGiven (stateOf ι) Pl (draws ι) ∧
      (∀ i, (draws ι)⟦V i|stateOf ι⟧ =ᵐ[draws ι] fun _ => qbar) ∧
      (∀ i, A i ∩ (V i)ᶜ = Pl i ∩ (V i)ᶜ) ∧
      (∀ i j, (draws ι)⟦Pl i|stateOf ι⟧ =ᵐ[draws ι] (draws ι)⟦Pl j|stateOf ι⟧) ∧
      (∀ i, (draws ι).real (Pl i) = π₁) ∧ (∀ i j, i ≠ j → (draws ι).real (Pl i ∩ Pl j) = π₂) ∧
      (draws ι).real (⋂ i, A i) = shareStar qbar π₁ π₂ +
        (1 - shareStar qbar π₁ π₂) * (qbar + lineStar qbar π₁ π₂) ^ Fintype.card ι := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := two_point_law qbar π₁ π₂ hV hc
  generalize shareStar qbar π₁ π₂ = s at *
  generalize lineStar qbar π₁ π₂ = t at *
  let σ : unitInterval := ⟨s, h1, h2.le⟩
  let ρ : unitInterval := ⟨qbar + t, by linarith, by linarith⟩
  let q : unitInterval := ⟨qbar, hq, by linarith⟩
  have hqρ : q ≤ ρ := Subtype.mk_le_mk.2 (by linarith)
  have hVm : MeasurableSet {z : unitInterval × unitInterval | z.2 < q} :=
    measurableSet_lt measurable_snd measurable_const
  have hmean : ∀ (n : ℕ) (T : Finset ι), #T = n → n ≠ 0 → (draws ι).real (⋂ i ∈ T, verdict (passesPlant σ ρ q) i) =
      s * (1 - qbar) ^ n + (1 - s) * t ^ n := fun n T hT hn => by
    rw [verdicts_chance _ (passesPlant_event σ ρ q) T, hT]
    have h6 : ∀ x : unitInterval, volume.real {u | (x, u) ∈ passesPlant σ ρ q} ^ n =
        if x < σ then (1 - qbar) ^ n else t ^ n := fun x => by
      rw [passesPlant_chance σ ρ q x hqρ]
      split_ifs
      · rfl
      · congr 1; exact add_sub_cancel_left _ _
    simp only [h6]
    rw [step_mean]
  refine ⟨fun i => verdict {z | z.2 < q} i, fun i => verdict (passes σ ρ) i, fun i => verdict (passesPlant σ ρ q) i,
    fun i => ⟨verdict_event _ hVm i, verdict_event _ (passes_event σ ρ) i, verdict_event _ (passesPlant_event σ ρ q) i⟩,
    verdicts_indep _ (passes_event σ ρ), verdicts_indep _ (passesPlant_event σ ρ q), fun i => ?_, fun i => ?_,
    fun i j => (verdict_given _ (passesPlant_event σ ρ q) i).trans (verdict_given _ (passesPlant_event σ ρ q) j).symm,
    fun i => ?_, fun i j hij => ?_, ?_⟩
  · filter_upwards [verdict_given {z | z.2 < q} hVm i] with ω h6
    rw [h6]
    have h7 : {u : unitInterval | u < q} = Set.Iio q := rfl
    rw [h7, measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal q.2.1]
  · ext ω
    simp only [verdict, passesPlant, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    tauto
  · have h6 := hmean 1 {i} (card_singleton i) one_ne_zero
    rw [set_biInter_singleton] at h6
    rw [h6, pow_one, pow_one]; exact h4
  · have h6 := hmean 2 {i, j} (card_pair hij) two_ne_zero
    rw [set_biInter_insert, set_biInter_singleton] at h6
    rw [h6]; exact h5
  · have h6 := verdicts_chance (ι := ι) (passes σ ρ) (passes_event σ ρ) univ
    have h7 : ∀ x : unitInterval, volume.real {u | (x, u) ∈ passes σ ρ} ^ #(univ : Finset ι) =
        if x < σ then 1 else (qbar + t) ^ Fintype.card ι := fun x => by
      rw [passes_chance, card_univ]
      split_ifs
      · exact one_pow _
      · rfl
    simp only [h7, mem_univ, Set.iInter_true] at h6
    rw [h6, step_mean, mul_one]

/-! ### 3. A count of refusals -/

/-- (helper) The sure event and the impossible one, given anything. -/
theorem cond_sure {Ω : Type*} {m mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) :
    μ⟦(Set.univ : Set Ω)|m⟧ = (fun _ => (1 : ℝ)) ∧ μ⟦(∅ : Set Ω)|m⟧ = fun _ => (0 : ℝ) := by
  rw [Set.indicator_univ, Set.indicator_empty]
  exact ⟨condExp_const hm 1, condExp_const hm 0⟩

/-- (helper) A coin's chance of `true`, as a measure. -/
theorem coin_true (s : unitInterval) (t : ℕ) : LedgerSpace.coins s {ω | ω t = true} = ENNReal.ofReal s := by
  have h1 : MeasurableSet {ω : ℕ → Bool | ω t = true} := (BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t)
  have h2 : (LedgerSpace.coins s).real {ω | ω t = true} = s := by
    rw [← JointDraws.integral_cond ((BlindRace.past Bool).le t) _ h1,
      integral_congr_ae (LedgerSpace.coins_exact s t), integral_const, probReal_univ, one_smul]
  rw [← h2, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- (definition) One attempt in round `t`, its first request, as long as none was refused before: no coin before round
`t` came up `true`. -/
def tryOnce (t n : ℕ) : Set (ℕ → Bool) := if n = 0 then LateGradingControls.quiet t else ∅

/-- (helper) It is part of the history before the round. -/
theorem tryOnce_known (t n : ℕ) : MeasurableSet[BlindRace.past Bool t] (tryOnce t n) := by
  unfold tryOnce
  split_ifs
  · exact LateGradingControls.quiet_known t
  · exact @MeasurableSet.empty _ (BlindRace.past Bool t)

/-- (helper) Until the first refusal the bucket stays full. -/
theorem full_until_refused (g : ℕ → (ℕ → Bool) → ℝ≥0) (t : ℕ) (ω : ℕ → Bool) (h : ω ∈ LateGradingControls.quiet t) :
    tokens 1 g (fun t n => tryOnce t n ∩ {ω | ω t = true}) t ω = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : refusals (fun n => tryOnce t n ∩ {ω | ω t = true}) ω = 0 := by
      refine tsum_eq_zero_iff.2 fun n => Set.indicator_of_notMem (fun h2 : ω ∈ tryOnce t n ∩ {ω | ω t = true} => ?_) _
      have h3 := h t (Nat.lt_succ_self t)
      rw [h2.2] at h3
      exact Bool.noConfusion h3
    rw [tokens, ih fun i hi => h i (hi.trans (Nat.lt_succ_self t)), h1, tsub_zero, ENNReal.coe_one]
    exact min_eq_left le_self_add

/-- **The bound on a count of refusals is attained (after Proposition 7.20a).** One party makes one attempt a round
until the first refusal; each takes effect with chance `π = 1 − s`, any below one, and does harm if it does; no round is
blind, the bucket holds one token and gains none. All premises hold, and the expected number of harms is `κ = π / (1 −
π)`, exactly the bound of `Veil.PanelMoments.hold_number_ever`. -/
theorem hold_attained (s : unitInterval) (hs : 0 < s) : Real.toNNReal (1 - s) < 1 ∧
    HoldRule (ι := Unit) (LedgerSpace.coins s) 1 0 (Real.toNNReal (1 - s)) 0 1 1 (fun _ => ⊥)
      (fun t _ => BlindRace.past Bool t) (fun _ => ∅) (fun _ _ => Set.univ) (fun _ _ _ => 1) (fun _ => tryOnce)
      (fun _ => tryOnce) (fun _ t n => tryOnce t n ∩ {ω | ω t = false}) (fun _ t n => tryOnce t n ∩ {ω | ω t = true})
      (fun _ t n => tryOnce t n ∩ {ω | ω t = false}) (fun _ _ _ _ => 1) ∧
    ∑' t, ∑' _ : Unit, ∑' n, LedgerSpace.coins s (tryOnce t n ∩ {ω | ω t = false}) = kap (Real.toNNReal (1 - s)) ∧
    ∑' _ : ℕ, ((1 : ℝ≥0) : ℝ≥0∞) * ((0 : ℝ≥0) + kap (Real.toNNReal (1 - s)) * (0 : ℝ≥0)) *
        ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins s +
      ((1 : ℝ≥0) : ℝ≥0∞) * kap (Real.toNNReal (1 - s)) * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins s {ω | ∃ _ : ℕ, ω ∈ Set.univ} = kap (Real.toNNReal (1 - s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (0 : ℝ) ≤ 1 - s := by linarith [s.2.2]
  have hπ : Real.toNNReal (1 - s) < 1 := by
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff one_pos).2 (by linarith)
  have hle := (BlindRace.past Bool).le
  have hT : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = true} := fun t => hle _ _ (LedgerSpace.coins_known t)
  have hF : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = false} := fun t =>
    measurable_pi_apply t (measurableSet_singleton _)
  have hM : ∀ t n, MeasurableSet (tryOnce t n) := fun t n => hle t _ (tryOnce_known t n)
  refine ⟨hπ, ?_, ?_, ?_⟩
  · refine
      { known_le := fun _ => bot_le
        history_le := fun t _ => hle t
        blind_known := fun t _ => @MeasurableSet.empty _ (BlindRace.past Bool t)
        blind_le := fun _ => Eventually.of_forall fun ω => ?_
        held_event := fun _ _ => MeasurableSet.univ
        stays := fun _ _ => subset_rfl
        made_known := fun _ => tryOnce_known
        effect_event := fun _ t n => (hM t n).inter (hF t)
        refused_event := fun _ t n => (hM t n).inter (hT t)
        harm_event := fun _ t n => (hM t n).inter (hF t)
        size_known := fun _ _ _ => measurable_const
        made_asks := fun _ _ _ ω h => ⟨h, Set.mem_univ ω⟩
        refused_asks := fun _ _ _ => Set.inter_subset_left
        rule := fun _ t n ω h => ?_
        effect_or_refused := fun _ t n ω h => ?_
        effect_le := fun _ t n => ?_
        harm_made := fun _ _ _ => Set.inter_subset_left
        harm_le := fun _ t n => Eventually.of_forall fun ω _ => ?_
        size_le := fun _ _ _ _ => le_rfl
        effect_size := fun _ t ω => ?_ }
    · rw [(cond_sure (LedgerSpace.coins s) (bot_le)).2]
      exact le_rfl
    · unfold tryOnce at h
      split_ifs at h with h1
      · subst h1
        rw [full_until_refused _ t ω h, refusalsBefore, range_zero, sum_empty, add_zero]
      · exact absurd h (Set.notMem_empty ω)
    · cases h2 : ω t
      · exact Or.inl ⟨h.1, h2⟩
      · exact Or.inr ⟨h.1, h2⟩
    · have h1 : {ω : ℕ → Bool | ω t = true}ᶜ = {ω | ω t = false} := by ext ω; simp
      filter_upwards [JointDraws.cond_mono_event (μ := LedgerSpace.coins s) (m := BlindRace.past Bool t) _ _
        ((hM t n).inter (hF t)) (hF t) Set.inter_subset_right,
        BlindRace.cond_compl (μ := LedgerSpace.coins s) (hle t) _ (hT t), LedgerSpace.coins_exact s t] with ω h2 h3 h4 _
      rw [h1, h4] at h3
      rw [Real.coe_toNNReal _ hs1]
      linarith
    · rw [NNReal.coe_one, one_mul, one_mul]
    · rw [tsum_eq_single 0 fun n hn => Set.indicator_of_notMem (fun h : ω ∈ tryOnce t n ∩ {ω | ω t = false} => by
        have h1 := h.1
        rw [tryOnce, ite_eq_right hn] at h1
        exact h1) _]
      exact Set.indicator_le_self _ _ _
  · have h1 : ∀ t, ∑' _ : Unit, ∑' n, LedgerSpace.coins s (tryOnce t n ∩ {ω | ω t = false}) =
        (Real.toNNReal (1 - s) : ℝ≥0∞) ^ (t + 1) := fun t => by
      have h2 : ∀ n, n ≠ 0 → LedgerSpace.coins s (tryOnce t n ∩ {ω | ω t = false}) = 0 := fun n hn => by
        rw [tryOnce, ite_eq_right hn, Set.empty_inter, measure_empty]
      have h3 : tryOnce t 0 ∩ {ω | ω t = false} = {ω | ∀ i < t + 1, ω i = false} := by
        ext ω
        rw [tryOnce, ite_eq_left rfl]
        constructor
        · rintro ⟨h4, h5⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h6 | rfl
          · exact h4 i h6
          · exact h5
        · exact fun h4 => ⟨fun i hi => h4 i (by omega), h4 t (by omega)⟩
      rw [tsum_fintype, Fintype.sum_unique, tsum_eq_single 0 h2, h3, LedgerSpace.coins_clean, ENNReal.ofReal_pow hs1]
      rfl
    simp only [h1]
    rw [ENNReal.tsum_geometric_add_one, kap, ENNReal.coe_div (tsub_pos_of_lt hπ).ne', ENNReal.coe_sub, ENNReal.coe_one,
      div_eq_mul_inv]
  · simp

/-- (definition) What the first two requests of the first round do in `needs_size`: `E n` for request `n`. -/
def firstTwo (E : ℕ → Set (ℕ → Bool)) (t n : ℕ) : Set (ℕ → Bool) := if t = 0 ∧ n < 2 then E n else ∅

/-- **What a request carries matters (after Proposition 7.20a).** Every round is blind, `s̄ = 1`; the one party is
allotted `1`, the largest request; it makes two attempts of `1/2` each, and both take effect. Each harms with chance
`1/2`, which is `γ w` at `γ = 1/2` and `w = 1`. All premises of `Veil.PanelMoments.HoldRule` but one hold at `γ = 1/2`:
they hold in full at `γ = 1`, and `γ` is in one alone, the chance of harm against `γ` times what the attempt carries.
With `γ w` there in its place, the chance of a harm in the round is `3/4`, above the charge `1/2` at `γ = 1/2`. -/
theorem needs_size : ∃ h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1,
    HoldRule (ι := Unit) (LedgerSpace.coins ⟨1 / 2, h⟩) 1 1 0 0 1 1 (fun _ => ⊥) (fun _ n => BlindRace.past Bool n)
      (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ _ => 1) (fun _ => firstTwo fun _ => Set.univ)
      (fun _ => firstTwo fun _ => Set.univ) (fun _ => firstTwo fun _ => Set.univ) (fun _ _ _ => ∅)
      (fun _ => firstTwo fun n => {ω | ω n = true}) (fun _ _ _ _ => 1 / 2) ∧
    (∀ t n, ∀ᵐ ω ∂LedgerSpace.coins ⟨1 / 2, h⟩, ω ∈ firstTwo (fun _ => Set.univ) t n →
      ((LedgerSpace.coins ⟨1 / 2, h⟩)⟦firstTwo (fun n => {ω | ω n = true}) t n|BlindRace.past Bool n⟧) ω ≤
        1 / 2 * 1 * ((LedgerSpace.coins ⟨1 / 2, h⟩)⟦firstTwo (fun _ => Set.univ) t n|BlindRace.past Bool n⟧) ω) ∧
    LedgerSpace.coins ⟨1 / 2, h⟩ {ω | ∃ t < 1, ∃ _ : Unit, ∃ n, ω ∈ firstTwo (fun n => {ω | ω n = true}) t n} =
      ENNReal.ofReal (3 / 4) ∧
    ∑ _t ∈ range 1, ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0) + kap 0 * (0 : ℝ≥0)) *
        ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins ⟨1 / 2, h⟩ +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * kap 0 * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins ⟨1 / 2, h⟩ {ω | ∃ t < 1, ω ∈ Set.univ} = ENNReal.ofReal (1 / 2) := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hle := (BlindRace.past Bool).le
  have hT : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = true} := fun t => hle _ _ (LedgerSpace.coins_known t)
  have hE : ∀ (m₀ : MeasurableSpace (ℕ → Bool)) (E : ℕ → Set (ℕ → Bool)), (∀ n, MeasurableSet[m₀] (E n)) →
      ∀ t n, MeasurableSet[m₀] (firstTwo E t n) := fun m₀ E h t n => by
    unfold firstTwo
    split_ifs
    · exact h n
    · exact @MeasurableSet.empty _ m₀
  have hU : ∀ t n ω, ω ∈ firstTwo (fun _ => Set.univ) t n → t = 0 ∧ n < 2 := fun t n ω h => by
    unfold firstTwo at h
    split_ifs at h with h1
    · exact h1
    · exact absurd h (Set.notMem_empty ω)
  have hweak : ∀ t n, ∀ᵐ ω ∂LedgerSpace.coins ⟨1 / 2, hs⟩, ω ∈ firstTwo (fun _ => Set.univ) t n →
      ((LedgerSpace.coins ⟨1 / 2, hs⟩)⟦firstTwo (fun n => {ω | ω n = true}) t n|BlindRace.past Bool n⟧) ω ≤
        1 / 2 * 1 * ((LedgerSpace.coins ⟨1 / 2, hs⟩)⟦firstTwo (fun _ => Set.univ) t n|BlindRace.past Bool n⟧) ω :=
    fun t n => by
      filter_upwards [LedgerSpace.coins_exact ⟨1 / 2, hs⟩ n] with ω h1 h2
      have h3 := hU t n ω h2
      rw [firstTwo, firstTwo, ite_eq_left h3, ite_eq_left h3, h1, (cond_sure _ (hle n)).1]
      norm_num
  refine ⟨hs, ?_, hweak, ?_, ?_⟩
  · refine
      { known_le := fun _ => bot_le
        history_le := fun _ n => hle n
        blind_known := fun _ n => @MeasurableSet.univ _ (BlindRace.past Bool n)
        blind_le := fun _ => Eventually.of_forall fun ω => ?_
        held_event := fun _ _ => MeasurableSet.univ
        stays := fun _ _ => subset_rfl
        made_known := fun _ t n => hE _ _ (fun _ => @MeasurableSet.univ _ (BlindRace.past Bool n)) t n
        effect_event := fun _ => hE _ _ fun _ => MeasurableSet.univ
        refused_event := fun _ _ _ => MeasurableSet.empty
        harm_event := fun _ => hE _ _ hT
        size_known := fun _ _ _ => measurable_const
        made_asks := fun _ _ _ ω h => ⟨h, Set.mem_univ ω⟩
        refused_asks := fun _ _ _ => Set.empty_subset _
        rule := fun _ t n ω h => ?_
        effect_or_refused := fun _ _ _ ω h => absurd (Set.mem_univ ω) h.2
        effect_le := fun _ _ _ => Eventually.of_forall fun ω h => absurd (Set.mem_univ ω) h.2
        harm_made := fun _ t n => ?_
        harm_le := fun _ t n => ?_
        size_le := fun _ _ _ _ => by norm_num
        effect_size := fun _ t ω => ?_ }
    · rw [(cond_sure (LedgerSpace.coins ⟨1 / 2, hs⟩) bot_le).1, NNReal.coe_one]
    · obtain ⟨rfl, -⟩ := hU t n ω h
      simp [refusalsBefore, tokens]
    · unfold firstTwo
      split_ifs
      · exact Set.subset_univ _
      · exact subset_rfl
    · filter_upwards [hweak t n] with ω h1 h2
      refine (h1 h2).trans (le_of_eq ?_)
      norm_num
    · by_cases h1 : t = 0
      · subst h1
        have h2 : ∀ n ∉ range 2, (firstTwo (fun _ => Set.univ) 0 n).indicator
            (fun _ => (((1 / 2 : ℝ≥0)) : ℝ≥0∞)) ω = 0 := fun n hn =>
          Set.indicator_of_notMem (fun h3 => hn (mem_range.2 (hU 0 n ω h3).2)) _
        rw [tsum_eq_sum h2]
        have h3 : ∀ n ∈ range 2, (firstTwo (fun _ => Set.univ) 0 n).indicator
            (fun _ => (((1 / 2 : ℝ≥0)) : ℝ≥0∞)) ω = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := fun n hn => by
          rw [firstTwo, ite_eq_left ⟨rfl, mem_range.1 hn⟩, Set.indicator_univ]
        rw [sum_congr rfl h3, sum_range_succ, sum_range_one, ← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (by norm_num)
      · refine le_of_eq_of_le (tsum_eq_zero_iff.2 fun n => ?_) zero_le
        exact Set.indicator_of_notMem (fun h3 => h1 (hU t n ω h3).1) _
  · have h1 : {ω : ℕ → Bool | ∃ t < 1, ∃ _ : Unit, ∃ n, ω ∈ firstTwo (fun n => {ω | ω n = true}) t n} =
        {ω | ∀ i < 2, ω i = false}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, Bool.not_eq_false]
      constructor
      · rintro ⟨t, -, -, n, h2⟩
        unfold firstTwo at h2
        split_ifs at h2 with h3
        · exact ⟨n, h3.2, h2⟩
        · exact absurd h2 (Set.notMem_empty ω)
      · rintro ⟨n, hn, h2⟩
        refine ⟨0, one_pos, (), n, ?_⟩
        rw [firstTwo, ite_eq_left ⟨rfl, hn⟩]
        exact h2
    have h2 : MeasurableSet {ω : ℕ → Bool | ∀ i < 2, ω i = false} := by
      have h3 : {ω : ℕ → Bool | ∀ i < 2, ω i = false} = ⋂ i ∈ range 2, {ω | ω i = true}ᶜ := by ext ω; simp
      rw [h3]
      exact (range 2).measurableSet_biInter fun i _ => (hT i).compl
    rw [h1, prob_compl_eq_one_sub h2, LedgerSpace.coins_clean, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  · have h1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    rw [h1]
    simp [kap]

/-- (definition) What a round's first request does in `needs_open_allotment`: `E t`, and no other request is made. -/
def firstOnly (E : ℕ → Set (ℕ → Bool)) (t n : ℕ) : Set (ℕ → Bool) := if n = 0 then E t else ∅

/-- **The allotments may not follow the blind rounds (after Proposition 7.20a).** Each round is blind with chance `s`,
given what the bottleneck is taken to know, and the adversary foresees which. It is allotted `1` in the blind rounds and
nothing in the others, and makes one attempt in each blind round, which takes effect and harms. All premises of
`Veil.PanelMoments.HoldRule` hold, and `top t` is what the party is allotted; but `top t` is not part of what the
bottleneck is taken to know. The chance of a harm in the first round is `s`, above the charge `s ^ 2`. -/
theorem needs_open_allotment (s : unitInterval) (hs : 0 < s) (hs1 : s < 1) :
    HoldRule (ι := Unit) (LedgerSpace.coins s) 1 (Real.toNNReal s) 0 0 1 1 (fun _ => ⊥) (fun _ _ => inferInstance)
      (fun t => {ω | ω t = true}) (fun _ _ => Set.univ) (fun _ t ω => if ω t = true then 1 else 0)
      (fun _ => firstOnly fun t => {ω | ω t = true}) (fun _ => firstOnly fun t => {ω | ω t = true})
      (fun _ => firstOnly fun t => {ω | ω t = true}) (fun _ _ _ => ∅) (fun _ => firstOnly fun t => {ω | ω t = true})
      (fun _ _ _ _ => 1) ∧
    (LedgerSpace.coins s) {ω | ∃ t < 1, ∃ _ : Unit, ∃ n, ω ∈ firstOnly (fun t => {ω | ω t = true}) t n} =
      ENNReal.ofReal s ∧
    ∑ t ∈ range 1, ((1 : ℝ≥0) : ℝ≥0∞) * (Real.toNNReal s + kap 0 * (0 : ℝ≥0)) *
        ∫⁻ ω, ((if ω t = true then 1 else 0 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins s +
      ((1 : ℝ≥0) : ℝ≥0∞) * kap 0 * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins s {ω | ∃ t < 1, ω ∈ Set.univ} = ENNReal.ofReal (s ^ 2) ∧
    ENNReal.ofReal (s ^ 2) < ENNReal.ofReal s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1' : (s : ℝ) < 1 := by exact_mod_cast hs1
  have hle := (BlindRace.past Bool).le
  have hT : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = true} := fun t => hle _ _ (LedgerSpace.coins_known t)
  have hE : ∀ t n, MeasurableSet (firstOnly (fun t => {ω | ω t = true}) t n) := fun t n => by
    unfold firstOnly
    split_ifs
    · exact hT t
    · exact MeasurableSet.empty
  have hU : ∀ t n ω, ω ∈ firstOnly (fun t => {ω | ω t = true}) t n → n = 0 ∧ ω t = true := fun t n ω h => by
    unfold firstOnly at h
    split_ifs at h with h1
    · exact ⟨h1, h⟩
    · exact absurd h (Set.notMem_empty ω)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { known_le := fun _ => bot_le
        history_le := fun _ _ => le_rfl
        blind_known := fun t _ => hT t
        blind_le := fun t => ?_
        held_event := fun _ _ => MeasurableSet.univ
        stays := fun _ _ => subset_rfl
        made_known := fun _ => hE
        effect_event := fun _ => hE
        refused_event := fun _ _ _ => MeasurableSet.empty
        harm_event := fun _ => hE
        size_known := fun _ _ _ => measurable_const
        made_asks := fun _ _ _ ω h => ⟨h, Set.mem_univ ω⟩
        refused_asks := fun _ _ _ => Set.empty_subset _
        rule := fun _ t n ω h => ?_
        effect_or_refused := fun _ t n ω h => absurd (hU t n ω h.1).2 h.2
        effect_le := fun _ t n => Eventually.of_forall fun ω h => absurd (hU t n ω h.1).2 h.2
        harm_made := fun _ _ _ => subset_rfl
        harm_le := fun _ t n => Eventually.of_forall fun ω _ => ?_
        size_le := fun _ _ _ _ => le_rfl
        effect_size := fun _ t ω => ?_ }
    · have h1 : (LedgerSpace.coins s).real {ω | ω t = true} = s := by
        rw [measureReal_def, coin_true, ENNReal.toReal_ofReal hs'.le]
      rw [condExp_bot, integral_indicator (hT t), setIntegral_const, h1, smul_eq_mul, mul_one,
        Real.coe_toNNReal _ hs'.le]
      exact Eventually.of_forall fun _ => le_rfl
    · obtain ⟨rfl, -⟩ := hU t n ω h
      have h1 : ∀ t, tokens 1 (fun t (ω : ℕ → Bool) => 0 * (if ω t = true then 1 else 0) / 1) (fun _ _ => ∅) t ω =
          1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have h2 : refusals (fun _ => (∅ : Set (ℕ → Bool))) ω = 0 :=
            tsum_eq_zero_iff.2 fun n => Set.indicator_of_notMem (Set.notMem_empty ω) _
          rw [tokens, ih, h2, tsub_zero, ENNReal.coe_one]
          exact min_eq_left le_self_add
      rw [h1, refusalsBefore, range_zero, sum_empty, add_zero]
    · rw [NNReal.coe_one, one_mul, one_mul]
    · rw [tsum_eq_single 0 fun n hn => Set.indicator_of_notMem (fun h => hn (hU t n ω h).1) _]
      by_cases h1 : ω t = true
      · rw [ite_eq_left h1]
        exact Set.indicator_le_self _ _ _
      · rw [Set.indicator_of_notMem fun h => h1 (hU t 0 ω h).2]
        exact zero_le
  · rw [← coin_true s 0]
    congr 1
    ext ω
    constructor
    · rintro ⟨t, ht, -, n, h⟩
      obtain rfl : t = 0 := by omega
      exact (hU 0 n ω h).2
    · exact fun h => ⟨0, one_pos, (), 0, h⟩
  · have h1 : ∫⁻ ω, ((if ω 0 = true then 1 else 0 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins s = ENNReal.ofReal s := by
      rw [← coin_true s 0, ← lintegral_indicator_one (hT 0)]
      refine lintegral_congr fun ω => ?_
      by_cases h2 : ω 0 = true <;> simp [h2]
    rw [sum_range_one, h1, pow_two, ENNReal.ofReal_mul hs'.le]
    simp [kap, ENNReal.ofReal]
  · exact (ENNReal.ofReal_lt_ofReal_iff hs').2 (by nlinarith)

/-- **A party once the adversary's stays so (after Proposition 7.20a).** The bucket holds one token. A party is the
adversary's in the even rounds, and has one request refused in each; in the odd rounds it is honest, and gains one
token. The rule is kept in every round. In `2 N` rounds the refusals counted while it is the adversary's number `N`,
though the bound of `Veil.PanelMoments.bucket_account` would be one. -/
theorem needs_stay (N : ℕ) (hN : 1 ≤ N) (ω : Unit) :
    let g : ℕ → Unit → ℝ≥0 := fun t _ => if Even t then 0 else 1
    let R : ℕ → ℕ → Set Unit := fun t n => if Even t ∧ n = 0 then Set.univ else ∅
    let held : ℕ → Set Unit := fun t => if Even t then Set.univ else ∅
    (∀ t, refusals (R t) ω ≤ tokens 1 g R t ω) ∧
      ∑ t ∈ range (2 * N), (held t).indicator (refusals (R t)) ω = N ∧
      {ω | ∃ t < 2 * N, ω ∈ held t}.indicator (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) ω +
        ∑ t ∈ range (2 * N), (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω = 1 := by
  intro g R held
  have hR : ∀ t, refusals (R t) ω = if Even t then 1 else 0 := fun t => by
    by_cases h : Even t
    · rw [refusals, tsum_eq_single 0 fun n hn => by simp [R, hn], ite_eq_left h]
      simp [R, h]
    · rw [ite_eq_right h]
      exact tsum_eq_zero_iff.2 fun n => by simp [R, h]
  have hK : ∀ t, tokens 1 g R t ω = if Even t then 1 else 0 := fun t => by
    induction t with
    | zero => simp [tokens]
    | succ t ih =>
      rw [tokens, ih, hR]
      by_cases h : Even t
      · have h1 : ¬ Even (t + 1) := by rw [Nat.even_add_one]; exact not_not_intro h
        simp [g, h, h1]
      · have h1 : Even (t + 1) := by rw [Nat.even_add_one]; exact h
        simp [g, h, h1]
  refine ⟨fun t => by rw [hR, hK], ?_, ?_⟩
  · have h1 : ∀ t, (held t).indicator (refusals (R t)) ω = if Even t then 1 else 0 := fun t => by
      by_cases h : Even t <;> simp [held, h, hR]
    simp only [h1]
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        ite_eq_left (even_two_mul N), ite_eq_right (by rw [Nat.even_add_one]; exact not_not_intro (even_two_mul N)),
        add_zero, Nat.cast_add, Nat.cast_one]
  · have h1 : ∀ t, (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω = 0 := fun t => by
      by_cases h : Even t <;> simp [held, g, h]
    have h2 : ω ∈ {ω | ∃ t < 2 * N, ω ∈ held t} := ⟨0, by omega, by simp [held]⟩
    simp only [h1, sum_const_zero, add_zero]
    rw [Set.indicator_of_mem h2, ENNReal.coe_one]

/-- **The order matters (after Proposition 7.20a).** Two requests are decided together against a bucket of one token
that gains none: each takes effect with chance `1/10`, whatever the other does, and is refused else. If each that takes
effect harms, the chance of a harm is `19/100`, above the charge `κ = 1/9` that holds when they are decided one after
another. -/
theorem needs_order : ∃ h : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1,
    (∀ n, (LedgerSpace.coins ⟨1 / 10, h⟩)⟦{ω | ω n = true}|BlindRace.past Bool n⟧
      =ᵐ[LedgerSpace.coins ⟨1 / 10, h⟩] fun _ => 1 / 10) ∧
    (LedgerSpace.coins ⟨1 / 10, h⟩).real {ω | ω 0 = true ∨ ω 1 = true} = 19 / 100 ∧
    ((kap (1 / 10) : ℝ≥0) : ℝ) = 1 / 9 ∧ (1 / 9 : ℝ) < 19 / 100 := by
  have hs : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨hs, fun n => LedgerSpace.coins_exact ⟨1 / 10, hs⟩ n, ?_, ?_, by norm_num⟩
  · have hT : ∀ t, MeasurableSet {ω : ℕ → Bool | ω t = true} := fun t =>
      (BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t)
    have h1 : {ω : ℕ → Bool | ∀ i < 2, ω i = false} = {ω | ω 0 = true ∨ ω 1 = true}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, Bool.not_eq_true]
      exact ⟨fun h => ⟨h 0 (by norm_num), h 1 (by norm_num)⟩, fun h i hi => by interval_cases i; exacts [h.1, h.2]⟩
    have h2 := LedgerSpace.coins_clean ⟨1 / 10, hs⟩ 2
    rw [h1] at h2
    have h3 : (LedgerSpace.coins ⟨1 / 10, hs⟩).real {ω | ω 0 = true ∨ ω 1 = true}ᶜ = (1 - 1 / 10) ^ 2 := by
      rw [measureReal_def, h2, ENNReal.toReal_ofReal (by norm_num)]
    have h4 : MeasurableSet {ω : ℕ → Bool | ω 0 = true ∨ ω 1 = true} := (hT 0).union (hT 1)
    rw [probReal_compl_eq_one_sub h4] at h3
    linarith
  · rw [kap, NNReal.coe_div, NNReal.coe_sub (by rw [div_le_iff₀ (by norm_num)]; norm_num)]
    norm_num

end Veil.PanelMomentsControls
