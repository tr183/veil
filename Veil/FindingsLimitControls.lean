/-
veil: release 57, controls for `Veil.FindingsLimit` (Proposition 7.20a). PROOFS, 23 December 2026.
The statements are those of statements/FindingsLimitControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.FindingsLimit

/-!
# Veil.FindingsLimitControls: controls for `Veil.FindingsLimit`

1. `bounds_attained`: the bounds of Proposition 7.20a are attained, (a) and the long run of (b) for every `ε`, `η`, and
   `Λ`, and (b) within `N` events at `ε = 0`, so the premises of the results can be met.
2. `finite_ratio_needed`: where an attempt that does no harm leaves a sign that no honest party leaves, no `Λ` is
   finite, and one rule never finds against an honest party and keeps the chance of a harm before a finding at `1/2` or
   less, whatever the adversary does.
3. `rate_is_greatest`: no adversary that attempts at its first event with a chance above `1/Λ` can count on part (a),
   whatever its other requests. `free_requests_needed`: with requests such as an honest party sends, an attempt with
   any chance above zero is found more often than an honest party, so at the rate `1/Λ` part (a) fails, and the slower
   adversary of Section S5.7 needs its raise.
4. `harm_chance_needed`: attempts that never harm bring no harm.
5. `harms_may_show`: the bound on the slower adversary's record in total variation (Section S5.7) holds for records
   without a harm; where a harm shows in the record, it fails.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.FindingsLimitControls

open Veil.JoinedLaw (Past past)
open Veil.FindingsLimit Veil.FindingsLimit.Setting

/-- (definition) A coin that shows `true` with chance `p`. -/
noncomputable def coin (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin is a probability law. -/
instance coin_prob (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]
  simp

/-- (helper) The chance of a set of outcomes. -/
theorem coin_real (p : unitInterval) (s : Set Bool) [Decidable (true ∈ s)] [Decidable (false ∈ s)] :
    (coin p).real s = (if true ∈ s then (p : ℝ) else 0) + if false ∈ s then 1 - (p : ℝ) else 0 := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true : Measure Bool) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false : Measure Bool) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [coin, measureReal_add_apply, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2)]
  congr 1
  · by_cases h : true ∈ s <;> simp [measureReal_def, h]
  · by_cases h : false ∈ s <;> simp [measureReal_def, h]

/-- (helper) Two indicators that agree on membership. -/
theorem indicator_iff {A B : Type*} {S : Set A} {T : Set B} {x : A} {y : B} (h : x ∈ S ↔ y ∈ T) (c : ℝ) :
    S.indicator (fun _ => c) x = T.indicator (fun _ => c) y := by
  by_cases h1 : x ∈ S
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (h.2 h2)]

/-- (definition) A setting that forgets the past: an honest party's entries have the law `P` at every event, and what
comes of an attempt has the law `T`. -/
noncomputable def steady {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (P : Measure X) [IsProbabilityMeasure P]
    (T : Measure W) [IsProbabilityMeasure T] (entry : W → X) (he : Measurable entry) (harm : Set W)
    (hh : MeasurableSet harm) : Setting X W where
  honest _ := Kernel.const _ P
  honest_prob _ := inferInstance
  attempt _ := Kernel.const _ T
  attempt_prob _ := inferInstance
  entry := entry
  entry_meas := he
  harm := harm
  harm_meas := hh

section First

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (M : Setting X W)

/-- (helper) The law of an adversary's first event. -/
theorem first_event (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X)
    [∀ n, IsMarkovKernel (R n)] (x₀ : X) {S : Set (X ⊕ W)} (hS : MeasurableSet S) :
    (M.life a R x₀).real {ω | ω 1 ∈ S} = (M.play a R 0 fun _ => Sum.inl x₀).real S := by
  have h := congrArg (fun κ => κ (fun _ => Sum.inl x₀))
    (Kernel.map_traj_succ_self (X := fun _ => X ⊕ W) (κ := M.play a R) (a := 0))
  rw [← h, Kernel.map_apply _ (measurable_pi_apply (0 + 1))]
  exact (map_measureReal_apply (measurable_pi_apply (X := fun _ : ℕ => X ⊕ W) (0 + 1)) hS).symm

/-- (helper) The law of an honest party's first event. -/
theorem first_entry (x₀ : X) {S : Set X} (hS : MeasurableSet S) :
    (M.honestLife x₀).real {x | x 1 ∈ S} = (M.honest 0 fun _ => x₀).real S := by
  have h := congrArg (fun κ => κ (fun _ => x₀))
    (Kernel.map_traj_succ_self (X := fun _ => X) (κ := M.honest) (a := 0))
  rw [← h, Kernel.map_apply _ (measurable_pi_apply (0 + 1))]
  exact (map_measureReal_apply (measurable_pi_apply (X := fun _ : ℕ => X) (0 + 1)) hS).symm

end First

/-! ### 1. The bounds are attained -/

/-- (definition) Entries that say nothing: there is one entry. Each attempt harms with chance `η`. -/
noncomputable def mute (η : unitInterval) : Setting Unit Bool :=
  steady (Measure.dirac ()) (coin η) (fun _ => ()) measurable_const {true} (measurableSet_singleton _)

/-- (helper) Every ratio of at least one is a ratio of entries that say nothing. -/
theorem mute_ratio (η : unitInterval) {Λ : ℝ} (hΛ : 1 ≤ Λ) : (mute η).Ratio Λ := by
  intro n z s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨⟨⟩, h⟩
  · simp
  · have : s = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ => h
    rw [this, probReal_univ, probReal_univ]; linarith

/-- (helper) An attempt harms with chance `η`. -/
theorem mute_harm (η : unitInterval) (n : ℕ) (z : Past (fun _ => Unit ⊕ Bool) n) :
    ((mute η).attempt n z).real (mute η).harm = η := by
  classical
  have := coin_real η {true}
  simpa [mute, steady] using this

/-- (definition) A rule that finds at the start, on a lot of chance `ε`, and never otherwise. -/
def byLot {X : Type*} (n : ℕ) : Set (Bool × Past (fun _ => X) n) := {p | n = 0 ∧ p.1 = true}

/-- (helper) The chance of no harm in `N` events, when every attempt harms with chance `η` exactly. -/
theorem no_harm_eq {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (M : Setting X W) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => X ⊕ W) n) X) [∀ n, IsMarkovKernel (R n)] (x₀ : X) {η : ℝ}
    (hη : ∀ n z, (M.attempt n z).real M.harm = η) (N : ℕ) :
    (M.life a R x₀).real (M.quietTo N) = ∏ i ∈ range N, (1 - a i * η) := by
  induction N with
  | zero =>
    have h0 := M.start_harmless a R x₀
    have h1 : M.quietTo 0 = {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful}ᶜ := by ext ω; simp [quietTo]
    have hm : MeasurableSet {ω : ℕ → X ⊕ W | ω 0 ∈ M.harmful} := measurable_pi_apply 0 M.measurableSet_harmful
    rw [h1, probReal_compl_eq_one_sub hm, h0]
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, M.no_harm_step, ← ih]
    simp_rw [hη]
    rw [integral_indicator (M.measurableSet_quietTo n), setIntegral_const, smul_eq_mul]

/-- **(control) The bounds of Proposition 7.20a are attained,** for every `Λ ≥ 1`, `0 < η ≤ 1`, and `0 ≤ ε ≤ 1`. The
entries say nothing, and every attempt harms with chance `η`. A rule that finds by a lot of chance `ε` finds against the
honest party with chance `ε`, against the mimic before its first harm with chance exactly `ε`, and the mimic harms
before a finding, sooner or later, with chance exactly `1 - ε`. Under a rule that never finds it harms within `N` events
with chance exactly `1 - (1 - η/Λ)^N`. -/
theorem bounds_attained {Λ : ℝ} (hΛ : 1 ≤ Λ) (η ε : unitInterval) (hη : 0 < (η : ℝ)) :
    ∃ (M : Setting Unit Bool) (h : M.Ratio Λ), (∀ n z, (M.attempt n z).real M.harm = η) ∧
      ∀ a : ℕ → unitInterval, (∀ n, (a n : ℝ) = 1 / Λ) →
        ((coin ε).prod (M.honestLife ())).real (everFound byLot) = ε ∧
        ((coin ε).prod (M.life a (M.mimic h) ())).real (M.foundFirst byLot) = ε ∧
        ((coin ε).prod (M.life a (M.mimic h) ())).real (M.harmFirstEver byLot) = 1 - ε ∧
        ∀ N, ((coin ε).prod (M.life a (M.mimic h) ())).real (M.harmFirst (fun _ => ∅) N) = 1 - (1 - η / Λ) ^ N := by
  classical
  refine ⟨mute η, mute_ratio η hΛ, mute_harm η, fun a ha => ?_⟩
  set M := mute η with hM
  have h := mute_ratio η hΛ
  have hF : ∀ n, MeasurableSet (byLot (X := Unit) n) := fun n => by
    by_cases h0 : n = 0
    · have : byLot (X := Unit) n = Prod.fst ⁻¹' {true} := by ext p; simp [byLot, h0]
      rw [this]; exact measurable_fst (measurableSet_singleton _)
    · have : byLot (X := Unit) n = ∅ := by ext p; simp [byLot, h0]
      rw [this]; exact MeasurableSet.empty
  have hlot : (coin ε).real {true} = ε := by simpa using coin_real ε {true}
  have hlot' : (coin ε).real {false} = 1 - ε := by simpa using coin_real ε {false}
  have h1 : ((coin ε).prod (M.honestLife ())).real (everFound byLot) = ε := by
    have : (everFound byLot : Set (Bool × (ℕ → Unit))) = {true} ×ˢ Set.univ := by
      ext ⟨c, x⟩; simp [everFound, byLot]
    rw [this, measureReal_prod_prod, hlot, probReal_univ, mul_one]
  have h2 : ((coin ε).prod (M.life a (M.mimic h) ())).real (M.foundFirst byLot) = ε := by
    have h3 : M.foundFirst byLot = {true} ×ˢ {ω : ℕ → Unit ⊕ Bool | ω 0 ∈ M.harmful}ᶜ := by
      ext ⟨c, ω⟩
      simp only [foundFirst, byLot, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨n, ⟨rfl, h4⟩, h5⟩; exact ⟨h4, h5 0 le_rfl⟩
      · rintro ⟨h4, h5⟩
        exact ⟨0, ⟨rfl, h4⟩, fun i hi => by rw [Nat.le_zero.1 hi]; exact h5⟩
    have hm : MeasurableSet {ω : ℕ → Unit ⊕ Bool | ω 0 ∈ M.harmful} := measurable_pi_apply 0 M.measurableSet_harmful
    rw [h3, measureReal_prod_prod, hlot, probReal_compl_eq_one_sub hm, M.start_harmless, sub_zero, mul_one]
  refine ⟨h1, h2, le_antisymm ?_ ?_, fun N => ?_⟩
  · have h3 : M.harmFirstEver byLot ⊆ {false} ×ˢ Set.univ := by
      rintro ⟨c, ω⟩ ⟨n, _, h4⟩
      have := h4 0 (Nat.zero_le n)
      simp only [byLot, Set.mem_ofPred_eq, true_and, Bool.not_eq_true] at this
      exact ⟨this, trivial⟩
    refine (measureReal_mono h3).trans ?_
    rw [measureReal_prod_prod, hlot', probReal_univ, mul_one]
  · exact mimic_harms_ever M h a ha () (coin ε) hF h1.le hη fun n z => (mute_harm η n z).ge
  · have h3 := no_harm_eq M a (M.mimic h) () (mute_harm η) N
    have h4 : ∏ i ∈ range N, (1 - (a i : ℝ) * η) = (1 - η / Λ) ^ N := by
      rw [Finset.prod_congr rfl fun i _ => by rw [ha i, one_div_mul_eq_div], Finset.prod_const, Finset.card_range]
    rw [h4] at h3
    have h5 := M.three_ways a (M.mimic h) () (coin ε) (fun _ => ∅) N
    have h6 : M.foundFirst (fun _ => (∅ : Set (Bool × Past (fun _ => Unit) _))) = ∅ := by
      ext p; simp [foundFirst]
    rw [h6, measureReal_empty, h3] at h5
    have h7 : M.harmFirst (fun _ => (∅ : Set (Bool × Past (fun _ => Unit) _))) N ⊆ (Set.univ ×ˢ M.quietTo N)ᶜ := by
      rintro ⟨c, ω⟩ ⟨n, hn, h8, _⟩ ⟨_, h9⟩
      exact h9 (n + 1) hn h8
    have h8 := measureReal_mono (μ := (coin ε).prod (M.life a (M.mimic h) ())) h7
    rw [probReal_compl_eq_one_sub (MeasurableSet.univ.prod (M.measurableSet_quietTo N)), measureReal_prod_prod,
      probReal_univ, one_mul, h3] at h8
    linarith

/-! ### 2. A finite ratio is needed -/

/-- (definition) An attempt harms with chance `1/2`, and leaves a sign that no honest party leaves. -/
noncomputable def telling : Setting Bool Bool :=
  steady (Measure.dirac false) (coin ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ => true) measurable_const {true}
    (measurableSet_singleton _)

/-- (definition) The rule that finds on any record with a sign. -/
def onSign (n : ℕ) : Set (Unit × Past (fun _ => Bool) n) := {p | ∃ i, p.2 i = true}

/-- (definition) No sign up to event `n`. -/
def noSign (n : ℕ) : Set (ℕ → Bool ⊕ Bool) := {ω | ∀ i ≤ n, telling.entryOf (ω i) = false}

/-- (definition) A harm within `n` events, and no sign before it. -/
def struck (n : ℕ) : Set (ℕ → Bool ⊕ Bool) :=
  {ω | ∃ m < n, ω (m + 1) ∈ telling.harmful ∧ ∀ i ≤ m, telling.entryOf (ω i) = false}

/-- (helper) One event more: a harm needs an attempt, and an attempt leaves a sign, harm or no harm, half and half. -/
theorem telling_step (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) (z : Past (fun _ => Bool ⊕ Bool) n) :
    ∫ y, ((telling.harmful.indicator (fun _ => (1 : ℝ)) y)
      + {y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) y) ∂(telling.play a R n z) ≤ 1 / 2 := by
  classical
  have hE : MeasurableSet {y : Bool ⊕ Bool | telling.entryOf y = false} :=
    telling.measurable_entryOf (measurableSet_singleton _)
  rw [telling.integral_play a R n z (fun y => (telling.harmful.indicator (fun _ => (1 : ℝ)) y)
    + {y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) y)
    ((measurable_const.indicator telling.measurableSet_harmful).add (measurable_const.indicator hE)) (B := 2)
    fun y => ?_]
  · have h1 : ∀ w : Bool, (telling.harmful.indicator (fun _ => (1 : ℝ)) (Sum.inr w : Bool ⊕ Bool))
        + {y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) (Sum.inr w : Bool ⊕ Bool)
        = ({true} : Set Bool).indicator (fun _ => (1 : ℝ)) w := fun w => by
      cases w <;> simp [harmful, entryOf, telling, steady]
    have h2 : ∀ x : Bool, (telling.harmful.indicator (fun _ => (1 : ℝ)) (Sum.inl x : Bool ⊕ Bool))
        + {y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) (Sum.inl x : Bool ⊕ Bool)
        = ({false} : Set Bool).indicator (fun _ => (1 / 2 : ℝ)) x := fun x => by
      cases x <;> simp [harmful, entryOf]
    simp_rw [h1, h2]
    rw [integral_indicator (measurableSet_singleton _), integral_indicator (measurableSet_singleton _),
      setIntegral_const, setIntegral_const]
    have h3 : (telling.attempt n z).real {true} = 1 / 2 := by
      have := coin_real ⟨1 / 2, by norm_num, by norm_num⟩ {true}
      simpa [telling, steady] using this
    have h4 : (R n z).real {false} ≤ 1 := measureReal_le_one
    rw [h3, smul_eq_mul, smul_eq_mul, mul_one]
    have h5 := (a n).2.2
    nlinarith
  · have h1 : ∀ (S : Set (Bool ⊕ Bool)) (c : ℝ), 0 ≤ c → c ≤ 1 → |S.indicator (fun _ => c) y| ≤ 1 := by
      intro S c h0 h1
      by_cases h : y ∈ S <;> simp [h, abs_of_nonneg h0, h1]
    have := abs_add_le (telling.harmful.indicator (fun _ => (1 : ℝ)) y)
      ({y | telling.entryOf y = false}.indicator (fun _ => (1 / 2 : ℝ)) y)
    linarith [h1 telling.harmful 1 zero_le_one le_rfl, h1 {y | telling.entryOf y = false} (1 / 2) (by norm_num)
      (by norm_num)]

/-- (helper) No sign up to event `n` is an event. -/
theorem measurableSet_noSign (n : ℕ) : MeasurableSet (noSign n) := by
  have : noSign n = ⋂ i, ⋂ _ : i ≤ n, (fun ω => telling.entryOf (ω i)) ⁻¹' {false} := by ext; simp [noSign]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (telling.measurable_entryOf.comp (measurable_pi_apply i)) (measurableSet_singleton _)

/-- (helper) A harm with no sign before it is an event. -/
theorem measurableSet_struck (n : ℕ) : MeasurableSet (struck n) := by
  have : struck n = ⋃ m, ⋃ _ : m < n, (fun ω => ω (m + 1)) ⁻¹' telling.harmful ∩ noSign m := by
    ext; simp [struck, noSign, and_left_comm]
  rw [this]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
    (measurable_pi_apply (m + 1) telling.measurableSet_harmful).inter (measurableSet_noSign m)

/-- (helper) A harm before a sign, and half the chance of no sign yet, stay at `1/2` or less. -/
theorem telling_le (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
    [∀ n, IsMarkovKernel (R n)] (n : ℕ) :
    ∫ ω, ((struck n).indicator (fun _ => (1 : ℝ)) ω + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω)
      ∂(telling.life a R false) ≤ 1 / 2 := by
  have hm : ∀ n, Measurable fun ω => (struck n).indicator (fun _ => (1 : ℝ)) ω
      + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω := fun n =>
    (measurable_const.indicator (measurableSet_struck n)).add (measurable_const.indicator (measurableSet_noSign n))
  have h0 : ∀ n ω, 0 ≤ (struck n).indicator (fun _ => (1 : ℝ)) ω + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω :=
    fun n ω => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (Set.indicator_nonneg (fun _ _ => by norm_num) ω)
  have h2 : ∀ n ω, (struck n).indicator (fun _ => (1 : ℝ)) ω + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω ≤ 2 :=
    fun n ω => by
      have h3 : (struck n).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := by by_cases h : ω ∈ struck n <;> simp [h]
      have h4 : (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω ≤ 1 := by
        by_cases h : ω ∈ noSign n <;> simp [h]; norm_num
      linarith
  have hi : ∀ n, Integrable (fun ω => (struck n).indicator (fun _ => (1 : ℝ)) ω
      + (noSign n).indicator (fun _ => (1 / 2 : ℝ)) ω) (telling.life a R false) := fun n =>
    Integrable.of_bound (hm n).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h0 n ω)]; exact h2 n ω)
  induction n with
  | zero =>
    calc _ ≤ ∫ _, (1 / 2 : ℝ) ∂(telling.life a R false) := by
          refine integral_mono (hi 0) (integrable_const _) fun ω => ?_
          have : ω ∉ struck 0 := fun ⟨m, hm, _⟩ => absurd hm (Nat.not_lt_zero m)
          simp only [Set.indicator_of_notMem this, zero_add]
          by_cases h : ω ∈ noSign 0 <;> simp [h]
      _ = 1 / 2 := by simp
  | succ n ih =>
    refine le_trans ?_ ih
    have hup : UpTo (n + 1) fun ω => (struck (n + 1)).indicator (fun _ => (1 : ℝ)) ω
        + (noSign (n + 1)).indicator (fun _ => (1 / 2 : ℝ)) ω := fun x y h => by
      have h3 : x ∈ struck (n + 1) ↔ y ∈ struck (n + 1) := by
        refine exists_congr fun m => and_congr_right fun hm => ?_
        rw [h (m + 1) (by omega)]
        exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i (by omega)]
      have h4 : x ∈ noSign (n + 1) ↔ y ∈ noSign (n + 1) := forall₂_congr fun i hi => by rw [h i hi]
      simp only
      rw [indicator_iff h3, indicator_iff h4]
    have h3 := integral_next (telling.play a R) (fun _ => Sum.inl false) n _ (hm (n + 1)) (B := 2) (fun ω => by
      rw [abs_of_nonneg (h0 _ ω)]; exact h2 _ ω) hup
    unfold life at hi ⊢
    rw [h3]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun y => h0 _ _) (hi n)
      (ae_of_all _ fun ω => ?_)
    have hold : ∀ (y : Bool ⊕ Bool) i, i ≤ n → nextPath n (past n ω, y) i = ω i := fun y i hi =>
      nextPath_le n ω y i hi
    by_cases h4 : ω ∈ noSign n
    · have h5 : ω ∉ struck n := fun ⟨m, hm, h6, _⟩ => by
        have h7 := h4 (m + 1) hm
        obtain ⟨w, _, h8⟩ := h6
        rw [← h8] at h7
        simp [entryOf, telling, steady] at h7
      simp only [Set.indicator_of_mem h4, Set.indicator_of_notMem h5, zero_add]
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) (telling_step a R n (past n ω))
      have h6 : nextPath n (past n ω, y) ∈ struck (n + 1) ↔ y ∈ telling.harmful := by
        constructor
        · rintro ⟨m, hm, h7, h8⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · rw [hold y (m + 1) hm] at h7
            exact absurd ⟨m, hm, h7, fun i hi => h4 i (by omega)⟩ h5
          · rwa [nextPath_self] at h7
        · intro h7
          exact ⟨n, Nat.lt_succ_self n, by rwa [nextPath_self], fun i hi => by rw [hold y i hi]; exact h4 i hi⟩
      have h7 : nextPath n (past n ω, y) ∈ noSign (n + 1) ↔ telling.entryOf y = false := by
        constructor
        · intro h8; have := h8 (n + 1) le_rfl; rwa [nextPath_self] at this
        · intro h8 i hi
          rcases Nat.le_succ_iff.1 hi with hi | rfl
          · rw [hold y i hi]; exact h4 i hi
          · rwa [nextPath_self]
      simp only
      rw [indicator_iff h6, indicator_iff (T := {y | telling.entryOf y = false}) h7]
    · have h5 : ∀ y, nextPath n (past n ω, y) ∉ noSign (n + 1) := fun y h6 =>
        h4 fun i hi => by rw [← hold y i hi]; exact h6 i (by omega)
      have h6 : ∀ y, nextPath n (past n ω, y) ∈ struck (n + 1) ↔ ω ∈ struck n := fun y => by
        constructor
        · rintro ⟨m, hm, h7, h8⟩
          have h9 : ∀ i ≤ m, telling.entryOf (ω i) = false := fun i hi => by
            rw [← hold y i (by omega)]; exact h8 i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact ⟨m, hm, by rwa [hold y (m + 1) hm] at h7, h9⟩
          · exact absurd h9 h4
        · rintro ⟨m, hm, h7, h8⟩
          exact ⟨m, by omega, by rwa [hold y (m + 1) hm], fun i hi => by rw [hold y i (by omega)]; exact h8 i hi⟩
      by_cases h7 : ω ∈ struck n
      · simp [Set.indicator_of_notMem (h5 _), Set.indicator_of_mem ((h6 _).2 h7), h4, h7]
      · simp [Set.indicator_of_notMem (h5 _), Set.indicator_of_notMem fun h => h7 ((h6 _).1 h), h4, h7]

/-- **(control) A finite ratio is needed** (Proposition 7.20a). Every attempt harms with chance `1/2`, and it leaves a
sign that no honest party leaves, so no `Λ` bounds the ratio. The rule that finds on a sign never finds against an
honest party, and under it no adversary, whatever its chances of attempting and its other requests, harms before a
finding with a chance above `1/2`. With a finite ratio the chance would be `1 - ε = 1`. -/
theorem finite_ratio_needed :
    ∃ M : Setting Bool Bool, (∀ Λ, ¬ M.Ratio Λ) ∧ (∀ n z, (M.attempt n z).real M.harm = 1 / 2) ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧
        ((Measure.dirac ()).prod (M.honestLife false)).real (everFound F) = 0 ∧
        ∀ (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Bool) n) Bool)
          [∀ n, IsMarkovKernel (R n)],
          ((Measure.dirac ()).prod (M.life a R false)).real (M.harmFirstEver F) ≤ 1 / 2 := by
  classical
  have hhalf : ∀ n z, (telling.attempt n z).real {true} = 1 / 2 := fun n z => by
    have := coin_real ⟨1 / 2, by norm_num, by norm_num⟩ {true}
    simpa [telling, steady] using this
  refine ⟨telling, fun Λ h => ?_, hhalf, onSign, fun n => ?_, ?_, fun a R _ => ?_⟩
  · have h1 := h 0 (fun _ => Sum.inl false) {true} (measurableSet_singleton _)
    have h2 : (telling.honest 0 (telling.record fun _ => Sum.inl false)).real {true} = 0 := by
      simp [telling, steady, measureReal_def]
    have h3 : telling.attempt 0 (fun _ => Sum.inl false) telling.harmᶜ ≠ 0 := fun h0 => by
      have h4 := probReal_compl_eq_one_sub (μ := telling.attempt 0 (fun _ => Sum.inl false)) telling.harm_meas
      rw [measureReal_def, h0, show telling.harm = {true} from rfl, hhalf] at h4
      norm_num at h4
    have h4 : (telling.quietLaw 0 fun _ => Sum.inl false).real {true} = 1 := by
      have h5 := cond_isProbabilityMeasure (μ := telling.attempt 0 (fun _ => Sum.inl false)) h3
      simp only [quietLaw, Kernel.coe_mk, h3, ite_false]
      rw [map_measureReal_apply telling.entry_meas (measurableSet_singleton _)]
      have : telling.entry ⁻¹' {true} = Set.univ := by ext; simp [telling, steady]
      rw [this, probReal_univ]
    rw [h2, h4] at h1
    linarith
  · have : onSign n = ⋃ i, (fun p : Unit × Past (fun _ => Bool) n => p.2 i) ⁻¹' {true} := by ext; simp [onSign]
    rw [this]
    exact MeasurableSet.iUnion fun i => ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton _)
  · have h1 : ∀ i, (telling.honestLife false).real {x | x i = true} = 0 := by
      intro i
      rcases i with _ | n
      · have hmS : MeasurableSet {x : ℕ → Bool | x 0 = true} := measurable_pi_apply 0 (measurableSet_singleton _)
        have h2 := integral_start telling.honest (fun _ => false) false (fun _ => rfl)
          ({x : ℕ → Bool | x 0 = true}.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hmS) fun x y h => by
            simp [Set.indicator, h 0 le_rfl]
        rw [integral_indicator hmS, setIntegral_const] at h2
        simpa [honestLife] using h2
      · have hmS : MeasurableSet {x : ℕ → Bool | x (n + 1) = true} :=
          measurable_pi_apply (n + 1) (measurableSet_singleton _)
        have h2 := integral_next telling.honest (fun _ => false) n
          ({x : ℕ → Bool | x (n + 1) = true}.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hmS) (B := 1)
          (fun x => by by_cases h : x ∈ {x : ℕ → Bool | x (n + 1) = true} <;> simp only [Set.indicator, h] <;> simp)
          fun x y h => by simp [Set.indicator, h (n + 1) le_rfl]
        rw [integral_indicator hmS, setIntegral_const] at h2
        have h3 : ∀ x : ℕ → Bool, ∫ u, {x : ℕ → Bool | x (n + 1) = true}.indicator (fun _ => (1 : ℝ))
            (nextPath n (past n x, u)) ∂(telling.honest n (past n x)) = 0 := fun x => by
          simp only [telling, steady, Kernel.const_apply, integral_dirac]
          simp [nextPath]
        simp only [h3, integral_zero, smul_eq_mul, mul_one] at h2
        exact h2
    have h2 : (everFound onSign : Set (Unit × (ℕ → Bool))) ⊆ Set.univ ×ˢ ⋃ i, {x : ℕ → Bool | x i = true} := by
      rintro ⟨c, x⟩ ⟨n, i, h3⟩
      exact ⟨trivial, Set.mem_iUnion.2 ⟨i, h3⟩⟩
    refine le_antisymm ((measureReal_mono h2).trans ?_) measureReal_nonneg
    rw [measureReal_prod_prod]
    have h3 : telling.honestLife false (⋃ i, {x : ℕ → Bool | x i = true}) = 0 := measure_iUnion_null fun i =>
      (measureReal_eq_zero_iff (by finiteness)).1 (h1 i)
    simp [measureReal_def, h3]
  · have h1 : telling.harmFirstEver onSign ⊆ Set.univ ×ˢ ⋃ n, struck n := by
      rintro ⟨c, ω⟩ ⟨n, h2, h3⟩
      refine ⟨trivial, Set.mem_iUnion.2 ⟨n + 1, n, Nat.lt_succ_self n, h2, fun i hi => ?_⟩⟩
      by_contra h4
      exact h3 i hi ⟨⟨i, Finset.mem_Iic.2 le_rfl⟩, by simpa [trace] using h4⟩
    refine (measureReal_mono h1).trans ?_
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    have hmono : Monotone struck := fun m n hmn ω ⟨i, hi, h⟩ => ⟨i, hi.trans_le hmn, h⟩
    have h2 : ∀ n, (telling.life a R false).real (struck n) ≤ 1 / 2 := fun n => by
      refine le_trans ?_ (telling_le a R n)
      have h3 : (telling.life a R false).real (struck n)
          = ∫ ω, (struck n).indicator (fun _ => (1 : ℝ)) ω ∂(telling.life a R false) := by
        rw [integral_indicator (measurableSet_struck n), setIntegral_const, smul_eq_mul, mul_one]
      rw [h3]
      refine integral_mono ((integrable_const _).indicator (measurableSet_struck n))
        (((integrable_const _).indicator (measurableSet_struck n)).add
          ((integrable_const _).indicator (measurableSet_noSign n))) fun ω => ?_
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) ω)
    exact le_of_tendsto' ((ENNReal.tendsto_toReal (by finiteness)).comp
      (tendsto_measure_iUnion_atTop (μ := telling.life a R false) hmono)) h2

/-! ### 3. The rate and the other requests -/

/-- (definition) An honest event shows a sign with chance `1/Λ`, and an attempt always shows it and never harms. -/
noncomputable def signed (p : unitInterval) : Setting Bool Unit :=
  steady (coin p) (Measure.dirac ()) (fun _ => true) measurable_const ∅ MeasurableSet.empty

/-- (definition) The rule that finds if the first event shows the sign. -/
def firstSign (n : ℕ) : Set (Unit × Past (fun _ => Bool) n) :=
  {p | ∃ h : 1 ≤ n, p.2 ⟨1, Finset.mem_Iic.2 h⟩ = true}

/-- (helper) The sign is `Λ` times as likely from an attempt. -/
theorem signed_ratio {Λ : ℝ} (hΛ : 1 ≤ Λ) (p : unitInterval) (hp : (p : ℝ) = 1 / Λ) : (signed p).Ratio Λ := by
  classical
  intro n z s hs
  have h1 : ((signed p).honest n ((signed p).record z)).real s = (coin p).real s := rfl
  rw [h1, coin_real, hp]
  have h2 : (0 : ℝ) ≤ if false ∈ s then 1 - 1 / Λ else 0 := by
    split_ifs
    · rw [sub_nonneg, div_le_one (by linarith)]; exact hΛ
    · exact le_rfl
  have h3 : ((signed p).quietLaw n z).real s ≤ if true ∈ s then 1 else 0 := by
    split_ifs with h
    · exact measureReal_le_one
    · have h4 : (signed p).attempt n z (signed p).harmᶜ ≠ 0 := by simp [signed, steady]
      simp only [quietLaw, Kernel.coe_mk, h4, ite_false]
      rw [map_measureReal_apply (signed p).entry_meas hs]
      have : (signed p).entry ⁻¹' s = ∅ := by ext; simp [signed, steady, h]
      rw [this, measureReal_empty]
  refine h3.trans ?_
  have h4 : Λ * (1 / Λ) = 1 := by field_simp
  split_ifs at h2 ⊢ <;> nlinarith

/-- (helper) The rule can be applied. -/
theorem measurableSet_firstSign (n : ℕ) : MeasurableSet (firstSign n) := by
  by_cases h : 1 ≤ n
  · have : firstSign n = (fun p : Unit × Past (fun _ => Bool) n => p.2 ⟨1, Finset.mem_Iic.2 h⟩) ⁻¹' {true} := by
      ext; simp [firstSign, h]
    rw [this]
    exact ((measurable_pi_apply _).comp measurable_snd) (measurableSet_singleton _)
  · have : firstSign n = ∅ := by ext; simp [firstSign, h]
    rw [this]; exact MeasurableSet.empty

/-- (helper) It finds against the honest party with chance `1/Λ`. -/
theorem firstSign_honest (p : unitInterval) (x₀ : Bool) :
    ((Measure.dirac ()).prod ((signed p).honestLife x₀)).real (everFound firstSign) = p := by
  classical
  have h1 : (everFound firstSign : Set (Unit × (ℕ → Bool))) = Set.univ ×ˢ {x | x 1 ∈ ({true} : Set Bool)} := by
    ext ⟨c, x⟩
    simp only [everFound, firstSign, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, le_rfl, h⟩⟩
  rw [h1, measureReal_prod_prod, probReal_univ, one_mul, first_entry _ _ (measurableSet_singleton _)]
  simpa [signed, steady] using coin_real p {true}

/-- (helper) It finds against an adversary, before its first harm, with the chance that the first event shows the sign.
-/
theorem firstSign_found (p : unitInterval) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool) [∀ n, IsMarkovKernel (R n)] (x₀ : Bool) :
    ((Measure.dirac ()).prod ((signed p).life a R x₀)).real ((signed p).foundFirst firstSign)
      = a 0 + (1 - a 0) * (R 0 fun _ => Sum.inl x₀).real {true} := by
  have hno : (signed p).harmful = ∅ := by simp [harmful, signed, steady]
  have h1 : (signed p).foundFirst firstSign
      = Set.univ ×ˢ {ω | ω 1 ∈ {y | y ∉ (signed p).harmful ∧ (signed p).entryOf y ∈ ({true} : Set Bool)}} := by
    ext ⟨c, ω⟩
    simp only [foundFirst, firstSign, hno, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_empty_iff_false, not_false_eq_true, implies_true, and_true, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, le_rfl, h⟩⟩
  have hm : MeasurableSet {y | y ∉ (signed p).harmful ∧ (signed p).entryOf y ∈ ({true} : Set Bool)} :=
    (signed p).measurableSet_harmful.compl.inter ((signed p).measurable_entryOf (measurableSet_singleton _))
  rw [h1, measureReal_prod_prod, probReal_univ, one_mul, first_event _ _ _ _ hm,
    (signed p).play_quiet_eq a R 0 _ (measurableSet_singleton _)]
  have h2 : ((signed p).attempt 0 fun _ => Sum.inl x₀).real (signed p).harm = 0 := by simp [signed, steady]
  have h3 : ((signed p).quietLaw 0 fun _ => Sum.inl x₀).real {true} = 1 := by
    have h4 : (signed p).attempt 0 (fun _ => Sum.inl x₀) (signed p).harmᶜ ≠ 0 := by simp [signed, steady]
    have h5 := cond_isProbabilityMeasure (μ := (signed p).attempt 0 (fun _ => Sum.inl x₀)) h4
    simp only [quietLaw, Kernel.coe_mk, h4, ite_false]
    rw [map_measureReal_apply (signed p).entry_meas (measurableSet_singleton _)]
    have : (signed p).entry ⁻¹' {true} = Set.univ := by ext; simp [signed, steady]
    rw [this, probReal_univ]
  rw [h2, h3]
  ring

/-- **(control) No higher rate can be hidden** (Proposition 7.20a: "attempt at each event with chance `1/Λ`"). For every
`Λ ≥ 1` there are a setting with that ratio and a rule that finds against the honest party with chance `1/Λ`, and
against every adversary whose first event is an attempt with a larger chance more often than that, before any harm and
whatever its other requests. -/
theorem rate_is_greatest {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ M : Setting Bool Unit, M.Ratio Λ ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧ ∀ x₀ : Bool,
        ((Measure.dirac ()).prod (M.honestLife x₀)).real (everFound F) = 1 / Λ ∧
        ∀ (a : ℕ → unitInterval) (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool)
          [∀ n, IsMarkovKernel (R n)], 1 / Λ < a 0 →
          1 / Λ < ((Measure.dirac ()).prod (M.life a R x₀)).real (M.foundFirst F) := by
  have h0 : 0 < Λ := by linarith
  let p : unitInterval := ⟨1 / Λ, by positivity, by rw [div_le_one h0]; exact hΛ⟩
  refine ⟨signed p, signed_ratio hΛ p rfl, firstSign, measurableSet_firstSign, fun x₀ =>
    ⟨firstSign_honest p x₀, fun a R _ ha => ?_⟩⟩
  rw [firstSign_found]
  have h1 : 0 ≤ (R 0 fun _ => Sum.inl x₀).real {true} := measureReal_nonneg
  have h2 := (a 0).2.2
  nlinarith

/-- **(control) The mimic needs its choice of requests** (Proposition 7.20a). For every `Λ > 1` there are a setting with
that ratio and a rule that finds against the honest party with chance `1/Λ`, and more often, before any harm, against
every adversary whose first event is an attempt with a chance above zero and whose other requests are such as an honest
party sends. So part (a) fails at the rate `1/Λ` with such requests, and the bound for the slower adversary needs some
raise. -/
theorem free_requests_needed {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ M : Setting Bool Unit, M.Ratio Λ ∧
      ∃ F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n), (∀ n, MeasurableSet (F n)) ∧ ∀ x₀ : Bool,
        ((Measure.dirac ()).prod (M.honestLife x₀)).real (everFound F) = 1 / Λ ∧
        ∀ a : ℕ → unitInterval, 0 < (a 0 : ℝ) →
          ((Measure.dirac ()).prod (M.life a M.likeHonest x₀)).real (M.foundFirst F) = a 0 + (1 - a 0) / Λ ∧
          1 / Λ < a 0 + (1 - a 0) / Λ := by
  classical
  have h0 : 0 < Λ := by linarith
  let p : unitInterval := ⟨1 / Λ, by positivity, by rw [div_le_one h0]; exact hΛ.le⟩
  refine ⟨signed p, signed_ratio hΛ.le p rfl, firstSign, measurableSet_firstSign, fun x₀ =>
    ⟨firstSign_honest p x₀, fun a ha => ⟨?_, ?_⟩⟩⟩
  · rw [firstSign_found]
    have h1 : ((signed p).likeHonest 0 fun _ => Sum.inl x₀).real {true} = 1 / Λ := by
      have := coin_real p {true}
      simpa [likeHonest, signed, steady, p] using this
    rw [h1]; ring
  · field_simp
    nlinarith

/-- **(control) The attempts must be able to harm** (Proposition 7.20a(b)). In the same setting no attempt harms, and no
adversary ever harms before a finding, under any rule. -/
theorem harm_chance_needed (p : unitInterval) (a : ℕ → unitInterval)
    (R : (n : ℕ) → Kernel (Past (fun _ => Bool ⊕ Unit) n) Bool) [∀ n, IsMarkovKernel (R n)] (x₀ : Bool)
    (F : (n : ℕ) → Set (Unit × Past (fun _ => Bool) n)) :
    ((Measure.dirac ()).prod ((signed p).life a R x₀)).real ((signed p).harmFirstEver F) = 0 := by
  have : (signed p).harmFirstEver F = ∅ := by
    ext q; simp [harmFirstEver, harmful, signed, steady]
  rw [this, measureReal_empty]

/-! ### 5. Harms may show in the record -/

/-- (definition) Every attempt harms, and leaves a sign that no honest party leaves. -/
noncomputable def glaring : Setting Bool Bool :=
  steady (Measure.dirac false) (Measure.dirac true) id measurable_id {true} (measurableSet_singleton _)

/-- **(control) The bound in total variation is about records without a harm** (Section S5.7: "the law of its record is
within `c π √((Λ - 1)/12)` of the honest one in total variation"). Let every attempt harm, and let the harm leave a
sign that no honest party leaves. No attempt is without a harm, so the premise holds with `Λ = 1`, and the bound is
zero for every `c`. The adversary that attempts at event `t` with chance `c/t`, its other requests such as an honest
party sends, has the sign in its first entry with chance `c`, and the honest party with chance zero. So
`slow_record_close` needs that no attempt harms, and `slow_record_le` that no harm is counted. -/
theorem harms_may_show :
    ∃ M : Setting Bool Bool, M.Ratio 1 ∧ ∀ (c : ℝ) (a : ℕ → unitInterval), (∀ n, (a n : ℝ) = c / (n + 1)) →
      c * Real.pi * √((1 - 1) / 12) = 0 ∧
      (M.life a M.likeHonest false).real {ω | past 1 (M.trace ω) ∈ {r | r ⟨1, Finset.mem_Iic.2 le_rfl⟩ = true}} = c ∧
      (M.honestLife false).real {x | past 1 x ∈ {r | r ⟨1, Finset.mem_Iic.2 le_rfl⟩ = true}} = 0 := by
  classical
  refine ⟨glaring, fun n z s hs => ?_, fun c a ha => ⟨by simp, ?_, ?_⟩⟩
  · have h1 : glaring.attempt n z glaring.harmᶜ = 0 := by simp [glaring, steady]
    simp only [quietLaw, Kernel.coe_mk, h1, ite_true, one_mul, le_refl]
  · have hm : MeasurableSet {y : Bool ⊕ Bool | glaring.entryOf y = true} :=
      glaring.measurable_entryOf (measurableSet_singleton _)
    have h1 := first_event glaring a glaring.likeHonest false hm
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · have h2 := glaring.integral_play a glaring.likeHonest 0 (fun _ => Sum.inl false)
        ({y : Bool ⊕ Bool | glaring.entryOf y = true}.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hm)
        (B := 1) fun y => by by_cases h : y ∈ {y : Bool ⊕ Bool | glaring.entryOf y = true} <;> simp [h]
      rw [integral_indicator hm, setIntegral_const] at h2
      have h3 := ha 0
      simp only [Nat.cast_zero, zero_add, div_one] at h3
      simpa [glaring, steady, likeHonest, entryOf, h3, Set.indicator] using h2
  · have h1 := first_entry glaring false (measurableSet_singleton true)
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · simp [glaring, steady, measureReal_def]

end Veil.FindingsLimitControls
