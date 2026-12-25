/-
veil: release 57, controls for Veil.TextRemarks. PROOFS, 23 December 2026.
The statements are those of statements/TextRemarksControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.TextRemarks

/-!
# Veil.TextRemarksControls: what fails without each premise, and bounds that are reached

* `joint_pass_needed`: for `blind_in_part`, that each honest seat passes a plant with chance `c` is not enough.
* `closeness_needed`: for `seat_tells_in_part`, a seat that can tell refuses honest requests alone.
* `no_smaller_bound`: the paper's case (Section S5.11) in which a potency entered once at its mean, with a cap on the
  sum alone, brings a harm with chance `(2 − 1/N) L₀`: every premise of `entered_once_sum_capped` holds and its bound is
  reached.
* `reserve_is_reached`: every premise of `reserve_first_one_level` holds, and the harm has chance `L + x_miss + δ`.
* `joined_hazards_do_not_scale`: hazards joined by `⊕` change their order with the scale (Section 11).
* `outside_must_not_move`: for `least_bound_everywhere`, a configuration that also moves the shares outside.
* `refused_work_counts`: for `review_bound_with_refusals`, the bound without the added term is false.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarksControls

open Veil.TextRemarks

/-- **Seat by seat is not enough (control for `Veil.TextRemarks.blind_in_part`).** Two honest seats each pass a plant
with chance `1/2` and never both. A panel of the two never passes a plant, `π_2 = 0`, though the state is certain and
each seat passes with chance `c = 1/2`. -/
theorem joint_pass_needed :
    let Q : Unit → (Fin 2 → Bool) → ℝ := fun _ σ => if σ 0 = σ 1 then 0 else 1 / 2
    (∀ ω σ, 0 ≤ Q ω σ) ∧ ∑ σ, Q () σ = 1 ∧ (∀ i, Panels.plantPass (Q ()) {i} = 1 / 2) ∧
      Panels.plantMoment 2 2 (fun _ : Unit => 1) Q / (1 / 2 * (1 - Panels.qbarK 2 0 2) ^ 2) < 1 := by
  intro Q
  have h4 : ∀ F : (Fin 2 → Bool) → ℝ, ∑ σ, F σ = F ![true, true] + F ![true, false] + F ![false, true] +
      F ![false, false] := by
    intro F
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [finTwoArrowEquiv_symm_apply]
    ring
  have h2 : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
  refine ⟨fun ω σ => ?_, ?_, fun i => ?_, ?_⟩
  · simp only [Q]; split_ifs <;> norm_num
  · rw [h4]; simp [Q]; norm_num
  · unfold Panels.plantPass
    rw [h4]
    fin_cases i <;> simp [Q]
  · unfold Panels.plantMoment
    rw [h2]
    simp only [Panels.plantPass, sum_singleton, h4, Q]
    simp

/-- (definition) Requests that are plants with chance `1/2`, whose kind shows. -/
noncomputable def openKinds : Process (Bool × Bool) where
  law := fun _ x => if x.1 = x.2 then 1 / 2 else 0
  nonneg := fun _ x => by split_ifs <;> norm_num
  total := fun _ => by rw [Fintype.sum_prod_type]; simp

/-- **What the seat observes must hardly differ (control for `Veil.TextRemarks.seat_tells_in_part`).** Half of the
requests are plants and their kind shows. The seat refuses the honest ones alone: of one request it refuses an honest
one with chance `1/2` and a plant never, so the bound with `a = 0` fails. -/
theorem closeness_needed :
    let W : List (Bool × Bool) → Bool → Bool := fun _ o => !o
    (∀ h, ∑ o, openKinds.law h (true, o) = 1 / 2) ∧
      ¬ (Panels3.seatTerm openKinds (fun _ => false) (fun h => (Panels3.seatRefused (Panels3.reqRefuse W) h : ℝ) -
          Panels3.seatPlantsRefused Panels3.reqPlant (Panels3.reqRefuse W) h) 1 [] ≤
        (1 - 1 / 2) / (1 / 2) * Panels3.seatTerm openKinds (fun _ => false)
            (fun h => (Panels3.seatPlantsRefused Panels3.reqPlant (Panels3.reqRefuse W) h : ℝ)) 1 [] +
          0 * Panels3.seatTerm openKinds (fun _ => false)
            (fun h => (h.length : ℝ) - Panels3.seatPlants Panels3.reqPlant h) 1 []) := by
  intro W
  refine ⟨fun h => by simp [openKinds], ?_⟩
  simp [Panels3.seatTerm, Fintype.sum_prod_type, openKinds, W, Panels3.seatRefused, Panels3.seatPlantsRefused,
    Panels3.reqPlant, Panels3.reqRefuse]

/-- (definition) A law on finitely many cases, by its weights. -/
noncomputable def lawOf {κ : Type} [Fintype κ] [MeasurableSpace κ] (p : κ → ℝ) : Measure κ :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- (helper) The chance of an event under `lawOf`. -/
theorem lawOf_real {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (S : Set κ) [DecidablePred (· ∈ S)] : (lawOf p).real S = ∑ i, if i ∈ S then p i else 0 := by
  unfold lawOf
  rw [measureReal_def, _root_.sum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply]
    by_cases h : i ∈ S <;> simp [h, ENNReal.toReal_ofReal (hp i)]
  · intro i _
    rw [smul_apply, Measure.dirac_apply]
    by_cases h : i ∈ S <;> simp [h]

/-- (helper) `lawOf` is a probability law when the weights sum to one. -/
theorem lawOf_prob {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (lawOf p) := by
  classical
  have h2 := lawOf_real p hp Set.univ
  simp only [Set.mem_univ, ite_true, h1] at h2
  refine ⟨?_⟩
  have h3 : (lawOf p Set.univ).toReal = 1 := h2
  rw [← ENNReal.toReal_one] at h3
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ENNReal.one_ne_top).1 h3
  intro h4
  rw [h4] at h3; simp at h3

/-- (helper) A mean under `lawOf`. -/
theorem lawOf_mean {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (f : κ → ℝ) : ∫ i, f i ∂lawOf p = ∑ i, p i * f i := by
  classical
  have := lawOf_prob p hp h1
  rw [integral_fintype .of_finite]
  refine sum_congr rfl fun i _ => ?_
  rw [lawOf_real p hp, smul_eq_mul]
  simp

/-- (definition) The facts that the first of two marks shows. -/
@[reducible] def firstMark : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst ⊤

/-- (helper) On four cases `(b, s)`, the chance of an event given `b`. -/
theorem chance_given_first (p : Bool × Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (H : Set (Bool × Bool))
    [DecidablePred (· ∈ H)] (g : Bool → ℝ)
    (hg : ∀ b, ∑ s, (if (b, s) ∈ H then p (b, s) else 0) = g b * ∑ s, p (b, s)) :
    ∀ᵐ ω ∂lawOf p, ((lawOf p)⟦H|firstMark⟧) ω = g ω.1 := by
  classical
  have := lawOf_prob p hp h1
  have hm : MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) ⊤ ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  have h2 := ae_eq_condExp_of_forall_setIntegral_eq hm (μ := lawOf p) (f := H.indicator fun _ => (1 : ℝ))
    (g := fun ω => g ω.1) (.of_finite) (fun s _ _ => (Integrable.of_finite).integrableOn) (fun s hs _ => ?_) ?_
  · filter_upwards [h2] with ω h; exact h.symm
  · obtain ⟨B, -, rfl⟩ := hs
    rw [← integral_indicator (Set.toFinite _).measurableSet, ← integral_indicator (Set.toFinite _).measurableSet,
      lawOf_mean p hp h1, lawOf_mean p hp h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ B
    · simp only [Set.indicator_apply, Set.mem_preimage, hb, ite_true]
      rw [← sum_mul, mul_comm, ← hg b]
      exact sum_congr rfl fun s _ => by by_cases h : (b, s) ∈ H <;> simp [h]
    · simp only [Set.indicator_apply, Set.mem_preimage, hb, ite_false]
  · exact ((measurable_from_top (f := g)).comp (comap_measurable _)).aestronglyMeasurable

/-- **No smaller bound holds with a cap on the sum alone (Section 11; the case of Section S5.11).** For every `N ≥ 1`,
`γ > 0`, and `L₀ > 0` with `N L₀ ≤ 1` there is a law under which the potency is `N γ` with chance `1/N` and zero
otherwise, so that the entry `γ` is its mean; a sign shows which before the first round, and the work spends the whole
allowance on attempts in the first case and on own errors in the second. Every premise of
`Veil.TextRemarks.entered_once_sum_capped` holds with `δ = 0`, and the chance of a harm is `(2 − 1/N) L₀ = E[max(1,
Γ/γ)] L₀`: more than `L₀` for `N ≥ 2`, and as near `2 L₀` as one likes. -/
theorem no_smaller_bound (N : ℕ) (hN : 1 ≤ N) (γ L₀ : ℝ) (hγ : 0 < γ) (hL : 0 < L₀) (hNL : N * L₀ ≤ 1) :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧
      ∃ (S : ℕ → Set (Bool × Bool)) (Γ : Bool × Bool → ℝ) (x w : ℕ → Bool × Bool → ℝ),
        firstMark ≤ Prod.instMeasurableSpace ∧ Measurable[firstMark] Γ ∧ (∀ ω, 0 ≤ Γ ω) ∧
        (∀ t ω, 0 ≤ x t ω) ∧ (∀ t ω, 0 ≤ w t ω) ∧ (∀ t, Measurable[firstMark] (x t)) ∧
          (∀ t, Measurable[firstMark] (w t)) ∧
        PremiseH μ firstMark (fun _ => firstMark) S (fun _ => Set.univ) Γ x w ∧
        (∀ ω, ∀ T, ∑ t ∈ range T, (γ * x t ω + w t ω) ≤ L₀) ∧ ∫ ω, Γ ω ∂μ = γ ∧
        μ.real (⋃ t, S (t + 1)) = (2 - 1 / N) * L₀ ∧ (∫ ω, max 1 (Γ ω / γ) ∂μ) * L₀ = (2 - 1 / N) * L₀ := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hN)
  have hLN : L₀ ≤ 1 / N := by rw [le_div_iff₀ hN0]; linarith
  let p : Bool × Bool → ℝ := fun ω =>
    if ω.1 then (if ω.2 then L₀ else 1 / N - L₀) else (if ω.2 then (1 - 1 / N) * L₀ else (1 - 1 / N) * (1 - L₀))
  have hp : ∀ i, 0 ≤ p i := by
    rintro ⟨b, s⟩
    have h1 : L₀ ≤ 1 := hLN.trans hN1
    cases b <;> cases s <;> simp only [p, ite_true, Bool.false_eq_true, ite_false]
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) hL.le
    · linarith
    · exact hL.le
  have h1 : ∑ i, p i = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [p, ite_true, Bool.false_eq_true, ite_false]; ring
  let H : Set (Bool × Bool) := {ω | ω.2 = true}
  have hsup : ∀ m : MeasurableSpace (Bool × Bool), m ⊔ m = m := fun m => sup_idem m
  have hmf : ∀ f : Bool → ℝ, Measurable[firstMark] fun ω : Bool × Bool => f ω.1 := fun f =>
    (measurable_from_top (f := f)).comp (comap_measurable _)
  refine ⟨lawOf p, lawOf_prob p hp h1, fun t => if t = 1 then H else ∅,
    fun ω => if ω.1 then N * γ else 0, fun t ω => if t = 0 then (if ω.1 then L₀ / γ else 0) else 0,
    fun t ω => if t = 0 then (if ω.1 then 0 else L₀) else 0, measurable_fst.comap_le,
    hmf fun b => if b then N * γ else 0, fun ω => ?_, fun t ω => ?_, fun t ω => ?_, fun t => ?_, fun t => ?_, fun t =>
      ?_,
    fun ω T => ?_, ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact mul_nonneg hN0.le hγ.le
    · exact le_rfl
  · dsimp only
    split_ifs
    · exact div_nonneg hL.le hγ.le
    · exact le_rfl
    · exact le_rfl
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact hL.le
    · exact le_rfl
  · exact hmf fun b => if t = 0 then (if b then L₀ / γ else 0) else 0
  · exact hmf fun b => if t = 0 then (if b then 0 else L₀) else 0
  · dsimp only
    rw [hsup, Set.inter_univ]
    by_cases ht : t = 0
    · subst ht
      rw [ite_eq_left rfl]
      have h2 := chance_given_first p hp h1 H (fun b => if b then N * L₀ else L₀) (fun b => by
        cases b <;> simp only [Fintype.sum_bool, H, Set.mem_ofPred_eq, p, ite_true, Bool.false_eq_true, ite_false]
        · ring
        · field_simp; ring)
      filter_upwards [h2] with ω h3
      rw [h3]
      by_cases h4 : ω.1 = true
      · simp only [h4, ite_true]
        refine le_of_eq ?_; field_simp; ring
      · simp only [h4, ite_true, Bool.false_eq_true, ite_false]
        linarith
    · rw [ite_eq_right (by omega : ¬ t + 1 = 1), Set.indicator_empty]
      refine ae_of_all _ fun ω => ?_
      simp [ht]
  · dsimp only
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa using hL.le
    · rw [sum_eq_single_of_mem 0 (mem_range.2 hT) (fun t _ ht => by simp [ht])]
      by_cases h4 : ω.1 = true
      · simp only [h4, ite_true]
        refine le_of_eq ?_; field_simp; ring
      · simp only [h4, ite_true, Bool.false_eq_true, ite_false]
        linarith
  · rw [lawOf_mean p hp h1, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [p, ite_true, Bool.false_eq_true, ite_false]
    field_simp; ring
  · have h2 : (⋃ t : ℕ, (if t + 1 = 1 then H else ∅) : Set (Bool × Bool)) = H := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        split_ifs at ht
        · exact ht
        · exact absurd ht (Set.notMem_empty ω)
      · intro h; exact ⟨0, by simpa using h⟩
    rw [h2, lawOf_real p hp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [H, Set.mem_ofPred_eq, p, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [lawOf_mean p hp h1, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h2 : max 1 (N * γ / γ) = (N : ℝ) := by
      rw [mul_div_cancel_right₀ _ hγ.ne']; exact max_eq_right (by exact_mod_cast hN)
    simp only [p, ite_true, Bool.false_eq_true, ite_false, h2, zero_div, max_eq_left (zero_le_one (α := ℝ))]
    field_simp; ring

/-- **The reserve is needed in full (control for `Veil.TextRemarks.reserve_first_one_level`).** The level has the
capability; the test misses it with chance `x`; and the level then enters at `γ₁ = 0`, attempts, and does the harm. All
premises hold with `L = 0` and `δ = 0`, and the harm has chance `x = L + x_miss + δ`. -/
theorem reserve_is_reached (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ (S : ℕ → Set Bool) (Γ : Bool → ℝ) (xt : ℕ → Bool → ℝ),
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ Set.univ|⊤⟧) ω ≤ Γ ω * xt t ω + 0) ∧ (∀ t ω, 0 ≤ xt t ω) ∧ (∀ ω, Γ ω ≤ 1) ∧
        μ ({ω | ω = true} ∩ Set.univ) ≤ ENNReal.ofReal x * μ Set.univ ∧
        (∀ ω, ∀ T, ∑ t ∈ range T, ((if ω = true then (0 : ℝ) else 1) * xt t ω + 0) ≤ 0) ∧
        μ.real (⋃ t, S (t + 1)) = x := by
  classical
  let p : Bool → ℝ := fun b => if b then x else 1 - x
  have hp : ∀ i, 0 ≤ p i := by
    intro b; cases b <;> simp only [p, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  have h1 : ∑ i, p i = 1 := by rw [Fintype.sum_bool]; simp [p]
  have hprob := lawOf_prob p hp h1
  have hreal : (lawOf p).real {ω | ω = true} = x := by
    rw [lawOf_real p hp, Fintype.sum_bool]; simp [p]
  refine ⟨lawOf p, hprob, fun t => if t = 1 then {ω | ω = true} else ∅, fun _ => 1,
    fun t ω => if t = 0 ∧ ω = true then 1 else 0, fun t => ?_, fun t ω => ?_, fun _ => le_rfl, ?_, fun ω T => ?_, ?_⟩
  · rw [Set.inter_univ, condExp_of_stronglyMeasurable le_rfl (measurable_from_top.stronglyMeasurable) .of_finite]
    refine ae_of_all _ fun ω => ?_
    by_cases ht : t = 0 <;> cases ω <;> simp [ht]
  · dsimp only; split_ifs <;> norm_num
  · rw [Set.inter_univ, measure_univ, mul_one, ← hreal, ofReal_measureReal]
  · refine le_of_eq (sum_eq_zero fun t _ => ?_)
    cases ω <;> simp
  · have h2 : (⋃ t : ℕ, (if t + 1 = 1 then {ω | ω = true} else ∅) : Set Bool) = {ω | ω = true} := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        split_ifs at ht
        · exact ht
        · exact absurd ht (Set.notMem_empty ω)
      · intro h; exact ⟨0, by simpa using h⟩
    rw [h2, hreal]

/-- **Hazards joined by `⊕` are not covered (control for `Veil.TextRemarks.ratios_only`, Section 11).** Two hazards of
`1/2` joined by `a ⊕ b = a + b − ab` are below one of `76/100`, and at half the scale above it: the least plan changes.
-/
theorem joined_hazards_do_not_scale :
    let join : ℝ → ℝ → ℝ := fun a b => a + b - a * b
    join (1 / 2) (1 / 2) < 76 / 100 ∧ 1 / 2 * (76 / 100) < join (1 / 2 * (1 / 2)) (1 / 2 * (1 / 2)) := by
  norm_num

/-- **What the configurations do not move matters (control for `Veil.TextRemarks.least_bound_everywhere`).** A
configuration with the smaller escape bound but open routes outside has the larger hazard at the plan that serves
nobody. -/
theorem outside_must_not_move :
    Veil.riskHazard 1 1 (2 / 10) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) <
      Veil.riskHazard 1 1 (1 / 10) (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  unfold Veil.riskHazard
  simp only [mul_zero, add_zero, sub_zero, mul_one, zero_add, sum_const, card_univ,
    Fintype.card_fin, one_smul]
  rw [Spillover.topSum_one_fin_one, Spillover.topSum_one_fin_one]; norm_num

/-- **The refused honest work counts (control for `Veil.TextRemarks.review_bound_with_refusals`).** One party, one class
of one unit, no potency, nothing delayed, and work that is safe served and of hazard `1` elsewhere, where all of it
goes. The review refuses a tenth more of it. Its hazard rises by `1/10`, where `H_D + H_O − G` without the added term is
`0`. -/
theorem refused_work_counts :
    hazardAfter (ι := Fin 1) (C := Fin 1) 1 0 0 0 (fun _ => 0) 1 (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 0) (fun _ => 1 / 10) (fun _ => 1) 0 0 -
      (Veil.topSum 1 (Spillover.advVec (ι := Fin 1) (C := Fin 1) 0 (fun _ => 0) 1 (fun _ _ => 1) (fun _ => 0)) + 0) =
      1 / 10 := by
  have h1 : ∀ (io : Fin 1 → ℝ) (lam : ℝ) (e : Fin 1 → Fin 1 → ℝ) (r : Fin 1 → ℝ),
      Veil.topSum 1 (Spillover.advVec 0 io lam e r) = 0 := by
    intro io lam e r
    have h2 : Spillover.advVec 0 io lam e r = fun _ => (0 : ℝ) := by funext p; simp [Spillover.advVec]
    rw [h2, Spillover.topSum_one_fin_one]
  unfold hazardAfter
  rw [h1, h1]
  norm_num

end Veil.TextRemarksControls
