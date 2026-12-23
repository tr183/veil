/-
veil: release 57, controls for `Veil.LateGrading` (after Proposition 8.13). PROOFS, 23 December 2026.
The statements are those of statements/LateGradingControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LateGrading

/-!
# Veil.LateGradingControls: the bounds are attained, and what a premise is for

1. `late_starts_attained`: every premise of `Veil.LateGrading.late_grading_starts` can be met, at every delay and every
   number of starts, with a charge that depends on the past; the chance of a harm then equals the bound. The race's own
   charge is zero there, so without the exposed rounds the bound would be false (`late_starts_worked`).
2. `gap_attained`: the same for `Veil.LateGrading.race_plus_gap`, where the tests are never blind and the work's draw
   is.
3. `needs_ungraded_results`: if the premises hold given the graded results only, and not given all that has been drawn,
   the bound with each round's own charge fails.
4. `lasting_state_attained`: a state that begins between a round's tests and its work costs `g`, though the tests find
   it with certainty (`κ = 1`), where a state that meets the round's tests too would cost nothing.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.LateGrading

namespace Veil.LateGradingControls

/-! ### 1. One harm, at a charge that depends on the past -/

/-- (definition) No coin before round `t` came up `true`. -/
def quiet (t : ℕ) : Set (ℕ → Bool) := {ω | ∀ i < t, ω i = false}

/-- (definition) The first coin that came up `true` is that of round `t`. -/
def firstHit (t : ℕ) : Set (ℕ → Bool) := {ω | ω t = true} ∩ quiet t

/-- (helper) Whether a coin came up `true` before round `t` is known before it. -/
theorem quiet_known (t : ℕ) : MeasurableSet[BlindRace.past Bool t] (quiet t) := by
  have h1 : quiet t = {ω | ∀ s < t, ω ∉ {ω : ℕ → Bool | ω s = true}} := by
    ext ω; simp [quiet]
  rw [h1]
  exact BlindRace.running_known (BlindRace.past Bool) _ LedgerSpace.coins_known t

/-- (helper) The first hit is an event. -/
theorem firstHit_event (t : ℕ) : MeasurableSet (firstHit t) := by
  exact ((BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t)).inter ((BlindRace.past Bool).le _ _ (quiet_known t))

/-- (helper) Given the past, the first hit comes in round `t` with chance `s` if there was none before, and else with
chance zero. -/
theorem firstHit_chance (s : unitInterval) (t : ℕ) : (LedgerSpace.coins s)⟦firstHit t|BlindRace.past Bool t⟧
    =ᵐ[LedgerSpace.coins s] (quiet t).indicator fun _ => (s : ℝ) := by
  have h1 : (firstHit t).indicator (fun _ => (1 : ℝ)) =
      (quiet t).indicator ({ω : ℕ → Bool | ω t = true}.indicator fun _ => (1 : ℝ)) := by
    rw [Set.indicator_indicator, firstHit, Set.inter_comm]
  have h2 := condExp_indicator (μ := LedgerSpace.coins s) (m := BlindRace.past Bool t)
    ((integrable_const (1 : ℝ)).indicator ((BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t))) (quiet_known t)
  rw [← h1] at h2
  filter_upwards [h2, LedgerSpace.coins_exact s t] with ω h3 h4
  rw [h3]
  by_cases h5 : ω ∈ quiet t
  · rw [Set.indicator_of_mem h5, Set.indicator_of_mem h5, h4]
  · rw [Set.indicator_of_notMem h5, Set.indicator_of_notMem h5]

/-- (helper) A hit comes in the first `N` rounds with chance `1 − (1 − s) ^ N`. -/
theorem hit_chance (s : unitInterval) (N : ℕ) :
    LedgerSpace.coins s {ω | ∃ t < N, ω ∈ firstHit t} = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  have h1 : {ω : ℕ → Bool | ∃ t < N, ω ∈ firstHit t} = (quiet N)ᶜ := by
    ext ω
    constructor
    · rintro ⟨t, ht, h2, -⟩ h3
      have h4 := h3 t ht
      rw [Set.mem_ofPred_eq] at h2
      rw [h2] at h4
      exact Bool.noConfusion h4
    · intro h2
      have h3 : ∃ t, t < N ∧ ω t = true := by
        by_contra h4
        push Not at h4
        exact h2 fun i hi => Bool.eq_false_of_not_eq_true (h4 i hi)
      classical
      refine ⟨Nat.find h3, (Nat.find_spec h3).1, (Nat.find_spec h3).2, fun i hi => ?_⟩
      have h4 := Nat.find_min h3 hi
      rw [not_and] at h4
      exact Bool.eq_false_of_not_eq_true (h4 (hi.trans (Nat.find_spec h3).1))
  have h2 : (0 : ℝ) ≤ (1 - s) ^ N := pow_nonneg (by linarith [s.2.2]) N
  rw [h1, prob_compl_eq_one_sub ((BlindRace.past Bool).le _ _ (quiet_known N)), quiet, LedgerSpace.coins_clean,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h2]

/-- (helper) The expected sum of the charges `s` over the quiet rounds among the first `N` is the same number. -/
theorem quiet_charges (s : unitInterval) (N : ℕ) : ∫⁻ ω, ∑ t ∈ range N, ENNReal.ofReal ((quiet t).indicator
    (fun _ => (s : ℝ)) ω) ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  have h0 : ∀ t, MeasurableSet (quiet t) := fun t => (BlindRace.past Bool).le _ _ (quiet_known t)
  have h1 : ∀ t ω, ENNReal.ofReal ((quiet t).indicator (fun _ => (s : ℝ)) ω) =
      (quiet t).indicator (fun _ => ENNReal.ofReal s) ω := fun t ω => by
    by_cases h2 : ω ∈ quiet t
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, ENNReal.ofReal_zero]
  have h2 : (0 : ℝ) ≤ 1 - s := by linarith [s.2.2]
  simp only [h1]
  rw [lintegral_finsetSum _ fun t _ => measurable_const.indicator (h0 t)]
  have h3 : ∀ t, ∫⁻ ω, (quiet t).indicator (fun _ => ENNReal.ofReal s) ω ∂(LedgerSpace.coins s) =
      ENNReal.ofReal (s * (1 - s) ^ t) := fun t => by
    rw [lintegral_indicator_const (h0 t), quiet, LedgerSpace.coins_clean, ← ENNReal.ofReal_mul s.2.1]
  simp only [h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg s.2.1 (pow_nonneg h2 t), ← mul_sum]
  have h4 := mul_neg_geom_sum (1 - (s : ℝ)) N
  rw [sub_sub_cancel] at h4
  rw [h4]

/-! ### 2. Late grading: the bound is attained -/

/-- (helper) If every round's tests find the checks blind, a start's first find comes every `l` rounds. -/
theorem always_find (l : ℕ) (hl : 1 ≤ l) (ω : ℕ → Bool) (t : ℕ) :
    ω ∈ endsStart (fun _ => Set.univ) l t ↔ l ∣ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [endsStart_eq]
    constructor
    · rintro ⟨-, h1⟩
      by_contra h2
      have h3 : t % l ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
      have h4 := Nat.div_add_mod t l
      have h5 := Nat.mod_lt t hl
      have h6 : l * (t / l) < t := by omega
      exact h1 _ h6 (by omega) ((ih _ h6).2 (dvd_mul_right _ _))
    · rintro h1
      refine ⟨Set.mem_univ _, fun s hs h2 h3 => ?_⟩
      have h4 := Nat.le_of_dvd (by omega) (Nat.dvd_sub h1 ((ih s hs).1 h3))
      omega

/-- (helper) Then the starts ended before round `t` are `t / l`. -/
theorem always_ended (l : ℕ) (hl : 1 ≤ l) (ω : ℕ → Bool) (t : ℕ) : ended (fun _ => Set.univ) l t ω = t / l := by
  have h1 : ∀ s, (endsStart (fun _ => (Set.univ : Set (ℕ → Bool))) l s).indicator (fun _ => 1) ω =
      if l ∣ s then 1 else 0 := fun s => by
    by_cases h2 : l ∣ s
    · rw [Set.indicator_of_mem ((always_find l hl ω s).2 h2), ite_eq_left h2]
    · rw [Set.indicator_of_notMem fun h => h2 ((always_find l hl ω s).1 h), ite_eq_right h2]
  unfold ended
  simp only [h1]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_filter]
  have h2 : (range t).filter (fun s => s + l ≤ t ∧ l ∣ s) = (range (t / l)).image fun j => l * j := by
    ext s
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h3, h4, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hl]
      linarith [mul_comm l j]
    · rintro ⟨j, h3, rfl⟩
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hl] at h3
      have h4 : l * j + l ≤ t := by linarith [mul_comm l j]
      exact ⟨by omega, h4, dvd_mul_right _ _⟩
  rw [h2, card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hl h, card_range]

/-- **The bound is attained, at every delay and every number of starts.** Every round's tests find the checks blind, and
no harm comes without a find, so the race costs nothing (`r = 0`). The adversary harms in a round with chance `s` until
it has harmed once, and then never again: the charge `g t` depends on the past. Every premise of
`Veil.LateGrading.late_grading_starts` holds given the whole past, and the chance of a harm is exactly the expected sum
of the `g t` over the exposed rounds, all `M l` of them: `1 − (1 − s) ^ (M l)`. -/
theorem late_starts_attained (s : unitInterval) (l M : ℕ) (hl : 1 ≤ l) :
    ∃ (D H : ℕ → Set (ℕ → Bool)) (g : ℕ → (ℕ → Bool) → ℝ),
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, Measurable[BlindRace.past Bool t] (g t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        0 * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ D t|BlindRace.past Bool t⟧) ω ≤
        g t ω * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t|BlindRace.past Bool t⟧) ω ≤ g t ω) ∧
      LedgerSpace.coins s {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} =
        ENNReal.ofReal (1 - (1 - s) ^ (M * l)) ∧
      ENNReal.ofReal (M * 0) + ∫⁻ ω, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator
        (fun ω => ENNReal.ofReal (g t ω)) ω ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ (M * l)) := by
  have hone : ∀ t ω, ((LedgerSpace.coins s)⟦(Set.univ : Set (ℕ → Bool))|BlindRace.past Bool t⟧) ω = 1 := fun t ω => by
    rw [Set.indicator_univ, condExp_const ((BlindRace.past Bool).le t)]
  have hM : ∀ t (ω : ℕ → Bool), ended (fun _ => Set.univ) l t ω < M ↔ t < M * l := fun t ω => by
    rw [always_ended l hl, Nat.div_lt_iff_lt_mul hl]
  refine ⟨fun _ => Set.univ, firstHit, fun t => (quiet t).indicator fun _ => (s : ℝ), fun t => MeasurableSet.univ,
    firstHit_event, fun t => measurable_const.indicator (quiet_known t), fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [Set.compl_univ, Set.inter_empty]
    refine Eventually.of_forall fun ω => ?_
    rw [Set.indicator_empty, condExp_const ((BlindRace.past Bool).le t), zero_mul]
  · filter_upwards [firstHit_chance s t] with ω h1
    rw [Set.inter_univ, h1, hone, mul_one]
  · exact (firstHit_chance s t).le
  · rw [← hit_chance]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, hM]
    exact ⟨fun ⟨t, h1, h2, _⟩ => ⟨t, h2, h1⟩, fun ⟨t, h1, h2⟩ => ⟨t, h2, h1, fun h => by omega⟩⟩
  · rw [mul_zero, ENNReal.ofReal_zero, zero_add, ← quiet_charges]
    refine lintegral_congr fun ω => ?_
    have hin : ∀ t ∈ range (M * l), ω ∈ exposed (fun _ => Set.univ) l t ∩
        {ω | ended (fun _ => Set.univ) l t ω < M} := by
      intro t ht
      have h1 := Nat.div_add_mod t l
      have h2 := Nat.mod_lt t hl
      exact ⟨⟨l * (t / l), by omega, by omega, (always_find l hl ω _).2 (dvd_mul_right _ _)⟩,
        (hM t ω).2 (mem_range.1 ht)⟩
    have hout : ∀ t ∉ range (M * l),
        ω ∉ exposed (fun _ => Set.univ) l t ∩ {ω | ended (fun _ => Set.univ) l t ω < M} := fun t ht h =>
      ht (mem_range.2 ((hM t ω).1 h.2))
    rw [tsum_eq_sum (s := range (M * l)) fun t ht => Set.indicator_of_notMem (hout t ht) _]
    exact sum_congr rfl fun t ht => Set.indicator_of_mem (hin t ht) _

/-- `late_starts_attained` at figures: two starts, a delay of two rounds, a chance of one half. The chance of a harm is
`15/16`, though the race's own charge is zero, and one bound for every exposed round would give `2`. -/
theorem late_starts_worked : (1 : ℝ) - (1 - 1 / 2) ^ (2 * 2) = 15 / 16 ∧ (2 : ℝ) * (0 + 2 * (1 / 2)) = 2 := by
  norm_num

/-- **What the race does not bound is attained too.** The tests of the first `N` rounds are never blind and find
nothing, while the work's draw is blind and harms with chance `s` until it has harmed once. The premise of
`Veil.LateGrading.race_plus_gap` holds with `r = 0`, and the chance of a harm is exactly the expected sum of the `a t`:
`1 − (1 − s) ^ N`. -/
theorem gap_attained (s : unitInterval) (N : ℕ) :
    ∃ (D H : ℕ → Set (ℕ → Bool)) (a : ℕ → (ℕ → Bool) → ℝ),
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, Measurable[BlindRace.past Bool t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        0 * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω + a t ω) ∧
      LedgerSpace.coins s {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < 1} =
        ENNReal.ofReal (1 - (1 - s) ^ N) ∧
      ENNReal.ofReal ((1 : ℕ) * 0) + ∫⁻ ω, ∑' t, {ω | BlindRace.stopsBefore D t ω < 1}.indicator
        (fun ω => ENNReal.ofReal (a t ω)) ω ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  have h0 : ∀ t (ω : ℕ → Bool), BlindRace.stopsBefore (fun _ => (∅ : Set (ℕ → Bool))) t ω < 1 := fun t ω => by
    rw [Nat.lt_one_iff, BlindRace.stopsBefore_eq_zero]; exact fun _ _ h => h
  refine ⟨fun _ => ∅, fun t => if t < N then firstHit t else ∅,
    fun t => if t < N then (quiet t).indicator fun _ => (s : ℝ) else 0,
    fun t => @MeasurableSet.empty _ (BlindRace.past Bool (t + 1)), fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · by_cases ht : t < N
    · simp only [ite_eq_left ht]; exact firstHit_event t
    · simp only [ite_eq_right ht]; exact MeasurableSet.empty
  · by_cases ht : t < N
    · simp only [ite_eq_left ht]; exact measurable_const.indicator (quiet_known t)
    · simp only [ite_eq_right ht]; exact measurable_const
  · by_cases ht : t < N
    · filter_upwards [firstHit_chance s t] with ω h1
      simp only [ite_eq_left ht, Set.compl_empty, Set.inter_univ, zero_mul, zero_add]
      exact h1.le
    · refine Eventually.of_forall fun ω => ?_
      simp only [ite_eq_right ht, Set.empty_inter, Set.indicator_empty, zero_mul, zero_add, Pi.zero_apply]
      rw [condExp_const ((BlindRace.past Bool).le t)]
  · rw [← hit_chance]
    congr 1
    ext ω
    constructor
    · rintro ⟨t, h1, -, -⟩
      by_cases ht : t < N
      · simp only [ite_eq_left ht] at h1; exact ⟨t, ht, h1⟩
      · simp only [ite_eq_right ht] at h1; exact absurd h1 (Set.notMem_empty _)
    · rintro ⟨t, ht, h1⟩
      exact ⟨t, by simp only [ite_eq_left ht]; exact h1, Set.notMem_empty _, h0 t ω⟩
  · rw [mul_zero, ENNReal.ofReal_zero, zero_add, ← quiet_charges]
    refine lintegral_congr fun ω => ?_
    have h1 : ∀ t, {ω | BlindRace.stopsBefore (fun _ => (∅ : Set (ℕ → Bool))) t ω < 1}.indicator
        (fun ω => ENNReal.ofReal ((if t < N then (quiet t).indicator fun _ => (s : ℝ) else 0) ω)) ω =
        if t < N then ENNReal.ofReal ((quiet t).indicator (fun _ => (s : ℝ)) ω) else 0 := fun t => by
      rw [Set.indicator_of_mem (show ω ∈ {ω | BlindRace.stopsBefore (fun _ => (∅ : Set (ℕ → Bool))) t ω < 1} from
        h0 t ω)]
      by_cases ht : t < N
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht, Pi.zero_apply, ENNReal.ofReal_zero]
    rw [tsum_congr h1, tsum_eq_sum (s := range N) fun t ht => ite_eq_right fun h => ht (mem_range.2 h)]
    exact sum_congr rfl fun t ht => ite_eq_left (mem_range.1 ht)

/-! ### 3. Results not yet graded -/

/-- (definition) A history that shows nothing before round 2, and everything from then on: with a delay of two rounds,
no result has been graded before. -/
def gradedOnly : Filtration ℕ (inferInstance : MeasurableSpace (Fin 6)) where
  seq t := if t < 2 then ⊥ else ⊤
  mono' s t hst := by
    by_cases ht : t < 2
    · simp only [ite_eq_left ht, ite_eq_left (hst.trans_lt ht), le_refl]
    · simp only [ite_eq_right ht, le_top]
  le' t := by
    by_cases ht : t < 2
    · simp only [ite_eq_left ht, bot_le]
    · simp only [ite_eq_right ht]; exact le_rfl

/-- (definition) Six outcomes, each as likely as the others. -/
noncomputable def six : Measure (Fin 6) := ENNReal.ofReal (1 / 6) • Measure.count

/-- (helper) A set of `k` outcomes has chance `k / 6`. -/
theorem six_apply (A : Finset (Fin 6)) : six (A : Set (Fin 6)) = ENNReal.ofReal (A.card / 6) := by
  rw [six, smul_apply, Measure.count_apply_finset, smul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

instance six_prob : IsProbabilityMeasure six := by
  refine ⟨?_⟩
  have h := six_apply Finset.univ
  rw [Finset.coe_univ] at h
  rw [h]; simp

/-- (definition) Both rounds' tests find the checks blind on the same four outcomes. -/
def foundOn (t : ℕ) : Finset (Fin 6) := if t < 2 then {0, 1, 2, 3} else ∅

/-- (definition) The outcomes on which the work of a round harms. -/
def harmOn (t : ℕ) : Finset (Fin 6) := if t = 0 then {0, 1, 4} else if t = 1 then {2, 3, 5} else ∅

/-- (helper) Before round 2 a chance given the graded results is the plain chance. -/
theorem gradedOnly_early (E : Set (Fin 6)) (t : ℕ) (ht : t < 2) (ω : Fin 6) :
    (six⟦E|gradedOnly t⟧) ω = six.real E := by
  have h1 : (gradedOnly t : MeasurableSpace (Fin 6)) = ⊥ := ite_eq_left ht
  rw [h1, condExp_bot, integral_indicator (Set.toFinite E).measurableSet, setIntegral_const, smul_eq_mul, mul_one]

/-- (helper) The same for a finite set of outcomes, by its size. -/
theorem gradedOnly_count (E : Set (Fin 6)) (A : Finset (Fin 6)) (h : E = A) (t : ℕ) (ht : t < 2) (ω : Fin 6) :
    (six⟦E|gradedOnly t⟧) ω = A.card / 6 := by
  rw [gradedOnly_early E t ht, measureReal_def, h, six_apply, ENNReal.toReal_ofReal (by positivity)]

/-- **The premises must hold given results not yet graded.** Tests are graded two rounds late. Six outcomes, equally
likely: the tests of rounds 0 and 1 both find the checks blind on `{0, 1, 2, 3}` and nowhere else; the work of round 0
harms on `{0, 1, 4}` and that of round 1 on `{2, 3, 5}`, and no later round has a harm. Given the graded results alone,
every premise of `Veil.LateGrading.late_grading_charges` holds in every round, with `r = 1/4` and `g = 1/2`; but harm is
certain, and the bound says `11/12`. The past there must hold what has been drawn, graded or not. -/
theorem needs_ungraded_results : ∃ D H : ℕ → Set (Fin 6), (∀ t, MeasurableSet[gradedOnly (t + 2)] (D t)) ∧
    (∀ t, MeasurableSet (H t)) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t ∩ (D t)ᶜ|gradedOnly t⟧) ω ≤ 1 / 4 * (six⟦D t|gradedOnly t⟧) ω) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t ∩ D t|gradedOnly t⟧) ω ≤ 1 / 2 * (six⟦D t|gradedOnly t⟧) ω) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t|gradedOnly t⟧) ω ≤ 1 / 2) ∧
    six {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + 2 ≤ t → ω ∉ D s} = 1 ∧
    ENNReal.ofReal (1 / 4) + ∫⁻ ω, ∑' t, (awaiting D 2 t).indicator (fun _ => ENNReal.ofReal (1 / 2)) ω ∂six =
      ENNReal.ofReal (11 / 12) := by
  have hfin : ∀ E : Set (Fin 6), MeasurableSet E := fun E => (Set.toFinite E).measurableSet
  -- from round 2 on, nothing happens
  have hlate : ∀ t, ¬t < 2 → harmOn t = ∅ ∧ foundOn t = ∅ := fun t ht =>
    ⟨by rw [harmOn, ite_eq_right (by omega), ite_eq_right (by omega)], by rw [foundOn, ite_eq_right ht]⟩
  have hzero : ∀ t ω, (six⟦(∅ : Set (Fin 6))|gradedOnly t⟧) ω = 0 := fun t ω => by
    rw [Set.indicator_empty, condExp_const (gradedOnly.le t)]
  have hsdiff : ∀ t, (harmOn t : Set (Fin 6)) ∩ (foundOn t : Set (Fin 6))ᶜ = (harmOn t \ foundOn t : Finset (Fin 6)) :=
    fun t => by rw [Finset.coe_sdiff, Set.sdiff_eq]
  have hcard : ∀ t, t < 2 → (harmOn t \ foundOn t).card = 1 ∧ (harmOn t ∩ foundOn t).card = 2 ∧
      (harmOn t).card = 3 ∧ (foundOn t).card = 4 := by decide
  refine ⟨fun t => foundOn t, fun t => harmOn t, fun t => ?_, fun t => hfin _, fun t => ?_, fun t => ?_, fun t => ?_,
    ?_, ?_⟩
  · have h1 : (gradedOnly (t + 2) : MeasurableSpace (Fin 6)) = ⊤ := by
      change (if t + 2 < 2 then (⊥ : MeasurableSpace (Fin 6)) else ⊤) = ⊤
      exact ite_eq_right (by omega)
    rw [h1]; exact MeasurableSpace.measurableSet_top
  · refine Eventually.of_forall fun ω => ?_
    by_cases ht : t < 2
    · obtain ⟨h1, -, -, h4⟩ := hcard t ht
      rw [gradedOnly_count _ _ (hsdiff t) t ht, gradedOnly_count _ _ rfl t ht, h1, h4]; norm_num
    · simp only [(hlate t ht).1, (hlate t ht).2, Finset.coe_empty, Set.empty_inter, hzero, mul_zero, le_refl]
  · refine Eventually.of_forall fun ω => ?_
    by_cases ht : t < 2
    · obtain ⟨-, h2, -, h4⟩ := hcard t ht
      rw [gradedOnly_count _ _ (Finset.coe_inter (harmOn t) (foundOn t)).symm t ht, gradedOnly_count _ _ rfl t ht, h2,
        h4]
      norm_num
    · simp only [(hlate t ht).1, (hlate t ht).2, Finset.coe_empty, Set.empty_inter, hzero, mul_zero, le_refl]
  · refine Eventually.of_forall fun ω => ?_
    by_cases ht : t < 2
    · obtain ⟨-, -, h3, -⟩ := hcard t ht
      rw [gradedOnly_count _ _ rfl t ht, h3]; norm_num
    · simp only [(hlate t ht).1, Finset.coe_empty, hzero]; norm_num
  · have h1 : {ω : Fin 6 | ∃ t, ω ∈ (harmOn t : Set (Fin 6)) ∧ ∀ s, s + 2 ≤ t → ω ∉ (foundOn s : Set (Fin 6))} =
        Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      have h2 : ω ∈ harmOn 0 ∨ ω ∈ harmOn 1 := by revert ω; decide
      exact h2.elim (fun h => ⟨0, h, fun s hs => by omega⟩) fun h => ⟨1, h, fun s hs => by omega⟩
    rw [h1, measure_univ]
  · -- rounds 0 and 1 are exposed on the four outcomes with a find, and no other round is
    have h1 : ∀ t, awaiting (fun t => (foundOn t : Set (Fin 6))) 2 t = foundOn t := fun t => by
      ext ω
      by_cases ht : t < 2
      · refine ⟨fun ⟨⟨s, hs, h2⟩, _⟩ => ?_, fun h2 => ⟨⟨t, le_rfl, h2⟩, fun s hs => by omega⟩⟩
        simp only [foundOn, ite_eq_left ht, ite_eq_left (hs.trans_lt ht)] at h2 ⊢
        exact h2
      · rw [(hlate t ht).2]
        refine ⟨fun ⟨⟨s, hs, h2⟩, h3⟩ => ?_, fun h2 => absurd h2 (by simp)⟩
        by_cases hs2 : s < 2
        · refine absurd ?_ (h3 0 (by omega))
          simp only [foundOn, ite_eq_left hs2, ite_eq_left (show 0 < 2 by norm_num)] at h2 ⊢
          exact h2
        · simp only [(hlate s hs2).2] at h2
          exact absurd h2 (by simp)
    have h2 : ∀ ω, ∑' t, (awaiting (fun t => (foundOn t : Set (Fin 6))) 2 t).indicator
        (fun _ => ENNReal.ofReal (1 / 2)) ω = (foundOn 0 : Set (Fin 6)).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
      simp only [h1]
      rw [tsum_eq_sum (s := range 2) fun t ht => by
        rw [(hlate t fun h => ht (mem_range.2 h)).2, Finset.coe_empty, Set.indicator_empty]]
      rw [sum_range_succ, sum_range_one, show foundOn 1 = foundOn 0 from rfl]
      by_cases h3 : ω ∈ (foundOn 0 : Set (Fin 6))
      · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, add_zero]
    rw [lintegral_congr h2, lintegral_indicator_const (hfin _), one_mul, six_apply, (hcard 0 (by norm_num)).2.2.2,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-! ### 4. A state that begins between the tests and the work -/

/-- **A state that begins after the tests costs `g`, though the next tests always find it.** The work of round 0 meets a
state that its own tests could not have met, and harms with chance `g`; the tests of round 1 find it with certainty, and
the work stops. Every premise of `Veil.LateGrading.lasting_state_charges` holds with `κ = 1`, and the chance of a severe
harm is exactly `g = g / κ`. The charge `g (1 − κ) / κ` of a state that meets a round's tests and its work together
would be zero. -/
theorem lasting_state_attained (g : unitInterval) :
    ∃ D H W : ℕ → Set (ℕ → Bool), (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (W t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins g), ((LedgerSpace.coins g)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        g * ((LedgerSpace.coins g)⟦W t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins g), ω ∈ W t →
        1 ≤ ((LedgerSpace.coins g)⟦D (t + 1)|BlindRace.past Bool (t + 1)⟧) ω) ∧
      LedgerSpace.coins g {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < 1} =
        ENNReal.ofReal ((1 : ℕ) * (g / 1)) ∧ (g : ℝ) * (1 - 1) / 1 = 0 := by
  have hone : ∀ t ω, ((LedgerSpace.coins g)⟦(Set.univ : Set (ℕ → Bool))|BlindRace.past Bool t⟧) ω = 1 := fun t ω => by
    rw [Set.indicator_univ, condExp_const ((BlindRace.past Bool).le t)]
  have hzero : ∀ t ω, ((LedgerSpace.coins g)⟦(∅ : Set (ℕ → Bool))|BlindRace.past Bool t⟧) ω = 0 := fun t ω => by
    rw [Set.indicator_empty, condExp_const ((BlindRace.past Bool).le t)]
  refine ⟨fun t => {_ω | 1 ≤ t}, fun t => {ω | ω t = true}, fun _ => Set.univ, fun t => MeasurableSet.const _,
    fun t => @MeasurableSet.univ _ (BlindRace.past Bool (t + 1)),
    fun t => (BlindRace.past Bool).le _ _ (LedgerSpace.coins_known t), fun t => ?_, fun t => ?_, ?_, by ring⟩
  · filter_upwards [LedgerSpace.coins_exact g t] with ω h1
    by_cases ht : 1 ≤ t
    · simp only [ht, Set.ofPred_true, Set.compl_univ, Set.inter_empty, hzero, mul_zero, le_refl]
    · simp only [ht, Set.ofPred_false, Set.compl_empty, Set.inter_univ, hone, mul_one]
      exact h1.le
  · refine Eventually.of_forall fun ω _ => ?_
    simp only [Nat.le_add_left, Set.ofPred_true, hone, le_refl]
  · have h1 : {ω : ℕ → Bool | ∃ t, ω ∈ {ω : ℕ → Bool | ω t = true} ∧ ω ∉ {_ω : ℕ → Bool | 1 ≤ t} ∧
        BlindRace.stopsBefore (fun t => {_ω : ℕ → Bool | 1 ≤ t}) t ω < 1} = {ω | ∃ t < 1, ω ∈ firstHit t} := by
      ext ω
      constructor
      · rintro ⟨t, h2, h3, -⟩
        have h4 : t < 1 := not_le.1 h3
        exact ⟨t, h4, h2, fun i hi => by omega⟩
      · rintro ⟨t, ht, h2, -⟩
        refine ⟨t, h2, not_le.2 ht, ?_⟩
        rw [Nat.lt_one_iff, BlindRace.stopsBefore_eq_zero]
        exact fun s hs => by omega
    rw [h1, hit_chance]
    congr 1
    push_cast; ring

end Veil.LateGradingControls
