/-
veil: release 57, joint draws: from independent or successive events to the products that Sections 7, 8, 11, and 13 use
(Propositions 7.1, 7.2, 7.5, 7.6, 7.13, 7.14, 7.17-7.20, 7.25, 8.5, 11.13, 12.21, and 13.17). PROOFS, 23 December 2026.
The statements are those of statements/JointDraws_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LedgerSpace
import Veil.Efficiency
import Veil.JoinedLaw
import Veil.Streamline
import Veil.Judges
import Veil.Bottleneck
import Veil.Formulas
import Veil.Levels
import Veil.Levers
import Veil.Panels3
import Veil.Rest
import Veil.Removal
import Veil.Guarantee
import Veil.Substitution

/-!
# Veil.JointDraws: the product, from the events

Earlier modules prove these results for a product of chances that is given as a number. Here the product is derived: the
authorizers' verdicts, the plants' panels, the trials, the harms, and the removals are events on any probability space,
and each theorem goes from them to the result's own claim.

Letters: `μ` is the chance; `μ⟦E|m⟧` is the chance of `E` given what `m` holds, a round's state or the past; `μ[|Bᶜ]` is
the chance outside the blind rounds `B`; `F t` is what is known before step `t`, so an event of step `t` is known in
`F (t + 1)`; `s`, `ρ`, `q`, `qbar`, `f`, `θ`, `η`, `κ` are the text's; the number `k` of authorizers is
`Fintype.card ι`.

1. General. `IndepGiven`: events independent given the state. `joint_given_le`, `joint_mean_le`, `joint_mean_eq`: all
   happen with chance at most (exactly) the product of their chances given the state, and the mean of it over the
   states.
2. One event after another. `chain_le`, `chain_ge`: chances given the past, at most or at least `b i`. `chain_rule`,
   `chain_rule_bounds`: no harm in `T` rounds has the chance of the product of the rounds' own chances, given none
   before. Proposition 11.13(2) and (3): `no_harm_tends_to_zero`, `no_harm_infinite_sum`.
3. Independent authorizers outside a common blind event. Proposition 7.1: `escape_le`, `escape_eq`, `honest_refused_le`,
   and `state_escape_le` for the remark that the form is not a special assumption. Propositions 7.13 and 8.5, by
   `MixedPanel`: `know_panel`, `new_level_pass`, `new_level_rises`. Proposition 7.25: `honest_service`. Proposition
   7.14: `search_none_passes`.
4. Proposition 7.18: `trials_floor` (independent trials) and `trials_union` (any dependence).
5. Proposition 7.2: `plants_certify_events`, for round states of any kind. Proposition 7.17(a) and (b):
   `held_batch_le`, `held_states_le`.
6. Drawn panels. `drawn_average`: a uniform draw, independent of the verdicts. Proposition 7.5: `unit_panel_le`.
   Proposition 7.6: `weighted_draw_le`. Proposition 7.17(c): `top_moment_le`.
7. Races. Proposition 7.19: `race_events`, and `race_converse`, where the converse's sum is the chance of a harm before
   a removal. Proposition 7.20(2): `round_counts` (linearity, from each attempt to a round's expected counts) and
   `lives_events`. Proposition 13.17: `rounds_held_geometric`, `excused_decline`.
8. Proposition 12.21(3), the chance of a severe harm with the lag `ℓ`: `life_harm_lag`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.JointDraws

/-! ### 1. From independent events to the product -/

section General

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*}

/-- (definition) **Independent given the state.** Given `m`, what is known (a round's state, or the history before it),
the events `A i` are independent: the chance that any finite set of them all happen is, given `m`, the product of their
chances given `m`. On a standard Borel space it is Mathlib's `iCondIndepSet` (`indepGiven_iff`); here the space may be
any. -/
def IndepGiven (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (A : ι → Set Ω) (μ : Measure Ω) : Prop :=
  ∀ S : Finset ι, μ⟦⋂ i ∈ S, A i|m⟧ =ᵐ[μ] fun ω => ∏ i ∈ S, (μ⟦A i|m⟧) ω

/-- (helper) On a standard Borel space the definition is Mathlib's. -/
theorem indepGiven_iff [StandardBorelSpace Ω] [IsFiniteMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) : IndepGiven m A μ ↔ iCondIndepSet m hm A μ := by
  rw [iCondIndepSet_iff m hm A hA μ, IndepGiven]
  refine forall_congr' fun S => ?_
  rw [show (∏ i ∈ S, μ⟦A i|m⟧) = fun ω => ∏ i ∈ S, (μ⟦A i|m⟧) ω from funext fun ω => Finset.prod_apply _ _ _]

/-- (helper) The integral of the conditional chance is the chance. -/
theorem integral_cond [IsFiniteMeasure μ] (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) :
    ∫ ω, (μ⟦E|m⟧) ω ∂μ = μ.real E := by
  rw [integral_condExp hm, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

/-- (helper) A conditional chance is at least zero and at most one. -/
theorem cond_unit [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ⟦E|m⟧) ω ∧ (μ⟦E|m⟧) ω ≤ 1 := by
  filter_upwards [BlindRace.cond_nonneg (m := m) (μ := μ) E, BlindRace.cond_nonneg (m := m) (μ := μ) Eᶜ,
    BlindRace.cond_compl (μ := μ) hm E hE] with ω h1 h2 h3
  exact ⟨h1, by linarith⟩

/-- **Independent given the state: at most the product.** If each event has chance at most `p i` given the state, a
quantity of the state or a number, all of `S` happen with chance at most the product, given the state. -/
theorem joint_given_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p i ω) :
    ∀ᵐ ω ∂μ, (μ⟦⋂ i ∈ S, A i|m⟧) ω ≤ ∏ i ∈ S, p i ω := by
  filter_upwards [h S, (ae_ball_iff S.countable_toSet).2 hp,
    (ae_ball_iff S.countable_toSet).2 fun i _ => cond_unit (μ := μ) hm (A i) (hA i)] with ω h1 h2 h3
  rw [h1]
  exact Finset.prod_le_prod₀ (fun i hi => (h3 i hi).1) fun i hi => h2 i hi

/-- **Averaged over the state.** The chance that all of `S` happen is at most the mean, over the state, of the product
of the bounds; with the chances themselves for the bounds it is that mean (`joint_mean_eq`). -/
theorem joint_mean_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p i ω)
    (hint : Integrable (fun ω => ∏ i ∈ S, p i ω) μ) : μ.real (⋂ i ∈ S, A i) ≤ ∫ ω, ∏ i ∈ S, p i ω ∂μ := by
  rw [← integral_cond hm _ (S.measurableSet_biInter fun i _ => hA i)]
  exact integral_mono_ae integrable_condExp hint (joint_given_le hm A hA h S p hp)

/-- (helper) Averaged over the state, exactly. -/
theorem joint_mean_eq [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω = p i ω) :
    μ.real (⋂ i ∈ S, A i) = ∫ ω, ∏ i ∈ S, p i ω ∂μ := by
  rw [← integral_cond hm _ (S.measurableSet_biInter fun i _ => hA i)]
  refine integral_congr_ae ?_
  filter_upwards [h S, (ae_ball_iff S.countable_toSet).2 hp] with ω h1 h2
  rw [h1]
  exact prod_congr rfl fun i hi => h2 i hi

/-- (helper) Independent events, all of them: the product. -/
theorem all_eq [Fintype ι] (A : ι → Set Ω) (h : iIndepSet A μ) : μ.real (⋂ i, A i) = ∏ i, μ.real (A i) := by
  have h1 := ((iIndepSet_iff_iIndep A μ).1 h).meas_iInter (s := A) fun i =>
    MeasurableSpace.measurableSet_generateFrom rfl
  simp only [measureReal_def, h1, ENNReal.toReal_prod]

/-- (helper) Independent events, none of them: the product of the chances that each does not happen. -/
theorem none_eq [Fintype ι] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (h : iIndepSet A μ) :
    μ.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - μ.real (A i)) := by
  have := h.isProbabilityMeasure
  have h1 := ((iIndepSet_iff_iIndep A μ).1 h).meas_iInter (s := fun i => (A i)ᶜ) fun i =>
    (MeasurableSpace.measurableSet_generateFrom rfl).compl
  simp only [measureReal_def, h1, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hA i)

/-- (helper) Two parts of the outcomes: on `B` anything may happen, off it `E` has chance at most `f` of the rest. -/
theorem split_le [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) (q f : ℝ) (hq : μ.real B ≤ q)
    (hf1 : f ≤ 1) (h : μ.real (E ∩ Bᶜ) ≤ f * μ.real Bᶜ) : μ.real E ≤ q + (1 - q) * f := by
  have h1 : μ.real E ≤ μ.real B + μ.real (E ∩ Bᶜ) := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hb : ω ∈ B
    · exact Or.inl hb
    · exact Or.inr ⟨hω, hb⟩
  rw [probReal_compl_eq_one_sub hB] at h
  nlinarith

/-- (helper) The same, exactly: on `B`, of chance `q`, `E` always happens. -/
theorem split_eq [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) (hBE : B ⊆ E) (q f : ℝ)
    (hq : μ.real B = q) (h : μ.real (E ∩ Bᶜ) = f * μ.real Bᶜ) : μ.real E = q + (1 - q) * f := by
  have h1 : μ.real E = μ.real B + μ.real (E ∩ Bᶜ) := by
    rw [← measureReal_inter_add_sdiff (s := E) hB, Set.inter_eq_self_of_subset_right hBE]; rfl
  rw [h1, h, probReal_compl_eq_one_sub hB, hq]; ring

/-- (helper) From a chance given that `B` did not happen to the joint chance. -/
theorem inter_compl_eq [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) :
    μ.real (E ∩ Bᶜ) = (μ[|Bᶜ]).real E * μ.real Bᶜ := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_mul, cond_mul_eq_inter hB.compl E μ, Set.inter_comm]

/-- (helper) An event of the past, and an event whose chance given the past is at most `c` there. -/
theorem step_le [IsFiniteMeasure μ] (hm : m ≤ mΩ) (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ c) : μ.real (E ∩ J) ≤ c * μ.real J := by
  have h1 := LedgerSpace.inter_le_of_bound hm E J hE hJ c h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ J)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

/-- (helper) The same, at least. -/
theorem step_ge [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J)
    (c : ℝ) (hc : c ≤ 1) (h : ∀ᵐ ω ∂μ, ω ∈ J → c ≤ (μ⟦E|m⟧) ω) : c * μ.real J ≤ μ.real (E ∩ J) := by
  have h1 := step_le (μ := μ) hm Eᶜ J hE.compl hJ (1 - c) (by linarith) (by
    filter_upwards [h, BlindRace.cond_compl (μ := μ) hm E hE] with ω h2 h3 h4
    have := h2 h4
    linarith)
  have h2 : μ.real (J ∩ E) + μ.real (J \ E) = μ.real J := measureReal_inter_add_sdiff hE
  rw [Set.inter_comm, ← Set.sdiff_eq] at h1
  rw [Set.inter_comm]
  linarith

end General

/-! ### 2. One event after another: the chain rule -/

section Chain

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (helper) One more event. -/
theorem all_succ (A : ℕ → Set Ω) (n : ℕ) : {ω | ∀ i < n + 1, ω ∈ A i} = A n ∩ {ω | ∀ i < n, ω ∈ A i} := by
  have h := LedgerSpace.clean_succ (fun i => (A i)ᶜ) n
  simpa using h

/-- (helper) That all of the first `n` events happened is known after them. -/
theorem all_known (F : Filtration ℕ mΩ) (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, ω ∈ A i} := by
  have h := BlindRace.running_known F (fun i => (A i)ᶜ) (fun i => (hA i).compl) n
  simpa using h

/-- **One after another: at most the product.** If event `i`, given what is known before it, has chance at most `b i`
wherever all the earlier ones happened, the first `n` all happen with chance at most `b 0 ⋯ b (n − 1)`. -/
theorem chain_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ)
    (h : ∀ i < n, ∀ᵐ ω ∂μ, (∀ k < i, ω ∈ A k) → (μ⟦A i|F i⟧) ω ≤ b i) :
    μ.real {ω | ∀ i < n, ω ∈ A i} ≤ ∏ i ∈ range n, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [all_succ, prod_range_succ, mul_comm]
    exact (step_le (F.le n) _ _ (F.le _ _ (hA n)) (all_known F A hA n) (b n) (hb n) (h n (by omega))).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) (hb n))

/-- **One after another: at least the product.** As `chain_le`, with chances at least `b i`, `0 ≤ b i ≤ 1`. -/
theorem chain_ge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (n : ℕ)
    (h : ∀ i < n, ∀ᵐ ω ∂μ, (∀ k < i, ω ∈ A k) → b i ≤ (μ⟦A i|F i⟧) ω) :
    ∏ i ∈ range n, b i ≤ μ.real {ω | ∀ i < n, ω ∈ A i} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [all_succ, prod_range_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) (hb n)).trans
      (step_ge (F.le n) _ _ (F.le _ _ (hA n)) (all_known F A hA n) (b n) (hb1 n) (h n (by omega)))

/-- (definition) No harm in the rounds before `T`: `H t` is the event of a harm in round `t`. -/
def noneBefore (H : ℕ → Set Ω) (T : ℕ) : Set Ω := {ω | ∀ t < T, ω ∉ H t}

omit mΩ in
/-- (helper) One more round without a harm. -/
theorem noneBefore_succ (H : ℕ → Set Ω) (T : ℕ) : noneBefore H (T + 1) = (H T)ᶜ ∩ noneBefore H T := by
  exact LedgerSpace.clean_succ H T

/-- (helper) No harm so far is an event. -/
theorem noneBefore_meas (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (T : ℕ) : MeasurableSet (noneBefore H T) := by
  induction T with
  | zero => simp [noneBefore]
  | succ T ih => rw [noneBefore_succ]; exact (hH T).compl.inter ih

/-- (definition) `p t` is the chance of a harm in round `t` given none before, wherever none before has a chance above
zero. (After a round in which harm was certain nothing is left to condition on, and `p t` may be any number.) -/
def HarmChance (μ : Measure Ω) (H : ℕ → Set Ω) (p : ℕ → ℝ) : Prop :=
  ∀ t, μ (noneBefore H t) ≠ 0 → p t = (μ[|noneBefore H t]).real (H t)

/-- (helper) One round of the chain rule. -/
theorem harmChance_step [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (t : ℕ) : μ.real (H t ∩ noneBefore H t) = p t * μ.real (noneBefore H t) := by
  by_cases h : μ (noneBefore H t) = 0
  · have h1 : μ (H t ∩ noneBefore H t) = 0 := measure_mono_null Set.inter_subset_right h
    simp [measureReal_def, h, h1]
  · rw [hp t h]
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter (noneBefore_meas H hH t), Set.inter_comm]

/-- **The chain rule.** The chance of no harm in the first `T` rounds is the product of the chances that each round
passes without one, given none before. Nothing is assumed about how the rounds depend on each other. -/
theorem chain_rule [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (T : ℕ) : μ.real (noneBefore H T) = ∏ t ∈ range T, (1 - p t) := by
  induction T with
  | zero => simp [noneBefore]
  | succ T ih =>
    rw [noneBefore_succ, prod_range_succ, ← ih]
    have h1 := harmChance_step H hH p hp T
    have h2 : μ.real (noneBefore H T ∩ H T) + μ.real (noneBefore H T \ H T) = μ.real (noneBefore H T) :=
      measureReal_inter_add_sdiff (hH T)
    rw [Set.inter_comm] at h1
    rw [Set.inter_comm, ← Set.sdiff_eq]
    linear_combination h2 - h1

/-- **The chain rule under bounds.** If in each of the first `T` rounds the chance of a harm, given none before, is at
most `b t`, no harm comes in them with chance at least `Π (1 − b t)`; if it is at least `b t`, with chance at most that.
(Where none before has chance zero there is nothing to ask of the round.) -/
theorem chain_rule_bounds [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (b : ℕ → ℝ)
    (hb1 : ∀ t, b t ≤ 1) (T : ℕ) :
    ((∀ t < T, μ (noneBefore H t) ≠ 0 → (μ[|noneBefore H t]).real (H t) ≤ b t) →
        ∏ t ∈ range T, (1 - b t) ≤ μ.real (noneBefore H T)) ∧
      ((∀ t < T, μ (noneBefore H t) ≠ 0 → b t ≤ (μ[|noneBefore H t]).real (H t)) →
        μ.real (noneBefore H T) ≤ ∏ t ∈ range T, (1 - b t)) := by
  classical
  set p : ℕ → ℝ := fun t => if μ (noneBefore H t) = 0 then b t else (μ[|noneBefore H t]).real (H t) with hp
  have h1 : HarmChance μ H p := fun t ht => by simp [hp, ht]
  have h2 : ∀ t, p t ≤ 1 := fun t => by
    by_cases ht : μ (noneBefore H t) = 0
    · simp [hp, ht, hb1 t]
    · have := cond_isProbabilityMeasure ht
      simp only [hp, ite_eq_right ht]
      exact measureReal_le_one
  rw [chain_rule H hH p h1]
  constructor
  · intro h
    refine Finset.prod_le_prod₀ (fun t _ => by linarith [hb1 t]) fun t ht => ?_
    have h3 : p t ≤ b t := by
      by_cases h0 : μ (noneBefore H t) = 0
      · simp [hp, h0]
      · simp only [hp, ite_eq_right h0]; exact h t (mem_range.1 ht) h0
    linarith
  · intro h
    refine Finset.prod_le_prod₀ (fun t _ => by linarith [h2 t]) fun t ht => ?_
    have h3 : b t ≤ p t := by
      by_cases h0 : μ (noneBefore H t) = 0
      · simp [hp, h0]
      · simp only [hp, ite_eq_right h0]; exact h t (mem_range.1 ht) h0
    linarith

/-- (helper) That a harm ever comes is that some round's record is not clean. -/
theorem ever_eq [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) :
    Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 (1 - μ.real (⋃ t, H t))) := by
  have h1 : Antitone (noneBefore H) := fun s t hst ω hω r hr => hω r (lt_of_lt_of_le hr hst)
  have h2 := tendsto_measure_iInter_atTop (μ := μ) (fun T => (noneBefore_meas H hH T).nullMeasurableSet) h1
    ⟨0, measure_ne_top _ _⟩
  have h3 : ⋂ T, noneBefore H T = (⋃ t, H t)ᶜ := by
    ext ω
    simp only [noneBefore, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h t => h (t + 1) t (Nat.lt_succ_self t), fun h _ t _ => h t⟩
  rw [h3] at h2
  rw [← probReal_compl_eq_one_sub (MeasurableSet.iUnion hH)]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2

/-- **Proposition 11.13(2).** `q t = 1 − p t` is the chance that round `t` passes without a severe harm, given none
before (`HarmChance`), on any probability space and with any dependence between rounds. If from some round on every `q
t` is at most a constant `q̂ < 1`, the chance of no severe harm in the first `T` rounds tends to `0`, and a severe harm
is certain. -/
theorem no_harm_tends_to_zero [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (qhat : ℝ) (hq : qhat < 1) (t₀ : ℕ)
    (h : ∀ t, t₀ ≤ t → 1 - p t ≤ qhat) :
    Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 0) ∧ μ (⋃ t, H t) = 1 := by
  have h1 := Efficiency.survival_tendsto_zero (fun t => 1 - p t) (1 - qhat) t₀ (fun t => by linarith [hp1 t])
    (fun t => by linarith [hp0 t]) (by linarith) fun t ht => by linarith [h t ht]
  simp only [← chain_rule H hH p hp] at h1
  refine ⟨h1, ?_⟩
  have h2 := tendsto_nhds_unique (ever_eq (μ := μ) H hH) h1
  exact (ENNReal.toReal_eq_one_iff _).1 (by simp only [measureReal_def] at h2; linarith)

/-- **Proposition 11.13(3).** `p t` is the chance of a severe harm in round `t`, given none before. If the `p t` have an
infinite sum, the chance of no severe harm in the first `T` rounds tends to `0`, and a severe harm is certain. If the
sum is finite and every `p t` is below `1`, that chance stays above a positive number for every `T`. -/
theorem no_harm_infinite_sum [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) :
    (¬ Summable p → Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 0) ∧ μ (⋃ t, H t) = 1) ∧
      (Summable p → (∀ t, p t < 1) → ∃ c > 0, ∀ T, c ≤ μ.real (noneBefore H T)) := by
  constructor
  · intro hs
    have h1 := Efficiency.survival_tendsto_zero_of_not_summable p hp0 hp1 hs
    simp only [← chain_rule H hH p hp] at h1
    refine ⟨h1, ?_⟩
    have h2 := tendsto_nhds_unique (ever_eq (μ := μ) H hH) h1
    exact (ENNReal.toReal_eq_one_iff _).1 (by simp only [measureReal_def] at h2; linarith)
  · intro hs hlt
    have h1 : ⨅ T, ∏ n ∈ range T, (1 - ENNReal.ofReal (p n)) ≠ 0 := by
      rw [Ne, JoinedLaw.prod_zero_iff _ fun n => by rw [ENNReal.ofReal_lt_one]; exact hlt n]
      rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hs]
      exact ENNReal.ofReal_ne_top
    set I := ⨅ T, ∏ n ∈ range T, (1 - ENNReal.ofReal (p n)) with hI
    have h2 : ∀ T, I ≤ ENNReal.ofReal (μ.real (noneBefore H T)) := by
      intro T
      refine (iInf_le _ T).trans (le_of_eq ?_)
      rw [chain_rule H hH p hp, ENNReal.ofReal_prod_of_nonneg fun n _ => by linarith [hp1 n]]
      refine prod_congr rfl fun n _ => ?_
      rw [ENNReal.ofReal_sub _ (hp0 n), ENNReal.ofReal_one]
    have h3 : I ≠ ⊤ := ((h2 0).trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨I.toReal, ENNReal.toReal_pos h1 h3, fun T => ?_⟩
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h2 T)
    rwa [ENNReal.toReal_ofReal measureReal_nonneg] at h4

end Chain

/-! ### 3. Authorizers who judge independently (Propositions 7.1, 7.13, 7.25 and 8.5) -/

section Panel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

/-- (helper) Outside the blind rounds, `B`, independent authorizers each pass with chance at most `ρ`; in a blind round
anything may happen. -/
theorem outside_le [IsProbabilityMeasure μ] (B : Set Ω) (A : ι → Set Ω) (hB : MeasurableSet B)
    (hind : iIndepSet A (μ[|Bᶜ])) (ρ : ℝ) (hρ : ∀ i, (μ[|Bᶜ]).real (A i) ≤ ρ) :
    μ.real ((⋂ i, A i) ∩ Bᶜ) ≤ ρ ^ Fintype.card ι * μ.real Bᶜ := by
  rw [inter_compl_eq B _ hB, all_eq A hind]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  calc ∏ i, (μ[|Bᶜ]).real (A i) ≤ ∏ _i : ι, ρ :=
        Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) fun i _ => hρ i
    _ = ρ ^ Fintype.card ι := by simp

/-- **Proposition 7.1, from events.** An attempt meets `k` authorizers; `A i` is the event that authorizer `i` passes
it, and `B` that the round is blind, of chance at most `s`. Outside blind rounds the authorizers pass independently,
each with chance at most `ρ ∈ [0, 1]`. Then all `k` pass with chance at most `s + (1 − s) ρ ^ k`; so, for `s < 1` and `0
< ρ < 1`, a target `t > s` is met by every `k ≥ ln((t − s)/(1 − s))/ln ρ`. -/
theorem escape_le [IsProbabilityMeasure μ] (B : Set Ω) (A : ι → Set Ω) (hB : MeasurableSet B)
    (hind : iIndepSet A (μ[|Bᶜ])) (s ρ : ℝ) (hs : μ.real B ≤ s) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, (μ[|Bᶜ]).real (A i) ≤ ρ) :
    μ.real (⋂ i, A i) ≤ s + (1 - s) * ρ ^ Fintype.card ι ∧
      ∀ t, s < 1 → 0 < ρ → ρ < 1 → s < t → Real.log ((t - s) / (1 - s)) / Real.log ρ ≤ Fintype.card ι →
        μ.real (⋂ i, A i) ≤ t := by
  have h1 := split_le B (⋂ i, A i) hB s (ρ ^ Fintype.card ι) hs (pow_le_one₀ hρ0 hρ1) (outside_le B A hB hind ρ hρ)
  exact ⟨h1, fun t hs1 hρ' hρ1' ht hk =>
    h1.trans ((Streamline.least_authorizers_iff_no_hs0 s ρ t hs1 hρ' hρ1' ht _).2 hk)⟩

/-- **Proposition 7.1, the least number, from events.** If a blind round, of chance `s < 1`, passes every authorizer,
and outside it they pass independently, each with chance exactly `ρ ∈ (0, 1)`, all `k` pass with chance exactly
`s + (1 − s) ρ ^ k`. So `k` authorizers meet a target `t > s` exactly when `k ≥ ln((t − s)/(1 − s))/ln ρ`, and no number
meets a target `t ≤ s`. -/
theorem escape_eq [IsProbabilityMeasure μ] (B : Set Ω) (A : ι → Set Ω) (hB : MeasurableSet B) (hBA : ∀ i, B ⊆ A i)
    (hind : iIndepSet A (μ[|Bᶜ])) (s ρ : ℝ) (hs : μ.real B = s) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ∀ i, (μ[|Bᶜ]).real (A i) = ρ) :
    μ.real (⋂ i, A i) = s + (1 - s) * ρ ^ Fintype.card ι ∧
      (∀ t, s < t → (μ.real (⋂ i, A i) ≤ t ↔ Real.log ((t - s) / (1 - s)) / Real.log ρ ≤ Fintype.card ι)) ∧
      ∀ t, t ≤ s → t < μ.real (⋂ i, A i) := by
  have h1 : μ.real (⋂ i, A i) = s + (1 - s) * ρ ^ Fintype.card ι := by
    refine split_eq B _ hB (Set.subset_iInter hBA) s _ hs ?_
    rw [inter_compl_eq B _ hB, all_eq A hind]
    simp [hρ]
  refine ⟨h1, fun t ht => ?_, fun t ht => ?_⟩ <;> rw [h1]
  · exact Streamline.least_authorizers_iff_no_hs0 s ρ t hs1 hρ0 hρ1 ht _
  · exact no_authorizers_below_floor s ρ t hs1 hρ0 ht _

/-- **Proposition 7.1, an honest action, from events.** `R i` is the event that authorizer `i` refuses an honest action,
and `V i` that it is the adversary's, of chance at most `q ≤ 1`; an honest one refuses with chance at most `f ≤ 1`.
The refusals are independent. Then each refuses with chance at most `f_A = q + (1 − q) f`, and the action is refused
with chance at most `1 − (1 − f_A) ^ k ≤ k f_A`. -/
theorem honest_refused_le [IsProbabilityMeasure μ] (R V : ι → Set Ω) (hR : ∀ i, MeasurableSet (R i))
    (hV : ∀ i, MeasurableSet (V i)) (hind : iIndepSet R μ) (q f : ℝ) (hq1 : q ≤ 1) (hf1 : f ≤ 1)
    (hq : ∀ i, μ.real (V i) ≤ q) (hf : ∀ i, μ.real (R i ∩ (V i)ᶜ) ≤ f * μ.real (V i)ᶜ) :
    (∀ i, μ.real (R i) ≤ q + (1 - q) * f) ∧
      μ.real (⋃ i, R i) ≤ 1 - (1 - (q + (1 - q) * f)) ^ Fintype.card ι ∧
      1 - (1 - (q + (1 - q) * f)) ^ Fintype.card ι ≤ Fintype.card ι * (q + (1 - q) * f) := by
  have h1 : ∀ i, μ.real (R i) ≤ q + (1 - q) * f := fun i => split_le (V i) (R i) (hV i) q f (hq i) hf1 (hf i)
  have hfA1 : q + (1 - q) * f ≤ 1 := by nlinarith
  have h2 : μ.real (⋃ i, R i) = 1 - ∏ i, (1 - μ.real (R i)) := by
    rw [← none_eq R hR hind, ← Set.compl_iUnion, probReal_compl_eq_one_sub (MeasurableSet.iUnion hR)]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    have h3 : (1 - (q + (1 - q) * f)) ^ Fintype.card ι ≤ ∏ i, (1 - μ.real (R i)) := by
      calc _ = ∏ _i : ι, (1 - (q + (1 - q) * f)) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by linarith [h1 i]
    linarith
  · by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      exact honest_refusal_le _ (measureReal_nonneg.trans (h1 i)) hfA1 _
    · rw [not_nonempty_iff] at hι
      simp

/-- **After Proposition 7.1: the form is not a special assumption, from events.** Given the round's state `m` the
authorizers pass independently, each with the chance `θ` that the state sets. If `θ > ρ` in a share at most `s` of the
rounds, all `k` pass with chance `E[θ ^ k] ≤ s + (1 − s) ρ ^ k`. -/
theorem state_escape_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hind : IndepGiven m A μ) (θ : Ω → ℝ) (hθm : Measurable[m] θ)
    (hθ1 : ∀ ω, θ ω ∈ Set.Icc (0 : ℝ) 1) (hθ : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω = θ ω) (s ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hs : μ.real {ω | ρ < θ ω} ≤ s) :
    μ.real (⋂ i, A i) = ∫ ω, θ ω ^ Fintype.card ι ∂μ ∧
      ∫ ω, θ ω ^ Fintype.card ι ∂μ ≤ s + (1 - s) * ρ ^ Fintype.card ι := by
  have h1 := joint_mean_eq hm A hA hind univ (fun _ => θ) fun i _ => hθ i
  simp only [mem_univ, Set.iInter_true, prod_const, card_univ] at h1
  refine ⟨h1, ?_⟩
  set k := Fintype.card ι
  have hBm : MeasurableSet {ω | ρ < θ ω} := hm _ (hθm measurableSet_Ioi)
  have hp1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hint : Integrable (fun ω => θ ω ^ k) μ := by
    refine Integrable.of_bound (C := 1) ((hθm.mono hm le_rfl).pow_const k).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hθ1 ω).1 k)]
    exact pow_le_one₀ (hθ1 ω).1 (hθ1 ω).2
  calc ∫ ω, θ ω ^ k ∂μ ≤ ∫ ω, (ρ ^ k + (1 - ρ ^ k) * {ω | ρ < θ ω}.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
        refine integral_mono hint ((integrable_const _).add
          (((integrable_const (1 : ℝ)).indicator hBm).const_mul _)) fun ω => ?_
        by_cases h2 : ρ < θ ω
        · have h3 : ω ∈ {ω | ρ < θ ω} := h2
          simp only [Set.indicator_of_mem h3]
          linarith [pow_le_one₀ (n := k) (hθ1 ω).1 (hθ1 ω).2]
        · have h3 : ω ∉ {ω | ρ < θ ω} := h2
          simp only [Set.indicator_of_notMem h3]
          linarith [pow_le_pow_left₀ (hθ1 ω).1 (not_lt.1 h2) k]
    _ = ρ ^ k + (1 - ρ ^ k) * μ.real {ω | ρ < θ ω} := by
        rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hBm).const_mul _),
          integral_const_mul, integral_indicator hBm, setIntegral_const]
        simp
    _ ≤ s + (1 - s) * ρ ^ k := by nlinarith

/-- (definition) A panel drawn from a pool in which a share `q` of the seats passes the attempt for certain (the
adversary's seats, or in Proposition 8.5 the new level's) and every other seat passes it with chance `p`. `B` is the
round in which every seat misses, of chance `s`; outside it the seats' verdicts are independent. -/
structure MixedPanel (μ : Measure Ω) (B : Set Ω) (V A : ι → Set Ω) (s q p : ℝ) : Prop where
  /-- the blind round is an event -/
  blind_meas : MeasurableSet B
  /-- so is each verdict -/
  pass_meas : ∀ i, MeasurableSet (A i)
  /-- and who holds each seat -/
  held_meas : ∀ i, MeasurableSet (V i)
  /-- a round is blind with chance `s` -/
  blind : μ.real B = s
  /-- in a blind round every seat passes the attempt -/
  blind_pass : ∀ i, B ⊆ A i
  /-- outside blind rounds the seats' verdicts are independent -/
  indep : iIndepSet A (μ[|Bᶜ])
  /-- outside blind rounds a seat drawn is of the share `V` with chance `q` -/
  share : ∀ i, (μ[|Bᶜ]).real (V i) = q
  /-- and then it passes the attempt -/
  share_pass : ∀ i, V i ⊆ A i
  /-- any other seat passes it with chance `p` -/
  other_pass : ∀ i, (μ[|Bᶜ]).real (A i ∩ (V i)ᶜ) = p * (μ[|Bᶜ]).real (V i)ᶜ

/-- **A mixed panel, from events.** Outside blind rounds all `k` seats pass with chance `(q + (1 − q) p) ^ k`, and in
all with chance `s + (1 − s) (q + (1 − q) p) ^ k`. -/
theorem MixedPanel.escape [IsProbabilityMeasure μ] {B : Set Ω} {V A : ι → Set Ω} {s q p : ℝ}
    (h : MixedPanel μ B V A s q p) :
    (μ[|Bᶜ]).real (⋂ i, A i) = (q + (1 - q) * p) ^ Fintype.card ι ∧
      μ.real (⋂ i, A i) = s + (1 - s) * (q + (1 - q) * p) ^ Fintype.card ι := by
  have := h.indep.isProbabilityMeasure
  have h1 : ∀ i, (μ[|Bᶜ]).real (A i) = q + (1 - q) * p := fun i =>
    split_eq (V i) (A i) (h.held_meas i) (h.share_pass i) q p (h.share i) (h.other_pass i)
  have h2 : (μ[|Bᶜ]).real (⋂ i, A i) = (q + (1 - q) * p) ^ Fintype.card ι := by
    rw [all_eq A h.indep]; simp [h1]
  refine ⟨h2, split_eq B _ h.blind_meas (Set.subset_iInter h.blind_pass) s _ h.blind ?_⟩
  rw [inter_compl_eq B _ h.blind_meas, h2]

/-- **Proposition 8.5, from events.** A share `σ` of a pool's seats belongs to the new level and is blind to a flaw that
level shares; each other seat detects it with chance `d`, independently outside a blind spot of chance `c` that they
share; `k` seats are drawn independently. The flaw passes the panel with chance `c + (1 − c)(σ + (1 − σ)(1 − d)) ^ k`,
which is at least `c + (1 − c)(1 − d) ^ k`. -/
theorem new_level_pass [IsProbabilityMeasure μ] {B : Set Ω} {V A : ι → Set Ω} {c σ d : ℝ}
    (h : MixedPanel μ B V A c σ (1 - d)) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ) :
    μ.real (⋂ i, A i) = c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ Fintype.card ι ∧
      c + (1 - c) * (1 - d) ^ Fintype.card ι ≤ μ.real (⋂ i, A i) := by
  have h1 := h.escape.2
  refine ⟨h1, ?_⟩
  rw [h1, ← (Levels.newlevel_pass_eq c σ d _).1]
  exact (Levels.newlevel_pass_ge_mono c σ σ d _ hc hd0 hd1 hσ0 le_rfl).1

/-- **Proposition 8.5, the share.** Of two such panels with the same number of seats, the flaw passes the one with the
larger share `σ'` of new-level seats with at least the chance that it passes the other. -/
theorem new_level_rises [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {B : Set Ω} {V A : ι → Set Ω} {B' : Set Ω'} {V' A' : ι → Set Ω'} {c σ σ' d : ℝ}
    (h : MixedPanel μ B V A c σ (1 - d)) (h' : MixedPanel μ' B' V' A' c σ' (1 - d)) (hc : c ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ σ') : μ.real (⋂ i, A i) ≤ μ'.real (⋂ i, A' i) := by
  rw [h.escape.2, h'.escape.2, ← (Levels.newlevel_pass_eq c σ d _).1, ← (Levels.newlevel_pass_eq c σ' d _).1]
  exact (Levels.newlevel_pass_ge_mono c σ σ' d _ hc hd0 hd1 hσ0 hσ).2

/-- **Proposition 7.13, from events.** For every `k`, on a probability space of its own, `k` authorizers sit who know
that `k` sit: a round is blind with chance `s < 1`; outside it they pass independently, each being the adversary's with
chance `q ∈ [0, 1)`, who passes the attempt, and otherwise catching it with chance `d k ^ (−η)`, `0 < d ≤ 1`, `η ≥ 0`.
Let `r = (1 − q) d < 1`. Outside blind rounds all `k` pass with chance `P_k = (1 − r k ^ (−η)) ^ k`, and in all with
chance `s + (1 − s) P_k`. (a) If `η < 1`, `P_k → 0`. (b) If `η = 1`, `P_k` rises strictly with `k ≥ 1`, to `e ^ (−r)`,
and every added authorizer raises the escape chance. (c) If `η > 1`, `P_k → 1`. -/
theorem know_panel {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] (B : ∀ k, Set (Ω k)) (V A : ∀ k, Fin k → Set (Ω k)) (s q d η : ℝ) (hs : s < 1)
    (hq1 : q < 1) (hd0 : 0 < d) (hη : 0 ≤ η) (hr1 : (1 - q) * d < 1)
    (h : ∀ k, MixedPanel (μ k) (B k) (V k) (A k) s q (1 - d * (k : ℝ) ^ (-η))) :
    (∀ k, ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i) = (1 - (1 - q) * d * (k : ℝ) ^ (-η)) ^ k) ∧
      (∀ k, (μ k).real (⋂ i, A k i) = s + (1 - s) * (1 - (1 - q) * d * (k : ℝ) ^ (-η)) ^ k) ∧
      (η < 1 → Tendsto (fun k => ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i)) atTop (𝓝 0)) ∧
      (η = 1 → (∀ k, 1 ≤ k → ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i) <
          ((μ (k + 1))[|(B (k + 1))ᶜ]).real (⋂ i, A (k + 1) i)) ∧
        Tendsto (fun k => ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i)) atTop (𝓝 (Real.exp (-((1 - q) * d)))) ∧
        ∀ k, 1 ≤ k → (μ k).real (⋂ i, A k i) < (μ (k + 1)).real (⋂ i, A (k + 1) i)) ∧
      (1 < η → Tendsto (fun k => ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i)) atTop (𝓝 1)) := by
  have hr0 : 0 < (1 - q) * d := mul_pos (by linarith) hd0
  have h1 : ∀ k, ((μ k)[|(B k)ᶜ]).real (⋂ i, A k i) = Panels3.knowPass ((1 - q) * d) η k := fun k => by
    rw [(h k).escape.1, Fintype.card_fin, (Panels3.know_one_pass q d η k).1]; rfl
  have h2 : ∀ k, (μ k).real (⋂ i, A k i) = Panels3.knowEscape s ((1 - q) * d) η k := fun k => by
    rw [(h k).escape.2, Fintype.card_fin, (Panels3.know_one_pass q d η k).1]; rfl
  refine ⟨h1, h2, fun hη1 => ?_, ?_, fun hη1 => ?_⟩
  · simp only [h1]; exact Panels3.know_tendsto_zero _ η hr0 hr1 hη hη1
  · rintro rfl
    simp only [h1, h2]
    exact ⟨fun k hk => Panels3.know_strict_mono _ hr0 hr1 k hk, Panels3.know_tendsto_exp _,
      (Panels3.know_escape_rises s _ hs hr0 hr1).1⟩
  · simp only [h1]; exact Panels3.know_tendsto_one _ η hr0.le hr1 hη1

/-- **Proposition 7.25, from events.** `R i` is the event that seat `i` refuses an honest action, of chance `f < 1`, and
`A i` that it passes an attempt, of chance `ρ ∈ (0, 1)`; each kind of event is independent over the seats. Then the
chance that the honest action passes all `k` seats is the chance that the attempt passes them all, raised to the power
`ln(1 − f)/ln ρ`, and the two chances are `(1 − f) ^ k` and `ρ ^ k`. -/
theorem honest_service [IsProbabilityMeasure μ] (R A : ι → Set Ω) (hR : ∀ i, MeasurableSet (R i))
    (hindR : iIndepSet R μ) (hindA : iIndepSet A μ) (f ρ : ℝ) (hf1 : f < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ∀ i, μ.real (R i) = f) (hρ : ∀ i, μ.real (A i) = ρ) :
    μ.real (⋂ i, (R i)ᶜ) = (1 - f) ^ Fintype.card ι ∧ μ.real (⋂ i, A i) = ρ ^ Fintype.card ι ∧
      μ.real (⋂ i, (R i)ᶜ) = μ.real (⋂ i, A i) ^ (Real.log (1 - f) / Real.log ρ) := by
  have h1 : μ.real (⋂ i, (R i)ᶜ) = (1 - f) ^ Fintype.card ι := by rw [none_eq R hR hindR]; simp [hf]
  have h2 : μ.real (⋂ i, A i) = ρ ^ Fintype.card ι := by rw [all_eq A hindA]; simp [hρ]
  exact ⟨h1, h2, by rw [h1, h2]; exact Formulas.honest_pass_eq_rpow hρ0 hρ1.ne hf1 _⟩

/-- **Proposition 7.14, from events.** `C q` is the event that candidate `q` of the adversary's search passes a copy of
the checks, of chance `ι₀ ∈ (0, 1)`, independently over the candidates. Among `Q` candidates none passes with chance
`(1 − ι₀) ^ Q`, and for `z > 0` this is at most `z` exactly when `Q ≥ ln(1/z)/(−ln(1 − ι₀))`. -/
theorem search_none_passes [IsProbabilityMeasure μ] (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hind : iIndepSet C μ) (ι₀ z : ℝ) (h0 : 0 < ι₀) (h1 : ι₀ < 1) (hz : 0 < z) (hι : ∀ i, μ.real (C i) = ι₀) :
    μ.real (⋂ i, (C i)ᶜ) = (1 - ι₀) ^ Fintype.card ι ∧
      (μ.real (⋂ i, (C i)ᶜ) ≤ z ↔ Real.log (1 / z) / (-Real.log (1 - ι₀)) ≤ Fintype.card ι) := by
  have h2 : μ.real (⋂ i, (C i)ᶜ) = (1 - ι₀) ^ Fintype.card ι := by rw [none_eq C hC hind]; simp [hι]
  exact ⟨h2, by rw [h2]; exact lock_iff ι₀ z h0 h1 hz _⟩

end Panel

/-! ### 4. Judges wrong together (Proposition 7.18) -/

section Judges

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*}

/-- **Proposition 7.18(2), from events.** In trial `j` of an honest party, `W j i` is the event that judge `i` is wrong
and `E j` that the panel finds against the party; it does whenever all its judges are wrong, which has chance at least
`sJ ∈ (0, 1)`. If the `J` trials are independent, a wrongful finding ever comes with chance at least `1 − (1 − sJ) ^ J`,
so a lifetime chance within `ε ∈ [0, 1)` needs `J ≤ ln(1 − ε)/ln(1 − sJ)`; and where each trial's chance is exactly `sJ`
the lifetime chance is within `ε` exactly when `J` is. -/
theorem trials_floor [IsProbabilityMeasure μ] (J : ℕ) (W : Fin J → κ → Set Ω) (E : Fin J → Set Ω)
    (hE : ∀ j, MeasurableSet (E j)) (hWE : ∀ j, ⋂ i, W j i ⊆ E j) (hind : iIndepSet E μ) (sJ ε : ℝ) (hs0 : 0 < sJ)
    (hs1 : sJ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : ∀ j, sJ ≤ μ.real (⋂ i, W j i)) :
    1 - (1 - sJ) ^ J ≤ μ.real (⋃ j, E j) ∧
      (μ.real (⋃ j, E j) ≤ ε → (J : ℝ) ≤ Real.log (1 - ε) / Real.log (1 - sJ)) ∧
      ((∀ j, μ.real (E j) = sJ) → (μ.real (⋃ j, E j) ≤ ε ↔ (J : ℝ) ≤ Real.log (1 - ε) / Real.log (1 - sJ))) := by
  have h1 : μ.real (⋃ j, E j) = 1 - ∏ j, (1 - μ.real (E j)) := by
    rw [← none_eq E hE hind, ← Set.compl_iUnion, probReal_compl_eq_one_sub (MeasurableSet.iUnion hE)]; ring
  have h2 : ∀ j, sJ ≤ μ.real (E j) := fun j => (hs j).trans (measureReal_mono (hWE j))
  have h3 : 1 - (1 - sJ) ^ J ≤ μ.real (⋃ j, E j) := by
    rw [h1]
    have h4 : ∏ j, (1 - μ.real (E j)) ≤ (1 - sJ) ^ J := by
      calc _ ≤ ∏ _j : Fin J, (1 - sJ) :=
            Finset.prod_le_prod₀ (fun j _ => by linarith [measureReal_le_one (μ := μ) (s := E j)])
              fun j _ => by linarith [h2 j]
        _ = (1 - sJ) ^ J := by simp
    linarith
  refine ⟨h3, fun h4 => (trials_cap_iff sJ ε hs0 hs1 hε0 hε1 J).1 (h3.trans h4), fun h4 => ?_⟩
  have h5 : μ.real (⋃ j, E j) = 1 - (1 - sJ) ^ J := by rw [h1]; simp [h4]
  rw [h5]
  exact trials_cap_iff sJ ε hs0 hs1 hε0 hε1 J

/-- **Proposition 7.18(1), from events.** Whatever the dependence between trials: if the trials' chances of a wrongful
finding sum to at most `ε`, as the union bound asks, the lifetime chance is at most `ε` and at most `ε / sJ` trials fit;
and a certified upper bound `w` on each trial's chance with `J w ≤ ε` keeps the lifetime chance within `ε`. -/
theorem trials_union [IsProbabilityMeasure μ] (J : ℕ) (W : Fin J → κ → Set Ω) (E : Fin J → Set Ω)
    (hWE : ∀ j, ⋂ i, W j i ⊆ E j) (sJ ε : ℝ) (hs : ∀ j, sJ ≤ μ.real (⋂ i, W j i)) :
    (∑ j, μ.real (E j) ≤ ε → μ.real (⋃ j, E j) ≤ ε ∧ J * sJ ≤ ε) ∧
      ∀ w, (∀ j, μ.real (E j) ≤ w) → J * w ≤ ε → μ.real (⋃ j, E j) ≤ ε := by
  have h1 := measureReal_iUnion_fintype_le (μ := μ) E
  refine ⟨fun h => ⟨h1.trans h, ?_⟩, fun w hw h => ?_⟩
  · calc J * sJ = ∑ _j : Fin J, sJ := by simp
      _ ≤ ∑ j, μ.real (E j) := sum_le_sum fun j _ => (hs j).trans (measureReal_mono (hWE j))
      _ ≤ ε := h
  · calc _ ≤ ∑ j, μ.real (E j) := h1
      _ ≤ ∑ _j : Fin J, w := sum_le_sum fun j _ => hw j
      _ = J * w := by simp
      _ ≤ ε := h

end Judges

/-! ### 5. What plants certify, and a batch held for its plants (Propositions 7.2 and 7.17) -/

section Plants

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*}

/-- (helper) A conditional chance is at most the sum of those of two events that cover it. -/
theorem cond_cover_le [IsProbabilityMeasure μ] (E E₁ E₂ : Set Ω) (hE : MeasurableSet E)
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (h : E ⊆ E₁ ∪ E₂) :
    ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ (μ⟦E₁|m⟧) ω + (μ⟦E₂|m⟧) ω := by
  have hint : ∀ A : Set Ω, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℝ)) μ := fun A hA =>
    (integrable_const _).indicator hA
  have h3 : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] E₁.indicator (fun _ => (1 : ℝ)) + E₂.indicator fun _ => (1 : ℝ) := by
    refine Eventually.of_forall fun ω => ?_
    rw [Pi.add_apply]
    have h0 : ∀ A : Set Ω, 0 ≤ A.indicator (fun _ => (1 : ℝ)) ω := fun A =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      rcases h hω with h4 | h4
      · rw [Set.indicator_of_mem h4]; linarith [h0 E₂]
      · rw [Set.indicator_of_mem h4]; linarith [h0 E₁]
    · rw [Set.indicator_of_notMem hω]; linarith [h0 E₁, h0 E₂]
  filter_upwards [condExp_mono (m := m) (hint E hE) ((hint E₁ h₁).add (hint E₂ h₂)) h3,
    condExp_add (hint E₁ h₁) (hint E₂ h₂) m] with ω h4 h5
  rwa [h5] at h4

/-- (helper) A conditional chance does not fall when the event grows. -/
theorem cond_mono_event [IsProbabilityMeasure μ] (E E' : Set Ω) (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (h : E ⊆ E') : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ (μ⟦E'|m⟧) ω := by
  refine condExp_mono ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hE')
    (Eventually.of_forall fun ω => ?_)
  exact Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω

/-- (helper) One seat, given the state: it is the adversary's with chance at most `qbar`, and an honest seat passes the
attempt and a plant alike, so it passes the attempt with chance at most `qbar` plus its chance on the plant. -/
theorem seat_le [IsProbabilityMeasure μ] (V A Pl : Set Ω) (hV : MeasurableSet V) (hA : MeasurableSet A)
    (hPl : MeasurableSet Pl) (qbar : ℝ) (hq : ∀ᵐ ω ∂μ, (μ⟦V|m⟧) ω ≤ qbar)
    (halike : ∀ᵐ ω ∂μ, (μ⟦A ∩ Vᶜ|m⟧) ω = (μ⟦Pl ∩ Vᶜ|m⟧) ω) : ∀ᵐ ω ∂μ, (μ⟦A|m⟧) ω ≤ qbar + (μ⟦Pl|m⟧) ω := by
  have h1 : A ⊆ V ∪ (A ∩ Vᶜ) := fun ω hω => by
    by_cases h : ω ∈ V
    · exact Or.inl h
    · exact Or.inr ⟨hω, h⟩
  filter_upwards [cond_cover_le (m := m) (μ := μ) A V (A ∩ Vᶜ) hA hV (hA.inter hV.compl) h1, hq, halike,
    cond_mono_event (m := m) (μ := μ) (Pl ∩ Vᶜ) Pl (hPl.inter hV.compl) hPl Set.inter_subset_left] with ω h2 h3 h4 h5
  linarith

/-- (helper) Raise `c` plus each number to the power of the panel, and expand over which seats give `c`. -/
theorem expand_le (T : Finset ι) (a x : ι → ℝ) (c n : ℝ) (hn : 0 ≤ n) (ha : ∀ i ∈ T, 0 ≤ a i)
    (h : ∀ i ∈ T, a i ≤ c + x i) :
    (∏ i ∈ T, a i) * n ≤ ∑ S ∈ T.powerset, c ^ (#T - #S) * ((∏ i ∈ S, x i) * n) := by
  classical
  calc (∏ i ∈ T, a i) * n ≤ (∏ i ∈ T, (x i + c)) * n :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ha fun i hi => by linarith [h i hi]) hn
    _ = ∑ S ∈ T.powerset, c ^ (#T - #S) * ((∏ i ∈ S, x i) * n) := by
        rw [prod_add, sum_mul]
        refine sum_congr rfl fun S hS => ?_
        rw [prod_const, card_sdiff_of_subset (mem_powerset.1 hS)]
        ring

/-- (helper) The moments, given the state: `N` is an event independent of the panel given the state. -/
theorem moments_given [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (T : Finset ι) (A Pl : ι → Set Ω) (N : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hN : MeasurableSet N)
    (hjA : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω = (∏ i ∈ T, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω)
    (hjPl : ∀ S ⊆ T, ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦Pl i|m⟧) ω) * (μ⟦N|m⟧) ω) (qbar : ℝ)
    (hseat : ∀ i ∈ T, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω) :
    ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω ≤
      ∑ S ∈ T.powerset, qbar ^ (#T - #S) * (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω := by
  have h3 : ∀ᵐ ω ∂μ, ∀ S ∈ T.powerset,
      (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦Pl i|m⟧) ω) * (μ⟦N|m⟧) ω :=
    (eventually_all_finset T.powerset).2 fun S hS => hjPl S (mem_powerset.1 hS)
  have h4 : ∀ᵐ ω ∂μ, ∀ i ∈ T, 0 ≤ (μ⟦A i|m⟧) ω ∧ (μ⟦A i|m⟧) ω ≤ 1 :=
    (eventually_all_finset T).2 fun i _ => cond_unit (μ := μ) hm (A i) (hA i)
  have h2 : ∀ᵐ ω ∂μ, ∀ i ∈ T, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω := (eventually_all_finset T).2 hseat
  filter_upwards [hjA, h2, h3, h4, cond_unit (μ := μ) hm N hN] with ω g1 g2 g3 g4 g5
  rw [g1, sum_congr rfl fun S hS => by rw [g3 S hS]]
  exact expand_le T (fun i => (μ⟦A i|m⟧) ω) (fun i => (μ⟦Pl i|m⟧) ω) qbar _ g5.1 (fun i hi => (g4 i hi).1) g2

/-- (helper) A multiple of a conditional chance has a mean. -/
theorem cond_scaled (c : ℝ) (E : Set Ω) : Integrable (fun ω => c * (μ⟦E|m⟧) ω) μ := by
  exact (integrable_condExp (m := m) (μ := μ) (f := E.indicator fun _ => (1 : ℝ))).const_mul c

/-- (helper) The moments, averaged over the states. -/
theorem moments_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (T : Finset ι) (A Pl : ι → Set Ω) (N : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hN : MeasurableSet N)
    (hjA : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω = (∏ i ∈ T, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω)
    (hjPl : ∀ S ⊆ T, ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦Pl i|m⟧) ω) * (μ⟦N|m⟧) ω) (qbar : ℝ)
    (hseat : ∀ i ∈ T, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω) (π : ℕ → ℝ)
    (hπ : ∀ S ⊆ T, μ.real ((⋂ i ∈ S, Pl i) ∩ N) = π #S) :
    μ.real ((⋂ i ∈ T, A i) ∩ N) ≤ ∑ j ∈ range (#T + 1), ((#T).choose j : ℝ) * qbar ^ (#T - j) * π j := by
  have hbi : ∀ (S : Finset ι) (E : ι → Set Ω), (∀ i, MeasurableSet (E i)) → MeasurableSet ((⋂ i ∈ S, E i) ∩ N) :=
    fun S E hE => (S.measurableSet_biInter fun i _ => hE i).inter hN
  have hi : ∀ S ∈ T.powerset, Integrable (fun ω => qbar ^ (#T - #S) * (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω) μ :=
    fun S _ => cond_scaled _ _
  have h1 : μ.real ((⋂ i ∈ T, A i) ∩ N) ≤
      ∫ ω, ∑ S ∈ T.powerset, qbar ^ (#T - #S) * (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω ∂μ := by
    rw [← integral_cond hm _ (hbi T A hA)]
    exact integral_mono_ae integrable_condExp (integrable_finsetSum _ hi)
      (moments_given hm T A Pl N hA hN hjA hjPl qbar hseat)
  refine h1.trans (le_of_eq ?_)
  rw [integral_finsetSum _ hi]
  calc _ = ∑ S ∈ T.powerset, qbar ^ (#T - #S) * π #S := by
        refine sum_congr rfl fun S hS => ?_
        rw [integral_const_mul, integral_cond hm _ (hbi S Pl hPl), hπ S (mem_powerset.1 hS)]
    _ = _ := by
        rw [sum_powerset_apply_card fun j => qbar ^ (#T - j) * π j]
        exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul, mul_assoc]

/-- (helper) Independence given the state, with one more event `N` that is independent of the others. -/
theorem joint_with (A : ι → Set Ω) (N : Set Ω) (h : IndepGiven m (fun o : Option ι => o.elim N A) μ)
    (S : Finset ι) : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, A i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω := by
  have h1 : ⋂ o ∈ insertNone S, (fun o : Option ι => o.elim N A) o = (⋂ i ∈ S, A i) ∩ N := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, mem_insertNone, Option.mem_def]
    constructor
    · exact fun h2 => ⟨fun i hi => h2 (some i) fun a ha => by rwa [← Option.some.inj ha],
        h2 none fun a ha => by simp at ha⟩
    · rintro ⟨h2, h3⟩ (_ | i) h4
      · exact h3
      · exact h2 i (h4 i rfl)
  have h2 := h (insertNone S)
  rw [h1] at h2
  filter_upwards [h2] with ω h3
  rw [h3, prod_insertNone, mul_comm]
  rfl

/-- (helper) The sure event has conditional chance one. -/
theorem cond_sure [IsProbabilityMeasure μ] (hm : m ≤ mΩ) : μ⟦Set.univ|m⟧ = fun _ => (1 : ℝ) := by
  rw [Set.indicator_univ]; exact condExp_const hm 1

/-- **Proposition 7.2, what plants certify, from events, for round states of any kind.** `m` is the round's state. For
each of the `k` authorizers, `V i` is the event that the one drawn is the adversary's, `A i` that it passes a deliberate
attempt, and `Pl i` that an authorizer drawn this way passes a planted item. Premises, given the state: the authorizers
are drawn and give their verdicts independently, on the attempt and on the plant; each is the adversary's with chance at
most `qbar`; and an honest one passes the attempt and the plant with the same chance (so any group of honest ones does,
jointly). `π j` is the chance that `j` authorizers drawn this way all pass a planted item, whichever `j` of them. Then
all `k` pass the attempt with chance at most `Σ_j C(k, j) qbar ^ (k − j) π j`; one passes it with chance at most
`qbar + π 1`; and for `k ≥ 2` all pass with chance at most `qbar ^ 2 + 2 qbar π 1 + π 2`. That adversarial authorizers
pass every attempt of their side is not used. -/
theorem plants_certify_events [Fintype ι] [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω)
    (hV : ∀ i, MeasurableSet (V i)) (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i))
    (hindA : IndepGiven m A μ) (hindPl : IndepGiven m Pl μ) (qbar : ℝ)
    (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω) (π : ℕ → ℝ)
    (hπ : ∀ S : Finset ι, μ.real (⋂ i ∈ S, Pl i) = π #S) :
    μ.real (⋂ i, A i) ≤ ∑ j ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose j : ℝ) * qbar ^ (Fintype.card ι - j) * π j ∧
      (∀ i, μ.real (A i) ≤ qbar + π 1) ∧
      (2 ≤ Fintype.card ι → μ.real (⋂ i, A i) ≤ qbar ^ 2 + 2 * qbar * π 1 + π 2) := by
  have hj : ∀ E : ι → Set Ω, IndepGiven m E μ → ∀ S : Finset ι, ∀ᵐ ω ∂μ,
      (μ⟦(⋂ i ∈ S, E i) ∩ Set.univ|m⟧) ω = (∏ i ∈ S, (μ⟦E i|m⟧) ω) * (μ⟦Set.univ|m⟧) ω := by
    intro E hE S
    rw [Set.inter_univ, cond_sure hm]
    filter_upwards [hE S] with ω h1
    rw [h1, mul_one]
  have key : ∀ T : Finset ι, μ.real (⋂ i ∈ T, A i) ≤
      ∑ j ∈ range (#T + 1), ((#T).choose j : ℝ) * qbar ^ (#T - j) * π j := by
    intro T
    have h1 := moments_le hm T A Pl Set.univ hA hPl MeasurableSet.univ (hj A hindA T) (fun S _ => hj Pl hindPl S) qbar
      (fun i _ => seat_le (V i) (A i) (Pl i) (hV i) (hA i) (hPl i) qbar (hq i) (halike i)) π
      fun S _ => by rw [Set.inter_univ]; exact hπ S
    rwa [Set.inter_univ] at h1
  have hπ0 : π 0 = 1 := by simpa using (hπ ∅).symm
  refine ⟨by simpa using key univ, fun i => ?_, fun hk => ?_⟩
  · have h1 := key {i}
    simp only [mem_singleton, Set.iInter_iInter_eq_left, card_singleton, sum_range_succ, range_zero, sum_empty] at h1
    simp only [Nat.choose_zero_right, Nat.choose_self, hπ0] at h1
    norm_num at h1
    linarith
  · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := 2) (by simpa using hk)
    have h1 := key T
    rw [hT] at h1
    simp only [sum_range_succ, range_zero, sum_empty, hπ0] at h1
    norm_num at h1
    refine (measureReal_mono (Set.iInter_mono fun i => Set.subset_iInter fun _ => le_rfl)).trans (h1.trans ?_)
    linarith

/-- **Proposition 7.17(a), a batch held for its plants, from events.** As `plants_certify_events`, with a batch whose
`P` further plants have panels of their own: `Z p` is the event that plant `p` passes its panel, and given the round's
state the attempt's panel, and a panel drawn this way on a plant, are independent of the event that no further plant
passes. The attempt takes effect when all its `k` seats pass it and no further plant passes. Its chance is at most
`Σ_j C(k, j) qbar ^ (k − j) πP j`, where `πP j` is the chance that `j` seats drawn this way all pass a plant and none of
the `P` further plants passes. And `πP j ≤ π j`, so the hold never raises the bound of Proposition 7.2. -/
theorem held_batch_le [Fintype ι] [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {P : ℕ} (V A Pl : ι → Set Ω)
    (Z : Fin P → Set Ω) (hV : ∀ i, MeasurableSet (V i)) (hA : ∀ i, MeasurableSet (A i))
    (hPl : ∀ i, MeasurableSet (Pl i)) (hZ : ∀ p, MeasurableSet (Z p))
    (hindA : IndepGiven m (fun o : Option ι => o.elim (⋂ p, (Z p)ᶜ) A) μ)
    (hindPl : IndepGiven m (fun o : Option ι => o.elim (⋂ p, (Z p)ᶜ) Pl) μ) (qbar : ℝ) (hq0 : 0 ≤ qbar)
    (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω) (π πP : ℕ → ℝ)
    (hπ : ∀ S : Finset ι, μ.real (⋂ i ∈ S, Pl i) = π #S)
    (hπP : ∀ S : Finset ι, μ.real ((⋂ i ∈ S, Pl i) ∩ ⋂ p, (Z p)ᶜ) = πP #S) :
    μ.real ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) ≤ ∑ j ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose j : ℝ) * qbar ^ (Fintype.card ι - j) * πP j ∧
      (∀ j ≤ Fintype.card ι, πP j ≤ π j) ∧
      ∑ j ∈ range (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) * qbar ^ (Fintype.card ι - j) * πP j ≤
        ∑ j ∈ range (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) * qbar ^ (Fintype.card ι - j) * π j := by
  have hNm : MeasurableSet (⋂ p, (Z p)ᶜ) := MeasurableSet.iInter fun p => (hZ p).compl
  have h1 := moments_le hm univ A Pl _ hA hPl hNm (joint_with A _ hindA univ) (fun S _ => joint_with Pl _ hindPl S) qbar
    (fun i _ => seat_le (V i) (A i) (Pl i) (hV i) (hA i) (hPl i) qbar (hq i) (halike i)) πP fun S _ => hπP S
  have h2 : ∀ j ≤ Fintype.card ι, πP j ≤ π j := by
    intro j hj
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := j) (by simpa using hj)
    rw [← hS, ← hπP S, ← hπ S]
    exact measureReal_mono Set.inter_subset_left
  refine ⟨by simpa using h1, h2, sum_le_sum fun j hj => ?_⟩
  exact mul_le_mul_of_nonneg_left (h2 j (Nat.lt_succ_iff.1 (mem_range.1 hj))) (by positivity)

/-- (definition) `g_P(θ)` of Proposition 7.17(b), for `k` seats on the attempt and `P` plants on panels of `kP`. -/
noncomputable def gP (qbar : ℝ) (k kP P : ℕ) (θ : ℝ) : ℝ :=
  (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P

/-- **Proposition 7.17(b), from events, for round states of any kind.** In a state in which a drawn seat is the
adversary's with chance `q' ≤ qbar` and honest seats pass a plant and an attempt with chance `θ`: `A i` is the event
that seat `i` of the attempt's panel passes the attempt; `Y p i` that seat `i` of plant `p`'s panel is honest and passes
the plant; and `Z p` that plant `p` passes its panel of `kP` seats, as it does at least when all of them are honest and
pass it. Given the state, seats are independent and so are panels. Then the attempt takes effect with chance at most
`g_P(θ)` in each state; and if `θ > θ₀` in a share at most `s` of the rounds and `G` bounds `g_P` on `[θ₀, 1]`, with
chance at most `ρ₀ ^ k + s (G − ρ₀ ^ k)^+`, `ρ₀ = qbar + (1 − qbar) θ₀`, which for `G ≥ ρ₀ ^ k` is `s G + (1 − s) ρ₀ ^
k`. -/
theorem held_states_le [Fintype ι] [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {P kP : ℕ} (A : ι → Set Ω)
    (Z : Fin P → Set Ω) (Y : Fin P → Fin kP → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hZ : ∀ p, MeasurableSet (Z p))
    (hY : ∀ p i, MeasurableSet (Y p i)) (hind : IndepGiven m (Sum.elim A fun p => (Z p)ᶜ) μ)
    (hindY : ∀ p, IndepGiven m (Y p) μ) (hYZ : ∀ p, ⋂ i, Y p i ⊆ Z p) (q' θ : Ω → ℝ) (qbar : ℝ)
    (hθm : Measurable[m] θ) (hq0 : ∀ ω, 0 ≤ q' ω) (hqq : ∀ ω, q' ω ≤ qbar) (hqb : qbar ≤ 1)
    (hθ01 : ∀ ω, θ ω ∈ Set.Icc (0 : ℝ) 1) (hseat : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ q' ω + (1 - q' ω) * θ ω)
    (hplant : ∀ p i, ∀ᵐ ω ∂μ, (μ⟦Y p i|m⟧) ω = (1 - q' ω) * θ ω) :
    (∀ᵐ ω ∂μ, (μ⟦(⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ|m⟧) ω ≤ gP qbar (Fintype.card ι) kP P (θ ω)) ∧
      ∀ θ₀ s G, 0 ≤ θ₀ → θ₀ ≤ 1 → μ.real {ω | θ₀ < θ ω} ≤ s →
        (∀ x, θ₀ ≤ x → x ≤ 1 → gP qbar (Fintype.card ι) kP P x ≤ G) →
        μ.real ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) ≤ (qbar + (1 - qbar) * θ₀) ^ Fintype.card ι +
            s * max (G - (qbar + (1 - qbar) * θ₀) ^ Fintype.card ι) 0 ∧
          ((qbar + (1 - qbar) * θ₀) ^ Fintype.card ι ≤ G → μ.real ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) ≤
            s * G + (1 - s) * (qbar + (1 - qbar) * θ₀) ^ Fintype.card ι) := by
  set k := Fintype.card ι
  have hEm : MeasurableSet ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) :=
    (MeasurableSet.iInter hA).inter (MeasurableSet.iInter fun p => (hZ p).compl)
  -- a further plant passes its panel at least when every seat is honest and passes it
  have hplant' : ∀ p, ∀ᵐ ω ∂μ, (μ⟦(Z p)ᶜ|m⟧) ω ≤ 1 - ((1 - q' ω) * θ ω) ^ kP := by
    intro p
    have h1 := hindY p univ
    simp only [mem_univ, Set.iInter_true] at h1
    filter_upwards [h1, ae_all_iff.2 (hplant p), BlindRace.cond_compl (μ := μ) hm (Z p) (hZ p),
      cond_mono_event (m := m) (μ := μ) (⋂ i, Y p i) (Z p) (MeasurableSet.iInter (hY p)) (hZ p) (hYZ p)]
      with ω h2 h3 h4 h5
    simp only [h2, h3, prod_const, card_univ, Fintype.card_fin] at h5
    linarith
  have hstate : ∀ᵐ ω ∂μ, (μ⟦(⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ|m⟧) ω ≤ gP qbar k kP P (θ ω) := by
    have h1 := hind univ
    have h2 : ⋂ x ∈ (univ : Finset (ι ⊕ Fin P)), Sum.elim A (fun p => (Z p)ᶜ) x = (⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ := by
      ext ω; simp
    rw [h2] at h1
    filter_upwards [h1, ae_all_iff.2 hseat, ae_all_iff.2 hplant',
      ae_all_iff.2 fun i => cond_unit (μ := μ) hm (A i) (hA i),
      ae_all_iff.2 fun p => cond_unit (μ := μ) hm (Z p)ᶜ (hZ p).compl] with ω h3 h4 h5 h6 h7
    rw [h3, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h8 : ∏ i, (μ⟦A i|m⟧) ω ≤ (q' ω + (1 - q' ω) * θ ω) ^ k := by
      calc _ ≤ ∏ _i : ι, (q' ω + (1 - q' ω) * θ ω) := Finset.prod_le_prod₀ (fun i _ => (h6 i).1) fun i _ => h4 i
        _ = _ := by simp [k]
    have h9 : ∏ p, (μ⟦(Z p)ᶜ|m⟧) ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P := by
      calc _ ≤ ∏ _p : Fin P, (1 - ((1 - q' ω) * θ ω) ^ kP) :=
            Finset.prod_le_prod₀ (fun p _ => (h7 p).1) fun p _ => h5 p
        _ = _ := by simp
    have h10 : 0 ≤ ∏ p, (μ⟦(Z p)ᶜ|m⟧) ω := prod_nonneg fun p _ => (h7 p).1
    have h11 : 0 ≤ q' ω + (1 - q' ω) * θ ω := by nlinarith [hq0 ω, hqq ω, (hθ01 ω).1]
    exact (mul_le_mul_of_nonneg_right h8 h10).trans (Levers.held_state_le_g (q' ω) qbar (θ ω) _ _ k kP P (hq0 ω)
      (hqq ω) hqb (hθ01 ω).1 (hθ01 ω).2 h11 le_rfl h10 h9)
  refine ⟨hstate, fun θ₀ s G h0 h01 hs hG => ?_⟩
  set r := (qbar + (1 - qbar) * θ₀) ^ k with hr
  have hqb0 : ∀ ω, 0 ≤ qbar := fun ω => (hq0 ω).trans (hqq ω)
  have hBm : MeasurableSet {ω | θ₀ < θ ω} := hm _ (hθm measurableSet_Ioi)
  have hbound : μ.real ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) ≤ r + s * max (G - r) 0 := by
    have hi1 : Integrable (fun _ : Ω => r) μ := integrable_const _
    have hi2 : Integrable (fun ω => max (G - r) 0 * {ω | θ₀ < θ ω}.indicator (fun _ => (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hBm).const_mul _
    calc μ.real ((⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ) = ∫ ω, (μ⟦(⋂ i, A i) ∩ ⋂ p, (Z p)ᶜ|m⟧) ω ∂μ :=
          (integral_cond hm _ hEm).symm
      _ ≤ ∫ ω, (r + max (G - r) 0 * {ω | θ₀ < θ ω}.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
          refine integral_mono_ae integrable_condExp (hi1.add hi2) ?_
          filter_upwards [hstate] with ω h1
          refine h1.trans ?_
          by_cases h2 : θ₀ < θ ω
          · have h3 : ω ∈ {ω | θ₀ < θ ω} := h2
            simp only [Set.indicator_of_mem h3]
            linarith [hG (θ ω) h2.le (hθ01 ω).2, le_max_left (G - r) 0]
          · have h3 : ω ∉ {ω | θ₀ < θ ω} := h2
            simp only [Set.indicator_of_notMem h3, mul_zero, add_zero]
            have h4 : 0 ≤ (1 - qbar) * θ ω := mul_nonneg (by linarith) (hθ01 ω).1
            have h5 : (1 - qbar) * θ ω ≤ 1 := by nlinarith [(hθ01 ω).1, (hθ01 ω).2, hqb0 ω]
            have h6 : (1 - ((1 - qbar) * θ ω) ^ kP) ^ P ≤ 1 :=
              pow_le_one₀ (by linarith [pow_le_one₀ (n := kP) h4 h5]) (by linarith [pow_nonneg h4 kP])
            have h7 : (qbar + (1 - qbar) * θ ω) ^ k ≤ r :=
              pow_le_pow_left₀ (by linarith [hqb0 ω]) (by nlinarith [not_lt.1 h2]) k
            calc gP qbar k kP P (θ ω) ≤ (qbar + (1 - qbar) * θ ω) ^ k * 1 :=
                  mul_le_mul_of_nonneg_left h6 (pow_nonneg (by linarith [hqb0 ω]) k)
              _ ≤ r := by rw [mul_one]; exact h7
      _ = r + max (G - r) 0 * μ.real {ω | θ₀ < θ ω} := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_indicator hBm, setIntegral_const]
          simp
      _ ≤ r + s * max (G - r) 0 := by nlinarith [le_max_right (G - r) 0]
  exact ⟨hbound, fun hGr => by rw [Levers.held_floor_form r s G hGr] at hbound; exact hbound⟩

end Plants

/-! ### 6. Panels that are drawn (Propositions 7.5, 7.6 and 7.17(c)) -/

section Draws

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **A panel drawn uniformly, independently of the verdicts.** `D` draws one of the `k`-sets of a finite pool, each
with the same chance, and for every set `S` the draw `D = S` is independent of the event `E S`. Then `E D` happens with
chance the average of the chances of `E S` over the `k`-sets. -/
theorem drawn_average [IsProbabilityMeasure μ] {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (hk : k ≤ Fintype.card α) (D : Ω → Finset α) (hD : ∀ S, MeasurableSet {ω | D ω = S}) (E : Finset α → Set Ω)
    (hE : ∀ S, MeasurableSet (E S))
    (hunif : ∀ S ∈ (univ : Finset α).powersetCard k, μ.real {ω | D ω = S} = 1 / ((Fintype.card α).choose k : ℝ))
    (hind : ∀ S, IndepSet {ω | D ω = S} (E S) μ) :
    μ.real {ω | ω ∈ E (D ω)} =
      (∑ S ∈ (univ : Finset α).powersetCard k, μ.real (E S)) / ((Fintype.card α).choose k : ℝ) := by
  have hdis : ∀ G : Finset α → Set Ω, Pairwise (Function.onFun Disjoint fun S => {ω | D ω = S} ∩ G S) := by
    intro G S S' hS
    refine Set.disjoint_left.2 fun ω h1 h2 => hS ?_
    exact h1.1.symm.trans h2.1
  have hC : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have htot : ∑ S, μ.real {ω | D ω = S} = 1 := by
    have h1 := measureReal_iUnion_fintype (μ := μ) (hdis fun _ => Set.univ) fun S => (hD S).inter MeasurableSet.univ
    simp only [Set.inter_univ] at h1
    rw [← h1, ← probReal_univ (μ := μ)]
    congr 1
    ext ω; simp
  have hsum : ∑ S ∈ (univ : Finset α).powersetCard k, μ.real {ω | D ω = S} = 1 := by
    rw [sum_congr rfl hunif, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one_div, div_self hC.ne']
  have hzero : ∀ S ∉ (univ : Finset α).powersetCard k, μ.real {ω | D ω = S} = 0 := by
    have h1 := sum_add_sum_compl ((univ : Finset α).powersetCard k) fun S => μ.real {ω | D ω = S}
    rw [htot, hsum] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg (s := ((univ : Finset α).powersetCard k)ᶜ)
      (f := fun S => μ.real {ω | D ω = S}) fun S _ => measureReal_nonneg).1 (by linarith)
    exact fun S hS => h2 S (mem_compl.2 hS)
  have hset : {ω | ω ∈ E (D ω)} = ⋃ S, {ω | D ω = S} ∩ E S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨D ω, rfl, h⟩, fun ⟨S, h1, h2⟩ => by rw [h1]; exact h2⟩
  have hmul : ∀ S, μ.real ({ω | D ω = S} ∩ E S) = μ.real {ω | D ω = S} * μ.real (E S) := fun S => by
    simp only [measureReal_def]
    rw [(indepSet_iff_measure_inter_eq_mul (hD S) (hE S) μ).1 (hind S), ENNReal.toReal_mul]
  rw [hset, measureReal_iUnion_fintype (hdis E) fun S => (hD S).inter (hE S), sum_congr rfl fun S _ => hmul S,
    ← sum_subset (subset_univ ((univ : Finset α).powersetCard k)) fun S _ hS => by rw [hzero S hS, zero_mul], sum_div]
  refine sum_congr rfl fun S hS => ?_
  rw [hunif S hS]; ring

/-- (helper) The seats of a panel, unit by unit. -/
theorem prod_by_unit {U c : ℕ} (t : Fin U → ℝ) (S : Finset (Fin U × Fin c)) :
    ∏ s ∈ S, t s.1 = ∏ u, t u ^ #{i | (u, i) ∈ S} := by
  calc ∏ s ∈ S, t s.1 = ∏ s, if s ∈ S then t s.1 else 1 := by rw [prod_ite_mem, univ_inter]
    _ = ∏ u, ∏ i, if (u, i) ∈ S then t u else 1 := Fintype.prod_prod_type _
    _ = _ := prod_congr rfl fun u _ => by rw [← prod_filter, prod_const]

/-- **Proposition 7.5, one seat for a unit, from events.** `U` units hold `c ≥ 1` seats each; `X (u, i)` is the event
that seat `i` of unit `u` passes the attempt. In a blind round, `B`, every seat does. Outside blind rounds the units
pass independently of each other; a seat of unit `u` passes with chance `t u`, and any `r` of its seats all pass with
chance at least `t u ^ r` (adversarial units have `t u = 1`). One panel, `D₁`, is `k ≤ U` distinct units drawn
uniformly, with seat `j u` of each unit `u` drawn; the other, `D₂`, is `k` seats drawn uniformly without replacement;
each draw is independent of the verdicts outside blind rounds. Then the panel of units lets the attempt through with
chance at most that of the panel of seats. -/
theorem unit_panel_le [IsProbabilityMeasure μ] {U c k : ℕ} (hk : k ≤ U) (hc : 1 ≤ c) (B : Set Ω)
    (hB : MeasurableSet B) (X : Fin U × Fin c → Set Ω) (hX : ∀ s, MeasurableSet (X s)) (hBX : ∀ s, B ⊆ X s)
    (hunits : iIndep (fun u => MeasurableSpace.generateFrom (Set.range fun i => X (u, i))) (μ[|Bᶜ])) (t : Fin U → ℝ)
    (j : Fin U → Fin c) (ht : ∀ u, (μ[|Bᶜ]).real (X (u, j u)) = t u)
    (htr : ∀ u (R : Finset (Fin c)), t u ^ #R ≤ (μ[|Bᶜ]).real (⋂ i ∈ R, X (u, i))) (D₁ : Ω → Finset (Fin U))
    (D₂ : Ω → Finset (Fin U × Fin c)) (hD₁ : ∀ S, MeasurableSet {ω | D₁ ω = S})
    (hD₂ : ∀ S, MeasurableSet {ω | D₂ ω = S})
    (hu₁ : ∀ S ∈ (univ : Finset (Fin U)).powersetCard k, (μ[|Bᶜ]).real {ω | D₁ ω = S} = 1 / (U.choose k : ℝ))
    (hu₂ : ∀ S ∈ (univ : Finset (Fin U × Fin c)).powersetCard k,
      (μ[|Bᶜ]).real {ω | D₂ ω = S} = 1 / ((U * c).choose k : ℝ))
    (hi₁ : ∀ S, IndepSet {ω | D₁ ω = S} (⋂ u ∈ S, X (u, j u)) (μ[|Bᶜ]))
    (hi₂ : ∀ S, IndepSet {ω | D₂ ω = S} (⋂ s ∈ S, X s) (μ[|Bᶜ])) :
    μ.real {ω | ∀ u ∈ D₁ ω, ω ∈ X (u, j u)} ≤ μ.real {ω | ∀ s ∈ D₂ ω, ω ∈ X s} := by
  have hν := hunits.isProbabilityMeasure
  have hE₁ : {ω | ∀ u ∈ D₁ ω, ω ∈ X (u, j u)} = {ω | ω ∈ ⋂ u ∈ D₁ ω, X (u, j u)} := by ext ω; simp
  have hE₂ : {ω | ∀ s ∈ D₂ ω, ω ∈ X s} = {ω | ω ∈ ⋂ s ∈ D₂ ω, X s} := by ext ω; simp
  have h1 := drawn_average (μ := μ[|Bᶜ]) k (by simpa using hk) D₁ hD₁ (fun S => ⋂ u ∈ S, X (u, j u))
    (fun S => S.measurableSet_biInter fun u _ => hX _) (by simpa using hu₁) hi₁
  have h2 := drawn_average (μ := μ[|Bᶜ]) k (by simpa using hk.trans (Nat.le_mul_of_pos_right U hc)) D₂ hD₂
    (fun S => ⋂ s ∈ S, X s) (fun S => S.measurableSet_biInter fun u _ => hX _) (by simpa using hu₂) hi₂
  have h3 : ∀ S : Finset (Fin U), (μ[|Bᶜ]).real (⋂ u ∈ S, X (u, j u)) = ∏ u ∈ S, t u := by
    intro S
    have h4 := hunits.meas_biInter (S := S) (s := fun u => X (u, j u)) fun u _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨j u, rfl⟩
    simp only [measureReal_def, h4, ENNReal.toReal_prod]
    exact prod_congr rfl fun u _ => ht u
  have h5 : ∀ S : Finset (Fin U × Fin c), ∏ s ∈ S, t s.1 ≤ (μ[|Bᶜ]).real (⋂ s ∈ S, X s) := by
    intro S
    have h6 : ⋂ s ∈ S, X s = ⋂ u, ⋂ i ∈ ({i | (u, i) ∈ S} : Finset (Fin c)), X (u, i) := by
      ext ω
      simp only [Set.mem_iInter, mem_filter, mem_univ, true_and]
      exact ⟨fun h u i hi => h (u, i) hi, fun h s hs => h s.1 s.2 hs⟩
    have h7 := hunits.meas_iInter (s := fun u => ⋂ i ∈ ({i | (u, i) ∈ S} : Finset (Fin c)), X (u, i)) fun u =>
      Finset.measurableSet_biInter _ fun i _ => MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
    rw [prod_by_unit, h6]
    simp only [measureReal_def, h7, ENNReal.toReal_prod]
    exact Finset.prod_le_prod₀ (fun u _ => pow_nonneg (by rw [← ht u]; exact measureReal_nonneg) _) fun u _ => htr u _
  have h8 := Panels3.unitk_le_seat hk hc t (fun u => by rw [← ht u]; exact measureReal_nonneg) _ h5
  have h9 : (μ[|Bᶜ]).real {ω | ∀ u ∈ D₁ ω, ω ∈ X (u, j u)} ≤ (μ[|Bᶜ]).real {ω | ∀ s ∈ D₂ ω, ω ∈ X s} := by
    rw [hE₁, hE₂, h1, h2]
    simpa [h3] using h8
  have hsplit : ∀ E : Set Ω, B ⊆ E → μ.real E = μ.real B + (μ[|Bᶜ]).real E * μ.real Bᶜ := fun E hE => by
    rw [← inter_compl_eq B E hB, ← measureReal_inter_add_sdiff (s := E) hB, Set.inter_eq_self_of_subset_right hE]; rfl
  rw [hsplit {ω | ∀ u ∈ D₁ ω, ω ∈ X (u, j u)} fun ω hω u _ => hBX _ hω,
    hsplit {ω | ∀ s ∈ D₂ ω, ω ∈ X s} fun ω hω s _ => hBX _ hω]
  linarith [mul_le_mul_of_nonneg_right h9 (measureReal_nonneg (μ := μ) (s := Bᶜ))]

omit mΩ in
/-- (helper) That a draw falls in a set, value by value. -/
theorem indicator_by_value {α : Type*} (f : Ω → α) (S : Finset α) :
    (f ⁻¹' (S : Set α)).indicator (fun _ => (1 : ℝ)) = ∑ x ∈ S, (f ⁻¹' {x}).indicator fun _ => (1 : ℝ) := by
  ext ω
  rw [Finset.sum_apply]
  by_cases h : f ω ∈ S
  · rw [Set.indicator_of_mem (show ω ∈ f ⁻¹' (S : Set α) from h), sum_eq_single (f ω) ?_ fun h1 => (h1 h).elim]
    · rw [Set.indicator_of_mem (show ω ∈ f ⁻¹' {f ω} from rfl)]
    · intro x _ hx
      have h1 : ω ∉ f ⁻¹' {x} := fun h2 => hx (show f ω = x from h2).symm
      rw [Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem (show ω ∉ f ⁻¹' (S : Set α) from h), sum_eq_zero]
    intro x hx
    have h1 : ω ∉ f ⁻¹' {x} := fun h2 => h (by rw [show f ω = x from h2]; exact hx)
    rw [Set.indicator_of_notMem h1]

/-- (definition) The units already on the panel when member `i` (counted from 0) is drawn: `X j` is the seat drawn for
member `j`, and `unit x` the unit that holds seat `x`. -/
def onPanel {N' : ℕ} {υ : Type*} [DecidableEq υ] (unit : Fin N' → υ) (X : ℕ → Ω → Fin N') (i : ℕ) (ω : Ω) : Finset υ :=
  (range i).image fun j => unit (X j ω)

/-- **Proposition 7.6, seats drawn by weight, one for a unit, from events.** The pool has `N'` seats in units of at most
`c` seats, at most `A` of the seats, `Adv`, the adversary's, and `(k − 1) c < N'`. `F i` is what is known, outside blind
rounds, before member `i` is drawn: the members drawn before it and their verdicts. Premises, outside blind rounds
(`B`, of chance at most `s ≤ 1`): member `i`'s seat `X i` is, given `F i`, uniform among the seats of units not yet on
the panel; and, given `F i`, member `i` passes the attempt while its unit is honest with chance at most `t ≤ 1` times
the chance that its unit is honest. Then (a) given `F i`, member `i` is the adversary's with chance at most
`q_i = min 1 (A / (N' − i c))`; and (b) all `k` pass with chance at most `s + (1 − s) Π_{i<k} (q_i + (1 − q_i) t)`. -/
theorem weighted_draw_le [IsProbabilityMeasure μ] {N' k : ℕ} {υ : Type*} [DecidableEq υ] (unit : Fin N' → υ) (c A : ℕ)
    (Adv : Finset (Fin N')) (hc : ∀ u, #{x | unit x = u} ≤ c) (hA : #Adv ≤ A) (hk : (k - 1) * c < N') (B : Set Ω)
    (hB : MeasurableSet B) (F : Filtration ℕ mΩ) (X : ℕ → Ω → Fin N') (hX : ∀ i, Measurable[F (i + 1)] (X i))
    (P : ℕ → Set Ω) (hP : ∀ i, MeasurableSet[F (i + 1)] (P i)) (s t : ℝ) (hs : μ.real B ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (hdraw : ∀ i < k, ∀ x, ∀ᵐ ω ∂(μ[|Bᶜ]), ((μ[|Bᶜ])⟦X i ⁻¹' {x}|F i⟧) ω =
      if unit x ∈ onPanel unit X i ω then 0 else 1 / (#{y | unit y ∉ onPanel unit X i ω} : ℝ))
    (hhonest : ∀ i < k, ∀ᵐ ω ∂(μ[|Bᶜ]), ((μ[|Bᶜ])⟦P i ∩ (X i ⁻¹' Adv)ᶜ|F i⟧) ω ≤
      t * ((μ[|Bᶜ])⟦(X i ⁻¹' Adv)ᶜ|F i⟧) ω) :
    (∀ i < k, ∀ᵐ ω ∂(μ[|Bᶜ]), ((μ[|Bᶜ])⟦X i ⁻¹' Adv|F i⟧) ω ≤ Rest.qW N' A c i) ∧
      μ.real {ω | ∀ i < k, ω ∈ P i} ≤
        s + (1 - s) * ∏ i ∈ range k, (Rest.qW N' A c i + (1 - Rest.qW N' A c i) * t) := by
  have hq1 : ∀ i, Rest.qW N' A c i ≤ 1 := fun i => min_le_left _ _
  have hq0 : ∀ i < k, 0 ≤ Rest.qW N' A c i := by
    intro i hi
    have h1 : ((i * c : ℕ) : ℝ) < N' := by
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right c (by omega : i ≤ k - 1)) hk
    push_cast at h1
    exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg A) (by linarith))
  by_cases h0 : μ Bᶜ = 0
  · have h1 : μ[|Bᶜ] = 0 := cond_eq_zero_of_meas_eq_zero h0
    refine ⟨fun i hi => by rw [h1]; simp, ?_⟩
    have h2 : μ.real Bᶜ = 0 := by simp [measureReal_def, h0]
    rw [probReal_compl_eq_one_sub hB] at h2
    have h3 : s = 1 := by linarith
    rw [h3]
    linarith [measureReal_le_one (μ := μ) (s := {ω | ∀ i < k, ω ∈ P i})]
  have hν : IsProbabilityMeasure (μ[|Bᶜ]) := cond_isProbabilityMeasure h0
  set ν := μ[|Bᶜ]
  have hXm : ∀ i, Measurable (X i) := fun i => (hX i).mono (F.le _) le_rfl
  have hAm : ∀ i, MeasurableSet (X i ⁻¹' (Adv : Set (Fin N'))) := fun i => hXm i (Adv.finite_toSet.measurableSet)
  -- (a) the share of the adversary's seats among those left
  have ha : ∀ i < k, ∀ᵐ ω ∂ν, (ν⟦X i ⁻¹' Adv|F i⟧) ω ≤ Rest.qW N' A c i := by
    intro i hi
    have h1 : (X i ⁻¹' (Adv : Set (Fin N'))).indicator (fun _ => (1 : ℝ)) =
        ∑ x ∈ Adv, (X i ⁻¹' {x}).indicator fun _ => (1 : ℝ) := indicator_by_value (X i) Adv
    have h2 := condExp_finsetSum (μ := ν) (s := Adv) (f := fun x => (X i ⁻¹' {x}).indicator fun _ => (1 : ℝ))
      (fun x _ => (integrable_const (1 : ℝ)).indicator (hXm i (measurableSet_singleton x))) (F i)
    rw [← h1] at h2
    filter_upwards [h2, (eventually_all_finset Adv).2 fun x _ => hdraw i hi x] with ω h3 h4
    rw [h3, Finset.sum_apply, sum_congr rfl h4]
    set D := onPanel unit X i ω
    have hDc : #D ≤ i := card_image_le.trans (card_range i).le
    have hDc' : #D * c ≤ i * c := Nat.mul_le_mul_right c hDc
    have hic : i * c < N' := lt_of_le_of_lt (Nat.mul_le_mul_right c (by omega : i ≤ k - 1)) hk
    have h5 := Panels3.p716_member_share unit c A D Adv (fun u _ => hc u) hA (hDc'.trans_lt hic)
    have h6 : ∑ x ∈ Adv, (if unit x ∈ D then (0 : ℝ) else 1 / (#{y | unit y ∉ D} : ℝ)) =
        (#(({y | unit y ∉ D} : Finset (Fin N')) ∩ Adv) : ℝ) / (#{y | unit y ∉ D} : ℝ) := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one_div]
      congr 3
      ext x; simp [and_comm]
    rw [h6]
    refine h5.trans (min_le_min le_rfl ?_)
    have h7 : ((#D * c : ℕ) : ℝ) ≤ ((i * c : ℕ) : ℝ) := by exact_mod_cast hDc'
    have h8 : ((i * c : ℕ) : ℝ) < N' := by exact_mod_cast hic
    push_cast at h7 h8
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg A) (by linarith) (by linarith)
  refine ⟨ha, ?_⟩
  -- (b) member by member
  have hb : ∀ i < k, ∀ᵐ ω ∂ν, (ν⟦P i|F i⟧) ω ≤ Rest.qW N' A c i + (1 - Rest.qW N' A c i) * t := by
    intro i hi
    have hPm : MeasurableSet (P i) := F.le _ _ (hP i)
    have h1 : P i ⊆ (X i ⁻¹' (Adv : Set (Fin N'))) ∪ (P i ∩ (X i ⁻¹' (Adv : Set (Fin N')))ᶜ) := fun ω hω => by
      by_cases h : ω ∈ X i ⁻¹' (Adv : Set (Fin N'))
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    filter_upwards [cond_cover_le (m := F i) (μ := ν) _ _ _ hPm (hAm i) (hPm.inter (hAm i).compl) h1, hhonest i hi,
      ha i hi, BlindRace.cond_compl (μ := ν) (F.le i) _ (hAm i)] with ω h2 h3 h4 h5
    have h6 := Rest.weighted_unit_step_le _ _ t h4 ht1
    have h7 : (ν⟦(X i ⁻¹' (Adv : Set (Fin N')))ᶜ|F i⟧) ω = 1 - (ν⟦X i ⁻¹' (Adv : Set (Fin N'))|F i⟧) ω := by linarith
    rw [h7] at h3
    linarith
  have hr0 : ∀ i < k, 0 ≤ Rest.qW N' A c i + (1 - Rest.qW N' A c i) * t := fun i hi => by nlinarith [hq0 i hi, hq1 i]
  have h1 : ν.real {ω | ∀ i < k, ω ∈ P i} ≤ ∏ i ∈ range k, (Rest.qW N' A c i + (1 - Rest.qW N' A c i) * t) := by
    have h2 := chain_le (μ := ν) F P hP (fun i => max (Rest.qW N' A c i + (1 - Rest.qW N' A c i) * t) 0)
      (fun i => le_max_right _ _) k fun i hi => by
        filter_upwards [hb i hi] with ω h3 _
        exact h3.trans (le_max_left _ _)
    exact h2.trans (le_of_eq (prod_congr rfl fun i hi => max_eq_left (hr0 i (mem_range.1 hi))))
  refine split_le B _ hB s _ hs (Finset.prod_le_one₀ (fun i hi => hr0 i (mem_range.1 hi)) fun i hi => ?_) ?_
  · nlinarith [hq0 i (mem_range.1 hi), hq1 i]
  · rw [inter_compl_eq B _ hB]
    exact mul_le_mul_of_nonneg_right h1 measureReal_nonneg

/-- **Proposition 7.17(c), the top moment, from events.** `Z p` is the event that plant `p` of a batch's `P ≥ 1` plants
of the class passes its panel, and `Y` that the further plant does. The plants are drawn alike: "the further plant
passes and none of the batch's plants other than `p` does" has the chance of "`p` passes and no other of the batch's
does". Then the chance `π^{(P)}` that the further plant passes and none of the batch's `P` does is at most the chance
that it passes and none of `P − 1` of them does, which is the chance that exactly one of the batch's `P` plants passes,
divided by `P`. -/
theorem top_moment_le [IsProbabilityMeasure μ] {P : ℕ} (hP : 0 < P) (Z : Fin P → Set Ω) (Y : Set Ω)
    (hZ : ∀ p, MeasurableSet (Z p))
    (halike : ∀ p, μ.real (Y ∩ ⋂ r ≠ p, (Z r)ᶜ) = μ.real (Z p ∩ ⋂ r ≠ p, (Z r)ᶜ)) :
    (∀ p, μ.real (Y ∩ ⋂ r, (Z r)ᶜ) ≤ μ.real (Y ∩ ⋂ r ≠ p, (Z r)ᶜ)) ∧
      (∀ p₀, (∀ p, μ.real (Y ∩ ⋂ r ≠ p, (Z r)ᶜ) = μ.real (Y ∩ ⋂ r ≠ p₀, (Z r)ᶜ)) →
        μ.real (Y ∩ ⋂ r ≠ p₀, (Z r)ᶜ) = μ.real {ω | ∃! p, ω ∈ Z p} / P) ∧
      μ.real (Y ∩ ⋂ r, (Z r)ᶜ) ≤ μ.real {ω | ∃! p, ω ∈ Z p} / P := by
  have h1 : ∀ p, μ.real (Y ∩ ⋂ r, (Z r)ᶜ) ≤ μ.real (Y ∩ ⋂ r ≠ p, (Z r)ᶜ) := fun p =>
    measureReal_mono (Set.inter_subset_inter_right _ fun ω hω => by
      simp only [Set.mem_iInter] at hω ⊢
      exact fun r _ => hω r)
  have h2 : {ω | ∃! p, ω ∈ Z p} = ⋃ p, Z p ∩ ⋂ r ≠ p, (Z r)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun ⟨p, h3, h4⟩ => ⟨p, h3, fun r hr h5 => hr (h4 r h5)⟩,
      fun ⟨p, h3, h4⟩ => ⟨p, h3, fun r h5 => by_contra fun hr => h4 r hr h5⟩⟩
  have h3 : μ.real {ω | ∃! p, ω ∈ Z p} = ∑ p, μ.real (Y ∩ ⋂ r ≠ p, (Z r)ᶜ) := by
    rw [h2, measureReal_iUnion_fintype]
    · exact sum_congr rfl fun p _ => (halike p).symm
    · intro p p' hp
      refine Set.disjoint_left.2 fun ω h4 h5 => ?_
      have h6 := h5.2
      simp only [Set.mem_iInter] at h6
      exact h6 p hp h4.1
    · exact fun p => (hZ p).inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => (hZ r).compl)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨h1, fun p₀ h => ?_, ?_⟩
  · rw [h3, sum_congr rfl fun p _ => h p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [le_div_iff₀ hP', h3]
    calc μ.real (Y ∩ ⋂ r, (Z r)ᶜ) * P = ∑ _p : Fin P, μ.real (Y ∩ ⋂ r, (Z r)ᶜ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p _ => h1 p

end Draws

/-! ### 7. Races against removal (Propositions 7.19, 7.20(2) and 13.17) -/

section Races

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Proposition 7.19, the race, from events.** `H t` is the event that the identity's attempt of step `t` harms and
`R t` that the identity is removed there. If, given the past `F t` and neither a harm nor a removal so far, a harm's
chance times `κ > 0` is at most `η ≥ 0` times the chance of a removal without a harm (a step without an attempt has both
at zero), the chance that it ever harms before its removal is at most `η / (η + κ)`. -/
theorem race_events [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H R : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hR : ∀ t, MeasurableSet[F (t + 1)] (R t)) (η κ : ℝ) (hη : 0 ≤ η)
    (hκ : 0 < κ) (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ R s ∧ ω ∉ H s) →
      κ * (μ⟦H t|F t⟧) ω ≤ η * (μ⟦R t ∩ (H t)ᶜ|F t⟧) ω) :
    μ.real {ω | ∃ t, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} ≤ η / (η + κ) := by
  have h1 := BlindRace.race_sharp (μ := μ) F (fun t => R t ∩ (H t)ᶜ) H (fun t => (hR t).inter (hH t).compl) hH (η / κ)
    (div_nonneg hη hκ.le) fun t => by
      have h2 : H t ∩ (R t ∩ (H t)ᶜ)ᶜ = H t :=
        Set.inter_eq_self_of_subset_left fun ω hω h3 => h3.2 hω
      rw [h2]
      filter_upwards [h t] with ω h3 h4
      have h5 := h3 fun s hs => ⟨fun h6 => (h4 s hs).1 ⟨h6, (h4 s hs).2⟩, (h4 s hs).2⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      linarith
  have h2 : η / κ / (1 + η / κ) = η / (η + κ) := by field_simp; ring
  rw [h2] at h1
  have h3 : {ω | ∃ t, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} ⊆ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ R s ∩ (H s)ᶜ} := by
    rintro ω ⟨t, h4, h5⟩
    refine ⟨t, h4, fun s hs h6 => ?_⟩
    rcases hs.lt_or_eq with h7 | rfl
    · exact h5 s h7 h6.1
    · exact h6.2 h4
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hη (by linarith)) ((measure_mono h3).trans h1)

omit mΩ in
/-- (helper) Two events that exclude each other are counted by the sum. -/
theorem indicator_add {A B : Set Ω} (h : Disjoint A B) :
    (A ∪ B).indicator (fun _ => (1 : ℝ)) = A.indicator (fun _ => (1 : ℝ)) + B.indicator fun _ => (1 : ℝ) := by
  rw [Set.indicator_union_of_disjoint h]; rfl

/-- **Proposition 7.19, the converse, from events.** An identity keeps attempting. At step `i`, given the past and
neither a harm nor a removal so far, its attempt harms with chance `η > 0` and ends in a removal without a harm with
chance `κ i`. Then it harms before its removal within `T` attempts with chance exactly `Σ_{t<T} η Π_{i<t} (1 − η − κ
i)`; and if the `κ i` sum to at most `K`, it ever does with chance at least `1 − K`. -/
theorem race_converse [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H R : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hR : ∀ t, MeasurableSet[F (t + 1)] (R t)) (η : ℝ) (κ : ℕ → ℝ)
    (hη : 0 < η) (hκ : ∀ i, 0 ≤ κ i) (hsum : ∀ i, η + κ i ≤ 1)
    (h : ∀ i, ∀ᵐ ω ∂μ, (∀ s < i, ω ∉ R s ∧ ω ∉ H s) →
      (μ⟦H i|F i⟧) ω = η ∧ (μ⟦R i ∩ (H i)ᶜ|F i⟧) ω = κ i) :
    (∀ T, μ.real {ω | ∃ t < T, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} =
        ∑ t ∈ range T, η * ∏ i ∈ range t, (1 - η - κ i)) ∧
      ∀ K, (∀ T, ∑ i ∈ range T, κ i ≤ K) → 1 - K ≤ μ.real {ω | ∃ t, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} := by
  have hHm : ∀ t, MeasurableSet (H t) := fun t => F.le _ _ (hH t)
  have hRm : ∀ t, MeasurableSet (R t) := fun t => F.le _ _ (hR t)
  -- neither a harm nor a removal in round `i`
  set A : ℕ → Set Ω := fun i => (H i ∪ R i ∩ (H i)ᶜ)ᶜ with hA
  have hAm : ∀ i, MeasurableSet[F (i + 1)] (A i) := fun i => ((hH i).union ((hR i).inter (hH i).compl)).compl
  have hAiff : ∀ i ω, ω ∈ A i ↔ ω ∉ R i ∧ ω ∉ H i := by
    intro i ω
    simp only [hA, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hAc : ∀ i, ∀ᵐ ω ∂μ, (∀ s < i, ω ∈ A s) → (μ⟦A i|F i⟧) ω = 1 - η - κ i := by
    intro i
    have h1 : (H i ∪ R i ∩ (H i)ᶜ).indicator (fun _ => (1 : ℝ)) =
        (H i).indicator (fun _ => (1 : ℝ)) + (R i ∩ (H i)ᶜ).indicator fun _ => (1 : ℝ) :=
      indicator_add (Set.disjoint_left.2 fun ω h2 h3 => h3.2 h2)
    have h2 := condExp_add (μ := μ) (m := F i) ((integrable_const (1 : ℝ)).indicator (hHm i))
      ((integrable_const (1 : ℝ)).indicator ((hRm i).inter (hHm i).compl))
    rw [← h1] at h2
    filter_upwards [h i, h2, BlindRace.cond_compl (μ := μ) (F.le i) (H i ∪ R i ∩ (H i)ᶜ)
      ((hHm i).union ((hRm i).inter (hHm i).compl))] with ω h3 h4 h5 h6
    have h7 := h3 fun s hs => (hAiff s ω).1 (h6 s hs)
    rw [Pi.add_apply, h7.1, h7.2] at h4
    linarith
  have hG : ∀ t, μ.real {ω | ∀ i < t, ω ∈ A i} = ∏ i ∈ range t, (1 - η - κ i) := fun t =>
    le_antisymm
      (chain_le F A hAm _ (fun i => by linarith [hsum i]) t fun i _ => by
        filter_upwards [hAc i] with ω h1 h2; exact (h1 h2).le)
      (chain_ge F A hAm _ (fun i => by linarith [hsum i]) (fun i => by linarith [hκ i]) t fun i _ => by
        filter_upwards [hAc i] with ω h1 h2; exact (h1 h2).ge)
  have hstep : ∀ t, μ.real (H t ∩ {ω | ∀ i < t, ω ∈ A i}) = η * ∏ i ∈ range t, (1 - η - κ i) := by
    intro t
    rw [← hG t]
    have h1 := all_known F A hAm t
    refine le_antisymm (step_le (F.le t) _ _ (hHm t) h1 η hη.le ?_)
      (step_ge (F.le t) _ _ (hHm t) h1 η (by linarith [hsum t, hκ t]) ?_)
    · filter_upwards [h t] with ω h2 h3; exact (h2 fun s hs => (hAiff s ω).1 (h3 s hs)).1.le
    · filter_upwards [h t] with ω h2 h3; exact (h2 fun s hs => (hAiff s ω).1 (h3 s hs)).1.ge
  have hset : ∀ T, {ω | ∃ t < T, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} = ⋃ t ∈ range T, H t ∩ {ω | ∀ i < t, ω ∈ A i} := by
    intro T
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      classical
      have hex : ∃ t, ω ∈ H t := ⟨t, h1⟩
      refine ⟨Nat.find hex, (Nat.find_min' hex h1).trans_lt ht, Nat.find_spec hex, fun i hi => (hAiff i ω).2 ⟨?_, ?_⟩⟩
      · exact h2 i (hi.trans_le (Nat.find_min' hex h1))
      · exact Nat.find_min hex hi
    · rintro ⟨t, ht, h1, h2⟩
      exact ⟨t, ht, h1, fun s hs => ((hAiff s ω).1 (h2 s hs)).1⟩
  have hfin : ∀ T, μ.real {ω | ∃ t < T, ω ∈ H t ∧ ∀ s < t, ω ∉ R s} =
      ∑ t ∈ range T, η * ∏ i ∈ range t, (1 - η - κ i) := by
    intro T
    have hdis : ∀ s t, s < t → Disjoint (H s ∩ {ω | ∀ i < s, ω ∈ A i}) (H t ∩ {ω | ∀ i < t, ω ∈ A i}) := fun s t hst =>
      Set.disjoint_left.2 fun ω h1 h2 => ((hAiff s ω).1 (h2.2 s hst)).2 h1.1
    rw [hset T, measureReal_biUnion_finset]
    · exact sum_congr rfl fun t _ => hstep t
    · intro s _ t _ hst
      rcases lt_or_gt_of_ne hst with h1 | h1
      · exact hdis s t h1
      · exact (hdis t s h1).symm
    · exact fun t _ => (hHm t).inter (F.le t _ (all_known F A hAm t))
  refine ⟨hfin, fun K hK => le_of_forall_pos_sub_le fun ε hε => ?_⟩
  obtain ⟨T₀, hT₀⟩ := Guarantee.race_long_run η K ε κ hη hκ hsum hK hε
  refine (hT₀ T₀ le_rfl).trans ?_
  rw [← hfin T₀]
  exact measureReal_mono fun ω ⟨t, _, h1⟩ => ⟨t, h1⟩

/-- **Proposition 7.20(2), from each attempt to a round's expected counts (linearity).** In a round finitely many
attempts run at once, of any identities; attempt `j` harms in the event `H j` and ends in a removal in the event `C j`.
If, given the past, each attempt's chance of a harm times `κ` is at most `η` times its chance of a removal, then, given
the past, the expected number of the round's harms times `κ` is at most `η` times the expected number of its removals,
whatever the dependence between the attempts. -/
theorem round_counts {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Type*}
    [Fintype J] (H C : J → Set Ω) (hH : ∀ j, MeasurableSet (H j)) (hC : ∀ j, MeasurableSet (C j)) (η κ : ℝ)
    (h : ∀ j, ∀ᵐ ω ∂μ, κ * (μ⟦H j|m⟧) ω ≤ η * (μ⟦C j|m⟧) ω) :
    ∀ᵐ ω ∂μ, κ * (μ[∑ j, (H j).indicator fun _ => (1 : ℝ)|m]) ω ≤
      η * (μ[∑ j, (C j).indicator fun _ => (1 : ℝ)|m]) ω := by
  have h1 := condExp_finsetSum (μ := μ) (s := (univ : Finset J)) (f := fun j => (H j).indicator fun _ => (1 : ℝ))
    (fun j _ => (integrable_const (1 : ℝ)).indicator (hH j)) m
  have h2 := condExp_finsetSum (μ := μ) (s := (univ : Finset J)) (f := fun j => (C j).indicator fun _ => (1 : ℝ))
    (fun j _ => (integrable_const (1 : ℝ)).indicator (hC j)) m
  filter_upwards [h1, h2, (eventually_all_finset univ).2 fun j _ => h j] with ω h3 h4 h5
  rw [h3, h4, Finset.sum_apply, Finset.sum_apply, mul_sum, mul_sum]
  exact sum_le_sum h5

/-- **Proposition 7.20(2), lives with any concurrency, from events.** In round `t` attempt `j`, of any identity, harms
in the event `H t j` and ends in a removal in the event `C t j`; the attempts of a round may be countably many, may
depend on each other in any way (blind rounds common to all identities), and identities may come and go. If, given the
past `F t`, each attempt's chance of a harm times `κ > 0` is at most `η ≥ 0` times its chance of a removal, and at most
`M` removals happen over all time on almost every path, a harm ever happens with chance at most `M η / κ`. -/
theorem lives_events [IsProbabilityMeasure μ] {J : Type*} [Countable J] (F : Filtration ℕ mΩ) (H C : ℕ → J → Set Ω)
    (hH : ∀ t j, MeasurableSet (H t j)) (hC : ∀ t j, MeasurableSet (C t j)) (η κ : ℝ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (h : ∀ t j, ∀ᵐ ω ∂μ, κ * (μ⟦H t j|F t⟧) ω ≤ η * (μ⟦C t j|F t⟧) ω) (M : ℕ)
    (hM : ∀ᵐ ω ∂μ, ∑' t, ∑' j, (C t j).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ M) :
    μ.real (⋃ t, ⋃ j, H t j) ≤ M * η / κ := by
  have h1 : ∀ t j, μ (H t j) ≤ ENNReal.ofReal (η / κ) * μ (C t j) := by
    intro t j
    have h2 : μ.real (H t j) ≤ η / κ * μ.real (C t j) := by
      rw [← integral_cond (F.le t) _ (hH t j), ← integral_cond (F.le t) _ (hC t j), ← integral_const_mul]
      refine integral_mono_ae integrable_condExp (cond_scaled _ _) ?_
      filter_upwards [h t j] with ω h3
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      linarith
    rw [← ofReal_measureReal (μ := μ) (s := H t j), ← ofReal_measureReal (μ := μ) (s := C t j),
      ← ENNReal.ofReal_mul (div_nonneg hη hκ.le)]
    exact ENNReal.ofReal_le_ofReal h2
  have h2 : ∑' t, ∑' j, μ (C t j) ≤ M := by
    calc ∑' t, ∑' j, μ (C t j) = ∫⁻ ω, ∑' t, ∑' j, (C t j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          rw [lintegral_tsum fun t => (Measurable.tsum fun j =>
            measurable_const.indicator (hC t j)).aemeasurable]
          refine tsum_congr fun t => ?_
          rw [lintegral_tsum fun j => (measurable_const.indicator (hC t j)).aemeasurable]
          exact tsum_congr fun j => by rw [lintegral_indicator (hC t j), setLIntegral_const, one_mul]
      _ ≤ ∫⁻ _ω, (M : ℝ≥0∞) ∂μ := lintegral_mono_ae hM
      _ = M := by simp
  have h3 : μ (⋃ t, ⋃ j, H t j) ≤ ENNReal.ofReal (M * η / κ) := by
    calc μ (⋃ t, ⋃ j, H t j) ≤ ∑' t, ∑' j, μ (H t j) :=
          (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun t => measure_iUnion_le _)
      _ ≤ ∑' t, ∑' j, ENNReal.ofReal (η / κ) * μ (C t j) :=
          _root_.tsum_le_tsum fun t => _root_.tsum_le_tsum fun j => h1 t j
      _ = ENNReal.ofReal (η / κ) * ∑' t, ∑' j, μ (C t j) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun t => ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (η / κ) * M := by gcongr
      _ = ENNReal.ofReal (M * η / κ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg hη hκ.le)]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- (definition) The number of rounds a party holds a role: the rounds before which it has not been removed, the round
of its removal included. `R t` is the event that it is removed in round `t`. -/
noncomputable def roundsHeld (R : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ := ∑' t, (noneBefore R t).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) A party removed first in round `n` holds a role for `n + 1` rounds, and one never removed for ever. -/
theorem roundsHeld_eq_iff (R : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    roundsHeld R ω = n + 1 ↔ ω ∈ R n ∩ noneBefore R n := by
  have key : ∀ m, ω ∈ R m ∩ noneBefore R m → roundsHeld R ω = m + 1 := by
    intro m hm
    have h1 : ∀ t ∉ range (m + 1), (noneBefore R t).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 := fun t ht =>
      Set.indicator_of_notMem (s := noneBefore R t) (fun h2 => h2 m (by simpa using ht) hm.1) _
    have h2 : ∀ t ∈ range (m + 1), (noneBefore R t).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun t ht =>
      Set.indicator_of_mem (s := noneBefore R t)
        (fun s hs => hm.2 s (hs.trans_le (Nat.lt_succ_iff.1 (mem_range.1 ht)))) _
    rw [roundsHeld, tsum_eq_sum h1, sum_congr rfl h2]
    simp
  refine ⟨fun h => ?_, key n⟩
  classical
  by_cases hex : ∃ t, ω ∈ R t
  · have h1 : ω ∈ R (Nat.find hex) ∩ noneBefore R (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
    have h2 := (key _ h1).symm.trans h
    have h3 : Nat.find hex + 1 = n + 1 := by exact_mod_cast h2
    have h3 : Nat.find hex = n := by omega
    rwa [h3] at h1
  · have h1 : roundsHeld R ω = ⊤ := by
      have h2 : ∀ t, (noneBefore R t).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun t =>
        Set.indicator_of_mem (s := noneBefore R t) (fun s _ hs => hex ⟨s, hs⟩) _
      rw [roundsHeld, tsum_congr h2]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [h1] at h
    exact absurd h.symm (by finiteness)

/-- **Proposition 13.17, the number of rounds held is geometric.** If in each round, given the past and no removal so
far, a party is removed with chance `p ∈ (0, 1]`, it holds a role for `n + 1` rounds with chance `p (1 − p) ^ n`, and
for `1 / p` rounds in expectation. -/
theorem rounds_held_geometric [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (R : ℕ → Set Ω)
    (hR : ∀ t, MeasurableSet[F (t + 1)] (R t)) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ R s) → (μ⟦R t|F t⟧) ω = p) :
    (∀ n : ℕ, μ.real {ω | roundsHeld R ω = n + 1} = p * (1 - p) ^ n) ∧
      ∫⁻ ω, roundsHeld R ω ∂μ = ENNReal.ofReal (1 / p) := by
  have hRm : ∀ t, MeasurableSet (R t) := fun t => F.le _ _ (hR t)
  have hc : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∈ (R s)ᶜ) → (μ⟦(R t)ᶜ|F t⟧) ω = 1 - p := fun t => by
    filter_upwards [h t, BlindRace.cond_compl (μ := μ) (F.le t) _ (hRm t)] with ω h1 h2 h3
    have := h1 h3
    linarith
  have hN : ∀ t, μ.real (noneBefore R t) = (1 - p) ^ t := fun t => by
    have h1 := le_antisymm
      (chain_le F (fun i => (R i)ᶜ) (fun i => (hR i).compl) (fun _ => 1 - p) (fun _ => by linarith) t fun i _ => by
        filter_upwards [hc i] with ω h1 h2; exact (h1 h2).le)
      (chain_ge F (fun i => (R i)ᶜ) (fun i => (hR i).compl) (fun _ => 1 - p) (fun _ => by linarith)
        (fun _ => by linarith) t fun i _ => by filter_upwards [hc i] with ω h1 h2; exact (h1 h2).ge)
    rw [prod_const, card_range] at h1
    exact h1
  constructor
  · intro n
    have h1 : {ω | roundsHeld R ω = n + 1} = R n ∩ noneBefore R n := by
      ext ω; exact roundsHeld_eq_iff R n ω
    have h2 : MeasurableSet[F n] (noneBefore R n) := BlindRace.running_known F R hR n
    rw [h1, ← hN n]
    refine le_antisymm (step_le (F.le n) _ _ (hRm n) h2 p hp0.le ?_) (step_ge (F.le n) _ _ (hRm n) h2 p hp1 ?_)
    · filter_upwards [h n] with ω h3 h4; exact (h3 h4).le
    · filter_upwards [h n] with ω h3 h4; exact (h3 h4).ge
  · have h1 : ∀ t, ∫⁻ ω, (noneBefore R t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ = ENNReal.ofReal (1 - p) ^ t := by
      intro t
      rw [lintegral_indicator (noneBefore_meas R hRm t), setLIntegral_const, one_mul,
        ← ENNReal.ofReal_pow (by linarith), ← hN t, ofReal_measureReal]
    simp only [roundsHeld]
    rw [lintegral_tsum fun t => (measurable_const.indicator (noneBefore_meas R hRm t)).aemeasurable, tsum_congr h1,
      ENNReal.tsum_geometric, one_div, ENNReal.ofReal_inv_of_pos hp0]
    congr 1
    rw [ENNReal.ofReal_sub _ hp0.le, ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 hp1)

/-- (definition) A bad party that holds a role until it is removed. In round `t`, given the past and no removal so far,
it is removed for other causes, `O t`, with chance `κo`; a finding on its declines, `X t`, which removes it otherwise,
comes with chance `κx`; and an excuse sets that finding aside, `Z t`, with chance `πx`, independently of the rest:
finding and excuse come together with chance `πx κx`. -/
structure Excused (μ : Measure Ω) (F : Filtration ℕ mΩ) (O X Z : ℕ → Set Ω) (κo κx πx : ℝ) : Prop where
  /-- removals for other causes are known after their round -/
  other_known : ∀ t, MeasurableSet[F (t + 1)] (O t)
  /-- so are findings on declines -/
  finding_known : ∀ t, MeasurableSet[F (t + 1)] (X t)
  /-- and excuses -/
  excuse_known : ∀ t, MeasurableSet[F (t + 1)] (Z t)
  /-- a removal has one cause -/
  one_cause : ∀ t, Disjoint (O t) (X t)
  /-- removed for other causes with chance `κo` -/
  other : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ O s ∪ X s \ Z s) → (μ⟦O t|F t⟧) ω = κo
  /-- found against on its declines with chance `κx` -/
  finding : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ O s ∪ X s \ Z s) → (μ⟦X t|F t⟧) ω = κx
  /-- each such finding is set aside with chance `πx`, independently of the rest -/
  excuse : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ O s ∪ X s \ Z s) → (μ⟦X t ∩ Z t|F t⟧) ω = πx * κx

/-- (helper) With excuses a party is removed with chance `κo + (1 − πx) κx` a round. -/
theorem Excused.removed [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {O X Z : ℕ → Set Ω} {κo κx πx : ℝ}
    (h : Excused μ F O X Z κo κx πx) (t : ℕ) :
    ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ O s ∪ X s \ Z s) → (μ⟦O t ∪ X t \ Z t|F t⟧) ω = κo + (1 - πx) * κx := by
  have hOm : MeasurableSet (O t) := F.le _ _ (h.other_known t)
  have hXm : MeasurableSet (X t) := F.le _ _ (h.finding_known t)
  have hZm : MeasurableSet (Z t) := F.le _ _ (h.excuse_known t)
  have hint : ∀ A : Set Ω, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℝ)) μ := fun A hA =>
    (integrable_const (1 : ℝ)).indicator hA
  have h1 : (O t ∪ X t \ Z t).indicator (fun _ => (1 : ℝ)) + (X t ∩ Z t).indicator (fun _ => (1 : ℝ)) =
      (O t).indicator (fun _ => (1 : ℝ)) + (X t).indicator fun _ => (1 : ℝ) := by
    have hd : Disjoint (O t) (X t \ Z t) := (h.one_cause t).mono_right Set.sdiff_subset
    have h2 : (X t).indicator (fun _ => (1 : ℝ)) =
        (X t \ Z t).indicator (fun _ => (1 : ℝ)) + (X t ∩ Z t).indicator fun _ => (1 : ℝ) := by
      rw [← indicator_add Set.disjoint_sdiff_inter, Set.sdiff_union_inter]
    rw [indicator_add hd, h2, add_assoc]
  have h2 := condExp_add (μ := μ) (m := F t) (hint _ (hOm.union (hXm.diff hZm))) (hint _ (hXm.inter hZm))
  have h3 := condExp_add (μ := μ) (m := F t) (hint _ hOm) (hint _ hXm)
  rw [h1] at h2
  filter_upwards [h2, h3, h.other t, h.finding t, h.excuse t] with ω h4 h5 h6 h7 h8 h9
  rw [h4, Pi.add_apply, Pi.add_apply, h6 h9, h7 h9, h8 h9] at h5
  linarith

/-- **Proposition 13.17, an excused decline, from events.** A bad party without excuses (`πx = 0`, on a space of its
own) and one with them, both removed for other causes with chance `κo` and found against on their declines with chance
`κx > 0` a round. The number of rounds each holds a role is geometric (`rounds_held_geometric`), so its expected value
is `1/(κo + κx)` without excuses and `1/(κo + (1 − πx) κx)` with them; it rises by the factor
`(κo + κx)/(κo + (1 − πx) κx)`; and for `hx ≥ 0` that factor is at most `1 + hx` exactly when
`πx ≤ hx (κo + κx)/((1 + hx) κx)`. -/
theorem excused_decline [IsProbabilityMeasure μ] {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {F : Filtration ℕ mΩ} {F' : Filtration ℕ mΩ'} {O X Z : ℕ → Set Ω} {O' X' Z' : ℕ → Set Ω'}
    (κo κx πx hx : ℝ) (h : Excused μ F O X Z κo κx 0) (h' : Excused μ' F' O' X' Z' κo κx πx) (hκx : 0 < κx)
    (hπ0 : 0 ≤ πx) (hpos : 0 < κo + (1 - πx) * κx) (hle : κo + κx ≤ 1) (hhx : 0 ≤ hx) :
    (∀ n : ℕ, μ.real {ω | roundsHeld (fun t => O t ∪ X t \ Z t) ω = n + 1} =
        (κo + κx) * (1 - (κo + κx)) ^ n) ∧
      (∀ n : ℕ, μ'.real {ω | roundsHeld (fun t => O' t ∪ X' t \ Z' t) ω = n + 1} =
        (κo + (1 - πx) * κx) * (1 - (κo + (1 - πx) * κx)) ^ n) ∧
      ∫⁻ ω, roundsHeld (fun t => O t ∪ X t \ Z t) ω ∂μ = ENNReal.ofReal (1 / (κo + κx)) ∧
      ∫⁻ ω, roundsHeld (fun t => O' t ∪ X' t \ Z' t) ω ∂μ' = ENNReal.ofReal (1 / (κo + (1 - πx) * κx)) ∧
      (1 / (κo + (1 - πx) * κx)) / (1 / (κo + κx)) = (κo + κx) / (κo + (1 - πx) * κx) ∧
      ((κo + κx) / (κo + (1 - πx) * κx) ≤ 1 + hx ↔ πx ≤ hx * (κo + κx) / ((1 + hx) * κx)) := by
  have hle' : κo + (1 - πx) * κx ≤ 1 := by nlinarith
  have hm : ∀ t, MeasurableSet[F (t + 1)] (O t ∪ X t \ Z t) := fun t =>
    (h.other_known t).union ((h.finding_known t).diff (h.excuse_known t))
  have hm' : ∀ t, MeasurableSet[F' (t + 1)] (O' t ∪ X' t \ Z' t) := fun t =>
    (h'.other_known t).union ((h'.finding_known t).diff (h'.excuse_known t))
  have h1 := rounds_held_geometric F (fun t => O t ∪ X t \ Z t) hm (κo + κx) (by nlinarith) hle fun t => by
    filter_upwards [h.removed t] with ω h2 h3
    rw [h2 h3]; ring
  have h2 := rounds_held_geometric F' (fun t => O' t ∪ X' t \ Z' t) hm' _ hpos hle' h'.removed
  obtain ⟨-, -, h3, -, h4⟩ := Panels3.excuse_factor_iff κo κx πx hx hκx hπ0 hpos hle hle' hhx
  exact ⟨h1.1, h2.1, h1.2, h2.2, h3, h4⟩

end Races

/-! ### 8. Calls that run unadmitted, with a lag (Proposition 12.21(3)) -/

section Lag

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) An event whose chance given the past is at most `γ` times a size, on an event of the past, happens there
with chance at most `γ` times the expected size there. -/
theorem harm_of_size {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (γ : ℝ≥0∞) (hγ : γ ≠ ⊤) (size : Ω → ℝ≥0∞)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → ENNReal.ofReal ((μ⟦E|m⟧) ω) ≤ γ * size ω) :
    μ (J ∩ E) ≤ γ * ∫⁻ ω, J.indicator size ω ∂μ := by
  have h1 : μ (J ∩ E) = ∫⁻ ω in J, (μ⁻[E.indicator 1|m]) ω ∂μ := by
    rw [setLIntegral_condLExp hm _ _ hJ, lintegral_indicator_one hE, Measure.restrict_apply hE, Set.inter_comm]
  rw [h1, lintegral_indicator (hm _ hJ), ← lintegral_const_mul' _ _ hγ]
  refine setLIntegral_mono_ae' (hm _ hJ) ?_
  filter_upwards [LedgerSpace.cond_ennreal (μ := μ) (m := m) E hE, h] with ω h2 h3 h4
  rw [h2]
  exact h3 h4

/-- **Proposition 12.21(3), a severe harm through what runs unadmitted, ever, with the lag.** Number the calls (or, for
an excess, the rounds). Before call `n` the operator knows the past `F n`, on which it depends whether the gateway still
runs (`up n`) and whether the call is unadmitted (`unvoted n`), of exposure `size n ≤ c`. Given every past in which one
runs and nothing was found before, it is found with chance at least `r > 0`; and at most `ℓ` more runs unadmitted
between the first finding and the gateway's end. If, given the past, an unadmitted call that runs does severe harm with
chance at most `γ` times its exposure, then the expected unadmitted exposure over all time is at most `c / r + ℓ`, and a
severe harm ever comes through it with chance at most `γ (c / r + ℓ)`. With `ℓ = 0` this is the bound for a gateway that
a finding ends at once, and with `c = (g − 1) E` that for a round's excess. -/
theorem life_harm_lag [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (up unvoted found harm : ℕ → Set Ω)
    (size : ℕ → Ω → ℝ≥0∞) (hup : ∀ n, MeasurableSet[F n] (up n)) (hun : ∀ n, MeasurableSet[F n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[F (n + 1)] (found n)) (hha : ∀ n, MeasurableSet (harm n))
    (hsm : ∀ n, Measurable (size n)) {r : ℝ} (hr : 0 < r) {c ℓ γ : ℝ≥0∞} (hγ : γ ≠ ⊤) (hsize : ∀ n ω, size n ω ≤ c)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n ∩ Substitution.clear up unvoted found n → r ≤ (μ⟦found n|F n⟧) ω)
    (hlag : ∀ ω, ∑' n, (up n ∩ unvoted n ∩ (Substitution.clear up unvoted found n)ᶜ).indicator (size n) ω ≤ ℓ)
    (hharm : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n → ENNReal.ofReal ((μ⟦harm n|F n⟧) ω) ≤ γ * size n ω) :
    ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ ≤ c / ENNReal.ofReal r + ℓ ∧
      μ (⋃ n, up n ∩ unvoted n ∩ harm n) ≤ γ * (c / ENNReal.ofReal r + ℓ) := by
  have h1 := Substitution.life_exposure_lag (μ := μ) F up unvoted found size hup hun hfo hr hsize hcheck hlag
  refine ⟨h1, ?_⟩
  have hm : ∀ n, MeasurableSet (up n ∩ unvoted n) := fun n => F.le _ _ ((hup n).inter (hun n))
  calc μ (⋃ n, up n ∩ unvoted n ∩ harm n) ≤ ∑' n, μ (up n ∩ unvoted n ∩ harm n) := measure_iUnion_le _
    _ ≤ ∑' n, γ * ∫⁻ ω, (up n ∩ unvoted n).indicator (size n) ω ∂μ :=
        _root_.tsum_le_tsum fun n => harm_of_size (F.le n) _ _ (hha n) ((hup n).inter (hun n)) γ hγ (size n) (hharm n)
    _ = γ * ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun n => ((hsm n).indicator (hm n)).aemeasurable]
    _ ≤ γ * (c / ENNReal.ofReal r + ℓ) := by gcongr

end Lag

end Veil.JointDraws
