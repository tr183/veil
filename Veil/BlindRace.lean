/-
veil: release 56, the race of the blind round: one charge for the harm of every blind round (Proposition 8.13). PROOFS,
23 December 2026.
The statements are those of statements/BlindRace_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.BlindRace: work that stops at the first test found blind

Before each round's work takes effect, the round's checks are tested; the work stops for good at the first test that
finds them blind. A blind spot likely to do harm soon is then likely to end the work first. If in every round, given the
past, the chance of a harm through a blind draw with no find is at most `r` times the chance of a find, the chance of
such a harm, ever, is at most `r`, whatever the chance of a blind draw is and however an adversary moves it.

Letters: `F t` is what has been observed before round `t` (rounds are counted from 0); `D t` is the event that a test
of round `t` finds the checks blind, known before round `t + 1`; `H t` is the event that the work of round `t`, if it
runs, does severe harm through a blind draw; `x` is the chance that a draw is blind, `κ` the least chance, over the
kinds of blind spot, that a blind test draw is found, `g` the chance of harm through a draw that is blind, and `B` the
number of test draws, each with plants of its own. `stopsBefore D t` counts the finds before round `t`, so
`stopsBefore D t ω < M` says that one of `M` starts is still at work.

1. `harm_le_stop`: `x (1 − x) ^ B ≤ (1 / B) (1 − (1 − x) ^ B)`.
2. The race for any conditional bounds: `race`; over `M` starts `race_starts` and `race_starts_mean`; where harm would
   be known, `race_sharp` (`r / (1 + r)`) and `race_starts_sharp` (`1 − (1 + r) ^ (−M)`).
3. One round, in the three cases of Proposition 8.13(d): `round_independent`, `round_sealed_lot`,
   `round_any_dependence`. Each gives the premise of the theorems of part 2, so the case may change from round to round.
   `round_kinds` and `lot_kinds`: with several kinds of blind spot, `κ` is the least over the kinds.
4. Proposition 8.13: `blind_race_independent`, `blind_race_sealed_lot`, `blind_race_any_dependence`; with `B` draws a
   round and one `g`, `blind_race` (`g / B`) and `blind_race_sharp` (`g / (B + g)`); `shared_state_race` and
   `lasting_state_race` for what is drawn once a round; `own_hazard_race` for a party's own hazard.
5. Restarts and the ledger: `blind_race_restarts` (`(M + 1) g / B`), `race_slices` (a charge for each start),
   `doubled_draws` (any number of starts at `2 g / B` in all), `charges_add`, `race_in_ledger` (Corollary 5.2 with these
   charges), `race_and_ledger`, `blind_race_gap`.
6. Tests graded late: `late_grading`, `late_grading_known`, `blind_race_late` (`g / (κ B) + l g`),
   `late_grading_sharp`, `late_grading_restarts`.
7. Where the premises come from: cases (i) and (ii) from the draws themselves, on any probability space
   (`round_independent_drawn`, `round_sealed_lot_drawn`), with `harm_after_draws` and `draws_one_by_one`;
   `sealed_choice` for a lot with several live draws.
8. Independent rounds of one law: `rounds_value`, the chance of harm exactly; `rounds_worked`, how long a start lasts;
   and `least_bound`: no bound below `g / (κ B + g)`, which is `r / (1 + r)`, holds at every `x`.
9. The worked figures: `worked_ten_draws` and the theorems beside it.

The chance `x` need not be known or fixed: the theorems hold for any function `x` that meets the two bounds of a round,
one that an adversary chooses from the past included. Every premise on a round is asked given all that `F t` holds, the
finds of earlier rounds and what they showed included. So plants that an earlier find has given away, or that all tests
of a round share, must be counted at the lower chance they then have of finding anything
(`Veil.BlindRaceControls.reused_plants`, `shared_batch_breaks_bound`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.BlindRace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The inequality of one round -/

/-- (helper) The inequality of `harm_le_stop` with `B` on the left; it holds for `B = 0` too. -/
theorem mul_none_blind_le (B : ℕ) (x : ℝ) (hx1 : x ≤ 1) : B * (x * (1 - x) ^ B) ≤ 1 - (1 - x) ^ B := by
  have h1 := mul_neg_geom_sum (1 - x) B
  rw [sub_sub_cancel] at h1
  have h2 : (B : ℝ) * (x * (1 - x) ^ B) = ∑ _k ∈ range B, x * (1 - x) ^ B := by simp
  rw [← h1, mul_sum, h2]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ B := (mem_range.1 hk).le
  rcases le_total 0 x with h | h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) hk') h
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ (by linarith) hk') h

/-- **The inequality.** For `B ≥ 1` and every `x ≤ 1`, `x (1 − x) ^ B ≤ (1 / B) (1 − (1 − x) ^ B)`: the chance that `B`
draws are clear and the next is blind is at most `1 / B` times the chance that one of the `B` is blind. -/
theorem harm_le_stop (B : ℕ) (hB : 1 ≤ B) (x : ℝ) (hx1 : x ≤ 1) :
    x * (1 - x) ^ B ≤ 1 / B * (1 - (1 - x) ^ B) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hB0, mul_comm]
  exact mul_none_blind_le B x hx1

/-- (helper) The chance of a find rises more slowly than `x`: `x / c` is at most the ratio of the two chances of a
find. -/
theorem chance_le_stop (B : ℕ) (x c : ℝ) (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc1 : c ≤ 1) :
    x * (1 - (1 - c) ^ B) ≤ c * (1 - (1 - x) ^ B) := by
  have h1 := mul_neg_geom_sum (1 - x) B
  have h2 := mul_neg_geom_sum (1 - c) B
  rw [sub_sub_cancel] at h1 h2
  rw [← h1, ← h2, ← mul_assoc, ← mul_assoc, mul_comm c x]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (mul_nonneg hx0 (hx0.trans hxc))
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

/-- (helper) The rate of a round whose tests are graded after it, at the largest chance `c`, is at most
`1 / B + (1 − 1 / B) c`. -/
theorem late_rate_le (B : ℕ) (hB : 1 ≤ B) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c / (1 - (1 - c) ^ B) ≤ 1 / B + (1 - 1 / B) * c := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 := mul_neg_geom_sum (1 - c) B
  rw [sub_sub_cancel] at h1
  set y := 1 - c with hy
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hS1 : 1 ≤ ∑ k ∈ range B, y ^ k := by
    calc (1 : ℝ) = ∑ k ∈ range 1, y ^ k := by simp
      _ ≤ ∑ k ∈ range B, y ^ k :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hB) fun _ _ _ => pow_nonneg hy0 _
  have hd : 0 < 1 - y ^ B := by rw [← h1]; exact mul_pos hc0 (by linarith)
  -- `B ≤ ∑_{k<B} y^k · (B − (B − 1) y)`
  have key : (B : ℝ) ≤ (∑ k ∈ range B, y ^ k) * (B - (B - 1) * y) := by
    have h3 : (∑ k ∈ range B, y ^ k) * y = ∑ k ∈ range B, y ^ k + y ^ B - 1 := by
      have := mul_neg_geom_sum y B
      linarith
    have h4 : 1 + ((B : ℝ) - 1) * y ^ B ≤ ∑ k ∈ range B, y ^ k := by
      obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
      rw [sum_range_succ', pow_zero, add_comm]
      have : ((n + 1 : ℕ) - 1 : ℝ) * y ^ (n + 1) = ∑ _k ∈ range n, y ^ (n + 1) := by simp
      rw [this]
      exact add_le_add (sum_le_sum fun k hk =>
        pow_le_pow_of_le_one hy0 hy1 (by have := mem_range.1 hk; omega)) le_rfl
    have h5 : (∑ k ∈ range B, y ^ k) * (B - (B - 1) * y) =
        B + (∑ k ∈ range B, y ^ k - (1 + (B - 1) * y ^ B)) := by
      have : (∑ k ∈ range B, y ^ k) * (B - (B - 1) * y) =
          B * (∑ k ∈ range B, y ^ k) - (B - 1) * ((∑ k ∈ range B, y ^ k) * y) := by ring
      rw [this, h3]; ring
    rw [h5]; linarith
  rw [div_le_iff₀ hd, ← h1]
  have h6 : 1 / (B : ℝ) + (1 - 1 / B) * c = (B - (B - 1) * y) / B := by rw [hy]; field_simp; ring
  rw [h6]
  have h7 : 1 ≤ (B - (B - 1) * y) / B * ∑ k ∈ range B, y ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB0, one_mul, mul_comm]; exact key
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * ((B - (B - 1) * y) / B * ∑ k ∈ range B, y ^ k) := mul_le_mul_of_nonneg_left h7 hc0.le
    _ = _ := by ring

/-! ### 2. The race, for any conditional bounds -/

/-- (definition) The number of rounds before round `t` whose tests found the checks blind. -/
noncomputable def stopsBefore (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℕ := ∑ s ∈ range t, (D s).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) One more round. -/
theorem stopsBefore_succ (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) :
    stopsBefore D (t + 1) ω = stopsBefore D t ω + (D t).indicator (fun _ => 1) ω := by
  exact sum_range_succ _ _

omit mΩ in
/-- (helper) The count of finds does not fall. -/
theorem stopsBefore_mono (D : ℕ → Set Ω) (ω : Ω) : Monotone fun t => stopsBefore D t ω := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [stopsBefore_succ]; exact Nat.le_add_right _ _

omit mΩ in
/-- (helper) No find so far. -/
theorem stopsBefore_eq_zero (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) : stopsBefore D t ω = 0 ↔ ∀ s < t, ω ∉ D s := by
  simp [stopsBefore, Finset.sum_eq_zero_iff]

/-- (helper) The count of finds before round `t` is known before round `t`. -/
theorem measurable_stopsBefore (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (t : ℕ) : Measurable[F t] (stopsBefore D t) := by
  refine Finset.measurable_sum _ fun s hs => ?_
  exact measurable_const.indicator (F.mono (mem_range.1 hs) _ (hD s))

/-- (helper) A bound that holds almost surely on a set bounds the integrals over the set. -/
theorem setIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (J : Set Ω) (hJ : MeasurableSet J) (r : ℝ)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ ω ∂μ, ω ∈ J → f ω ≤ r * g ω) :
    ∫ ω in J, f ω ∂μ ≤ r * ∫ ω in J, g ω ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_ae hf.restrict (hg.restrict.const_mul r) ((ae_restrict_iff' hJ).2 h)

/-- (helper) If on an event `J` of the past the conditional chance of `E` is at most `r` times that of `D`, then
`E ∩ J` has chance at most `r` times that of `D ∩ J`. -/
theorem inter_le_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E D J : Set Ω)
    (hE : MeasurableSet E) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω) : μ (E ∩ J) ≤ ENNReal.ofReal r * μ (D ∩ J) := by
  have hint : ∀ A : Set Ω, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℝ)) μ := fun A hA =>
    (integrable_const _).indicator hA
  have hval : ∀ A : Set Ω, MeasurableSet A → ∫ ω in J, (μ⟦A|m⟧) ω ∂μ = μ.real (A ∩ J) := by
    intro A hA
    rw [setIntegral_condExp hm (hint A hA) hJ, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hA]
  have hJ' : MeasurableSet[mΩ] J := hm _ hJ
  have h1 : μ.real (E ∩ J) ≤ r * μ.real (D ∩ J) := by
    rw [← hval E hE, ← hval D hD]
    exact setIntegral_le J hJ' r _ _ integrable_condExp integrable_condExp h
  rw [← ofReal_measureReal (μ := μ) (s := E ∩ J), ← ofReal_measureReal (μ := μ) (s := D ∩ J), ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal h1

/-- (helper) Events that agree on a part of the past have the same chance there. -/
theorem cond_local {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (A C J : Set Ω)
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hJ : MeasurableSet[m] J) (h : A ∩ J = C ∩ J) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦A|m⟧) ω = (μ⟦C|m⟧) ω := by
  have key : ∀ E : Set Ω, MeasurableSet E → ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω = (μ⟦E ∩ J|m⟧) ω := by
    intro E hE
    have h1 := condExp_indicator (μ := μ) ((integrable_const (1 : ℝ)).indicator hE) hJ
    rw [Set.indicator_indicator, Set.inter_comm J E] at h1
    filter_upwards [h1] with ω h2 hω
    rw [h2, Set.indicator_of_mem hω]
  filter_upwards [key A hA, key C hC] with ω h1 h2 hω
  rw [h1 hω, h2 hω, h]

omit mΩ in
/-- (helper) Events that exclude each other in order exclude each other. -/
theorem disjoint_rounds (A : ℕ → Set Ω) (h : ∀ s t : ℕ, s < t → Disjoint (A s) (A t)) :
    Pairwise (Function.onFun Disjoint A) := by
  intro s t hst
  rcases lt_or_gt_of_ne hst with h1 | h1
  · exact h s t h1
  · exact (h t s h1).symm

/-- (helper) A start ends at most once. -/
theorem start_ends_once [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (j : ℕ) : ∑' t, μ (D t ∩ {ω | stopsBefore D t ω = j}) ≤ 1 := by
  have hJ : ∀ t, MeasurableSet {ω | stopsBefore D t ω = j} := fun t =>
    F.le _ _ (measurable_stopsBefore F D hD t (measurableSet_singleton j))
  have hdisj : ∀ s t : ℕ, s < t →
      Disjoint (D s ∩ {ω | stopsBefore D s ω = j}) (D t ∩ {ω | stopsBefore D t ω = j}) := by
    intro s t hst
    rw [Set.disjoint_left]
    rintro ω ⟨hs, hs'⟩ ⟨_, ht'⟩
    have h1 := stopsBefore_mono D ω (Nat.succ_le_of_lt hst)
    simp only [Set.mem_ofPred_eq] at hs' ht'
    simp only [Nat.succ_eq_add_one, stopsBefore_succ, Set.indicator_of_mem hs, hs', ht'] at h1
    omega
  rw [← measure_iUnion (disjoint_rounds _ hdisj) fun t => (F.le _ _ (hD t)).inter (hJ t)]
  exact prob_le_one

/-- (helper) `M` starts end at most `M` times, in expectation too. -/
theorem stops_le_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (M : ℕ) : ∑' t, μ (D t ∩ {ω | stopsBefore D t ω < M}) ≤ M := by
  have h1 : ∀ t, μ (D t ∩ {ω | stopsBefore D t ω < M}) ≤ ∑ j ∈ range M, μ (D t ∩ {ω | stopsBefore D t ω = j}) := by
    intro t
    refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le (range M) _)
    simp only [Set.mem_iUnion]
    exact ⟨stopsBefore D t ω, mem_range.2 hω.2, hω.1, rfl⟩
  calc ∑' t, μ (D t ∩ {ω | stopsBefore D t ω < M})
      ≤ ∑' t, ∑ j ∈ range M, μ (D t ∩ {ω | stopsBefore D t ω = j}) := tsum_le_tsum h1
    _ = ∑ j ∈ range M, ∑' t, μ (D t ∩ {ω | stopsBefore D t ω = j}) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ _j ∈ range M, 1 := sum_le_sum fun j _ => start_ends_once F D hD j
    _ = M := by simp

/-- **The race, in expected numbers.** Suppose that in every round in which one of `M` starts is at work, given the
past, the chance of a harm with no find is at most `r` times the chance of a find. Then the expected number of rounds
with such a harm, over all time, is at most `M r`, also when the work goes on after a harm that nobody has noticed. -/
theorem race_starts_mean [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    ∑' t, μ {ω | ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  have hJ : ∀ t, MeasurableSet[F t] {ω | stopsBefore D t ω < M} := fun t =>
    measurable_stopsBefore F D hD t measurableSet_Iio
  have h1 : ∀ t, μ {ω | ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤
      ENNReal.ofReal r * μ (D t ∩ {ω | stopsBefore D t ω < M}) := by
    intro t
    have h2 : {ω | ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ⊆ (H t ∩ (D t)ᶜ) ∩ {ω | stopsBefore D t ω < M} := by
      rintro ω ⟨h3, h4, h5⟩; exact ⟨⟨h3, h4⟩, h5⟩
    exact (measure_mono h2).trans (inter_le_of_cond (F.le t) _ _ _ ((hH t).inter (F.le _ _ (hD t)).compl)
      (F.le _ _ (hD t)) (hJ t) r hr (h t))
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, mul_comm (M : ℝ) r, ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast]
  exact mul_le_mul_right (stops_le_starts F D hD M) _

/-- **The race over `M` starts (Proposition 8.13, "Starting again").** Work starts again after a find, in the same or
another configuration, until `M` starts are used. If in every round at work, given the past, the chance of a harm with
no find is at most `r` times the chance of a find, the chance that a harm ever comes is at most `M r`. The premise is
asked given everything before the round, the finds that ended earlier starts included: plants that a find has shown to
the adversary find less, and the premise then fails (`Veil.BlindRaceControls.reused_plants`). -/
theorem race_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  rw [Set.ofPred_exists]
  exact (measure_iUnion_le _).trans (race_starts_mean F D H hD hH r hr M h)

omit mΩ in
/-- (helper) A harm before the first find is a harm in the first of the starts. -/
theorem first_start (D H : ℕ → Set Ω) : {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} =
    {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < 1} := by
  ext ω
  constructor
  · rintro ⟨t, ht, hs⟩
    exact ⟨t, ht, hs t le_rfl, Nat.lt_one_iff.2 ((stopsBefore_eq_zero D t ω).2 fun s h => hs s h.le)⟩
  · rintro ⟨t, ht, hDt, h0⟩
    refine ⟨t, ht, fun s hs => ?_⟩
    rcases hs.lt_or_eq with h1 | rfl
    · exact (stopsBefore_eq_zero D t ω).1 (Nat.lt_one_iff.1 h0) s h1
    · exact hDt

/-- **The race.** Work stops for good at the first find. If in every round that the work reaches, given the past, the
chance of a harm with no find is at most `r` times the chance of a find, then the chance that a harm ever comes before
a find is at most `r`. -/
theorem race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal r := by
  have h1 := race_starts F D H hD hH r hr 1 (by simpa only [Nat.lt_one_iff, stopsBefore_eq_zero] using h)
  rwa [Nat.cast_one, one_mul, ← first_start] at h1

/-- (helper) A weight known from the past may be taken against the event or against its conditional chance. -/
theorem integral_mul_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Z ω * (μ⟦A|m⟧) ω ∂μ := by
  have h1 := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hm hZ ((integrable_const (1 : ℝ)).indicator hA) C
    (Eventually.of_forall hC)
  rw [← integral_condExp hm]
  exact integral_congr_ae h1

/-- (helper) One round of the race under a weight known from the past. -/
theorem weighted_round {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (E D : Set Ω)
    (hE : MeasurableSet E) (hD : MeasurableSet D) (r : ℝ)
    (h : ∀ᵐ ω ∂μ, Z ω ≠ 0 → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω) :
    ∫ ω, Z ω * E.indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ r * ∫ ω, Z ω * D.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
  have hint : ∀ A : Set Ω, Integrable (fun ω => Z ω * (μ⟦A|m⟧) ω) μ := fun A => by
    have h1 : Integrable (μ⟦A|m⟧) μ := integrable_condExp
    exact h1.bdd_mul (hZ.mono hm).aestronglyMeasurable (Eventually.of_forall hC)
  rw [integral_mul_cond hm Z hZ C hC E hE, integral_mul_cond hm Z hZ C hC D hD, ← integral_const_mul]
  refine integral_mono_ae (hint E) ((hint D).const_mul r) ?_
  filter_upwards [h] with ω h1
  by_cases h2 : Z ω = 0
  · simp [h2]
  · calc Z ω * (μ⟦E|m⟧) ω ≤ Z ω * (r * (μ⟦D|m⟧) ω) := mul_le_mul_of_nonneg_left (h1 h2) (hZ0 ω)
      _ = r * (Z ω * (μ⟦D|m⟧) ω) := by ring

/-- **The race over `M` starts, where a harm would be known.** If the premise of `race_starts` holds given also that no
harm has come yet, the chance that a harm ever comes is at most `1 − (1 / (1 + r)) ^ M`. -/
theorem race_starts_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (∀ s < t, ω ∈ H s → ω ∈ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (1 - (1 / (1 + r)) ^ M) := by
  set w : ℝ := 1 / (1 + r) with hw
  have h1r : 0 < 1 + r := by linarith
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := (div_le_one h1r).2 (by linarith)
  have hwr : w * (1 + r) = 1 := by rw [hw]; field_simp
  have hKm : ∀ t, Measurable[F t] (stopsBefore D t) := measurable_stopsBefore F D hD
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have hHm : ∀ t, MeasurableSet (H t) := fun t => F.le _ _ (hH t)
  -- the paths on which no harm has come before round `t` while a start was left
  set N : ℕ → Set Ω := fun t => {ω | ∀ s < t, ω ∈ H s → ω ∉ D s → M ≤ stopsBefore D s ω} with hN
  have hNm : ∀ t, MeasurableSet[F t] (N t) := by
    intro t
    have h2 : N t = ⋂ s ∈ Set.Iio t, ((H s)ᶜ ∪ D s) ∪ {ω | M ≤ stopsBefore D s ω} := by
      ext ω
      simp only [hN, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Iio, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h3 s hs; have := h3 s hs; tauto
      · intro h3 s hs; have := h3 s hs; tauto
    rw [h2]
    refine MeasurableSet.biInter (Set.to_countable _) fun s hs => ?_
    have hs' : s + 1 ≤ t := hs
    exact ((F.mono hs' _ (hH s)).compl.union (F.mono hs' _ (hD s))).union
      (F.mono (Nat.le_of_succ_le hs') _ (hKm s measurableSet_Ici))
  set Y : ℕ → Ω → ℝ := fun t => (N t).indicator fun ω => w ^ (M - stopsBefore D t ω) with hY
  set Z : ℕ → Ω → ℝ := fun t => (N t ∩ {ω | stopsBefore D t ω < M}).indicator fun ω => w ^ (M - stopsBefore D t ω)
    with hZ
  have hpow : ∀ t ω, 0 ≤ w ^ (M - stopsBefore D t ω) ∧ w ^ (M - stopsBefore D t ω) ≤ 1 := fun t ω =>
    ⟨by positivity, pow_le_one₀ hw0.le hw1⟩
  have hpm : ∀ t, Measurable[F t] fun ω => w ^ (M - stopsBefore D t ω) := fun t =>
    (measurable_from_top (f := fun k : ℕ => w ^ (M - k))).comp (hKm t)
  have hZm : ∀ t, StronglyMeasurable[F t] (Z t) := fun t =>
    ((hpm t).indicator ((hNm t).inter (hKm t measurableSet_Iio))).stronglyMeasurable
  have hZ0 : ∀ t ω, 0 ≤ Z t ω := fun t ω => Set.indicator_nonneg (fun ω _ => (hpow t ω).1) ω
  have hZ1 : ∀ t ω, |Z t ω| ≤ 1 := fun t ω => by
    rw [abs_of_nonneg (hZ0 t ω)]
    exact Set.indicator_le' (fun ω _ => (hpow t ω).2) (fun _ _ => zero_le_one) ω
  have hY0 : ∀ t ω, 0 ≤ Y t ω := fun t ω => Set.indicator_nonneg (fun ω _ => (hpow t ω).1) ω
  have hY1 : ∀ t ω, Y t ω ≤ (N t).indicator (fun _ => (1 : ℝ)) ω := fun t ω =>
    Set.indicator_le_indicator (hpow t ω).2
  have hYint : ∀ t, Integrable (Y t) μ := fun t => by
    refine Integrable.of_bound (C := 1) (((hpm t).indicator (hNm t)).mono (F.le t) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 t ω)]
    exact (hY1 t ω).trans (Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) ω)
  -- one round
  have hstep : ∀ t ω, Y (t + 1) ω - Y t ω = r * (Z t ω * (D t).indicator (fun _ => (1 : ℝ)) ω) -
      Z t ω * (H t ∩ (D t)ᶜ).indicator (fun _ => (1 : ℝ)) ω := by
    intro t ω
    have hNs : ω ∈ N (t + 1) ↔ ω ∈ N t ∧ (ω ∈ H t → ω ∉ D t → M ≤ stopsBefore D t ω) := by
      simp only [hN, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · exact fun h2 => ⟨fun s hs => h2 s (Or.inl hs), h2 t (Or.inr rfl)⟩
      · rintro ⟨h2, h3⟩ s (hs | rfl)
        · exact h2 s hs
        · exact h3
    by_cases hNt : ω ∈ N t
    · by_cases hK : stopsBefore D t ω < M
      · have hZt : Z t ω = w ^ (M - stopsBefore D t ω) := by
          simp only [hZ]; exact Set.indicator_of_mem (Set.mem_inter hNt hK) _
        have hYt : Y t ω = w ^ (M - stopsBefore D t ω) := Set.indicator_of_mem hNt _
        by_cases hDt : ω ∈ D t
        · have hN' : ω ∈ N (t + 1) := hNs.2 ⟨hNt, fun _ h2 => absurd hDt h2⟩
          have hYs : Y (t + 1) ω = w ^ (M - (stopsBefore D t ω + 1)) := by
            have : stopsBefore D (t + 1) ω = stopsBefore D t ω + 1 := by simp [stopsBefore_succ, hDt]
            simp only [hY]; rw [Set.indicator_of_mem hN', this]
          have hp : w ^ (M - stopsBefore D t ω) = w ^ (M - (stopsBefore D t ω + 1)) * w := by
            rw [← pow_succ]; congr 1; omega
          rw [hYs, hYt, hZt, Set.indicator_of_mem hDt,
            Set.indicator_of_notMem (fun h2 : ω ∈ H t ∩ (D t)ᶜ => h2.2 hDt), hp]
          linear_combination (-(w ^ (M - (stopsBefore D t ω + 1)))) * hwr
        · have hKs : stopsBefore D (t + 1) ω = stopsBefore D t ω := by simp [stopsBefore_succ, hDt]
          by_cases hHt : ω ∈ H t
          · have hN' : ω ∉ N (t + 1) := fun h2 => absurd ((hNs.1 h2).2 hHt hDt) (by omega)
            have hYs : Y (t + 1) ω = 0 := Set.indicator_of_notMem hN' _
            rw [hYs, hYt, hZt, Set.indicator_of_notMem hDt,
              Set.indicator_of_mem (show ω ∈ H t ∩ (D t)ᶜ from ⟨hHt, hDt⟩)]
            ring
          · have hN' : ω ∈ N (t + 1) := hNs.2 ⟨hNt, fun h2 => absurd h2 hHt⟩
            have hYs : Y (t + 1) ω = w ^ (M - stopsBefore D t ω) := by
              simp only [hY]; rw [Set.indicator_of_mem hN', hKs]
            rw [hYs, hYt, Set.indicator_of_notMem hDt,
              Set.indicator_of_notMem (fun h2 => hHt ((Set.mem_inter_iff _ _ _).1 h2).1)]
            ring
      · have hZt : Z t ω = 0 := by
          simp only [hZ]; exact Set.indicator_of_notMem (fun h2 => hK ((Set.mem_inter_iff _ _ _).1 h2).2) _
        have hN' : ω ∈ N (t + 1) := hNs.2 ⟨hNt, fun _ _ => by omega⟩
        have hKs : stopsBefore D t ω ≤ stopsBefore D (t + 1) ω := stopsBefore_mono D ω (Nat.le_succ t)
        have hYt : Y t ω = 1 := by
          simp only [hY]; rw [Set.indicator_of_mem hNt, Nat.sub_eq_zero_of_le (by omega), pow_zero]
        have hYs : Y (t + 1) ω = 1 := by
          simp only [hY]; rw [Set.indicator_of_mem hN', Nat.sub_eq_zero_of_le (by omega), pow_zero]
        rw [hYs, hYt, hZt]; ring
    · have hN' : ω ∉ N (t + 1) := fun h2 => hNt (hNs.1 h2).1
      have hZt : Z t ω = 0 := by
        simp only [hZ]; exact Set.indicator_of_notMem (fun h2 => hNt ((Set.mem_inter_iff _ _ _).1 h2).1) _
      have hYt : Y t ω = 0 := Set.indicator_of_notMem hNt _
      have hYs : Y (t + 1) ω = 0 := Set.indicator_of_notMem hN' _
      rw [hYs, hYt, hZt]; ring
  have hmono : ∀ t, ∫ ω, Y t ω ∂μ ≤ ∫ ω, Y (t + 1) ω ∂μ := by
    intro t
    have hbd : ∀ A : Set Ω, MeasurableSet A → Integrable (fun ω => Z t ω * A.indicator (fun _ => (1 : ℝ)) ω) μ :=
      fun A hA => ((integrable_const (1 : ℝ)).indicator hA).bdd_mul ((hZm t).mono (F.le t)).aestronglyMeasurable
        (Eventually.of_forall (hZ1 t))
    have hEm : MeasurableSet (H t ∩ (D t)ᶜ) := (hHm t).inter (hDm t).compl
    have h2 : ∫ ω, Y (t + 1) ω ∂μ - ∫ ω, Y t ω ∂μ = r * ∫ ω, Z t ω * (D t).indicator (fun _ => (1 : ℝ)) ω ∂μ -
        ∫ ω, Z t ω * (H t ∩ (D t)ᶜ).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [← integral_sub (hYint (t + 1)) (hYint t), ← integral_const_mul,
        ← integral_sub ((hbd _ (hDm t)).const_mul r) (hbd _ hEm)]
      exact integral_congr_ae (Eventually.of_forall (hstep t))
    have h3 := weighted_round (μ := μ) (F.le t) (Z t) (hZm t) (hZ0 t) 1 (hZ1 t) (H t ∩ (D t)ᶜ) (D t) hEm (hDm t) r (by
      filter_upwards [h t] with ω hω h4
      have h5 : ω ∈ N t ∩ {ω | stopsBefore D t ω < M} := by
        by_contra h6; exact h4 (Set.indicator_of_notMem h6 _)
      obtain ⟨h6, h7⟩ := h5
      have h7' : stopsBefore D t ω < M := h7
      refine hω h7' fun s hs hHs => ?_
      by_contra hDs
      have h8 : M ≤ stopsBefore D s ω := h6 s hs hHs hDs
      have h9 : stopsBefore D s ω ≤ stopsBefore D t ω := stopsBefore_mono D ω hs.le
      omega)
    linarith
  have hlow : ∀ t, w ^ M ≤ ∫ ω, Y t ω ∂μ := by
    intro t
    induction t with
    | zero =>
      have h2 : Y 0 = fun _ => w ^ M := by
        funext ω
        have : ω ∈ N 0 := fun s hs => absurd hs (Nat.not_lt_zero s)
        simp only [hY]; rw [Set.indicator_of_mem this]; simp [stopsBefore]
      rw [h2]; simp
    | succ t ih => exact ih.trans (hmono t)
  have hNt : ∀ t, μ (N t)ᶜ ≤ ENNReal.ofReal (1 - w ^ M) := by
    intro t
    have hNmt : MeasurableSet (N t) := F.le _ _ (hNm t)
    have h2 : w ^ M ≤ μ.real (N t) := (hlow t).trans (by
      rw [← integral_indicator_one hNmt]
      exact integral_mono (hYint t) ((integrable_const (1 : ℝ)).indicator hNmt) (hY1 t))
    rw [← ofReal_measureReal (μ := μ), probReal_compl_eq_one_sub hNmt]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hU : {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ⊆ ⋃ t, (N t)ᶜ := by
    rintro ω ⟨t, h2, h3, h4⟩
    refine Set.mem_iUnion.2 ⟨t + 1, fun h5 => ?_⟩
    have := h5 t (Nat.lt_succ_self t) h2 h3
    omega
  refine (measure_mono hU).trans ?_
  have hmonoN : Monotone fun t => (N t)ᶜ := fun s t hst => Set.compl_subset_compl.2 fun ω hω k hk =>
    hω k (lt_of_lt_of_le hk hst)
  rw [hmonoN.measure_iUnion]
  exact iSup_le hNt

/-- The bound of `race_starts_sharp` is at most `M r / (1 + r)`. -/
theorem starts_sharp_le (r : ℝ) (hr : 0 ≤ r) (M : ℕ) : 1 - (1 / (1 + r)) ^ M ≤ M * (r / (1 + r)) := by
  have h1r : 0 < 1 + r := by linarith
  have h1 := one_add_mul_le_pow (a := -(r / (1 + r))) (by
    have : r / (1 + r) ≤ 1 := (div_le_one h1r).2 (by linarith)
    linarith) M
  have h2 : 1 + -(r / (1 + r)) = 1 / (1 + r) := by field_simp; ring
  rw [h2] at h1
  linarith

/-- **The race, where a harm would be known.** If the premise of `race` holds given also that no harm has come yet, the
chance that a harm ever comes before a find is at most `r / (1 + r)`. -/
theorem race_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (r / (1 + r)) := by
  have h1 := race_starts_sharp F D H hD hH r hr 1 (fun t => by
    filter_upwards [h t] with ω hω h0 h2
    rw [Nat.lt_one_iff, stopsBefore_eq_zero] at h0
    exact hω fun s hs => ⟨h0 s hs, fun h3 => h0 s hs (h2 s hs h3)⟩)
  have h2 : 1 - (1 / (1 + r)) ^ 1 = r / (1 + r) := by
    have : 1 + r ≠ 0 := by linarith
    field_simp; ring
  rwa [h2, ← first_start] at h1

/-! ### 3. One round: the three cases of Proposition 8.13(d) -/

/-- (helper) A conditional chance is at least zero. -/
theorem cond_nonneg {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (E : Set Ω) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ⟦E|m⟧) ω := by
  exact condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

/-- (helper) The conditional chances of an event and of its complement add up to one. -/
theorem cond_compl {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E : Set Ω) (hE : MeasurableSet E) : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω = 1 - (μ⟦Eᶜ|m⟧) ω := by
  have h1 : (E.indicator fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) - Eᶜ.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h : ω ∈ E <;> simp [h]
  have h2 := condExp_sub (m := m) (μ := μ) (integrable_const (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator hE.compl)
  rw [← h1, condExp_const hm] at h2
  filter_upwards [h2] with ω hω
  rw [hω]; rfl

/-- (helper) A ratio that holds given more holds given the past. -/
theorem ratio_of_finer {Ω : Type*} {m S mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ S)
    (hS : S ≤ mΩ) (E D J : Set Ω) (hJ : MeasurableSet[m] J) (r : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|S⟧) ω ≤ r * (μ⟦D|S⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  set z : Ω → ℝ := J.indicator fun _ => (1 : ℝ) with hz
  have hzm : StronglyMeasurable[m] z := stronglyMeasurable_const.indicator hJ
  have hzb : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ 1 := Eventually.of_forall fun ω => by
    by_cases h1 : ω ∈ J <;> simp [hz, h1]
  have hint : ∀ A : Set Ω, Integrable (μ⟦A|S⟧) μ := fun A => integrable_condExp
  have hzi : ∀ A : Set Ω, Integrable (z * μ⟦A|S⟧) μ := fun A =>
    (hint A).bdd_mul (hzm.mono (hm.trans hS)).aestronglyMeasurable hzb
  have hpull : ∀ A : Set Ω, ∀ᵐ ω ∂μ, (μ[z * μ⟦A|S⟧ | m]) ω = z ω * (μ⟦A|m⟧) ω := by
    intro A
    have h1 := condExp_stronglyMeasurable_mul_of_bound (hm.trans hS) hzm (hint A) 1 hzb
    have h2 := condExp_condExp_of_le (μ := μ) (f := A.indicator fun _ => (1 : ℝ)) hm hS
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3, Pi.mul_apply, h4]
  have h1 : z * μ⟦E|S⟧ ≤ᵐ[μ] r • (z * μ⟦D|S⟧) := by
    filter_upwards [h] with ω h2
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h3 : ω ∈ J
    · simp [hz, h3, h2 h3]
    · simp [hz, h3]
  have h2 := condExp_mono (m := m) (hzi E) ((hzi D).smul r) h1
  have h3 := condExp_smul (μ := μ) r (z * μ⟦D|S⟧) m
  filter_upwards [h2, h3, hpull E, hpull D] with ω h4 h5 h6 h7 hω
  rw [h6, h5, Pi.smul_apply, h7, smul_eq_mul] at h4
  simpa [hz, hω] using h4

/-- (helper) The numbers of one round, independent draws. -/
theorem round_ratio (B : ℕ) (x κ g r p e : ℝ) (hx0 : 0 ≤ x) (hκ0 : 0 ≤ κ) (hκx : κ * x ≤ 1) (hr : 0 ≤ r)
    (hg : g ≤ r * (κ * B)) (hp0 : 0 ≤ p) (hp : p ≤ (1 - κ * x) ^ B) (he : e ≤ g * x * p) : e ≤ r * (1 - p) := by
  calc e ≤ g * x * p := he
    _ ≤ r * (κ * B) * x * p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hx0) hp0
    _ ≤ r * (κ * B) * x * (1 - κ * x) ^ B := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = r * (B * (κ * x * (1 - κ * x) ^ B)) := by ring
    _ ≤ r * (1 - (1 - κ * x) ^ B) := mul_le_mul_of_nonneg_left (mul_none_blind_le B (κ * x) hκx) hr
    _ ≤ r * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) hr

/-- (helper) A bound on the harm given no find, with the bound on the chance of no find. -/
theorem harm_and_clear {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (D H J : Set Ω) (y p : Ω → ℝ)
    (hy : ∀ ω, 0 ≤ y ω) (hdraws : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦Dᶜ|m⟧) ω ≤ p ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * (μ⟦Dᶜ|m⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * p ω := by
  filter_upwards [hdraws, hharm] with ω h1 h2 hω
  exact (h2 hω).trans (mul_le_mul_of_nonneg_left (h1 hω) (hy ω))

/-- **One round, case (i): independent draws.** Given the past, or given the past and some state `S` of the round, each
of `B` test draws is blind with chance at least `x`, the work's draw with chance at most `x`, all independently; each
test draw has plants of its own, and a blind one is found with chance at least `κ`, independently of all else: so no
test finds a blind draw with chance at most `(1 − κ x) ^ B`, and harm comes with no find with chance at most `g x (1 −
κ x) ^ B`. If `g ≤ r κ B`, then given the past the chance of a harm with no find is at most `r` times the chance of a
find. `x`, `κ`, `g`, and `B` may depend on the state; `J` is the event that the work is running. Finds of draws that
were not blind only help. -/
theorem round_independent {Ω : Type*} {m S mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ S)
    (hS : S ≤ mΩ) (D H J : Set Ω) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J)
    (x κ g : Ω → ℝ) (B : Ω → ℕ) (hx : ∀ ω, 0 ≤ x ω) (hκ : ∀ ω, 0 ≤ κ ω) (hκx : ∀ ω, κ ω * x ω ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ ω, g ω ≤ r * (κ ω * B ω)) (hdraws : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦Dᶜ|S⟧) ω ≤ (1 - κ ω * x ω) ^ B ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|S⟧) ω ≤ g ω * x ω * (1 - κ ω * x ω) ^ B ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  refine ratio_of_finer hm hS (H ∩ Dᶜ) D J hJ r ?_
  filter_upwards [hdraws, hharm, cond_compl (μ := μ) hS D hD] with ω h1 h2 h4 hω
  rw [h4]
  refine (round_ratio (B ω) (x ω) (κ ω) (g ω) r _ _ (hx ω) (hκ ω) (hκx ω) hr (hg ω)
    (pow_nonneg (by linarith [hκx ω]) _) le_rfl (h2 hω)).trans (mul_le_mul_of_nonneg_left (by linarith [h1 hω]) hr)

/-- (helper) The numbers of the sealed lot when `u` of `B + 1` draws are blind. -/
theorem sealed_core (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (B u : ℕ) (hu : u ≤ B + 1) :
    κ * B * (u * (1 - κ) ^ (u - 1)) ≤ (B + 1 - u) * (1 - (1 - κ) ^ u) + u * (1 - (1 - κ) ^ (u - 1)) := by
  set p := 1 - κ with hp
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hu' : (u : ℝ) ≤ B + 1 := by exact_mod_cast hu
  -- `1 − p^k ≥ κ k p^n` for `k − 1 ≤ n`
  have hgeo : ∀ k n : ℕ, k ≤ n + 1 → κ * (k * p ^ n) ≤ 1 - p ^ k := by
    intro k n hk
    have h1 := mul_neg_geom_sum p k
    have h2 : (k : ℝ) * p ^ n ≤ ∑ i ∈ range k, p ^ i := by
      calc (k : ℝ) * p ^ n = ∑ _i ∈ range k, p ^ n := by simp
        _ ≤ ∑ i ∈ range k, p ^ i := sum_le_sum fun i hi =>
            pow_le_pow_of_le_one hp0 hp1 (by have := mem_range.1 hi; omega)
    rw [← h1, show 1 - p = κ by rw [hp]; ring]
    exact mul_le_mul_of_nonneg_left h2 hκ0
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · simp
  · have h1 := hgeo u (u - 1) (by omega)
    have h2 := hgeo (u - 1) (u - 1) (by omega)
    have h3 : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [h3] at h2
    calc κ * B * (u * p ^ (u - 1)) = (B + 1 - u) * (κ * (u * p ^ (u - 1))) + u * (κ * ((u - 1) * p ^ (u - 1))) := by
          ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg u))

/-- (definition) The chance that no test finds a blind draw under a sealed lot. `B + 1` draws are prepared; `w S` is
the chance that the blind ones are exactly those of `S`, whatever joins them. An even lot picks the draw `i` that the
work meets, and the other `B` are the tests. Each blind draw is one that a test would find with chance `κ`,
independently of all else, and `R` is the set of these. No test finds a blind draw when no draw of `R` is a test. -/
noncomputable def lotClear (B : ℕ) (κ : ℝ) (w : Finset (Fin (B + 1)) → ℝ) : ℝ :=
  ∑ S, w S * ∑ i : Fin (B + 1), 1 / (B + 1) *
    ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * if R ⊆ {i} then 1 else 0

/-- (definition) The chance, under the sealed lot of `lotClear`, that the work meets a blind draw and no test finds
one. -/
noncomputable def lotLive (B : ℕ) (κ : ℝ) (w : Finset (Fin (B + 1)) → ℝ) : ℝ :=
  ∑ S, w S * ∑ i : Fin (B + 1), 1 / (B + 1) *
    ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * if R ⊆ {i} ∧ i ∈ S then 1 else 0

/-- (helper) The blind draws other than `i` all go unfound with chance `(1 − κ)` to their number. -/
theorem unfound_chance {ι : Type*} [DecidableEq ι] (κ : ℝ) (S : Finset ι) (i : ι) :
    ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * (if R ⊆ {i} then 1 else 0) = (1 - κ) ^ #(S.erase i) := by
  by_cases hi : i ∈ S
  · have h1 : ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * (if R ⊆ {i} then (1 : ℝ) else 0) =
        ∑ R ∈ ({∅, {i}} : Finset (Finset ι)), κ ^ #R * (1 - κ) ^ #(S \ R) * (if R ⊆ {i} then (1 : ℝ) else 0) := by
      symm
      refine sum_subset (fun R hR => ?_) fun R _ hR => ?_
      · rcases mem_insert.1 hR with rfl | h
        · exact empty_mem_powerset S
        · rw [Finset.mem_singleton.1 h]; exact mem_powerset.2 (singleton_subset_iff.2 hi)
      · rw [ite_eq_right fun h => hR ?_, mul_zero]
        rcases subset_singleton_iff.1 h with rfl | rfl <;> simp
    have h2 : #S = #(S.erase i) + 1 := (card_erase_add_one hi).symm
    rw [h1, sum_pair (by simp)]
    simp only [card_empty, pow_zero, sdiff_empty, one_mul, empty_subset, ite_true, mul_one, card_singleton, pow_one,
      Subset.refl, sdiff_singleton_eq_erase]
    rw [h2, pow_succ]; ring
  · rw [sum_eq_single ∅ (fun R hR h0 => ?_) fun h => absurd (empty_mem_powerset S) h, erase_eq_of_notMem hi]
    · simp
    · rw [ite_eq_right fun h => ?_, mul_zero]
      rcases subset_singleton_iff.1 h with rfl | rfl
      · exact h0 rfl
      · exact hi (singleton_subset_iff.1 (mem_powerset.1 hR))

/-- **The sealed lot.** Whatever joins the `B + 1` draws, `κ B` times the chance that the work meets a blind draw and
no test finds one is at most the chance that a test finds one. -/
theorem sealed_lot (B : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Finset (Fin (B + 1)) → ℝ) (hw0 : ∀ S, 0 ≤ w S)
    (hw1 : ∑ S, w S = 1) : κ * B * lotLive B κ w ≤ 1 - lotClear B κ w := by
  have hB1 : (0 : ℝ) < B + 1 := by positivity
  have hclear : ∀ S : Finset (Fin (B + 1)), ∑ i : Fin (B + 1), (1 : ℝ) / (B + 1) *
      ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * (if R ⊆ {i} then 1 else 0) =
      ((B + 1 - #S) * (1 - κ) ^ #S + #S * (1 - κ) ^ (#S - 1)) / (B + 1) := by
    intro S
    simp only [unfound_chance]
    have h1 : (#(univ \ S) : ℝ) = B + 1 - #S := by
      have h2 := card_sdiff_add_card_inter (univ : Finset (Fin (B + 1))) S
      rw [univ_inter, card_univ, Fintype.card_fin] at h2
      have h3 : (#(univ \ S) : ℝ) + #S = B + 1 := by exact_mod_cast h2
      linarith
    rw [← mul_sum, ← sum_sdiff (subset_univ S),
      sum_congr rfl fun i hi => by rw [erase_eq_of_notMem (Finset.mem_sdiff.1 hi).2],
      sum_congr (s₁ := S) rfl fun i hi => by rw [card_erase_of_mem hi], sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, h1]
    ring
  have hlive : ∀ S : Finset (Fin (B + 1)), ∑ i : Fin (B + 1), (1 : ℝ) / (B + 1) *
      ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) * (if R ⊆ {i} ∧ i ∈ S then 1 else 0) =
      #S * (1 - κ) ^ (#S - 1) / (B + 1) := by
    intro S
    have h1 : ∀ i : Fin (B + 1), ∑ R ∈ S.powerset, κ ^ #R * (1 - κ) ^ #(S \ R) *
        (if R ⊆ {i} ∧ i ∈ S then (1 : ℝ) else 0) = if i ∈ S then (1 - κ) ^ (#S - 1) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, and_true, ite_true]
        rw [unfound_chance, card_erase_of_mem hi]
      · simp [hi]
    simp only [h1]
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  unfold lotLive lotClear
  simp only [hclear, hlive]
  have htot : ∀ f : Finset (Fin (B + 1)) → ℝ, 1 - ∑ S, w S * f S = ∑ S, w S * (1 - f S) := fun f => by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw1]
  rw [htot, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hS : #S ≤ B + 1 := by simpa using card_le_univ S
  have h1 := sealed_core κ hκ0 hκ1 B #S hS
  have h2 : κ * B * (#S * (1 - κ) ^ (#S - 1) / (B + 1)) ≤
      1 - ((B + 1 - #S) * (1 - κ) ^ #S + #S * (1 - κ) ^ (#S - 1)) / (B + 1) := by
    rw [← mul_div_assoc, div_le_iff₀ hB1, sub_mul, div_mul_cancel₀ _ hB1.ne']
    linarith
  calc κ * B * (w S * (#S * (1 - κ) ^ (#S - 1) / (B + 1))) = w S * (κ * B * (#S * (1 - κ) ^ (#S - 1) / (B + 1))) := by
        ring
    _ ≤ w S * (1 - ((B + 1 - #S) * (1 - κ) ^ #S + #S * (1 - κ) ^ (#S - 1)) / (B + 1)) :=
        mul_le_mul_of_nonneg_left h2 (hw0 S)

/-- **One round, case (ii): a sealed lot.** Given the past, the `B + 1` draws of the round are blind together in any
way (`w`), and a sealed lot, drawn evenly once they are fixed, decides which of them the work meets. If a blind test
draw is found with chance `κ` and `g ≤ r κ B`, the chance of a harm with no find is at most `r` times the chance of a
find. A lot known before the draws are fixed bounds nothing (`Veil.BlindRaceControls.known_lot_bounds_nothing`). -/
theorem round_sealed_lot {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (D H J : Set Ω) (hD : MeasurableSet D) (B : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (g : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ ω, g ω ≤ r * (κ * B)) (w : Ω → Finset (Fin (B + 1)) → ℝ) (hw0 : ∀ ω S, 0 ≤ w ω S)
    (hw1 : ∀ ω, ∑ S, w ω S = 1) (hdraws : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦Dᶜ|m⟧) ω ≤ lotClear B κ (w ω))
    (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ g ω * lotLive B κ (w ω)) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  filter_upwards [hdraws, hharm, cond_compl (μ := μ) hm D hD] with ω h1 h2 h3 hω
  have hlive : 0 ≤ lotLive B κ (w ω) := by
    unfold lotLive
    refine sum_nonneg fun S _ => mul_nonneg (hw0 ω S) (sum_nonneg fun i _ => mul_nonneg (by positivity)
      (sum_nonneg fun R _ => mul_nonneg (mul_nonneg (pow_nonneg hκ0 _) (pow_nonneg (by linarith) _)) ?_))
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  rw [h3]
  calc (μ⟦H ∩ Dᶜ|m⟧) ω ≤ g ω * lotLive B κ (w ω) := h2 hω
    _ ≤ r * (κ * B) * lotLive B κ (w ω) := mul_le_mul_of_nonneg_right (hg ω) hlive
    _ = r * (κ * B * lotLive B κ (w ω)) := by ring
    _ ≤ r * (1 - lotClear B κ (w ω)) :=
        mul_le_mul_of_nonneg_left (sealed_lot B κ hκ0 hκ1 (w ω) (hw0 ω) (hw1 ω)) hr
    _ ≤ r * (1 - (μ⟦Dᶜ|m⟧) ω) := mul_le_mul_of_nonneg_left (by linarith [h1 hω]) hr

/-- **One round, case (iii): draws that depend on each other in any way.** Given the past, a harm with no find has
chance at most `g x`, and a find has chance at least `κ x`, as when one test draw is blind at least as often as the
work's draw. If `g ≤ r κ`, the chance of a harm with no find is at most `r` times the chance of a find: the round
counts as one test draw, however many it has. -/
theorem round_any_dependence {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (D H J : Set Ω) (x κ g : Ω → ℝ)
    (hx : ∀ ω, 0 ≤ x ω) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ ω, g ω ≤ r * κ ω)
    (hfind : ∀ᵐ ω ∂μ, ω ∈ J → κ ω * x ω ≤ (μ⟦D|m⟧) ω) (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ g ω * x ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  filter_upwards [hfind, hharm] with ω h1 h2 hω
  calc (μ⟦H ∩ Dᶜ|m⟧) ω ≤ g ω * x ω := h2 hω
    _ ≤ r * κ ω * x ω := mul_le_mul_of_nonneg_right (hg ω) (hx ω)
    _ = r * (κ ω * x ω) := by ring
    _ ≤ r * (μ⟦D|m⟧) ω := mul_le_mul_of_nonneg_left (h1 hω) hr

/-- **`κ` is the least over the kinds of blind spot.** A draw can be blind in several ways: the work's draw in the way
`k` with chance at most `x k`, each test draw with chance at least `x k`, and a test draw blind in that way is found
with chance at least `κ k`. So no test finds a blind draw with chance at most `(1 − ∑ κ k x k) ^ B`, and harm comes
with no find with chance at most `g (∑ x k) (1 − ∑ κ k x k) ^ B`. If `κ₀` is at most every `κ k` and `g ≤ r κ₀ B`, the
chance of a harm with no find is at most `r` times the chance of a find. The average of the `κ k` in place of the least
is not enough, since an adversary picks the kind (`Veil.BlindRaceControls.mean_over_kinds_fails`). -/
theorem round_kinds {K : Type*} [Fintype K] {Ω : Type*} {m S mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ S) (hS : S ≤ mΩ) (D H J : Set Ω) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J)
    (x κ : K → Ω → ℝ) (κ₀ g : Ω → ℝ) (B : Ω → ℕ) (hx : ∀ k ω, 0 ≤ x k ω) (hκ₀ : ∀ ω, 0 ≤ κ₀ ω)
    (hκ : ∀ k ω, κ₀ ω ≤ κ k ω) (hκx : ∀ ω, ∑ k, κ k ω * x k ω ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ ω, g ω ≤ r * (κ₀ ω * B ω))
    (hdraws : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦Dᶜ|S⟧) ω ≤ (1 - ∑ k, κ k ω * x k ω) ^ B ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|S⟧) ω ≤ g ω * (∑ k, x k ω) * (1 - ∑ k, κ k ω * x k ω) ^ B ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  have h0 : ∀ ω, 0 ≤ ∑ k, x k ω := fun ω => sum_nonneg fun k _ => hx k ω
  have h1 : ∀ ω, κ₀ ω * ∑ k, x k ω ≤ ∑ k, κ k ω * x k ω := fun ω => by
    rw [mul_sum]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hκ k ω) (hx k ω)
  let y : Ω → ℝ := fun ω => if ∑ k, x k ω = 0 then κ₀ ω else (∑ k, κ k ω * x k ω) / ∑ k, x k ω
  have h2 : ∀ ω, y ω * ∑ k, x k ω = ∑ k, κ k ω * x k ω := fun ω => by
    by_cases h : ∑ k, x k ω = 0
    · have h3 := (sum_eq_zero_iff_of_nonneg fun k _ => hx k ω).1 h
      rw [h, mul_zero, sum_eq_zero fun k hk => by rw [h3 k hk, mul_zero]]
    · simp only [y, ite_eq_right h]; exact div_mul_cancel₀ _ h
  have h3 : ∀ ω, κ₀ ω ≤ y ω := fun ω => by
    by_cases h : ∑ k, x k ω = 0
    · simp only [y, ite_eq_left h]; exact le_rfl
    · simp only [y, ite_eq_right h]; rw [le_div_iff₀ (lt_of_le_of_ne (h0 ω) (Ne.symm h))]; exact h1 ω
  exact round_independent hm hS D H J hD hJ (fun ω => ∑ k, x k ω) y g B h0 (fun ω => (hκ₀ ω).trans (h3 ω))
    (fun ω => (h2 ω).trans_le (hκx ω)) r hr
    (fun ω => (hg ω).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h3 ω) (Nat.cast_nonneg _)) hr))
    (by simpa only [h2] using hdraws) (by simpa only [h2] using hharm)

/-- **The least over the kinds, under a sealed lot.** If the blind draws `S` are of different kinds, `j` found with
chance `κ j ≥ κ₀`, the tests (all but `i`) miss them all with chance at most `(1 − κ₀)` to their number. So `lotClear`
and `lotLive` at the least chance bound the two chances that `round_sealed_lot` asks for. -/
theorem lot_kinds {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (κ : ι → ℝ) (κ₀ : ℝ) (hκ : ∀ j, κ₀ ≤ κ j)
    (hκ1 : ∀ j, κ j ≤ 1) : ∏ j ∈ S.erase i, (1 - κ j) ≤ (1 - κ₀) ^ #(S.erase i) := by
  calc ∏ j ∈ S.erase i, (1 - κ j) ≤ ∏ _j ∈ S.erase i, (1 - κ₀) :=
        prod_le_prod₀ (fun j _ => by linarith [hκ1 j]) fun j _ => by linarith [hκ j]
    _ = (1 - κ₀) ^ #(S.erase i) := prod_const _

/-! ### 4. Proposition 8.13, the race of the blind round -/

/-- (helper) That the work is still running is known before the round. -/
theorem running_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (t : ℕ) :
    MeasurableSet[F t] {ω | ∀ s < t, ω ∉ D s} := by
  have h1 := measurable_stopsBefore F D hD t (measurableSet_singleton 0)
  have h2 : stopsBefore D t ⁻¹' {0} = {ω | ∀ s < t, ω ∉ D s} := Set.ext fun ω => stopsBefore_eq_zero D t ω
  rwa [h2] at h1

/-- **Proposition 8.13, case (i): independent draws.** Before the work of round `t` takes effect, `B t` test draws are
graded, and the work stops for good at the first find. In every round that the work reaches, given the past, or given
the past and some state `𝒮 t` of the round, each test draw is blind with chance at least `x`, the work's draw with
chance at most `x`, all independently; each test draw has plants of its own, and a blind one is found with chance at
least `κ`, whatever the kind of blind spot and independently of all else: so no test finds a blind draw with chance at
most `(1 − κ x) ^ B`, and a severe harm through a blind draw comes with no find with chance at most `g x (1 − κ x) ^
B`. If `g ≤ r κ B` in every round, the chance that such a harm ever comes is at most `r`, whatever `x` is and however
it changes with the past, an adversary's choice included. -/
theorem blind_race_independent [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (𝒮 : ℕ → MeasurableSpace Ω)
    (h𝒮 : ∀ t, F t ≤ 𝒮 t) (h𝒮' : ∀ t, 𝒮 t ≤ mΩ) (D H : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet (H t)) (x κ g : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ) (hx : ∀ t ω, 0 ≤ x t ω) (hκ : ∀ t ω, 0 ≤ κ t ω)
    (hκx : ∀ t ω, κ t ω * x t ω ≤ 1) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ t ω, g t ω ≤ r * (κ t ω * B t ω))
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|𝒮 t⟧) ω ≤ (1 - κ t ω * x t ω) ^ B t ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|𝒮 t⟧) ω ≤ g t ω * x t ω * (1 - κ t ω * x t ω) ^ B t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal r := by
  exact race F D H hD hH r hr fun t => round_independent (h𝒮 t) (h𝒮' t) (D t) (H t) {ω | ∀ s < t, ω ∉ D s}
    (F.le _ _ (hD t)) (running_known F D hD t) (x t) (κ t) (g t) (B t) (hx t) (hκ t) (hκx t) r hr (hg t)
    (hdraws t) (hharm t)

/-- **Proposition 8.13, case (ii): a sealed lot.** As case (i), but the `B t + 1` draws of a round may be blind
together in any way, with weights `w t ω` that may change with the past; a sealed lot, drawn evenly once they are
fixed, decides which of them the work meets, and a blind test draw is found with chance `κ t`, the least over the kinds
of blind spot (`lot_kinds`), independently of all else. If `g ≤ r κ B` in every round, the chance that a severe harm
ever comes through a blind draw is at most `r`. -/
theorem blind_race_sealed_lot [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (B : ℕ → ℕ) (κ : ℕ → ℝ)
    (hκ : ∀ t, κ t ∈ Set.Icc (0 : ℝ) 1) (g : ℕ → Ω → ℝ) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ t ω, g t ω ≤ r * (κ t * B t))
    (w : (t : ℕ) → Ω → Finset (Fin (B t + 1)) → ℝ) (hw0 : ∀ t ω S, 0 ≤ w t ω S) (hw1 : ∀ t ω, ∑ S, w t ω S = 1)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ lotClear (B t) (κ t) (w t ω))
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * lotLive (B t) (κ t) (w t ω)) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal r := by
  exact race F D H hD hH r hr fun t => round_sealed_lot (F.le t) (D t) (H t) {ω | ∀ s < t, ω ∉ D s} (F.le _ _ (hD t))
    (B t) (κ t) (hκ t).1 (hκ t).2 (g t) r hr (hg t) (w t) (hw0 t) (hw1 t) (hdraws t) (hharm t)

/-- **Proposition 8.13, case (iii): draws that depend on each other in any way.** The work's draw is blind with chance
at most `x`, so that a harm with no find has chance at most `g x`, and a round's tests find the checks blind with
chance at least `κ x`, as when one test draw is blind at least as often as the work's draw. If `g ≤ r κ` in every
round, that is, `g ≤ r κ B` with `B` read as `1`, the chance that a severe harm ever comes through a blind draw is at
most `r`. -/
theorem blind_race_any_dependence [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x κ g : ℕ → Ω → ℝ)
    (hx : ∀ t ω, 0 ≤ x t ω) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ t ω, g t ω ≤ r * κ t ω)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → κ t ω * x t ω ≤ (μ⟦D t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal r := by
  exact race F D H hD hH r hr fun t => round_any_dependence (D t) (H t) {ω | ∀ s < t, ω ∉ D s} (x t) (κ t) (g t)
    (hx t) r hr (hg t) (hfind t) (hharm t)

/-- **The race with `B` draws a round.** Before the live work of each round takes effect, `B ≥ 1` test draws are made,
and the work stops for good at the first blind one. Given the past, the chance that no draw is blind is at most
`(1 − x) ^ B`, with `x` in `[0, 1]` any quantity of the past, an adversary's choice included; given the past and no
blind draw in the round, the chance of a harm through a blind round is at most `g x`. Then the chance of a harm through
a blind round, ever, is at most `g / B`. -/
theorem blind_race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (g / B) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  exact blind_race_independent F (fun t => F t) (fun _ => le_rfl) F.le D H hD hH x (fun _ _ => 1) (fun _ _ => g)
    (fun _ _ => B) (fun t ω => (hx t ω).1) (fun _ _ => zero_le_one) (fun t ω => by rw [one_mul]; exact (hx t ω).2)
    (g / B) (by positivity) (fun _ _ => by rw [one_mul, div_mul_cancel₀ g hB0]) (by simpa only [one_mul] using hdraws)
    fun t => by
      simpa only [one_mul, Set.mem_ofPred_eq] using harm_and_clear (D t) (H t)
        {ω | ∀ s < t, ω ∉ D s} (fun ω => g * x t ω) _ (fun ω => mul_nonneg hg (hx t ω).1) (hdraws t) (hharm t)

/-- **The race with `B` draws a round, where a harm would be known.** If the premises of `blind_race` hold given also
that no harm has come yet, the chance of a harm through a blind round, ever, is at most `g / (B + g)`. By `least_bound`
no smaller bound holds at every `x`. -/
theorem blind_race_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (g / (B + g)) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : g / (B + g) = g / B / (1 + g / B) := by field_simp
  rw [h1]
  have hJ : ∀ t, MeasurableSet[F t] {ω | ∀ s < t, ω ∉ D s ∧ ω ∉ H s} := by
    intro t
    have h2 : {ω | ∀ s < t, ω ∉ D s ∧ ω ∉ H s} = {ω | ∀ s < t, ω ∉ D s} ∩ {ω | ∀ s < t, ω ∉ H s} :=
      Set.ext fun ω => ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩, fun h s hs => ⟨h.1 s hs, h.2 s hs⟩⟩
    rw [h2]
    exact (running_known F D hD t).inter (running_known F H hH t)
  exact race_sharp F D H hD hH (g / B) (by positivity) fun t => round_independent le_rfl (F.le t) (D t) (H t)
    {ω | ∀ s < t, ω ∉ D s ∧ ω ∉ H s} (F.le _ _ (hD t)) (hJ t) (x t) (fun _ => 1) (fun _ => g)
    (fun _ => B) (fun ω => (hx t ω).1) (fun _ => zero_le_one) (fun ω => by rw [one_mul]; exact (hx t ω).2) (g / B)
    (by positivity) (fun _ => by rw [one_mul, div_mul_cancel₀ g hB0.ne'])
    (by simpa only [one_mul, Set.mem_ofPred_eq] using hdraws t) (by
      simpa only [one_mul, Set.mem_ofPred_eq] using harm_and_clear (D t) (H t)
        {ω | ∀ s < t, ω ∉ D s ∧ ω ∉ H s} (fun ω => g * x t ω) _
        (fun ω => mul_nonneg hg (hx t ω).1) (hdraws t) (hharm t))

/-- **What is drawn once a round (Proposition 8.13).** A state of the round, blind with chance `x`, meets all of the
round's tests and its work together, and a round's tests find it with chance at least `κ`. Then a harm with no find has
chance at most `g (1 − κ) x`, and the chance that a severe harm ever comes through it is at most `g (1 − κ) / κ`,
however many tests a round has. (For a state that can begin after the tests, see `lasting_state_race`.) -/
theorem shared_state_race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (hx : ∀ t ω, 0 ≤ x t ω)
    (κ g : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hg : 0 ≤ g)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → κ * x t ω ≤ (μ⟦D t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * (1 - κ) * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (g * (1 - κ) / κ) := by
  exact blind_race_any_dependence F D H hD hH x (fun _ _ => κ) (fun _ _ => g * (1 - κ)) hx _
    (div_nonneg (mul_nonneg hg (by linarith)) hκ0.le) (fun _ _ => (div_mul_cancel₀ _ hκ0.ne').ge) hfind hharm

/-- **A state that begins after the tests and lasts until the next (Proposition 8.13).** `W t` is the event that the
work of round `t` meets a blind state of the round, one that may have begun after the round's tests. With no find, harm
has chance at most `g` where the work meets it; and if the work of round `t` met it, the tests of round `t + 1` find it
with chance at least `κ`. Then over `M` starts the chance that a severe harm ever comes through it is at most
`M g / κ`. Here `F t` holds all that has happened before round `t`, seen or not, the states `W s` of earlier rounds
included. -/
theorem lasting_state_race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hW : ∀ t, MeasurableSet[F (t + 1)] (W t))
    (hH : ∀ t, MeasurableSet (H t)) (g κ : ℝ) (hg : 0 ≤ g) (hκ : 0 < κ) (M : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ W t → stopsBefore D (t + 1) ω < M → κ ≤ (μ⟦D (t + 1)|F (t + 1)⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (g / κ)) := by
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have h1 : ∀ t, μ (H t ∩ (D t)ᶜ ∩ {ω | stopsBefore D t ω < M}) ≤
      ENNReal.ofReal (g / κ) * μ (D (t + 1) ∩ {ω | stopsBefore D (t + 1) ω < M}) := by
    intro t
    have h2 := inter_le_of_cond (μ := μ) (F.le t) (H t ∩ (D t)ᶜ) (W t ∩ (D t)ᶜ) {ω | stopsBefore D t ω < M}
      ((hH t).inter (hDm t).compl) ((F.le _ _ (hW t)).inter (hDm t).compl)
      (measurable_stopsBefore F D hD t measurableSet_Iio) g hg (hharm t)
    -- the next round's tests find the state that this round's work met
    have hone : (μ⟦(Set.univ : Set Ω)|F (t + 1)⟧) = fun _ => (1 : ℝ) := by
      rw [Set.indicator_univ]; exact condExp_const (F.le (t + 1)) 1
    have h3 := inter_le_of_cond (μ := μ) (F.le (t + 1)) Set.univ (D (t + 1)) (W t ∩ {ω | stopsBefore D (t + 1) ω < M})
      MeasurableSet.univ (hDm (t + 1)) ((hW t).inter (measurable_stopsBefore F D hD (t + 1) measurableSet_Iio))
      (1 / κ) (by positivity) (by
        filter_upwards [hfind t] with ω h4 h5
        rw [hone, one_div, inv_mul_eq_div, le_div_iff₀ hκ, one_mul]
        exact h4 h5.1 h5.2)
    have h4 : W t ∩ (D t)ᶜ ∩ {ω | stopsBefore D t ω < M} ⊆ Set.univ ∩ (W t ∩ {ω | stopsBefore D (t + 1) ω < M}) := by
      rintro ω ⟨⟨h5, h6⟩, h7⟩
      refine ⟨Set.mem_univ ω, h5, ?_⟩
      rw [Set.mem_ofPred_eq, stopsBefore_succ, Set.indicator_of_notMem h6, add_zero]
      exact h7
    calc μ (H t ∩ (D t)ᶜ ∩ {ω | stopsBefore D t ω < M})
        ≤ ENNReal.ofReal g * μ (W t ∩ (D t)ᶜ ∩ {ω | stopsBefore D t ω < M}) := h2
      _ ≤ ENNReal.ofReal g * (ENNReal.ofReal (1 / κ) * μ (D (t + 1) ∩ (W t ∩ {ω | stopsBefore D (t + 1) ω < M}))) :=
          mul_le_mul_right ((measure_mono h4).trans h3) _
      _ ≤ ENNReal.ofReal g * (ENNReal.ofReal (1 / κ) * μ (D (t + 1) ∩ {ω | stopsBefore D (t + 1) ω < M})) :=
          mul_le_mul_right (mul_le_mul_right (measure_mono (Set.inter_subset_inter_right _ Set.inter_subset_right)) _) _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hg, mul_one_div]
  have h0 : {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} =
      ⋃ t, H t ∩ (D t)ᶜ ∩ {ω | stopsBefore D t ω < M} := by
    ext ω; simp [and_assoc]
  rw [h0]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_mul_left, mul_comm (M : ℝ) (g / κ), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine mul_le_mul_right (le_trans ?_ (stops_le_starts (μ := μ) F D hD M)) _
  exact tsum_comp_le_tsum_of_injective (add_left_injective 1)
    fun t => μ (D t ∩ {ω | stopsBefore D t ω < M})

/-- **A party's own hazard, raced (Section 10, beside Proposition 10.16).** Before the `e t` live units of a round take
effect, `N t ≥ n · e t` planted units are graded, and the configuration stops for good at the first planted error.
Given the past, the units err independently, a live unit does severe harm with chance at most `u`, and a planted unit
errs with chance at least `K u`. Then the chance that this configuration ever does severe harm is at most `1 / (K n)`,
on evidence in a fixed proportion to use. -/
theorem own_hazard_race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (u e : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    (K n : ℝ) (hK : 0 < K) (hn : 0 < n) (hu : ∀ t ω, 0 ≤ u t ω) (hKu : ∀ t ω, K * u t ω ≤ 1)
    (he : ∀ t ω, 0 ≤ e t ω) (hN : ∀ t ω, n * e t ω ≤ N t ω)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - K * u t ω) ^ N t ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ e t ω * u t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (1 / (K * n)) := by
  refine blind_race_independent F (fun t => F t) (fun _ => le_rfl) F.le D H hD hH u (fun _ _ => K) e N hu
    (fun _ _ => hK.le) hKu (1 / (K * n)) (by positivity) (fun t ω => ?_) hdraws fun t =>
      harm_and_clear (D t) (H t) {ω | ∀ s < t, ω ∉ D s} (fun ω => e t ω * u t ω) _
        (fun ω => mul_nonneg (he t ω) (hu t ω)) (hdraws t) (hharm t)
  have h1 : 1 / (K * n) * (K * (N t ω : ℝ)) = N t ω / n := by field_simp
  rw [h1, le_div_iff₀ hn, mul_comm]
  exact hN t ω

/-! ### 5. Restarts, and the charges in the ledger -/

/-- **Restarts.** As `blind_race`, but after a blind draw the work may start again, in the same or in a changed
configuration, at most `M` times. The chance of a harm through a blind round, ever, is at most `(M + 1) g / B`: one
charge for each start. Nothing is assumed of the repair, but the premises are asked again in each start, given
everything before the round, the finds and all they showed included. So a new start needs plants that the adversary has
not seen; with the plants of an earlier start harm can be certain (`Veil.BlindRaceControls.reused_plants`). -/
theorem blind_race_restarts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g) (M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω ≤ M} ≤ ENNReal.ofReal ((M + 1) * (g / B)) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h1 := race_starts F D H hD hH (g / B) (by positivity) (M + 1) fun t => round_independent le_rfl (F.le t) (D t)
    (H t) {ω | stopsBefore D t ω < M + 1} (F.le _ _ (hD t)) (measurable_stopsBefore F D hD t measurableSet_Iio)
    (x t) (fun _ => 1) (fun _ => g) (fun _ => B) (fun ω => (hx t ω).1) (fun _ => zero_le_one)
    (fun ω => by rw [one_mul]; exact (hx t ω).2) (g / B) (by positivity)
    (fun _ => by rw [one_mul, div_mul_cancel₀ g hB0])
    (by simpa only [one_mul, Set.mem_ofPred_eq, Nat.lt_succ_iff] using hdraws t)
    (by
      simpa only [one_mul, Set.mem_ofPred_eq, Nat.lt_succ_iff] using harm_and_clear (D t) (H t)
        {ω | stopsBefore D t ω ≤ M} (fun ω => g * x t ω) _ (fun ω => mul_nonneg hg (hx t ω).1) (hdraws t) (hharm t))
  simpa only [Nat.lt_succ_iff, Nat.cast_add, Nat.cast_one] using h1

/-- (helper) The rounds sorted by the start they belong to. -/
theorem tsum_le_slices (D E : ℕ → Set Ω) :
    ∑' t, μ (E t) ≤ ∑' j, ∑' t, μ (E t ∩ {ω | stopsBefore D t ω = j}) := by
  rw [tsum_comm]
  refine tsum_le_tsum fun t => (measure_mono fun ω hω => ?_).trans (measure_iUnion_le _)
  exact Set.mem_iUnion.2 ⟨stopsBefore D t ω, hω, rfl⟩

/-- **A charge of its own for each start.** Let the `j`-th start (counted from 0) keep the chance of a harm with no
find at most `r j` times the chance of a find. Then the chance that a harm ever comes, over any number of starts, is at
most the sum of the `r j`. Given everything before the round, as in `race_starts`. -/
theorem race_slices [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r (stopsBefore D t ω) * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t} ≤ ∑' j, ENNReal.ofReal (r j) := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_le _).trans ((tsum_le_slices D _).trans (tsum_le_tsum fun j => ?_))
  have h1 : ∀ t, μ ({ω | ω ∈ H t ∧ ω ∉ D t} ∩ {ω | stopsBefore D t ω = j}) ≤
      ENNReal.ofReal (r j) * μ (D t ∩ {ω | stopsBefore D t ω = j}) := by
    intro t
    refine inter_le_of_cond (F.le t) (H t ∩ (D t)ᶜ) (D t) _ ((hH t).inter (F.le _ _ (hD t)).compl) (F.le _ _ (hD t))
      (measurable_stopsBefore F D hD t (measurableSet_singleton j)) (r j) (hr j) ?_
    filter_upwards [h t] with ω h2 h3
    rwa [show stopsBefore D t ω = j from h3] at h2
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_of_le_one_right' (start_ends_once F D hD j)

/-- **Any number of starts within a finite charge.** Work of one size goes on forever, with no limit on the restarts,
and each blind draw doubles the number of test draws a round, from `B`. The chance of a harm through a blind round,
ever, is at most `2 g / B`. Each start needs plants that the adversary has not seen, as in `blind_race_restarts`. -/
theorem doubled_draws [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ (B * 2 ^ stopsBefore D t ω))
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t} ≤ ENNReal.ofReal (2 * (g / B)) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h1 : ∀ j : ℕ, g / B * (1 / 2) ^ j * (B * 2 ^ j) = g := by
    intro j; rw [one_div, inv_pow]; field_simp
  refine (race_slices F D H hD hH (fun j => g / B * (1 / 2) ^ j) (fun j => by positivity) fun t => ?_).trans
    (le_of_eq ?_)
  · filter_upwards [hdraws t, hharm t, cond_nonneg (m := F t) (μ := μ) (D t)ᶜ,
      cond_compl (μ := μ) (F.le t) (D t) (F.le _ _ (hD t))] with ω h2 h3 h4 h5
    rw [h5]
    refine round_ratio (B * 2 ^ stopsBefore D t ω) (x t ω) 1 g _ _ _ (hx t ω).1 zero_le_one
      (by rw [one_mul]; exact (hx t ω).2) (by positivity) ?_ h4 (by rwa [one_mul]) h3
    push_cast; rw [one_mul, h1]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_two.mul_left (g / B)),
      tsum_mul_left, tsum_geometric_two, mul_comm]

/-- **The charges of two parts add.** Harms of two kinds, each at most `r₁` or `r₂` times the chance of a find in every
round at work, come over `M` starts with chance at most `M (r₁ + r₂)`: the part of the common cause that is drawn for
each plant and the part that is drawn once a round, say. -/
theorem charges_add [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H₁ H₂ : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH₁ : ∀ t, MeasurableSet (H₁ t)) (hH₂ : ∀ t, MeasurableSet (H₂ t))
    (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (M : ℕ)
    (h₁ : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H₁ t ∩ (D t)ᶜ|F t⟧) ω ≤ r₁ * (μ⟦D t|F t⟧) ω)
    (h₂ : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H₂ t ∩ (D t)ᶜ|F t⟧) ω ≤ r₂ * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H₁ t ∪ H₂ t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (r₁ + r₂)) := by
  have h3 : {ω | ∃ t, ω ∈ H₁ t ∪ H₂ t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ⊆
      {ω | ∃ t, ω ∈ H₁ t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ∪
        {ω | ∃ t, ω ∈ H₂ t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} := by
    rintro ω ⟨t, h4 | h4, h5⟩
    · exact Or.inl ⟨t, h4, h5⟩
    · exact Or.inr ⟨t, h4, h5⟩
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono h3).trans ((measure_union_le _ _).trans (add_le_add (race_starts F D H₁ hD hH₁ r₁ hr₁ M h₁)
    (race_starts F D H₂ hD hH₂ r₂ hr₂ M h₂)))

/-- **The charges in the ledger (Corollary 5.2, second form, with Proposition 8.13).** `ρ t` is what has been debited
for the start at work in round `t`, known before the round, and `a t` the rest of the round's debit, for the harms that
are charged by the round. While the certificates hold (`G t`, nested), the chance of a severe harm of round `t` with no
find, given the past, is at most `ρ t` times the chance of a find plus `a t`. If the charges of the starts that a find
has ended and the debits of the rounds stay within `L₀` on every path, the chance of a severe harm by `T` is at most
the chance that the certificates fail by `T` plus `L₀`. No work is the case `ρ t = a t = 0`, so nothing is said here of
when a start is allowed. -/
theorem race_in_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H G : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hG : Antitone G) (ρ a : ℕ → Ω → ℝ) (C L₀ : ℝ) (hρm : ∀ t, Measurable[F t] (ρ t)) (hρ : ∀ t ω, |ρ t ω| ≤ C)
    (ha : ∀ t, Integrable (a t) μ) (T : ℕ)
    (hL : ∀ᵐ ω ∂μ, ∑ t ∈ range T, ((D t).indicator (ρ t) ω + a t ω) ≤ L₀)
    (h : ∀ t < T, ∀ᵐ ω ∂μ, (μ⟦H t ∩ (D t)ᶜ ∩ G t|F t⟧) ω ≤ ρ t ω * (μ⟦D t|F t⟧) ω + a t ω) :
    μ (⋃ t ∈ range T, H t ∩ (D t)ᶜ) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  set E : ℕ → Set Ω := fun t => H t ∩ (D t)ᶜ ∩ G t with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t => ((hH t).inter (hDm t).compl).inter (hGm t)
  have hρs : ∀ t, StronglyMeasurable[F t] (ρ t) := fun t => (hρm t).stronglyMeasurable
  have hci : ∀ t (A : Set Ω), Integrable (μ⟦A|F t⟧) μ := fun t A => integrable_condExp
  have hρi : ∀ t, Integrable (fun ω => ρ t ω * (μ⟦D t|F t⟧) ω) μ := fun t =>
    (hci t (D t)).bdd_mul ((hρs t).mono (F.le t)).aestronglyMeasurable (Eventually.of_forall (hρ t))
  have hind : ∀ t ω, ρ t ω * (D t).indicator (fun _ => (1 : ℝ)) ω = (D t).indicator (ρ t) ω := fun t ω => by
    by_cases h1 : ω ∈ D t <;> simp [h1]
  have hDi : ∀ t, Integrable ((D t).indicator (ρ t)) μ := fun t => by
    have h1 : Integrable (fun ω => ρ t ω * (D t).indicator (fun _ => (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator (hDm t)).bdd_mul ((hρs t).mono (F.le t)).aestronglyMeasurable
        (Eventually.of_forall (hρ t))
    exact h1.congr (Eventually.of_forall (hind t))
  have h1 : ∀ t < T, μ.real (E t) ≤ ∫ ω, ((D t).indicator (ρ t) ω + a t ω) ∂μ := by
    intro t ht
    have h2 : ∫ ω, (μ⟦E t|F t⟧) ω ∂μ = μ.real (E t) := by
      rw [integral_condExp (F.le t)]; exact integral_indicator_one (hEm t)
    have h3 := integral_mul_cond (μ := μ) (F.le t) (ρ t) (hρs t) C (hρ t) (D t) (hDm t)
    simp only [hind] at h3
    rw [← h2, integral_add (hDi t) (ha t), h3, ← integral_add (hρi t) (ha t)]
    exact integral_mono_ae (hci t (E t)) ((hρi t).add (ha t)) (h t ht)
  have h2 : μ.real (⋃ t ∈ range T, E t) ≤ L₀ := by
    have h3 : μ.real (⋃ t ∈ range T, E t) ≤ ∑ t ∈ range T, μ.real (E t) := measureReal_biUnion_finset_le _ _
    calc μ.real (⋃ t ∈ range T, E t) ≤ ∑ t ∈ range T, μ.real (E t) := h3
      _ ≤ ∑ t ∈ range T, ∫ ω, ((D t).indicator (ρ t) ω + a t ω) ∂μ := sum_le_sum fun t ht => h1 t (mem_range.1 ht)
      _ = ∫ ω, ∑ t ∈ range T, ((D t).indicator (ρ t) ω + a t ω) ∂μ :=
          (integral_finsetSum _ fun t _ => (hDi t).add (ha t)).symm
      _ ≤ ∫ _ω, L₀ ∂μ :=
          integral_mono_ae (integrable_finsetSum _ fun t _ => (hDi t).add (ha t)) (integrable_const L₀) hL
      _ = L₀ := by simp
  have hsub : ⋃ t ∈ range T, H t ∩ (D t)ᶜ ⊆ (G T)ᶜ ∪ ⋃ t ∈ range T, E t := by
    intro ω hω
    simp only [Set.mem_iUnion, mem_range] at hω
    obtain ⟨t, ht, h3⟩ := hω
    by_cases h4 : ω ∈ G t
    · exact Or.inr (Set.mem_biUnion (mem_range.2 ht) ⟨h3, h4⟩)
    · exact Or.inl fun h5 => h4 (hG ht.le h5)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [← ofReal_measureReal (μ := μ) (s := ⋃ t ∈ range T, E t) (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal h2

/-- **The race beside a ledger.** Over `M` starts, in every round at work, let the chance of a severe harm with no
find, given the past, be at most `r` times the chance of a find plus `a t`, the round's debit for the harms that the
race does not bound; let the debits of all rounds stay within `L₀`. Then the chance that a severe harm of either kind
ever comes is at most `M r + L₀`. -/
theorem race_and_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ L₀)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω + a t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r + L₀) := by
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  set J : ℕ → Set Ω := fun t => {ω | stopsBefore D t ω < M} with hJdef
  have hJ : ∀ t, MeasurableSet[F t] (J t) := fun t => measurable_stopsBefore F D hD t measurableSet_Iio
  have hJm : ∀ t, MeasurableSet (J t) := fun t => F.le _ _ (hJ t)
  set E : ℕ → Set Ω := fun t => (H t ∩ (D t)ᶜ) ∩ J t with hEdef
  have hint : ∀ A : Set Ω, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℝ)) μ := fun A hA =>
    (integrable_const _).indicator hA
  have hval : ∀ t (A : Set Ω), MeasurableSet A → ∫ ω in J t, (μ⟦A|F t⟧) ω ∂μ = μ.real (A ∩ J t) := by
    intro t A hA
    rw [setIntegral_condExp (F.le t) (hint A hA) (hJ t), integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hA]
  have h1 : ∀ t, μ.real (E t) ≤ r * μ.real (D t ∩ J t) + ∫ ω, a t ω ∂μ := by
    intro t
    have hE1 : Integrable (μ⟦H t ∩ (D t)ᶜ|F t⟧) μ := integrable_condExp
    have hD1 : Integrable (fun ω => r * (μ⟦D t|F t⟧) ω) μ := by
      have h3 : Integrable (μ⟦D t|F t⟧) μ := integrable_condExp
      exact h3.const_mul r
    have h2 : ∫ ω in J t, (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ∂μ ≤ ∫ ω in J t, (r * (μ⟦D t|F t⟧) ω + a t ω) ∂μ :=
      integral_mono_ae hE1.restrict (hD1.add (ha t)).restrict ((ae_restrict_iff' (hJm t)).2 (h t))
    rw [hval t _ ((hH t).inter (hDm t).compl), integral_add hD1.restrict (ha t).restrict,
      integral_const_mul, hval t _ (hDm t)] at h2
    exact h2.trans (add_le_add le_rfl (setIntegral_le_integral (ha t) (ha0 t)))
  have hstops : ∀ T, ∑ t ∈ range T, μ.real (D t ∩ J t) ≤ M := by
    intro T
    have h2 : ∑ t ∈ range T, μ (D t ∩ J t) ≤ M := (sum_le_tsum _).trans (stops_le_starts F D hD M)
    have h3 := ENNReal.toReal_mono (ENNReal.natCast_ne_top M) h2
    rwa [ENNReal.toReal_sum fun t _ => measure_ne_top μ _, ENNReal.toReal_natCast] at h3
  have hT : ∀ T, μ (⋃ t ∈ range T, E t) ≤ ENNReal.ofReal (M * r + L₀) := by
    intro T
    have h2 : ∑ t ∈ range T, ∫ ω, a t ω ∂μ ≤ L₀ := by
      rw [← integral_finsetSum _ fun t _ => ha t]
      calc ∫ ω, ∑ t ∈ range T, a t ω ∂μ ≤ ∫ _ω, L₀ ∂μ :=
            integral_mono_ae (integrable_finsetSum _ fun t _ => ha t) (integrable_const L₀) (hL T)
        _ = L₀ := by simp
    have h3 : μ.real (⋃ t ∈ range T, E t) ≤ M * r + L₀ := by
      have h4 : μ.real (⋃ t ∈ range T, E t) ≤ ∑ t ∈ range T, μ.real (E t) := measureReal_biUnion_finset_le _ _
      calc μ.real (⋃ t ∈ range T, E t) ≤ ∑ t ∈ range T, μ.real (E t) := h4
        _ ≤ ∑ t ∈ range T, (r * μ.real (D t ∩ J t) + ∫ ω, a t ω ∂μ) := sum_le_sum fun t _ => h1 t
        _ = r * ∑ t ∈ range T, μ.real (D t ∩ J t) + ∑ t ∈ range T, ∫ ω, a t ω ∂μ := by
            rw [sum_add_distrib, mul_sum]
        _ ≤ r * M + L₀ := add_le_add (mul_le_mul_of_nonneg_left (hstops T) hr) h2
        _ = M * r + L₀ := by ring
    rw [← ofReal_measureReal (μ := μ) (s := ⋃ t ∈ range T, E t) (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h3
  have hU : {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ⊆ ⋃ T, ⋃ t ∈ range T, E t := by
    rintro ω ⟨t, h2, h3, h4⟩
    simp only [Set.mem_iUnion]
    exact ⟨t + 1, t, mem_range.2 (Nat.lt_succ_self t), ⟨h2, h3⟩, h4⟩
  have hmono : Monotone fun T => ⋃ t ∈ range T, E t := fun S T hST =>
    Set.biUnion_subset_biUnion_left fun t ht => mem_range.2 (lt_of_lt_of_le (mem_range.1 ht) hST)
  refine (measure_mono hU).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hT

/-- **Tests blind less often than the work (Proposition 8.13).** As case (i) over `M` starts, but the work's draw may
be blind with a chance up to `Δ t` higher than the tests' (`x + Δ` in place of `x`). The race does not bound that part:
`g Δ` is added in every round, and with these additions within `L₀` the chance of a harm, ever, is at most `M r + L₀`.
-/
theorem blind_race_gap [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x κ g Δ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hx : ∀ t ω, 0 ≤ x t ω) (hκ : ∀ t ω, 0 ≤ κ t ω) (hκx : ∀ t ω, κ t ω * x t ω ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ t ω, g t ω ≤ r * (κ t ω * B t ω)) (M : ℕ) (L₀ : ℝ) (hi : ∀ t, Integrable (fun ω => g t ω * Δ t ω) μ)
    (h0 : ∀ t ω, 0 ≤ g t ω * Δ t ω) (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, g t ω * Δ t ω ≤ L₀)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ t ω * x t ω) ^ B t ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (x t ω + Δ t ω) * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r + L₀) := by
  refine race_and_ledger F D H hD hH r hr M (fun t ω => g t ω * Δ t ω) L₀ hi (fun t => Eventually.of_forall (h0 t)) hL
    fun t => ?_
  filter_upwards [hdraws t, hharm t, cond_nonneg (m := F t) (μ := μ) (D t)ᶜ, cond_nonneg (m := F t) (μ := μ) (D t),
    cond_compl (μ := μ) (F.le t) (D t) (F.le _ _ (hD t))] with ω h1 h2 h3 h4 h5 hω
  have h6 := round_ratio (B t ω) (x t ω) (κ t ω) (g t ω) r ((μ⟦(D t)ᶜ|F t⟧) ω) _ (hx t ω) (hκ t ω) (hκx t ω) hr
    (hg t ω) h3 (h1 hω) le_rfl
  have h7 : g t ω * Δ t ω * (μ⟦(D t)ᶜ|F t⟧) ω ≤ g t ω * Δ t ω :=
    mul_le_of_le_one_right (h0 t ω) (by linarith)
  have h8 := h2 hω
  rw [h5]
  calc (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω + g t ω * Δ t ω * (μ⟦(D t)ᶜ|F t⟧) ω := by
        linarith [h8]
    _ ≤ _ := add_le_add h6 h7

/-! ### 6. Tests graded late -/

/-- (helper) What late grading exposes. The tests of round `s` are graded only before the work of round `s + l` takes
effect. A harm that the late finds do not stop is a harm before any blind draw is found, or a harm in one of the `l`
rounds from the draw of the first find on; each of these has chance at most `a`. -/
theorem late_rounds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ a * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤
      μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ENNReal.ofReal (l * a) := by
  -- the event that the first find came in the tests of round `t - i`
  set A : ℕ → ℕ → Set Ω := fun i t => {ω | i ≤ t ∧ ω ∈ D (t - i) ∧ stopsBefore D (t - i) ω = 0} with hA
  have hsm : ∀ t, MeasurableSet[F t] {ω | stopsBefore D t ω = 0} := fun t =>
    measurable_stopsBefore F D hD t (measurableSet_singleton 0)
  have hAeq : ∀ i t, i ≤ t → A i t = D (t - i) ∩ {ω | stopsBefore D (t - i) ω = 0} := fun i t hi =>
    Set.ext fun ω => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  have hAemp : ∀ i t, ¬ i ≤ t → A i t = ∅ := fun i t hi => Set.eq_empty_of_forall_notMem fun ω h => hi h.1
  have hAm : ∀ i t, MeasurableSet (A i t) := by
    intro i t
    by_cases hi : i ≤ t
    · rw [hAeq i t hi]; exact (F.le _ _ (hD _)).inter (F.le _ _ (hsm _))
    · rw [hAemp i t hi]; exact MeasurableSet.empty
  have hcover : {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ⊆
      {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ∪ ⋃ i ∈ range l, ⋃ t, H t ∩ A i t := by
    rintro ω ⟨t, ht, hs⟩
    by_cases h0 : ∃ s, s ≤ t ∧ ω ∈ D s
    · right
      classical
      have hsp := Nat.find_spec h0
      set τ := Nat.find h0 with hτ
      have hk : t < τ + l := by by_contra hlt; exact hs τ (by omega) hsp.2
      simp only [Set.mem_iUnion]
      refine ⟨t - τ, mem_range.2 (by omega), t, ht, by omega, ?_⟩
      rw [show t - (t - τ) = τ by omega, stopsBefore_eq_zero]
      exact ⟨hsp.2, fun s hsτ hDs => Nat.find_min h0 hsτ ⟨hsτ.le.trans hsp.1, hDs⟩⟩
    · left
      push Not at h0
      exact ⟨t, ht, h0⟩
  have h2 : ∀ i ∈ range l, μ (⋃ t, H t ∩ A i t) ≤ ENNReal.ofReal a := by
    intro i hi
    have hi' := mem_range.1 hi
    have hstep : ∀ t, μ (H t ∩ A i t) ≤ ENNReal.ofReal a * μ (A i t) := by
      intro t
      by_cases hit : i ≤ t
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · have h3 := inter_le_of_cond (μ := μ) (F.le t) (H t ∩ D t) (D t) {ω | stopsBefore D t ω = 0}
            ((hH t).inter (F.le _ _ (hD t))) (F.le _ _ (hD t)) (hsm t) a ha (by
              filter_upwards [hfound t] with ω h h0
              exact h ((stopsBefore_eq_zero D t ω).1 h0))
          rw [hAeq 0 t hit, Nat.sub_zero, ← Set.inter_assoc]
          exact h3
        · have hAF : MeasurableSet[F t] (A i t) := by
            rw [hAeq i t hit]
            exact (F.mono (by omega) _ (hD _)).inter (F.mono (by omega) _ (hsm _))
          have hone : (μ⟦(Set.univ : Set Ω)|F t⟧) = fun _ => (1 : ℝ) := by
            rw [Set.indicator_univ]; exact condExp_const (F.le t) 1
          have h3 := inter_le_of_cond (μ := μ) (F.le t) (H t) Set.univ (A i t) (hH t) MeasurableSet.univ hAF a ha (by
            filter_upwards [hlive t] with ω h hω
            rw [hone, mul_one]
            exact h fun s hs hDs => (stopsBefore_eq_zero D _ ω).1 hω.2.2 s (by omega) hDs)
          rwa [Set.univ_inter] at h3
      · rw [hAemp i t hit]; simp
    have hdisj : ∀ s t : ℕ, s < t → Disjoint (A i s) (A i t) := by
      intro s t hst
      rw [Set.disjoint_left]
      rintro ω ⟨hs1, hs2, _⟩ ⟨_, _, ht⟩
      exact (stopsBefore_eq_zero D _ ω).1 ht (s - i) (by omega) hs2
    calc μ (⋃ t, H t ∩ A i t) ≤ ∑' t, μ (H t ∩ A i t) := measure_iUnion_le _
      _ ≤ ∑' t, ENNReal.ofReal a * μ (A i t) := tsum_le_tsum hstep
      _ = ENNReal.ofReal a * μ (⋃ t, A i t) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (disjoint_rounds _ hdisj) fun t => hAm i t]
      _ ≤ ENNReal.ofReal a := mul_le_of_le_one_right' prob_le_one
  calc μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s}
      ≤ μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ∑ i ∈ range l, μ (⋃ t, H t ∩ A i t) :=
        (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ∑ _i ∈ range l, ENNReal.ofReal a :=
        add_le_add le_rfl (sum_le_sum h2)
    _ = μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ENNReal.ofReal (l * a) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg l)]

/-- **Tests graded late (Proposition 8.13).** The tests of round `s` are graded only before the work of round `s + l`
takes effect, so a harm of round `t` counts if no test of a round `s` with `s + l ≤ t` has found a blind draw. Results
not yet graded belong to the past `F t`, and the premises hold given them: before the first find, the chance of a harm
with no find is at most `r` times the chance of a find; and in every round that may still run, the chance of a harm is
at most `a`, in the round of the first find also given the find. Then the chance of a harm, ever, is at most `r + l a`:
the charge of the race and `a` for each exposed round. -/
theorem late_grading [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r a : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (l : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ a * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal (r + l * a) := by
  rw [ENNReal.ofReal_add hr (by positivity)]
  exact (late_rounds F D H hD hH l a ha hfound hlive).trans (add_le_add (race F D H hD hH r hr h) le_rfl)

/-- **Tests graded late, where a harm would be known.** If the first premise of `late_grading` holds given also that no
harm has come yet, the chance of a harm, ever, is at most `r / (1 + r) + l a`. -/
theorem late_grading_known [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r a : ℝ) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (l : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ a * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal (r / (1 + r) + l * a) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (late_rounds F D H hD (fun t => F.le _ _ (hH t)) l a ha hfound hlive).trans
    (add_le_add (race_sharp F D H hD hH r hr h) le_rfl)

/-- **The race with `B` draws a round, graded late.** As `blind_race`, with a blind test draw found with chance `κ` and
the tests of a round graded only before the work of `l` rounds later takes effect. If a draw is blind with chance at
most `c`, the chance of a harm through a blind round, ever, is at most `g / (κ B) + l g c`; with `c = 1`, each round of
delay costs one more round's largest charge `g`. -/
theorem blind_race_late [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ) (hB : 1 ≤ B)
    (g : ℝ) (hg : 0 ≤ g) (l : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hclear : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ g * x t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal (g / (κ * B) + l * (g * c)) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hgx : ∀ t ω, g * x t ω ≤ g * c := fun t ω => mul_le_mul_of_nonneg_left (hx t ω).2 hg
  refine late_grading F D H hD hH (g / (κ * B)) (g * c) (by positivity) (mul_nonneg hg hc0) l (fun t => ?_)
    (fun t => ?_) fun t => ?_
  · refine round_independent le_rfl (F.le t) (D t) (H t) {ω | ∀ s < t, ω ∉ D s} (F.le _ _ (hD t))
      (running_known F D hD t) (x t) (fun _ => κ) (fun _ => g) (fun _ => B) (fun ω => (hx t ω).1) (fun _ => hκ0.le)
      (fun ω => (mul_le_of_le_one_left (hx t ω).1 hκ1).trans ((hx t ω).2.trans hc1)) _ (by positivity)
      (fun _ => (div_mul_cancel₀ g (by positivity)).ge) (hdraws t) (harm_and_clear (D t) (H t) {ω | ∀ s < t, ω ∉ D s}
        (fun ω => g * x t ω) _ (fun ω => mul_nonneg hg (hx t ω).1) (hdraws t) (hclear t))
  · filter_upwards [hfound t, cond_nonneg (m := F t) (μ := μ) (D t)] with ω h1 h2 h0
    exact (h1 h0).trans (mul_le_mul_of_nonneg_right (hgx t ω) h2)
  · filter_upwards [hlive t] with ω h1 h0
    exact (h1 h0).trans (hgx t ω)

/-- (helper) One round late, over `M` starts. -/
theorem late_slice [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ)
    (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g) (M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (g * (c / (1 - (1 - κ * c) ^ B)))) := by
  have hκc : κ * c ≤ 1 := (mul_le_of_le_one_left hc0.le hκ1).trans hc1
  have hκc0 : 0 < κ * c := mul_pos hκ0 hc0
  have hd : 0 < 1 - (1 - κ * c) ^ B := by
    have : (1 - κ * c) ^ B < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  set r : ℝ := g * (c / (1 - (1 - κ * c) ^ B)) with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : ∀ t, μ (H t ∩ {ω | stopsBefore D t ω < M}) ≤
      ENNReal.ofReal r * μ (D t ∩ {ω | stopsBefore D t ω < M}) := by
    intro t
    refine inter_le_of_cond (F.le t) (H t) (D t) _ (hH t) (F.le _ _ (hD t))
      (measurable_stopsBefore F D hD t measurableSet_Iio) r hr0 ?_
    filter_upwards [hdraws t, hharm t, cond_compl (μ := μ) (F.le t) (D t) (F.le _ _ (hD t))] with ω h1 h2 h3 hj
    rw [h3]
    have h4 := chance_le_stop B (κ * x t ω) (κ * c) (mul_nonneg hκ0.le (hx t ω).1)
      (mul_le_mul_of_nonneg_left (hx t ω).2 hκ0.le) hκc
    have h5 : x t ω * (1 - (1 - κ * c) ^ B) ≤ c * (1 - (1 - κ * x t ω) ^ B) := by
      refine le_of_mul_le_mul_left ?_ hκ0
      linarith
    calc (μ⟦H t|F t⟧) ω ≤ g * x t ω := h2 hj
      _ ≤ g * (c * (1 - (1 - κ * x t ω) ^ B) / (1 - (1 - κ * c) ^ B)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).2 h5) hg
      _ = r * (1 - (1 - κ * x t ω) ^ B) := by rw [hr]; ring
      _ ≤ r * (1 - (μ⟦(D t)ᶜ|F t⟧) ω) := mul_le_mul_of_nonneg_left (by linarith [h1 hj]) hr0
  have h0 : {ω | ∃ t, ω ∈ H t ∧ stopsBefore D t ω < M} = ⋃ t, H t ∩ {ω | stopsBefore D t ω < M} := by
    ext ω; simp
  rw [h0]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_mul_left, mul_comm (M : ℝ) r, ENNReal.ofReal_mul hr0, ENNReal.ofReal_natCast]
  exact mul_le_mul_right (stops_le_starts F D hD M) _

/-- **One round late, sharply.** Tests graded after the round's work: the round of a find has already run. If a round's
tests find a blind draw as in `blind_race_late`, and given the past the live work harms through a blind round with
chance at most `g x`, with `x ≤ c`, the chance of such a harm, ever, is at most `g c / (1 − (1 − κ c) ^ B)`. At `c = 1`
and `κ = 1` this is `g`, however large `B` is, and it is attained (`Veil.BlindRaceControls.late_grading_attained`).
Nothing is asked here of how the harm and the round's tests hang together. -/
theorem late_grading_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ)
    (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s < t, ω ∉ D s} ≤ ENNReal.ofReal (g * (c / (1 - (1 - κ * c) ^ B))) := by
  have h1 := late_slice F D H hD hH x c hc0 hc1 hx κ hκ0 hκ1 B hB g hg 1
    (by simpa only [Nat.lt_one_iff, stopsBefore_eq_zero] using hdraws)
    (by simpa only [Nat.lt_one_iff, stopsBefore_eq_zero] using hharm)
  simpa only [Nat.lt_one_iff, stopsBefore_eq_zero, Nat.cast_one, one_mul] using h1

/-- The sharp bound of `late_grading_sharp` is at most `g / (κ B) + g c`: the charge of the race and one more round. -/
theorem late_rate_le_add (B : ℕ) (hB : 1 ≤ B) (c κ g : ℝ) (hc0 : 0 < c) (hκ0 : 0 < κ) (hκc : κ * c ≤ 1) (hg : 0 ≤ g) :
    g * (c / (1 - (1 - κ * c) ^ B)) ≤ g / (κ * B) + g * c := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 := late_rate_le B hB (κ * c) (mul_pos hκ0 hc0) hκc
  have h2 : g * (c / (1 - (1 - κ * c) ^ B)) = g / κ * (κ * c / (1 - (1 - κ * c) ^ B)) := by field_simp
  rw [h2]
  calc g / κ * (κ * c / (1 - (1 - κ * c) ^ B)) ≤ g / κ * (1 / B + (1 - 1 / B) * (κ * c)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = g / (κ * B) + g * c - g * c / B := by field_simp; ring
    _ ≤ g / (κ * B) + g * c := by linarith [show 0 ≤ g * c / B by positivity]

/-- **One round late, with restarts.** With at most `M` restarts, tests graded one round late cost at most `(M + 1) (g
/ (κ B) + g c)`. The premises are asked again in each start, as in `blind_race_restarts`. -/
theorem late_grading_restarts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ)
    (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g) (M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ stopsBefore D t ω ≤ M} ≤ ENNReal.ofReal ((M + 1) * (g / (κ * B) + g * c)) := by
  have h1 := late_slice F D H hD hH x c hc0 hc1 hx κ hκ0 hκ1 B hB g hg (M + 1)
    (by simpa only [Nat.lt_succ_iff] using hdraws) (by simpa only [Nat.lt_succ_iff] using hharm)
  simp only [Nat.lt_succ_iff, Nat.cast_add, Nat.cast_one] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (late_rate_le_add B hB c κ g hc0 hκ0 ((mul_le_of_le_one_left hc0.le hκ1).trans hc1) hg) (by positivity)))

/-! ### 7. Where the premises come from -/

/-- **From the round's order to the premise on harm.** The tests are graded first (`m'` knows their results) and the
live work runs then. If given the past and the tests, with no blind draw found, the chance of a harm is at most `y`, a
quantity of the past, then given the past the chance of a harm with no blind draw is at most `y` times the chance that
no draw is blind. With `y = g x` this is the premise on harm of `blind_race`. -/
theorem harm_after_draws {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m') (hm' : m' ≤ mΩ) (D H : Set Ω) (hD : MeasurableSet[m'] D) (hH : MeasurableSet H) (y : Ω → ℝ) (C : ℝ)
    (hym : Measurable[m] y) (hy : ∀ ω, |y ω| ≤ C) (h : ∀ᵐ ω ∂μ, ω ∉ D → (μ⟦H|m'⟧) ω ≤ y ω) :
    ∀ᵐ ω ∂μ, (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * (μ⟦Dᶜ|m⟧) ω := by
  have hDm : MeasurableSet D := hm' _ hD
  have hint : ∀ A : Set Ω, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℝ)) μ := fun A hA =>
    (integrable_const _).indicator hA
  have hprod : ((H ∩ Dᶜ).indicator fun _ => (1 : ℝ)) =
      (Dᶜ.indicator fun _ => (1 : ℝ)) * H.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ D <;> by_cases h2 : ω ∈ H <;> simp [h1, h2]
  have hDs : StronglyMeasurable[m'] (Dᶜ.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hD.compl
  have hD1 : ∀ᵐ ω ∂μ, ‖Dᶜ.indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := Eventually.of_forall fun ω => by
    by_cases h1 : ω ∈ D <;> simp [h1]
  -- given the finer information
  have h1 : μ⟦H ∩ Dᶜ|m'⟧ ≤ᵐ[μ] y * Dᶜ.indicator fun _ => (1 : ℝ) := by
    rw [hprod]
    have h2 := condExp_stronglyMeasurable_mul_of_bound hm' hDs (hint H hH) 1 hD1
    filter_upwards [h2, h] with ω h3 h4
    rw [h3, Pi.mul_apply, Pi.mul_apply]
    by_cases h5 : ω ∈ D
    · simp [h5]
    · simp [h5, h4 h5]
  have hys : StronglyMeasurable[m] y := hym.stronglyMeasurable
  have hyb : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ C := Eventually.of_forall hy
  have hyint : Integrable (y * Dᶜ.indicator fun _ => (1 : ℝ)) μ :=
    (hint _ hDm.compl).bdd_mul (hys.mono (hm.trans hm')).aestronglyMeasurable hyb
  have h6 := condExp_mono (m := m) (μ := μ) integrable_condExp hyint h1
  have h7 := condExp_condExp_of_le (μ := μ) (f := (H ∩ Dᶜ).indicator fun _ => (1 : ℝ)) hm hm'
  have h8 := condExp_stronglyMeasurable_mul_of_bound (hm.trans hm') hys (hint _ hDm.compl) C hyb
  filter_upwards [h6, h7, h8] with ω h9 h10 h11
  rw [← h10]; refine h9.trans (le_of_eq ?_); rw [h11]; rfl

/-- **Draw by draw.** If each of `B` test draws, given the past and the draws before it, all clear, finds the checks
blind with chance at least `x`, a quantity of the past, then given the past the chance that none does is at most
`(1 − x) ^ B`: the premise on the draws of `blind_race`, and with `κ x` for `x` that of `blind_race_independent`. -/
theorem draws_one_by_one [IsProbabilityMeasure μ] (G : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[G (i + 1)] (A i)) (x : Ω → ℝ) (hxm : Measurable[G 0] x)
    (hx : ∀ ω, x ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ)
    (h : ∀ i < B, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → x ω ≤ (μ⟦A i|G i⟧) ω) :
    ∀ᵐ ω ∂μ, (μ⟦{ω | ∀ i < B, ω ∉ A i}|G 0⟧) ω ≤ (1 - x ω) ^ B := by
  have hNm : ∀ n, MeasurableSet[G n] {ω | ∀ i < n, ω ∉ A i} := by
    intro n
    have : {ω | ∀ i < n, ω ∉ A i} = ⋂ i ∈ Set.Iio n, (A i)ᶜ := by ext ω; simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun i hi => (G.mono (Nat.succ_le_of_lt hi) _ (hA i)).compl
  have key : ∀ n ≤ B, ∀ᵐ ω ∂μ, (μ⟦{ω | ∀ i < n, ω ∉ A i}|G 0⟧) ω ≤ (1 - x ω) ^ n := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 : (μ⟦{ω | ∀ i < 0, ω ∉ A i}|G 0⟧) = fun _ => (1 : ℝ) := by
        rw [show {ω | ∀ i < 0, ω ∉ A i} = Set.univ by ext ω; simp, Set.indicator_univ]
        exact condExp_const (G.le 0) 1
      rw [h1]; simp
    | succ n ih =>
      intro hn
      -- the draw after `n` clear ones, given the past and those `n` draws
      have h1 := harm_after_draws (μ := μ) (G.mono (Nat.zero_le n)) (G.le n) {ω | ∀ i < n, ω ∉ A i}ᶜ (A n)ᶜ
        (hNm n).compl (G.le _ _ (hA n)).compl (fun ω => 1 - x ω) 1 (measurable_const.sub hxm)
        (fun ω => by rw [abs_le]; constructor <;> linarith [(hx ω).1, (hx ω).2]) (by
          filter_upwards [h n (by omega), cond_compl (μ := μ) (G.le n) (A n) (G.le _ _ (hA n))] with ω h2 h3 h4
          have := h2 (by simpa using h4)
          linarith)
      have h5 : (A n)ᶜ ∩ {ω | ∀ i < n, ω ∉ A i}ᶜᶜ = {ω | ∀ i < n + 1, ω ∉ A i} := by
        ext ω
        simp only [compl_compl, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨h6, h7⟩ i (hi | rfl)
          · exact h7 i hi
          · exact h6
        · exact fun h6 => ⟨h6 n (Or.inr rfl), fun i hi => h6 i (Or.inl hi)⟩
      rw [h5, compl_compl] at h1
      filter_upwards [h1, ih (by omega)] with ω h6 h7
      calc _ ≤ (1 - x ω) * _ := h6
        _ ≤ (1 - x ω) * (1 - x ω) ^ n := mul_le_mul_of_nonneg_left h7 (by linarith [(hx ω).2])
        _ = (1 - x ω) ^ (n + 1) := by ring
  exact key B le_rfl

/-- **Case (i) from the draws themselves.** Given the past `G 0`, `B` test draws are graded one after the other (`A i`
is the event that the `i`-th finds the checks blind, known to `G (i + 1)`), and then the work meets its draw. If each
test draw, given what is known before it and no find so far, finds the checks blind with chance at least `κ x`, and
given all the tests, with no find, a harm through a blind draw has chance at most `g x`, then with `g ≤ r κ B` the
chance of a harm with no find is, given the past, at most `r` times the chance of a find. -/
theorem round_independent_drawn [IsProbabilityMeasure μ] (G : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[G (i + 1)] (A i)) (H : Set Ω) (hH : MeasurableSet H) (x : Ω → ℝ) (hxm : Measurable[G 0] x)
    (hx : ∀ ω, x ω ∈ Set.Icc (0 : ℝ) 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (B : ℕ) (g r : ℝ) (hg0 : 0 ≤ g) (hr : 0 ≤ r)
    (hg : g ≤ r * (κ * B)) (hdraw : ∀ i < B, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → κ * x ω ≤ (μ⟦A i|G i⟧) ω)
    (hharm : ∀ᵐ ω ∂μ, (∀ i < B, ω ∉ A i) → (μ⟦H|G B⟧) ω ≤ g * x ω) :
    ∀ᵐ ω ∂μ, (μ⟦H ∩ {ω | ∀ i < B, ω ∉ A i}|G 0⟧) ω ≤ r * (μ⟦{ω | ∀ i < B, ω ∉ A i}ᶜ|G 0⟧) ω := by
  have hN : MeasurableSet[G B] {ω | ∀ i < B, ω ∉ A i} := running_known G A hA B
  have h1 := draws_one_by_one (μ := μ) G A hA (fun ω => κ * x ω) (measurable_const.mul hxm)
    (fun ω => ⟨mul_nonneg hκ0 (hx ω).1, (mul_le_of_le_one_left (hx ω).1 hκ1).trans (hx ω).2⟩) B hdraw
  have h2 := harm_after_draws (μ := μ) (G.mono (Nat.zero_le B)) (G.le B) {ω | ∀ i < B, ω ∉ A i}ᶜ H hN.compl hH
    (fun ω => g * x ω) g (measurable_const.mul hxm)
    (fun ω => by rw [abs_of_nonneg (mul_nonneg hg0 (hx ω).1)]; exact mul_le_of_le_one_right hg0 (hx ω).2)
    (by filter_upwards [hharm] with ω h3 h4; exact h3 (by simpa using h4))
  rw [compl_compl] at h2
  filter_upwards [h1, h2, cond_nonneg (m := G 0) (μ := μ) {ω | ∀ i < B, ω ∉ A i},
    cond_compl (μ := μ) (G.le 0) _ (G.le _ _ hN)] with ω h3 h4 h5 h6
  have h7 := round_ratio B (x ω) κ g r _ _ (hx ω).1 hκ0 ((mul_le_of_le_one_left (hx ω).1 hκ1).trans (hx ω).2) hr hg h5
    h3 h4
  rwa [show (μ⟦{ω | ∀ i < B, ω ∉ A i}ᶜ|G 0⟧) ω = 1 - (μ⟦{ω | ∀ i < B, ω ∉ A i}|G 0⟧) ω by linarith]

/-- (helper) The chance, given the past, of an event decided by the blind draws `S`, the lot `I`, and the draws `R`
that a test would find, when the lot is even and each blind draw is found with chance `κ`, all independently. -/
theorem lot_chance {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (B : ℕ) (κ : ℝ)
    (S R : Ω → Finset (Fin (B + 1))) (I : Ω → Fin (B + 1)) (hSm : ∀ s, MeasurableSet {ω | S ω = s})
    (hRm : ∀ ρ, MeasurableSet {ω | R ω = ρ}) (hIm : ∀ i, MeasurableSet {ω | I ω = i}) (hRS : ∀ ω, R ω ⊆ S ω)
    (w : Ω → Finset (Fin (B + 1)) → ℝ)
    (hcell : ∀ s i, ∀ ρ ⊆ s, ∀ᵐ ω ∂μ, (μ⟦{ω | S ω = s ∧ I ω = i ∧ R ω = ρ}|m⟧) ω =
      w ω s * (1 / (B + 1) * (κ ^ #ρ * (1 - κ) ^ #(s \ ρ))))
    (Q : Finset (Fin (B + 1)) → Fin (B + 1) → Finset (Fin (B + 1)) → Prop) [∀ s i ρ, Decidable (Q s i ρ)] :
    ∀ᵐ ω ∂μ, (μ⟦{ω | Q (S ω) (I ω) (R ω)}|m⟧) ω = ∑ s, w ω s * ∑ i : Fin (B + 1), 1 / (B + 1) *
      ∑ ρ ∈ s.powerset, κ ^ #ρ * (1 - κ) ^ #(s \ ρ) * if Q s i ρ then 1 else 0 := by
  set T : Finset (Finset (Fin (B + 1)) × Fin (B + 1) × Finset (Fin (B + 1))) :=
    univ.filter fun p => p.2.2 ⊆ p.1 ∧ Q p.1 p.2.1 p.2.2 with hT
  set c : Finset (Fin (B + 1)) × Fin (B + 1) × Finset (Fin (B + 1)) → Set Ω := fun p =>
    {ω | S ω = p.1 ∧ I ω = p.2.1 ∧ R ω = p.2.2} with hc
  have hcm : ∀ p, MeasurableSet (c p) := fun p => (hSm p.1).inter ((hIm p.2.1).inter (hRm p.2.2))
  have h1 : ({ω | Q (S ω) (I ω) (R ω)}.indicator fun _ => (1 : ℝ)) = ∑ p ∈ T, (c p).indicator fun _ => (1 : ℝ) := by
    funext ω
    rw [Finset.sum_apply]
    by_cases hQ : Q (S ω) (I ω) (R ω)
    · have hmem : (S ω, I ω, R ω) ∈ T := mem_filter.2 ⟨mem_univ _, hRS ω, hQ⟩
      have h2 : ∑ p ∈ T, (c p).indicator (fun _ => (1 : ℝ)) ω = (c (S ω, I ω, R ω)).indicator (fun _ => (1 : ℝ)) ω := by
        refine sum_eq_single (S ω, I ω, R ω) (fun p _ hp => ?_) fun h => absurd hmem h
        refine Set.indicator_of_notMem (fun h : ω ∈ c p => hp ?_) _
        obtain ⟨h2, h3, h4⟩ := h
        exact Prod.ext h2.symm (Prod.ext h3.symm h4.symm)
      rw [h2, Set.indicator_of_mem (show ω ∈ {ω | Q (S ω) (I ω) (R ω)} from hQ),
        Set.indicator_of_mem (show ω ∈ c (S ω, I ω, R ω) from ⟨rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Q (S ω) (I ω) (R ω)} from hQ)]
      symm
      refine sum_eq_zero fun p hp => Set.indicator_of_notMem (fun h : ω ∈ c p => hQ ?_) _
      obtain ⟨h2, h3, h4⟩ := h
      rw [h2, h3, h4]
      exact (mem_filter.1 hp).2.2
  have h2 := condExp_finsetSum (μ := μ) (s := T) (f := fun p => (c p).indicator fun _ => (1 : ℝ))
    (fun p _ => (integrable_const (1 : ℝ)).indicator (hcm p)) m
  have h3 : ∀ᵐ ω ∂μ, ∀ p ∈ T, (μ⟦c p|m⟧) ω =
      w ω p.1 * (1 / (B + 1) * (κ ^ #p.2.2 * (1 - κ) ^ #(p.1 \ p.2.2))) := by
    rw [Filter.eventually_all_finset]
    exact fun p hp => hcell p.1 p.2.1 p.2.2 (mem_filter.1 hp).2.1
  rw [h1]
  filter_upwards [h2, h3] with ω h4 h5
  rw [h4, Finset.sum_apply, sum_congr rfl h5, hT, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_filter_add_sum_filter_not univ (fun ρ => ρ ⊆ s)]
  have h6 : univ.filter (fun ρ => ρ ⊆ s) = s.powerset := by ext ρ; simp
  rw [h6, sum_eq_zero (s := univ.filter fun ρ => ¬ρ ⊆ s) fun ρ hρ => ite_eq_right fun h => (mem_filter.1 hρ).2 h.1,
    add_zero]
  refine sum_congr rfl fun ρ hρ => ?_
  by_cases hQ : Q s i ρ
  · simp [hQ, mem_powerset.1 hρ]
  · simp [hQ]

/-- **Case (ii) from the draws themselves.** Given the past `m`, the blind ones among the `B + 1` prepared draws are
the random set `S`, with any law `w`; the lot `I` names the draw that the work meets, and is even and independent of
`S`; each blind draw is one that a test would find with chance `κ`, independently of the rest, and these form `R`.
Whenever a draw of `R` is a test, the round has a find (`hfind`). Harm comes only through a blind draw (`hblind`), and
given the draws, the lot, and the tests (`m'`), its chance is at most `g`. Then with `g ≤ r κ B` the chance of a harm
with no find is, given the past, at most `r` times the chance of a find. -/
theorem round_sealed_lot_drawn {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m') (hm' : m' ≤ mΩ) (B : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (S R : Ω → Finset (Fin (B + 1)))
    (I : Ω → Fin (B + 1)) (hSm : ∀ s, MeasurableSet[m'] {ω | S ω = s}) (hRm : ∀ ρ, MeasurableSet[m'] {ω | R ω = ρ})
    (hIm : ∀ i, MeasurableSet[m'] {ω | I ω = i}) (hRS : ∀ ω, R ω ⊆ S ω) (w : Ω → Finset (Fin (B + 1)) → ℝ)
    (hw0 : ∀ ω s, 0 ≤ w ω s) (hw1 : ∀ ω, ∑ s, w ω s = 1)
    (hcell : ∀ s i, ∀ ρ ⊆ s, ∀ᵐ ω ∂μ, (μ⟦{ω | S ω = s ∧ I ω = i ∧ R ω = ρ}|m⟧) ω =
      w ω s * (1 / (B + 1) * (κ ^ #ρ * (1 - κ) ^ #(s \ ρ))))
    (D H : Set Ω) (hD : MeasurableSet D) (hH : MeasurableSet H) (hfind : ∀ ω, ω ∉ D → R ω ⊆ {I ω})
    (hblind : ∀ ω ∈ H, I ω ∈ S ω) (g r : ℝ) (hg0 : 0 ≤ g) (hr : 0 ≤ r) (hg : g ≤ r * (κ * B))
    (hharm : ∀ᵐ ω ∂μ, I ω ∈ S ω → (μ⟦H|m'⟧) ω ≤ g) :
    ∀ᵐ ω ∂μ, (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  classical
  have hSm' := fun s => hm' _ (hSm s)
  have hRm' := fun ρ => hm' _ (hRm ρ)
  have hIm' := fun i => hm' _ (hIm i)
  -- the event that no test finds a blind draw and the work's draw is blind
  have hset : {ω | R ω ⊆ {I ω} ∧ I ω ∈ S ω} = ⋃ p : Finset (Fin (B + 1)) × Fin (B + 1) × Finset (Fin (B + 1)),
      ⋃ _ : p.2.2 ⊆ {p.2.1} ∧ p.2.1 ∈ p.1, {ω | S ω = p.1} ∩ ({ω | I ω = p.2.1} ∩ {ω | R ω = p.2.2}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨(S ω, I ω, R ω), h, rfl, rfl, rfl⟩
    · rintro ⟨p, h, h1, h2, h3⟩
      rwa [h1, h2, h3]
  have hL : MeasurableSet[m'] {ω | R ω ⊆ {I ω} ∧ I ω ∈ S ω} := by
    rw [hset]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => (hSm _).inter ((hIm _).inter (hRm _))
  have hint : ∀ E : Set Ω, MeasurableSet E → Integrable (E.indicator fun _ => (1 : ℝ)) μ := fun E hE =>
    (integrable_const _).indicator hE
  have hclear := lot_chance (m := m) (μ := μ) B κ S R I hSm' hRm' hIm' hRS w hcell fun _ i ρ => ρ ⊆ {i}
  have hlive := lot_chance (m := m) (μ := μ) B κ S R I hSm' hRm' hIm' hRS w hcell fun s i ρ => ρ ⊆ {i} ∧ i ∈ s
  have hCm : MeasurableSet {ω | R ω ⊆ {I ω}} := by
    have : {ω | R ω ⊆ {I ω}} = ⋃ p : Fin (B + 1) × Finset (Fin (B + 1)), ⋃ _ : p.2 ⊆ {p.1},
        {ω | I ω = p.1} ∩ {ω | R ω = p.2} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨(I ω, R ω), h, rfl, rfl⟩
      · rintro ⟨p, h, h1, h2⟩
        rwa [h1, h2]
    rw [this]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => (hIm' _).inter (hRm' _)
  have h1 : ∀ᵐ ω ∂μ, (μ⟦Dᶜ|m⟧) ω ≤ (μ⟦{ω | R ω ⊆ {I ω}}|m⟧) ω :=
    condExp_mono (hint _ hD.compl) (hint _ hCm) (Eventually.of_forall
      (Set.indicator_le_indicator_of_subset (fun ω h => hfind ω h) fun _ => zero_le_one))
  have h2 := harm_after_draws (μ := μ) hm hm' {ω | R ω ⊆ {I ω} ∧ I ω ∈ S ω}ᶜ H hL.compl hH (fun _ => g) g
    measurable_const (fun _ => (abs_of_nonneg hg0).le)
    (by filter_upwards [hharm] with ω h3 h4; exact h3 (not_not.1 h4).2)
  rw [compl_compl] at h2
  have h3 : ∀ᵐ ω ∂μ, (μ⟦H ∩ Dᶜ|m⟧) ω ≤ (μ⟦H ∩ {ω | R ω ⊆ {I ω} ∧ I ω ∈ S ω}|m⟧) ω :=
    condExp_mono (hint _ (hH.inter hD.compl)) (hint _ (hH.inter (hm' _ hL))) (Eventually.of_forall
      (Set.indicator_le_indicator_of_subset (fun ω h => ⟨h.1, hfind ω h.2, hblind ω h.1⟩) fun _ => zero_le_one))
  have h4 := round_sealed_lot (μ := μ) (hm.trans hm') D H Set.univ hD B κ hκ0 hκ1 (fun _ => g) r hr (fun _ => hg) w hw0
    hw1 (by filter_upwards [h1, hclear] with ω h5 h6 _; exact h5.trans h6.le)
    (by
      filter_upwards [h3, h2, hlive] with ω h5 h6 h7 _
      rw [h7] at h6
      exact h5.trans h6)
  filter_upwards [h4] with ω h5
  exact h5 (Set.mem_univ ω)

/-- (helper) A test set and one live draw outside it, or a set of one more draw and a member of it: the same pairs. -/
theorem swap_live_test {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (f : Finset ι → ι → ℝ) :
    ∑ T ∈ powersetCard B univ, ∑ i ∈ univ \ T, f T i =
      ∑ U ∈ powersetCard (B + 1) univ, ∑ i ∈ U, f (U.erase i) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, Finset.mem_sdiff, mem_univ] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self i T⟩
  · rintro ⟨U, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, Finset.mem_sdiff, mem_univ] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, notMem_erase i U⟩
  · rintro ⟨T, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, Finset.mem_sdiff, mem_univ] at h
    simp [erase_insert h.2]
  · rintro ⟨U, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at h
    simp [insert_erase h.2]
  · rintro ⟨T, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, Finset.mem_sdiff, mem_univ] at h
    simp [erase_insert h.2]

/-- **A sealed choice of several live draws.** `A + B` draws are prepared, those of `S` blind in whatever way, and a
sealed choice, every set of `B` equally likely, makes `B` of them tests and `A` live. A blind test draw is found with
chance `κ`, independently. Then `κ B` times the expected share of the live draws that are blind, on the event that no
test finds a blind draw, is at most the chance that a test finds one. (Both sides carry the number of choices as a
common factor. With `A = 1` this is `sealed_lot` for blind draws that are fixed.) -/
theorem sealed_choice {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℕ) (hA : 1 ≤ A) (hN : Fintype.card ι = A + B)
    (S : Finset ι) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    κ * B * ∑ T ∈ powersetCard B univ, (1 - κ) ^ #(T ∩ S) * (#(S \ T) / A) ≤
      ∑ T ∈ powersetCard B univ, (1 - (1 - κ) ^ #(T ∩ S)) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  -- each side as a sum over the `B + 1` draws made of the tests and one live draw
  have h1 : ∑ T ∈ powersetCard B (univ : Finset ι), (1 - κ) ^ #(T ∩ S) * (#(S \ T) : ℝ) =
      ∑ U ∈ powersetCard (B + 1) (univ : Finset ι), (#(U ∩ S) : ℝ) * (1 - κ) ^ (#(U ∩ S) - 1) := by
    have h2 := swap_live_test B fun (T : Finset ι) (i : ι) => if i ∈ S then (1 - κ) ^ #(T ∩ S) else 0
    calc _ = ∑ T ∈ powersetCard B (univ : Finset ι), ∑ i ∈ univ \ T, if i ∈ S then (1 - κ) ^ #(T ∩ S) else 0 := by
          refine sum_congr rfl fun T _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext i; simp [and_comm]
      _ = _ := h2
      _ = _ := by
          refine sum_congr rfl fun U _ => ?_
          rw [← sum_filter, filter_mem_eq_inter]
          calc _ = ∑ i ∈ U ∩ S, (1 - κ) ^ (#(U ∩ S) - 1) := by
                refine sum_congr rfl fun i hi => ?_
                rw [erase_inter, card_erase_of_mem hi]
            _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h3 : (A : ℝ) * ∑ T ∈ powersetCard B (univ : Finset ι), (1 - (1 - κ) ^ #(T ∩ S)) =
      ∑ U ∈ powersetCard (B + 1) (univ : Finset ι), ((B + 1 - #(U ∩ S)) * (1 - (1 - κ) ^ #(U ∩ S)) +
        #(U ∩ S) * (1 - (1 - κ) ^ (#(U ∩ S) - 1))) := by
    have h2 := swap_live_test B fun (T : Finset ι) (_ : ι) => 1 - (1 - κ) ^ #(T ∩ S)
    calc _ = ∑ T ∈ powersetCard B (univ : Finset ι), ∑ _i ∈ univ \ T, (1 - (1 - κ) ^ #(T ∩ S)) := by
          rw [mul_sum]
          refine sum_congr rfl fun T hT => ?_
          have h4 : #(univ \ T) = A := by
            rw [card_sdiff_of_subset (subset_univ T), card_univ, hN, (mem_powersetCard.1 hT).2]; omega
          rw [sum_const, nsmul_eq_mul, h4]
      _ = _ := h2
      _ = _ := by
          refine sum_congr rfl fun U hU => ?_
          have h5 : (#(U \ S) : ℝ) = B + 1 - #(U ∩ S) := by
            have h6 := card_sdiff_add_card_inter U S
            rw [(mem_powersetCard.1 hU).2] at h6
            have h7 : (#(U \ S) : ℝ) + #(U ∩ S) = B + 1 := by exact_mod_cast h6
            linarith
          rw [← sum_sdiff (inter_subset_left : U ∩ S ⊆ U), sdiff_inter_self_left, ← h5]
          congr 1
          · calc _ = ∑ _i ∈ U \ S, (1 - (1 - κ) ^ #(U ∩ S)) := by
                  refine sum_congr rfl fun i hi => ?_
                  rw [erase_inter, erase_eq_of_notMem fun h => (mem_sdiff.1 hi).2 (mem_inter.1 h).2]
              _ = _ := by rw [sum_const, nsmul_eq_mul]
          · calc _ = ∑ _i ∈ U ∩ S, (1 - (1 - κ) ^ (#(U ∩ S) - 1)) := by
                  refine sum_congr rfl fun i hi => ?_
                  rw [erase_inter, card_erase_of_mem hi]
              _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine le_of_mul_le_mul_left ?_ hA0
  rw [h3]
  calc (A : ℝ) * (κ * B * ∑ T ∈ powersetCard B (univ : Finset ι), (1 - κ) ^ #(T ∩ S) * (#(S \ T) / A))
      = κ * B * ∑ T ∈ powersetCard B (univ : Finset ι), (1 - κ) ^ #(T ∩ S) * (#(S \ T) : ℝ) := by
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun T _ => ?_
        field_simp
    _ = ∑ U ∈ powersetCard (B + 1) (univ : Finset ι), κ * B * (#(U ∩ S) * (1 - κ) ^ (#(U ∩ S) - 1)) := by
        rw [h1, mul_sum]
    _ ≤ _ := sum_le_sum fun U hU => sealed_core κ hκ0 hκ1 B _
        ((card_le_card inter_subset_left).trans (mem_powersetCard.1 hU).2.le)

/-! ### 8. Independent rounds of one law, and the least bound -/

section Model

variable {S : Type*} [MeasurableSpace S]

/-- (definition) What is known before round `t` when the rounds' outcomes are all that is seen: the outcomes of rounds
`0, …, t − 1`. -/
def past (S : Type*) [MeasurableSpace S] : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) where
  seq t := ⨆ s ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → S => ω s) inferInstance
  mono' := fun _ _ h => biSup_mono fun _ hs => lt_of_lt_of_le hs h
  le' := fun _ => iSup₂_le fun s _ => (measurable_pi_apply s).comap_le

/-- (helper) The outcome of a round is known before the next. -/
theorem past_known (A : Set S) (hA : MeasurableSet A) (t : ℕ) : MeasurableSet[past S (t + 1)] {ω | ω t ∈ A} := by
  have h1 : MeasurableSpace.comap (fun ω : ℕ → S => ω t) inferInstance ≤ past S (t + 1) :=
    le_iSup₂_of_le (f := fun s (_ : s ∈ Set.Iio (t + 1)) =>
      MeasurableSpace.comap (fun ω : ℕ → S => ω s) inferInstance) t (Set.mem_Iio.2 (Nat.lt_succ_self t)) le_rfl
  exact h1 _ ⟨A, hA, rfl⟩

/-- (helper) A round's chances do not depend on the past. -/
theorem cond_past (ν : Measure S) [IsProbabilityMeasure ν] (A : Set S) (hA : MeasurableSet A) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν)⟦{ω | ω t ∈ A}|past S t⟧ =ᵐ[Measure.infinitePi fun _ : ℕ => ν]
      fun _ => ν.real A := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  have hind : iIndepFun (fun (s : ℕ) (ω : ℕ → S) => ω s) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ s => s) fun _ => measurable_id
  have h1 : Indep (⨆ s ∈ ({t} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → S => ω s) inferInstance)
      (⨆ s ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → S => ω s) inferInstance) P :=
    indep_iSup_of_disjoint (fun s => (measurable_pi_apply s).comap_le) hind.iIndep (by simp)
  rw [_root_.iSup_singleton] at h1
  have hAt : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → S => ω t) inferInstance] {ω : ℕ → S | ω t ∈ A} :=
    ⟨A, hA, rfl⟩
  have h2 := condExp_indep_eq (μ := P) (measurable_pi_apply t).comap_le ((past S).le t)
    (stronglyMeasurable_const.indicator hAt : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → S => ω t)
      inferInstance] ({ω : ℕ → S | ω t ∈ A}.indicator fun _ => (1 : ℝ))) h1
  refine h2.trans (Eventually.of_forall fun _ => ?_)
  have hAm : MeasurableSet {ω : ℕ → S | ω t ∈ A} := measurable_pi_apply t hA
  simp only
  rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def]
  congr 1
  have h3 := Measure.infinitePi_map_eval (fun _ : ℕ => ν) t
  rw [← h3, Measure.map_apply (measurable_pi_apply t) hA]
  rfl

/-- (helper) The first round whose outcome lies in `Q` has it in `E` with chance `ν E / ν Q`. -/
theorem first_value (ν : Measure S) [IsProbabilityMeasure ν] (E Q : Set S) (hE : MeasurableSet E)
    (hQ : MeasurableSet Q) (hEQ : E ⊆ Q) :
    (Measure.infinitePi fun _ : ℕ => ν) {ω | ∃ t, ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} = ν E / ν Q := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  set A : ℕ → Set (ℕ → S) := fun t => {ω | ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} with hA
  have hAeq : ∀ t, A t = ((range (t + 1) : Finset ℕ) : Set ℕ).pi fun s => if s = t then E else Qᶜ := by
    intro t
    ext ω
    simp only [hA, Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨h1, h2⟩ s (hs | rfl)
      · rw [ite_eq_right hs.ne]; exact h2 s hs
      · simpa using h1
    · intro h
      refine ⟨by simpa using h t (Or.inr rfl), fun s hs => ?_⟩
      have := h s (Or.inl hs)
      rwa [ite_eq_right hs.ne] at this
  have hset : ∀ s t : ℕ, MeasurableSet (if s = t then E else Qᶜ) := fun s t => by
    split_ifs
    · exact hE
    · exact hQ.compl
  have hAm : ∀ t, MeasurableSet (A t) := fun t => by
    rw [hAeq t]; exact MeasurableSet.pi (Set.to_countable _) fun s _ => hset s t
  have hval : ∀ t, P (A t) = ν Qᶜ ^ t * ν E := by
    intro t
    rw [hAeq t, hP, Measure.infinitePi_pi _ fun s _ => hset s t, prod_range_succ]
    simp only [ite_true]
    congr 1
    rw [prod_congr rfl fun s hs => by rw [ite_eq_right (mem_range.1 hs).ne], prod_const, card_range]
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    have hlt : ∀ s t : ℕ, s < t → Disjoint (A s) (A t) := by
      intro s t hst
      rw [Set.disjoint_left]
      exact fun ω hs ht => ht.2 s hst (hEQ hs.1)
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact hlt s t h
    · exact (hlt t s h).symm
  have hU : {ω : ℕ → S | ∃ t, ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} = ⋃ t, A t := by ext ω; simp [hA]
  rw [hU, measure_iUnion hdisj hAm]
  simp only [hval]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, prob_compl_eq_one_sub hQ,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

end Model

/-- (definition) One coin: `true` with chance `p`. -/
noncomputable def coin (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

instance coin_prob (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]
  simp

/-- (helper) The chance of `true`. -/
theorem coin_true (p : unitInterval) : coin p {true} = ENNReal.ofReal p := by
  simp [coin]

/-- (helper) The chance of `false`. -/
theorem coin_false (p : unitInterval) : coin p {false} = ENNReal.ofReal (1 - p) := by
  simp [coin]

/-- (definition) Independent rounds of one law. An outcome is a pair: whether a test draw of the round was blind, which
has chance `d`, and whether the round's live work would harm through a blind round, which has chance `h`,
independently. -/
noncomputable def rounds (d h : unitInterval) : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ => (coin d).prod (coin h)

instance rounds_prob (d h : unitInterval) : IsProbabilityMeasure (rounds d h) := by
  unfold rounds; infer_instance

/-- (definition) The event that a test draw of round `t` was blind. -/
def blindIn (t : ℕ) : Set (ℕ → Bool × Bool) := {ω | (ω t).1 = true}

/-- (definition) The event that the live work of round `t` harms through a blind round, if it runs. -/
def harmIn (t : ℕ) : Set (ℕ → Bool × Bool) := {ω | (ω t).2 = true}

/-- (helper) A find of round `t` is known before round `t + 1`. -/
theorem blindIn_known (t : ℕ) : MeasurableSet[past (Bool × Bool) (t + 1)] (blindIn t) := by
  exact past_known {p : Bool × Bool | p.1 = true} (Set.toFinite _).measurableSet t

/-- (helper) A harm of round `t` is known before round `t + 1`. -/
theorem harmIn_known (t : ℕ) : MeasurableSet[past (Bool × Bool) (t + 1)] (harmIn t) := by
  exact past_known {p : Bool × Bool | p.2 = true} (Set.toFinite _).measurableSet t

/-- (helper) The chances of one round. -/
theorem pair_chance (d h : unitInterval) :
    ((coin d).prod (coin h)).real {p | p.1 = true} = d ∧
    ((coin d).prod (coin h)).real {p | p.1 = true}ᶜ = 1 - d ∧
    ((coin d).prod (coin h)).real {p | p.2 = true} = h ∧
    ((coin d).prod (coin h)).real ({p | p.2 = true} ∩ {p | p.1 = true}ᶜ) = h * (1 - d) := by
  have h1 : {p : Bool × Bool | p.1 = true} = {true} ×ˢ Set.univ := by ext p; simp
  have h2 : {p : Bool × Bool | p.1 = true}ᶜ = {false} ×ˢ Set.univ := by ext p; simp
  have h3 : {p : Bool × Bool | p.2 = true} = Set.univ ×ˢ {true} := by ext p; simp
  have h4 : {p : Bool × Bool | p.2 = true} ∩ {p | p.1 = true}ᶜ = {false} ×ˢ {true} := by
    ext p; simp [and_comm, Prod.ext_iff]
  have hd : 0 ≤ 1 - (d : ℝ) := by linarith [d.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, measureReal_def, Measure.prod_prod, coin_true, measure_univ, mul_one, ENNReal.toReal_ofReal d.2.1]
  · rw [h2, measureReal_def, Measure.prod_prod, coin_false, measure_univ, mul_one, ENNReal.toReal_ofReal hd]
  · rw [h3, measureReal_def, Measure.prod_prod, coin_true, measure_univ, one_mul, ENNReal.toReal_ofReal h.2.1]
  · rw [h4, measureReal_def, Measure.prod_prod, coin_true, coin_false, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd,
      ENNReal.toReal_ofReal h.2.1, mul_comm]

/-- (helper) The chance of a find, given the past. -/
theorem rounds_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦blindIn t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (d : ℝ) := by
  have h1 := cond_past ((coin d).prod (coin h)) {p | p.1 = true} (Set.toFinite _).measurableSet t
  rw [(pair_chance d h).1] at h1
  exact h1

/-- (helper) The chance of no find, given the past. -/
theorem rounds_none_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => 1 - (d : ℝ) := by
  have h1 := cond_past ((coin d).prod (coin h)) {p | p.1 = true}ᶜ (Set.toFinite _).measurableSet t
  rw [(pair_chance d h).2.1] at h1
  exact h1

/-- (helper) The chance of a harm, given the past. -/
theorem rounds_harm (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (h : ℝ) := by
  have h1 := cond_past ((coin d).prod (coin h)) {p | p.2 = true} (Set.toFinite _).measurableSet t
  rw [(pair_chance d h).2.2.1] at h1
  exact h1

/-- (helper) The chance of a harm with no find, given the past. -/
theorem rounds_harm_none_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (h : ℝ) * (1 - d) := by
  have h1 := cond_past ((coin d).prod (coin h)) ({p | p.2 = true} ∩ {p | p.1 = true}ᶜ) (Set.toFinite _).measurableSet t
  rw [(pair_chance d h).2.2.2] at h1
  exact h1

/-- **The chance exactly, in independent rounds of one law.** If a round's tests find the checks blind with chance `d`
and its live work harms with chance `h`, independently, the chance that a harm ever comes before a find is
`h (1 − d) / (d + h (1 − d))`. -/
theorem rounds_value (d h : unitInterval) :
    rounds d h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} =
      ENNReal.ofReal (h * (1 - d) / (d + h * (1 - d))) := by
  have he0 : 0 ≤ (h : ℝ) * (1 - d) := mul_nonneg h.2.1 (by linarith [d.2.2])
  set E : Set (Bool × Bool) := {p | p.2 = true} ∩ {p | p.1 = true}ᶜ with hE
  set Q : Set (Bool × Bool) := {p | p.1 = true} ∪ E with hQ
  have hEm : MeasurableSet E := (Set.toFinite _).measurableSet
  have hQm : MeasurableSet Q := (Set.toFinite _).measurableSet
  have hset : {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} =
      {ω : ℕ → Bool × Bool | ∃ t, ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} := by
    ext ω
    constructor
    · intro hω
      classical
      have hsp := Nat.find_spec hω
      refine ⟨Nat.find hω, ⟨hsp.1, hsp.2 _ le_rfl⟩, fun s hs hQs => ?_⟩
      rcases hQs with h1 | h1
      · exact hsp.2 s hs.le h1
      · exact Nat.find_min hω hs ⟨h1.1, fun k hk => hsp.2 k (hk.trans hs.le)⟩
    · rintro ⟨t, ht, hs⟩
      refine ⟨t, ht.1, fun s hst => ?_⟩
      rcases hst.lt_or_eq with h1 | rfl
      · exact fun h2 => hs s h1 (Or.inl h2)
      · exact ht.2
  have hEv : ((coin d).prod (coin h)) E = ENNReal.ofReal (h * (1 - d)) := by
    rw [← (pair_chance d h).2.2.2, ofReal_measureReal]
  have hQv : ((coin d).prod (coin h)) Q = ENNReal.ofReal (d + h * (1 - d)) := by
    rw [hQ, measure_union (disjoint_compl_right.mono_right Set.inter_subset_right) hEm, hEv,
      ENNReal.ofReal_add d.2.1 (mul_nonneg h.2.1 (by linarith [d.2.2])),
      ← ofReal_measureReal (s := {p : Bool × Bool | p.1 = true}), (pair_chance d h).1]
  rw [hset, rounds, first_value _ E Q hEm hQm Set.subset_union_right, hEv, hQv]
  rcases (add_nonneg d.2.1 he0).eq_or_lt with h0 | h0
  · have h1 : (h : ℝ) * (1 - d) = 0 := by linarith [d.2.1]
    rw [h1]; simp
  · rw [ENNReal.ofReal_div_of_pos h0]

/-- **How long a start lasts.** In the same rounds, the expected number of rounds worked before a test finds the checks
blind is `(1 − d) / d`. -/
theorem rounds_worked (d h : unitInterval) (hd : 0 < (d : ℝ)) :
    ∫⁻ ω, ∑' t, {ω | ∀ s ≤ t, ω ∉ blindIn s}.indicator (fun _ => 1) ω ∂(rounds d h) =
      ENNReal.ofReal ((1 - d) / d) := by
  have hq0 : 0 ≤ 1 - (d : ℝ) := by linarith [d.2.2]
  have hset : ∀ t : ℕ, {ω : ℕ → Bool × Bool | ∀ s ≤ t, ω ∉ blindIn s} =
      ((range (t + 1) : Finset ℕ) : Set ℕ).pi fun _ => {p | p.1 = true}ᶜ := by
    intro t
    ext ω
    simp [blindIn, Set.mem_pi]
  have hm : ∀ t : ℕ, MeasurableSet {ω : ℕ → Bool × Bool | ∀ s ≤ t, ω ∉ blindIn s} := fun t => by
    rw [hset t]; exact MeasurableSet.pi (Set.to_countable _) fun _ _ => (Set.toFinite _).measurableSet
  have hv : ∀ t : ℕ, rounds d h {ω | ∀ s ≤ t, ω ∉ blindIn s} = ENNReal.ofReal (1 - d) ^ (t + 1) := by
    intro t
    rw [hset t, rounds, Measure.infinitePi_pi _ fun _ _ => (Set.toFinite _).measurableSet, prod_const, card_range,
      ← ofReal_measureReal, (pair_chance d h).2.1]
  rw [lintegral_tsum fun t => (measurable_const.indicator (hm t)).aemeasurable]
  simp only [lintegral_indicator_const (hm _), one_mul, hv, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0, sub_sub_cancel,
    ← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le), inv_mul_eq_div]

/-- (definition) The chance that at least one of `B` independent draws is blind, each blind with chance `x`. -/
def anyBlind (B : ℕ) (x : unitInterval) : unitInterval :=
  ⟨1 - (1 - x) ^ B, by
    have h0 : (0 : ℝ) ≤ 1 - x := by linarith [x.2.2]
    have h1 : (1 - (x : ℝ)) ^ B ≤ 1 := pow_le_one₀ h0 (by linarith [x.2.1])
    exact ⟨by linarith, by linarith [pow_nonneg h0 B]⟩⟩

/-- (helper) A union bound. -/
theorem anyBlind_le (B : ℕ) (x : unitInterval) : (anyBlind B x : ℝ) ≤ B * x := by
  have h1 := one_add_mul_le_pow (a := -(x : ℝ)) (by linarith [x.2.2]) B
  have h2 : (anyBlind B x : ℝ) = 1 - (1 - x) ^ B := rfl
  rw [h2, sub_eq_add_neg (1 : ℝ) x]
  linarith

/-- (helper) A round whose tests find with chance at most `b x` and whose work harms with chance `g x` comes near
`g / (b + g)` for small `x`. -/
theorem rounds_value_gt (d h : unitInterval) (b g x c : ℝ) (hb : 0 ≤ b) (hg : 0 < g) (hx0 : 0 < x)
    (hh : (h : ℝ) = g * x) (hd : (d : ℝ) ≤ b * x) (hc : 0 ≤ c) (hx : (b + g) * (b * x) < g - c * (b + g)) :
    ENNReal.ofReal c < rounds d h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  have hbx : 0 ≤ b * x := by positivity
  have hbg : 0 < b + g := by linarith
  have hbx1 : b * x < 1 := by
    by_contra h1
    push Not at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hbg.le, mul_nonneg hc hbg.le]
  have hc1 : c < 1 := by
    by_contra h1
    push Not at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hbg.le, mul_nonneg hbg.le hbx]
  have he : g * x * (1 - b * x) ≤ h * (1 - d) := by
    rw [hh]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he0 : 0 < (h : ℝ) * (1 - d) := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) he
  have hden : 0 < (d : ℝ) + h * (1 - d) := by linarith [d.2.1]
  rw [rounds_value, ENNReal.ofReal_lt_ofReal_iff (div_pos he0 hden), lt_div_iff₀ hden]
  have h1 : c * (b * x) < g * x * (1 - b * x) * (1 - c) := by
    have h2 : 0 < x * (g - c * (b + g) - g * (1 - c) * (b * x)) := by
      refine mul_pos hx0 ?_
      have h3 : g * (1 - c) * (b * x) ≤ (b + g) * (b * x) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hg.le hc]) hbx
      linarith
    nlinarith [h2]
  have h4 : c * d ≤ c * (b * x) := mul_le_mul_of_nonneg_left hd hc
  have h5 := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1 - c)
  nlinarith [h1, h4, h5]

/-- (helper) A chance small enough for `rounds_value_gt`. -/
theorem small_chance (b g c : ℝ) (hb : 0 ≤ b) (hg : 0 < g) (hc : c < g / (b + g)) :
    ∃ x : unitInterval, 0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧ (b + g) * (b * x) < g - c * (b + g) := by
  have hbg : 0 < b + g := by linarith
  have hδ : 0 < g - c * (b + g) := by linarith [(lt_div_iff₀ hbg).1 hc]
  set δ := g - c * (b + g) with hδd
  have hK : 0 < 2 * ((b + g) * b + δ) := by positivity
  have h1 : δ / (2 * ((b + g) * b + δ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    nlinarith [mul_nonneg hbg.le hb]
  refine ⟨⟨δ / (2 * ((b + g) * b + δ)), by positivity, by linarith⟩, by positivity, ?_, ?_⟩
  · simp only; linarith
  · simp only
    calc (b + g) * (b * (δ / (2 * ((b + g) * b + δ)))) = δ * (((b + g) * b) / (2 * ((b + g) * b + δ))) := by ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hK).2 (by nlinarith [mul_nonneg hbg.le hb])) hδ
      _ = δ := mul_one δ

/-- **No smaller bound.** For every `c` below `g / (κ B + g)`, which is `r / (1 + r)` at `r = g / (κ B)`, there is a
chance `x`, the same in every round, for which the premises of case (i) hold with equality and the chance of a harm
through a blind draw, ever, exceeds `c`. So the charge `r` is at most `1 + r` times the least possible, and a bound
that holds at every `x` cannot fall faster than the number of test draws a round. -/
theorem least_bound (B : ℕ) (κ g : unitInterval) (hg : 0 < (g : ℝ)) (c : ℝ) (hc : c < g / (κ * B + g)) :
    ∃ x : unitInterval, 0 < (x : ℝ) ∧
      (∀ t, (rounds (anyBlind B (κ * x)) (g * x))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (κ * x)) (g * x)] fun _ => (1 - κ * (x : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B (κ * x)) (g * x))⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (κ * x)) (g * x)] fun _ => g * x * (1 - κ * (x : ℝ)) ^ B) ∧
      ENNReal.ofReal c < rounds (anyBlind B (κ * x)) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  have hb : (0 : ℝ) ≤ κ * B := mul_nonneg κ.2.1 (Nat.cast_nonneg B)
  have hc' : max c 0 < g / (κ * B + g) := max_lt hc (by positivity)
  obtain ⟨x, hx0, _, hx⟩ := small_chance (κ * B) g (max c 0) hb hg hc'
  have h1 : 1 - (anyBlind B (κ * x) : ℝ) = (1 - κ * (x : ℝ)) ^ B := by
    have : (anyBlind B (κ * x) : ℝ) = 1 - (1 - ((κ * x : unitInterval) : ℝ)) ^ B := rfl
    rw [this, sub_sub_cancel, Set.Icc.coe_mul]
  refine ⟨x, hx0, fun t => ?_, fun t => ?_, ?_⟩
  · simpa only [h1] using rounds_none_blind (anyBlind B (κ * x)) (g * x) t
  · simpa only [h1, Set.Icc.coe_mul] using rounds_harm_none_blind (anyBlind B (κ * x)) (g * x) t
  · refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left c 0))
      (rounds_value_gt _ _ (κ * B) g x (max c 0) hb hg hx0 (Set.Icc.coe_mul g x) ?_ (le_max_right c 0) hx)
    refine (anyBlind_le B (κ * x)).trans (le_of_eq ?_)
    rw [Set.Icc.coe_mul]; ring

/-! ### 9. The worked figures -/

/-- **Worked: ten test draws a round.** In the worked round of Section 10 the work is `29.04` units and a hostile party
holds six of every hundred, at potency `γ = 1/1000`, so `g = 6 × 10⁻⁵ × 29.04`. With ten test draws before each round
and a stop at the first blind one, the chance of a harm through a blind round, ever, is at most `1.7424 × 10⁻⁴`. -/
theorem worked_ten_draws [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (g : ℝ) (hg : g = 1 / 1000 * (6 / 100) * (2904 / 100))
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ 10)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (17424 / 10 ^ 8) := by
  refine (blind_race F D H hD hH x hx 10 (by norm_num) g (by rw [hg]; norm_num) hdraws hharm).trans (le_of_eq ?_)
  rw [hg]; norm_num

/-- **Worked: the cap of Section 10 exactly.** The round is charged `L / 100` with `γ = 1/1000`, six hostile units, the
escape chance `ι = 1/100 + (99/100) (77/500)²`, and own hazard `U = 1.09 × 10⁻⁴`, so the common cap is
`θ = (L / 100) / (6 γ ι + U)`: work of `29.04` units, `g = 1.7426 × 10⁻³`, and a start at ten draws a round costs
`1.7426 × 10⁻⁴`, less than two percent of `L = 9/1000`; 51 such starts cost less than `L`, and 52 more. With one draw a
round a start costs `1.7426 × 10⁻³`, and with ten graded one round late `1.9169 × 10⁻³`. Independent misses and own
hazard still cost `f = 7.30 × 10⁻⁵` a round, and `L` pays for 120 rounds with one start, and not for 121. -/
theorem worked_cap (γ ι U L θ g f : ℝ) (hγ : γ = 1 / 1000) (hι : ι = 1 / 100 + 99 / 100 * (77 / 500) ^ 2)
    (hU : U = 109 / 10 ^ 6) (hL : L = 9 / 1000) (hθ : θ = L / 100 / (γ * ι * 6 + U)) (hg : g = γ * 6 * θ)
    (hf : f = θ * (γ * 6 * (77 / 500) ^ 2 + U)) :
    (2904 / 100 < 100 * θ ∧ 100 * θ < 2905 / 100) ∧ (17425 / 10 ^ 7 < g ∧ g < 17427 / 10 ^ 7) ∧
      g / 10 < 2 / 100 * L ∧ (51 * (g / 10) < L ∧ L < 52 * (g / 10)) ∧
      (19168 / 10 ^ 7 < g / 10 + 1 * (g * 1) ∧ g / 10 + 1 * (g * 1) < 19170 / 10 ^ 7) ∧
      (7298 / 10 ^ 8 < f ∧ f < 7300 / 10 ^ 8) ∧ (g / 10 + 120 * f ≤ L ∧ L < g / 10 + 121 * f) := by
  subst hγ hι hU hL
  norm_num at hθ
  subst hθ
  norm_num at hg hf
  subst hg hf
  norm_num

/-- **Worked: the charge of a start.** At ten test draws a round, work of `29.04` units costs `1.7424 × 10⁻⁴` a start
and full service `6 × 10⁻⁴`; at one draw a round they cost `1.7424 × 10⁻³` and `6 × 10⁻³`, both below `L = 9/1000`.
Were nothing else charged, `L` would cover 51 starts of the first kind and not 52. -/
theorem worked_race (γ share L : ℝ) (hγ : γ = 1 / 1000) (hs : share = 6 / 100) (hL : L = 9 / 1000) :
    γ * share * (2904 / 100) / 10 = 17424 / 10 ^ 8 ∧ γ * share * 100 / 10 = 6 / 10 ^ 4 ∧
    γ * share * (2904 / 100) / 1 = 17424 / 10 ^ 7 ∧ γ * share * 100 / 1 = 6 / 10 ^ 3 ∧ (6 / 10 ^ 3 : ℝ) < L ∧
    L / 52 < 17424 / 10 ^ 8 ∧ 17424 / 10 ^ 8 < L / 51 := by
  subst hγ hs hL
  norm_num

/-- **Worked: restarts within the allowance.** Were nothing else charged, `L = 9/1000` would pay for 50 restarts at
work `29.04` and not for 51, and for 14 restarts at full service exactly. -/
theorem worked_restarts (g G L : ℝ) (hg : g = 1 / 1000 * (6 / 100) * (2904 / 100))
    (hG : G = 1 / 1000 * (6 / 100) * 100) (hL : L = 9 / 1000) :
    (((50 : ℕ) : ℝ) + 1) * (g / 10) ≤ L ∧ L < (((51 : ℕ) : ℝ) + 1) * (g / 10) ∧
      (((14 : ℕ) : ℝ) + 1) * (G / 10) = L := by
  subst hg hG hL
  norm_num

/-- **Worked: tests graded one round late.** At ten draws a round and work `29.04`: if a draw is blind with chance at
most `1/100`, the bound rises from `1.7424 × 10⁻⁴` to `1.91664 × 10⁻⁴` (sharply, to between `1.822` and
`1.823 × 10⁻⁴`); if nothing bounds that chance, to `1.91664 × 10⁻³` (sharply, `1.7424 × 10⁻³`), eleven times as much.
-/
theorem worked_late (g c : ℝ) (hg : g = 1 / 1000 * (6 / 100) * (2904 / 100)) (hc : c = 1 / 100) :
    g / 10 + g * c = 191664 / 10 ^ 9 ∧ 1822 / 10 ^ 7 < g * (c / (1 - (1 - c) ^ 10)) ∧
      g * (c / (1 - (1 - c) ^ 10)) < 1823 / 10 ^ 7 ∧ g / 10 + g * 1 = 191664 / 10 ^ 8 ∧
      g / 10 + g * 1 = 11 * (g / 10) ∧ g * (1 / (1 - (1 - 1) ^ 10)) = 17424 / 10 ^ 7 := by
  subst hg hc
  norm_num

/-- **Worked: how long steady work goes on.** With ten test draws a round and a draw blind with chance `x`, a start
lasts `(1 − x) ^ 10 / (1 − (1 − x) ^ 10)` rounds on average (`rounds_worked`): about `9.5` rounds at `x = 1/100`,
`99.5` at `1/1000`, and `999.5` at `1/10000`; over 51 starts, `482`, `5072`, and `50972`, each to the nearest round.
`L` pays for that many starts only if nothing else is charged; in the worked round independent misses and own hazard,
charged by the round, end the work much sooner. -/
theorem worked_rounds (w : ℝ → ℝ) (hw : ∀ x, w x = (1 - x) ^ 10 / (1 - (1 - x) ^ 10)) :
    |w (1 / 100) - 95 / 10| < 5 / 100 ∧ |w (1 / 1000) - 995 / 10| < 5 / 100 ∧
      |w (1 / 10000) - 9995 / 10| < 5 / 100 ∧ |51 * w (1 / 100) - 482| < 1 / 2 ∧
      |51 * w (1 / 1000) - 5072| < 1 / 2 ∧ |51 * w (1 / 10000) - 50972| < 1 / 2 := by
  simp only [hw, abs_lt]
  norm_num

/-- **Worked: planted units for own hazard.** One configuration costs at most `L / 2 = 9/2000` for all time at `223`
planted units for each live one if a planted unit errs as often as a live one does severe harm (`K = 1`), not at `222`,
and at one for four if it errs a thousand times as often. -/
theorem worked_own_hazard :
    (1 : ℝ) / (1 * 223) ≤ 9 / 2000 ∧ (9 : ℝ) / 2000 < 1 / (1 * 222) ∧ (1 : ℝ) / (1000 * (1 / 4)) ≤ 9 / 2000 := by
  norm_num

end Veil.BlindRace
