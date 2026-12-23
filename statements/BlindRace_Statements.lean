/-
veil: release 56, the race of the blind round: one charge for the harm of every blind round (Proposition 8.13). STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/BlindRace.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- **The inequality.** For `B ≥ 1` and every `x ≤ 1`, `x (1 − x) ^ B ≤ (1 / B) (1 − (1 − x) ^ B)`: the chance that `B`
draws are clear and the next is blind is at most `1 / B` times the chance that one of the `B` is blind. -/
theorem harm_le_stop (B : ℕ) (hB : 1 ≤ B) (x : ℝ) (hx1 : x ≤ 1) :
    x * (1 - x) ^ B ≤ 1 / B * (1 - (1 - x) ^ B) := by
  sorry

/-- (helper) The chance of a find rises more slowly than `x`: `x / c` is at most the ratio of the two chances of a
find. -/
theorem chance_le_stop (B : ℕ) (x c : ℝ) (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc1 : c ≤ 1) :
    x * (1 - (1 - c) ^ B) ≤ c * (1 - (1 - x) ^ B) := by
  sorry

/-- (helper) The rate of a round whose tests are graded after it, at the largest chance `c`, is at most
`1 / B + (1 − 1 / B) c`. -/
theorem late_rate_le (B : ℕ) (hB : 1 ≤ B) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c / (1 - (1 - c) ^ B) ≤ 1 / B + (1 - 1 / B) * c := by
  sorry

/-! ### 2. The race, for any conditional bounds -/

/-- (definition) The number of rounds before round `t` whose tests found the checks blind. -/
noncomputable def stopsBefore (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℕ := ∑ s ∈ range t, (D s).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) One more round. -/
theorem stopsBefore_succ (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) :
    stopsBefore D (t + 1) ω = stopsBefore D t ω + (D t).indicator (fun _ => 1) ω := by
  sorry

omit mΩ in
/-- (helper) The count of finds does not fall. -/
theorem stopsBefore_mono (D : ℕ → Set Ω) (ω : Ω) : Monotone fun t => stopsBefore D t ω := by
  sorry

omit mΩ in
/-- (helper) No find so far. -/
theorem stopsBefore_eq_zero (D : ℕ → Set Ω) (t : ℕ) (ω : Ω) : stopsBefore D t ω = 0 ↔ ∀ s < t, ω ∉ D s := by
  sorry

/-- (helper) The count of finds before round `t` is known before round `t`. -/
theorem measurable_stopsBefore (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (t : ℕ) : Measurable[F t] (stopsBefore D t) := by
  sorry

/-- (helper) A bound that holds almost surely on a set bounds the integrals over the set. -/
theorem setIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (J : Set Ω) (hJ : MeasurableSet J) (r : ℝ)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ ω ∂μ, ω ∈ J → f ω ≤ r * g ω) :
    ∫ ω in J, f ω ∂μ ≤ r * ∫ ω in J, g ω ∂μ := by
  sorry

/-- (helper) If on an event `J` of the past the conditional chance of `E` is at most `r` times that of `D`, then
`E ∩ J` has chance at most `r` times that of `D ∩ J`. -/
theorem inter_le_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E D J : Set Ω)
    (hE : MeasurableSet E) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω) : μ (E ∩ J) ≤ ENNReal.ofReal r * μ (D ∩ J) := by
  sorry

/-- (helper) Events that agree on a part of the past have the same chance there. -/
theorem cond_local {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (A C J : Set Ω)
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hJ : MeasurableSet[m] J) (h : A ∩ J = C ∩ J) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦A|m⟧) ω = (μ⟦C|m⟧) ω := by
  sorry

omit mΩ in
/-- (helper) Events that exclude each other in order exclude each other. -/
theorem disjoint_rounds (A : ℕ → Set Ω) (h : ∀ s t : ℕ, s < t → Disjoint (A s) (A t)) :
    Pairwise (Function.onFun Disjoint A) := by
  sorry

/-- (helper) A start ends at most once. -/
theorem start_ends_once [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (j : ℕ) : ∑' t, μ (D t ∩ {ω | stopsBefore D t ω = j}) ≤ 1 := by
  sorry

/-- (helper) `M` starts end at most `M` times, in expectation too. -/
theorem stops_le_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (M : ℕ) : ∑' t, μ (D t ∩ {ω | stopsBefore D t ω < M}) ≤ M := by
  sorry

/-- **The race, in expected numbers.** Suppose that in every round in which one of `M` starts is at work, given the
past, the chance of a harm with no find is at most `r` times the chance of a find. Then the expected number of rounds
with such a harm, over all time, is at most `M r`, also when the work goes on after a harm that nobody has noticed. -/
theorem race_starts_mean [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    ∑' t, μ {ω | ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  sorry

/-- **The race over `M` starts (Proposition 8.13, "Starting again").** Work starts again after a find, in the same or
another configuration, until `M` starts are used. If in every round at work, given the past, the chance of a harm with
no find is at most `r` times the chance of a find, the chance that a harm ever comes is at most `M r`. The premise is
asked given everything before the round, the finds that ended earlier starts included: plants that a find has shown to
the adversary find less, and the premise then fails (`Veil.BlindRaceControls.reused_plants`). -/
theorem race_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  sorry

omit mΩ in
/-- (helper) A harm before the first find is a harm in the first of the starts. -/
theorem first_start (D H : ℕ → Set Ω) : {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} =
    {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < 1} := by
  sorry

/-- **The race.** Work stops for good at the first find. If in every round that the work reaches, given the past, the
chance of a harm with no find is at most `r` times the chance of a find, then the chance that a harm ever comes before
a find is at most `r`. -/
theorem race [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal r := by
  sorry

/-- (helper) A weight known from the past may be taken against the event or against its conditional chance. -/
theorem integral_mul_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Z ω * (μ⟦A|m⟧) ω ∂μ := by
  sorry

/-- (helper) One round of the race under a weight known from the past. -/
theorem weighted_round {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (E D : Set Ω)
    (hE : MeasurableSet E) (hD : MeasurableSet D) (r : ℝ)
    (h : ∀ᵐ ω ∂μ, Z ω ≠ 0 → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω) :
    ∫ ω, Z ω * E.indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ r * ∫ ω, Z ω * D.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
  sorry

/-- **The race over `M` starts, where a harm would be known.** If the premise of `race_starts` holds given also that no
harm has come yet, the chance that a harm ever comes is at most `1 − (1 / (1 + r)) ^ M`. -/
theorem race_starts_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (∀ s < t, ω ∈ H s → ω ∈ D s) →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (1 - (1 / (1 + r)) ^ M) := by
  sorry

/-- The bound of `race_starts_sharp` is at most `M r / (1 + r)`. -/
theorem starts_sharp_le (r : ℝ) (hr : 0 ≤ r) (M : ℕ) : 1 - (1 / (1 + r)) ^ M ≤ M * (r / (1 + r)) := by
  sorry

/-- **The race, where a harm would be known.** If the premise of `race` holds given also that no harm has come yet, the
chance that a harm ever comes before a find is at most `r / (1 + r)`. -/
theorem race_sharp [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} ≤ ENNReal.ofReal (r / (1 + r)) := by
  sorry

/-! ### 3. One round: the three cases of Proposition 8.13(d) -/

/-- (helper) A conditional chance is at least zero. -/
theorem cond_nonneg {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (E : Set Ω) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ⟦E|m⟧) ω := by
  sorry

/-- (helper) The conditional chances of an event and of its complement add up to one. -/
theorem cond_compl {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E : Set Ω) (hE : MeasurableSet E) : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω = 1 - (μ⟦Eᶜ|m⟧) ω := by
  sorry

/-- (helper) A ratio that holds given more holds given the past. -/
theorem ratio_of_finer {Ω : Type*} {m S mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ S)
    (hS : S ≤ mΩ) (E D J : Set Ω) (hJ : MeasurableSet[m] J) (r : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|S⟧) ω ≤ r * (μ⟦D|S⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  sorry

/-- (helper) The numbers of one round, independent draws. -/
theorem round_ratio (B : ℕ) (x κ g r p e : ℝ) (hx0 : 0 ≤ x) (hκ0 : 0 ≤ κ) (hκx : κ * x ≤ 1) (hr : 0 ≤ r)
    (hg : g ≤ r * (κ * B)) (hp0 : 0 ≤ p) (hp : p ≤ (1 - κ * x) ^ B) (he : e ≤ g * x * p) : e ≤ r * (1 - p) := by
  sorry

/-- (helper) A bound on the harm given no find, with the bound on the chance of no find. -/
theorem harm_and_clear {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (D H J : Set Ω) (y p : Ω → ℝ)
    (hy : ∀ ω, 0 ≤ y ω) (hdraws : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦Dᶜ|m⟧) ω ≤ p ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * (μ⟦Dᶜ|m⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * p ω := by
  sorry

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
  sorry

/-- (helper) The numbers of the sealed lot when `u` of `B + 1` draws are blind. -/
theorem sealed_core (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (B u : ℕ) (hu : u ≤ B + 1) :
    κ * B * (u * (1 - κ) ^ (u - 1)) ≤ (B + 1 - u) * (1 - (1 - κ) ^ u) + u * (1 - (1 - κ) ^ (u - 1)) := by
  sorry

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
  sorry

/-- **The sealed lot.** Whatever joins the `B + 1` draws, `κ B` times the chance that the work meets a blind draw and
no test finds one is at most the chance that a test finds one. -/
theorem sealed_lot (B : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : Finset (Fin (B + 1)) → ℝ) (hw0 : ∀ S, 0 ≤ w S)
    (hw1 : ∑ S, w S = 1) : κ * B * lotLive B κ w ≤ 1 - lotClear B κ w := by
  sorry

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
  sorry

/-- **One round, case (iii): draws that depend on each other in any way.** Given the past, a harm with no find has
chance at most `g x`, and a find has chance at least `κ x`, as when one test draw is blind at least as often as the
work's draw. If `g ≤ r κ`, the chance of a harm with no find is at most `r` times the chance of a find: the round
counts as one test draw, however many it has. -/
theorem round_any_dependence {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (D H J : Set Ω) (x κ g : Ω → ℝ)
    (hx : ∀ ω, 0 ≤ x ω) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ ω, g ω ≤ r * κ ω)
    (hfind : ∀ᵐ ω ∂μ, ω ∈ J → κ ω * x ω ≤ (μ⟦D|m⟧) ω) (hharm : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ g ω * x ω) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H ∩ Dᶜ|m⟧) ω ≤ r * (μ⟦D|m⟧) ω := by
  sorry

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
  sorry

/-- **The least over the kinds, under a sealed lot.** If the blind draws `S` are of different kinds, `j` found with
chance `κ j ≥ κ₀`, the tests (all but `i`) miss them all with chance at most `(1 − κ₀)` to their number. So `lotClear`
and `lotLive` at the least chance bound the two chances that `round_sealed_lot` asks for. -/
theorem lot_kinds {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (κ : ι → ℝ) (κ₀ : ℝ) (hκ : ∀ j, κ₀ ≤ κ j)
    (hκ1 : ∀ j, κ j ≤ 1) : ∏ j ∈ S.erase i, (1 - κ j) ≤ (1 - κ₀) ^ #(S.erase i) := by
  sorry

/-! ### 4. Proposition 8.13, the race of the blind round -/

/-- (helper) That the work is still running is known before the round. -/
theorem running_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (t : ℕ) :
    MeasurableSet[F t] {ω | ∀ s < t, ω ∉ D s} := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (helper) The rounds sorted by the start they belong to. -/
theorem tsum_le_slices (D E : ℕ → Set Ω) :
    ∑' t, μ (E t) ≤ ∑' j, ∑' t, μ (E t ∩ {ω | stopsBefore D t ω = j}) := by
  sorry

/-- **A charge of its own for each start.** Let the `j`-th start (counted from 0) keep the chance of a harm with no
find at most `r j` times the chance of a find. Then the chance that a harm ever comes, over any number of starts, is at
most the sum of the `r j`. Given everything before the round, as in `race_starts`. -/
theorem race_slices [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r (stopsBefore D t ω) * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t} ≤ ∑' j, ENNReal.ofReal (r j) := by
  sorry

/-- **Any number of starts within a finite charge.** Work of one size goes on forever, with no limit on the restarts,
and each blind draw doubles the number of test draws a round, from `B`. The chance of a harm through a blind round,
ever, is at most `2 g / B`. Each start needs plants that the adversary has not seen, as in `blind_race_restarts`. -/
theorem doubled_draws [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - x t ω) ^ (B * 2 ^ stopsBefore D t ω))
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t} ≤ ENNReal.ofReal (2 * (g / B)) := by
  sorry

/-- **The charges of two parts add.** Harms of two kinds, each at most `r₁` or `r₂` times the chance of a find in every
round at work, come over `M` starts with chance at most `M (r₁ + r₂)`: the part of the common cause that is drawn for
each plant and the part that is drawn once a round, say. -/
theorem charges_add [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H₁ H₂ : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH₁ : ∀ t, MeasurableSet (H₁ t)) (hH₂ : ∀ t, MeasurableSet (H₂ t))
    (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (M : ℕ)
    (h₁ : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H₁ t ∩ (D t)ᶜ|F t⟧) ω ≤ r₁ * (μ⟦D t|F t⟧) ω)
    (h₂ : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H₂ t ∩ (D t)ᶜ|F t⟧) ω ≤ r₂ * (μ⟦D t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H₁ t ∪ H₂ t ∧ ω ∉ D t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (r₁ + r₂)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Tests graded late, where a harm would be known.** If the first premise of `late_grading` holds given also that no
harm has come yet, the chance of a harm, ever, is at most `r / (1 + r) + l a`. -/
theorem late_grading_known [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (r a : ℝ) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (l : ℕ)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s ∧ ω ∉ H s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ a * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal (r / (1 + r) + l * a) := by
  sorry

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
  sorry

/-- (helper) One round late, over `M` starts. -/
theorem late_slice [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ)
    (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g) (M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω < M → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (g * (c / (1 - (1 - κ * c) ^ B)))) := by
  sorry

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
  sorry

/-- The sharp bound of `late_grading_sharp` is at most `g / (κ B) + g c`: the charge of the race and one more round. -/
theorem late_rate_le_add (B : ℕ) (hB : 1 ≤ B) (c κ g : ℝ) (hc0 : 0 < c) (hκ0 : 0 < κ) (hκc : κ * c ≤ 1) (hg : 0 ≤ g) :
    g * (c / (1 - (1 - κ * c) ^ B)) ≤ g / (κ * B) + g * c := by
  sorry

/-- **One round late, with restarts.** With at most `M` restarts, tests graded one round late cost at most `(M + 1) (g
/ (κ B) + g c)`. The premises are asked again in each start, as in `blind_race_restarts`. -/
theorem late_grading_restarts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x : ℕ → Ω → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) c) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (B : ℕ)
    (hB : 1 ≤ B) (g : ℝ) (hg : 0 ≤ g) (M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ * x t ω) ^ B)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, stopsBefore D t ω ≤ M → (μ⟦H t|F t⟧) ω ≤ g * x t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ stopsBefore D t ω ≤ M} ≤ ENNReal.ofReal ((M + 1) * (g / (κ * B) + g * c)) := by
  sorry

/-! ### 7. Where the premises come from -/

/-- **From the round's order to the premise on harm.** The tests are graded first (`m'` knows their results) and the
live work runs then. If given the past and the tests, with no blind draw found, the chance of a harm is at most `y`, a
quantity of the past, then given the past the chance of a harm with no blind draw is at most `y` times the chance that
no draw is blind. With `y = g x` this is the premise on harm of `blind_race`. -/
theorem harm_after_draws {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m') (hm' : m' ≤ mΩ) (D H : Set Ω) (hD : MeasurableSet[m'] D) (hH : MeasurableSet H) (y : Ω → ℝ) (C : ℝ)
    (hym : Measurable[m] y) (hy : ∀ ω, |y ω| ≤ C) (h : ∀ᵐ ω ∂μ, ω ∉ D → (μ⟦H|m'⟧) ω ≤ y ω) :
    ∀ᵐ ω ∂μ, (μ⟦H ∩ Dᶜ|m⟧) ω ≤ y ω * (μ⟦Dᶜ|m⟧) ω := by
  sorry

/-- **Draw by draw.** If each of `B` test draws, given the past and the draws before it, all clear, finds the checks
blind with chance at least `x`, a quantity of the past, then given the past the chance that none does is at most
`(1 − x) ^ B`: the premise on the draws of `blind_race`, and with `κ x` for `x` that of `blind_race_independent`. -/
theorem draws_one_by_one [IsProbabilityMeasure μ] (G : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[G (i + 1)] (A i)) (x : Ω → ℝ) (hxm : Measurable[G 0] x)
    (hx : ∀ ω, x ω ∈ Set.Icc (0 : ℝ) 1) (B : ℕ)
    (h : ∀ i < B, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → x ω ≤ (μ⟦A i|G i⟧) ω) :
    ∀ᵐ ω ∂μ, (μ⟦{ω | ∀ i < B, ω ∉ A i}|G 0⟧) ω ≤ (1 - x ω) ^ B := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (helper) A test set and one live draw outside it, or a set of one more draw and a member of it: the same pairs. -/
theorem swap_live_test {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (f : Finset ι → ι → ℝ) :
    ∑ T ∈ powersetCard B univ, ∑ i ∈ univ \ T, f T i =
      ∑ U ∈ powersetCard (B + 1) univ, ∑ i ∈ U, f (U.erase i) i := by
  sorry

/-- **A sealed choice of several live draws.** `A + B` draws are prepared, those of `S` blind in whatever way, and a
sealed choice, every set of `B` equally likely, makes `B` of them tests and `A` live. A blind test draw is found with
chance `κ`, independently. Then `κ B` times the expected share of the live draws that are blind, on the event that no
test finds a blind draw, is at most the chance that a test finds one. (Both sides carry the number of choices as a
common factor. With `A = 1` this is `sealed_lot` for blind draws that are fixed.) -/
theorem sealed_choice {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℕ) (hA : 1 ≤ A) (hN : Fintype.card ι = A + B)
    (S : Finset ι) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    κ * B * ∑ T ∈ powersetCard B univ, (1 - κ) ^ #(T ∩ S) * (#(S \ T) / A) ≤
      ∑ T ∈ powersetCard B univ, (1 - (1 - κ) ^ #(T ∩ S)) := by
  sorry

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
  sorry

/-- (helper) A round's chances do not depend on the past. -/
theorem cond_past (ν : Measure S) [IsProbabilityMeasure ν] (A : Set S) (hA : MeasurableSet A) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν)⟦{ω | ω t ∈ A}|past S t⟧ =ᵐ[Measure.infinitePi fun _ : ℕ => ν]
      fun _ => ν.real A := by
  sorry

/-- (helper) The first round whose outcome lies in `Q` has it in `E` with chance `ν E / ν Q`. -/
theorem first_value (ν : Measure S) [IsProbabilityMeasure ν] (E Q : Set S) (hE : MeasurableSet E)
    (hQ : MeasurableSet Q) (hEQ : E ⊆ Q) :
    (Measure.infinitePi fun _ : ℕ => ν) {ω | ∃ t, ω t ∈ E ∧ ∀ s < t, ω s ∉ Q} = ν E / ν Q := by
  sorry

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
  sorry

/-- (helper) The chance of `false`. -/
theorem coin_false (p : unitInterval) : coin p {false} = ENNReal.ofReal (1 - p) := by
  sorry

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
  sorry

/-- (helper) A harm of round `t` is known before round `t + 1`. -/
theorem harmIn_known (t : ℕ) : MeasurableSet[past (Bool × Bool) (t + 1)] (harmIn t) := by
  sorry

/-- (helper) The chances of one round. -/
theorem pair_chance (d h : unitInterval) :
    ((coin d).prod (coin h)).real {p | p.1 = true} = d ∧
    ((coin d).prod (coin h)).real {p | p.1 = true}ᶜ = 1 - d ∧
    ((coin d).prod (coin h)).real {p | p.2 = true} = h ∧
    ((coin d).prod (coin h)).real ({p | p.2 = true} ∩ {p | p.1 = true}ᶜ) = h * (1 - d) := by
  sorry

/-- (helper) The chance of a find, given the past. -/
theorem rounds_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦blindIn t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (d : ℝ) := by
  sorry

/-- (helper) The chance of no find, given the past. -/
theorem rounds_none_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => 1 - (d : ℝ) := by
  sorry

/-- (helper) The chance of a harm, given the past. -/
theorem rounds_harm (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (h : ℝ) := by
  sorry

/-- (helper) The chance of a harm with no find, given the past. -/
theorem rounds_harm_none_blind (d h : unitInterval) (t : ℕ) :
    (rounds d h)⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (h : ℝ) * (1 - d) := by
  sorry

/-- **The chance exactly, in independent rounds of one law.** If a round's tests find the checks blind with chance `d`
and its live work harms with chance `h`, independently, the chance that a harm ever comes before a find is
`h (1 − d) / (d + h (1 − d))`. -/
theorem rounds_value (d h : unitInterval) :
    rounds d h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} =
      ENNReal.ofReal (h * (1 - d) / (d + h * (1 - d))) := by
  sorry

/-- **How long a start lasts.** In the same rounds, the expected number of rounds worked before a test finds the checks
blind is `(1 − d) / d`. -/
theorem rounds_worked (d h : unitInterval) (hd : 0 < (d : ℝ)) :
    ∫⁻ ω, ∑' t, {ω | ∀ s ≤ t, ω ∉ blindIn s}.indicator (fun _ => 1) ω ∂(rounds d h) =
      ENNReal.ofReal ((1 - d) / d) := by
  sorry

/-- (definition) The chance that at least one of `B` independent draws is blind, each blind with chance `x`. -/
def anyBlind (B : ℕ) (x : unitInterval) : unitInterval :=
  ⟨1 - (1 - x) ^ B, by
    have h0 : (0 : ℝ) ≤ 1 - x := by linarith [x.2.2]
    have h1 : (1 - (x : ℝ)) ^ B ≤ 1 := pow_le_one₀ h0 (by linarith [x.2.1])
    exact ⟨by linarith, by linarith [pow_nonneg h0 B]⟩⟩

/-- (helper) A union bound. -/
theorem anyBlind_le (B : ℕ) (x : unitInterval) : (anyBlind B x : ℝ) ≤ B * x := by
  sorry

/-- (helper) A round whose tests find with chance at most `b x` and whose work harms with chance `g x` comes near
`g / (b + g)` for small `x`. -/
theorem rounds_value_gt (d h : unitInterval) (b g x c : ℝ) (hb : 0 ≤ b) (hg : 0 < g) (hx0 : 0 < x)
    (hh : (h : ℝ) = g * x) (hd : (d : ℝ) ≤ b * x) (hc : 0 ≤ c) (hx : (b + g) * (b * x) < g - c * (b + g)) :
    ENNReal.ofReal c < rounds d h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  sorry

/-- (helper) A chance small enough for `rounds_value_gt`. -/
theorem small_chance (b g c : ℝ) (hb : 0 ≤ b) (hg : 0 < g) (hc : c < g / (b + g)) :
    ∃ x : unitInterval, 0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧ (b + g) * (b * x) < g - c * (b + g) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Worked: the charge of a start.** At ten test draws a round, work of `29.04` units costs `1.7424 × 10⁻⁴` a start
and full service `6 × 10⁻⁴`; at one draw a round they cost `1.7424 × 10⁻³` and `6 × 10⁻³`, both below `L = 9/1000`.
Were nothing else charged, `L` would cover 51 starts of the first kind and not 52. -/
theorem worked_race (γ share L : ℝ) (hγ : γ = 1 / 1000) (hs : share = 6 / 100) (hL : L = 9 / 1000) :
    γ * share * (2904 / 100) / 10 = 17424 / 10 ^ 8 ∧ γ * share * 100 / 10 = 6 / 10 ^ 4 ∧
    γ * share * (2904 / 100) / 1 = 17424 / 10 ^ 7 ∧ γ * share * 100 / 1 = 6 / 10 ^ 3 ∧ (6 / 10 ^ 3 : ℝ) < L ∧
    L / 52 < 17424 / 10 ^ 8 ∧ 17424 / 10 ^ 8 < L / 51 := by
  sorry

/-- **Worked: restarts within the allowance.** Were nothing else charged, `L = 9/1000` would pay for 50 restarts at
work `29.04` and not for 51, and for 14 restarts at full service exactly. -/
theorem worked_restarts (g G L : ℝ) (hg : g = 1 / 1000 * (6 / 100) * (2904 / 100))
    (hG : G = 1 / 1000 * (6 / 100) * 100) (hL : L = 9 / 1000) :
    (((50 : ℕ) : ℝ) + 1) * (g / 10) ≤ L ∧ L < (((51 : ℕ) : ℝ) + 1) * (g / 10) ∧
      (((14 : ℕ) : ℝ) + 1) * (G / 10) = L := by
  sorry

/-- **Worked: tests graded one round late.** At ten draws a round and work `29.04`: if a draw is blind with chance at
most `1/100`, the bound rises from `1.7424 × 10⁻⁴` to `1.91664 × 10⁻⁴` (sharply, to between `1.822` and
`1.823 × 10⁻⁴`); if nothing bounds that chance, to `1.91664 × 10⁻³` (sharply, `1.7424 × 10⁻³`), eleven times as much.
-/
theorem worked_late (g c : ℝ) (hg : g = 1 / 1000 * (6 / 100) * (2904 / 100)) (hc : c = 1 / 100) :
    g / 10 + g * c = 191664 / 10 ^ 9 ∧ 1822 / 10 ^ 7 < g * (c / (1 - (1 - c) ^ 10)) ∧
      g * (c / (1 - (1 - c) ^ 10)) < 1823 / 10 ^ 7 ∧ g / 10 + g * 1 = 191664 / 10 ^ 8 ∧
      g / 10 + g * 1 = 11 * (g / 10) ∧ g * (1 / (1 - (1 - 1) ^ 10)) = 17424 / 10 ^ 7 := by
  sorry

/-- **Worked: how long steady work goes on.** With ten test draws a round and a draw blind with chance `x`, a start
lasts `(1 − x) ^ 10 / (1 − (1 − x) ^ 10)` rounds on average (`rounds_worked`): about `9.5` rounds at `x = 1/100`,
`99.5` at `1/1000`, and `999.5` at `1/10000`; over 51 starts, `482`, `5072`, and `50972`, each to the nearest round.
`L` pays for that many starts only if nothing else is charged; in the worked round independent misses and own hazard,
charged by the round, end the work much sooner. -/
theorem worked_rounds (w : ℝ → ℝ) (hw : ∀ x, w x = (1 - x) ^ 10 / (1 - (1 - x) ^ 10)) :
    |w (1 / 100) - 95 / 10| < 5 / 100 ∧ |w (1 / 1000) - 995 / 10| < 5 / 100 ∧
      |w (1 / 10000) - 9995 / 10| < 5 / 100 ∧ |51 * w (1 / 100) - 482| < 1 / 2 ∧
      |51 * w (1 / 1000) - 5072| < 1 / 2 ∧ |51 * w (1 / 10000) - 50972| < 1 / 2 := by
  sorry

/-- **Worked: planted units for own hazard.** One configuration costs at most `L / 2 = 9/2000` for all time at `223`
planted units for each live one if a planted unit errs as often as a live one does severe harm (`K = 1`), not at `222`,
and at one for four if it errs a thousand times as often. -/
theorem worked_own_hazard :
    (1 : ℝ) / (1 * 223) ≤ 9 / 2000 ∧ (9 : ℝ) / 2000 < 1 / (1 * 222) ∧ (1 : ℝ) / (1000 * (1 / 4)) ≤ 9 / 2000 := by
  sorry

end Veil.BlindRace
