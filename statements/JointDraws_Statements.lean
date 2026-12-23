/-
veil: release 57, joint draws: from independent or successive events to the products that Sections 7, 8, 11, and 13 use
(Propositions 7.1, 7.2, 7.5, 7.6, 7.13, 7.14, 7.17-7.20, 7.25, 8.5, 11.13, 12.21, and 13.17). STATEMENTS, 23 December
2026. Every proof here is `sorry`. The proof file `Veil/JointDraws.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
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
  sorry

/-- (helper) The integral of the conditional chance is the chance. -/
theorem integral_cond [IsFiniteMeasure μ] (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) :
    ∫ ω, (μ⟦E|m⟧) ω ∂μ = μ.real E := by
  sorry

/-- (helper) A conditional chance is at least zero and at most one. -/
theorem cond_unit [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ⟦E|m⟧) ω ∧ (μ⟦E|m⟧) ω ≤ 1 := by
  sorry

/-- **Independent given the state: at most the product.** If each event has chance at most `p i` given the state, a
quantity of the state or a number, all of `S` happen with chance at most the product, given the state. -/
theorem joint_given_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p i ω) :
    ∀ᵐ ω ∂μ, (μ⟦⋂ i ∈ S, A i|m⟧) ω ≤ ∏ i ∈ S, p i ω := by
  sorry

/-- **Averaged over the state.** The chance that all of `S` happen is at most the mean, over the state, of the product
of the bounds; with the chances themselves for the bounds it is that mean (`joint_mean_eq`). -/
theorem joint_mean_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p i ω)
    (hint : Integrable (fun ω => ∏ i ∈ S, p i ω) μ) : μ.real (⋂ i ∈ S, A i) ≤ ∫ ω, ∏ i ∈ S, p i ω ∂μ := by
  sorry

/-- (helper) Averaged over the state, exactly. -/
theorem joint_mean_eq [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (h : IndepGiven m A μ) (S : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ S, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω = p i ω) :
    μ.real (⋂ i ∈ S, A i) = ∫ ω, ∏ i ∈ S, p i ω ∂μ := by
  sorry

/-- (helper) Independent events, all of them: the product. -/
theorem all_eq [Fintype ι] (A : ι → Set Ω) (h : iIndepSet A μ) : μ.real (⋂ i, A i) = ∏ i, μ.real (A i) := by
  sorry

/-- (helper) Independent events, none of them: the product of the chances that each does not happen. -/
theorem none_eq [Fintype ι] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (h : iIndepSet A μ) :
    μ.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - μ.real (A i)) := by
  sorry

/-- (helper) Two parts of the outcomes: on `B` anything may happen, off it `E` has chance at most `f` of the rest. -/
theorem split_le [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) (q f : ℝ) (hq : μ.real B ≤ q)
    (hf1 : f ≤ 1) (h : μ.real (E ∩ Bᶜ) ≤ f * μ.real Bᶜ) : μ.real E ≤ q + (1 - q) * f := by
  sorry

/-- (helper) The same, exactly: on `B`, of chance `q`, `E` always happens. -/
theorem split_eq [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) (hBE : B ⊆ E) (q f : ℝ)
    (hq : μ.real B = q) (h : μ.real (E ∩ Bᶜ) = f * μ.real Bᶜ) : μ.real E = q + (1 - q) * f := by
  sorry

/-- (helper) From a chance given that `B` did not happen to the joint chance. -/
theorem inter_compl_eq [IsProbabilityMeasure μ] (B E : Set Ω) (hB : MeasurableSet B) :
    μ.real (E ∩ Bᶜ) = (μ[|Bᶜ]).real E * μ.real Bᶜ := by
  sorry

/-- (helper) An event of the past, and an event whose chance given the past is at most `c` there. -/
theorem step_le [IsFiniteMeasure μ] (hm : m ≤ mΩ) (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ c) : μ.real (E ∩ J) ≤ c * μ.real J := by
  sorry

/-- (helper) The same, at least. -/
theorem step_ge [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J)
    (c : ℝ) (hc : c ≤ 1) (h : ∀ᵐ ω ∂μ, ω ∈ J → c ≤ (μ⟦E|m⟧) ω) : c * μ.real J ≤ μ.real (E ∩ J) := by
  sorry

end General

/-! ### 2. One event after another: the chain rule -/

section Chain

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (helper) One more event. -/
theorem all_succ (A : ℕ → Set Ω) (n : ℕ) : {ω | ∀ i < n + 1, ω ∈ A i} = A n ∩ {ω | ∀ i < n, ω ∈ A i} := by
  sorry

/-- (helper) That all of the first `n` events happened is known after them. -/
theorem all_known (F : Filtration ℕ mΩ) (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, ω ∈ A i} := by
  sorry

/-- **One after another: at most the product.** If event `i`, given what is known before it, has chance at most `b i`
wherever all the earlier ones happened, the first `n` all happen with chance at most `b 0 ⋯ b (n − 1)`. -/
theorem chain_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ)
    (h : ∀ i < n, ∀ᵐ ω ∂μ, (∀ k < i, ω ∈ A k) → (μ⟦A i|F i⟧) ω ≤ b i) :
    μ.real {ω | ∀ i < n, ω ∈ A i} ≤ ∏ i ∈ range n, b i := by
  sorry

/-- **One after another: at least the product.** As `chain_le`, with chances at least `b i`, `0 ≤ b i ≤ 1`. -/
theorem chain_ge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (n : ℕ)
    (h : ∀ i < n, ∀ᵐ ω ∂μ, (∀ k < i, ω ∈ A k) → b i ≤ (μ⟦A i|F i⟧) ω) :
    ∏ i ∈ range n, b i ≤ μ.real {ω | ∀ i < n, ω ∈ A i} := by
  sorry

/-- (definition) No harm in the rounds before `T`: `H t` is the event of a harm in round `t`. -/
def noneBefore (H : ℕ → Set Ω) (T : ℕ) : Set Ω := {ω | ∀ t < T, ω ∉ H t}

omit mΩ in
/-- (helper) One more round without a harm. -/
theorem noneBefore_succ (H : ℕ → Set Ω) (T : ℕ) : noneBefore H (T + 1) = (H T)ᶜ ∩ noneBefore H T := by
  sorry

/-- (helper) No harm so far is an event. -/
theorem noneBefore_meas (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (T : ℕ) : MeasurableSet (noneBefore H T) := by
  sorry

/-- (definition) `p t` is the chance of a harm in round `t` given none before, wherever none before has a chance above
zero. (After a round in which harm was certain nothing is left to condition on, and `p t` may be any number.) -/
def HarmChance (μ : Measure Ω) (H : ℕ → Set Ω) (p : ℕ → ℝ) : Prop :=
  ∀ t, μ (noneBefore H t) ≠ 0 → p t = (μ[|noneBefore H t]).real (H t)

/-- (helper) One round of the chain rule. -/
theorem harmChance_step [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (t : ℕ) : μ.real (H t ∩ noneBefore H t) = p t * μ.real (noneBefore H t) := by
  sorry

/-- **The chain rule.** The chance of no harm in the first `T` rounds is the product of the chances that each round
passes without one, given none before. Nothing is assumed about how the rounds depend on each other. -/
theorem chain_rule [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (T : ℕ) : μ.real (noneBefore H T) = ∏ t ∈ range T, (1 - p t) := by
  sorry

/-- **The chain rule under bounds.** If in each of the first `T` rounds the chance of a harm, given none before, is at
most `b t`, no harm comes in them with chance at least `Π (1 − b t)`; if it is at least `b t`, with chance at most that.
(Where none before has chance zero there is nothing to ask of the round.) -/
theorem chain_rule_bounds [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (b : ℕ → ℝ)
    (hb1 : ∀ t, b t ≤ 1) (T : ℕ) :
    ((∀ t < T, μ (noneBefore H t) ≠ 0 → (μ[|noneBefore H t]).real (H t) ≤ b t) →
        ∏ t ∈ range T, (1 - b t) ≤ μ.real (noneBefore H T)) ∧
      ((∀ t < T, μ (noneBefore H t) ≠ 0 → b t ≤ (μ[|noneBefore H t]).real (H t)) →
        μ.real (noneBefore H T) ≤ ∏ t ∈ range T, (1 - b t)) := by
  sorry

/-- (helper) That a harm ever comes is that some round's record is not clean. -/
theorem ever_eq [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) :
    Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 (1 - μ.real (⋃ t, H t))) := by
  sorry

/-- **Proposition 11.13(2).** `q t = 1 − p t` is the chance that round `t` passes without a severe harm, given none
before (`HarmChance`), on any probability space and with any dependence between rounds. If from some round on every `q
t` is at most a constant `q̂ < 1`, the chance of no severe harm in the first `T` rounds tends to `0`, and a severe harm
is certain. -/
theorem no_harm_tends_to_zero [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (qhat : ℝ) (hq : qhat < 1) (t₀ : ℕ)
    (h : ∀ t, t₀ ≤ t → 1 - p t ≤ qhat) :
    Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 0) ∧ μ (⋃ t, H t) = 1 := by
  sorry

/-- **Proposition 11.13(3).** `p t` is the chance of a severe harm in round `t`, given none before. If the `p t` have an
infinite sum, the chance of no severe harm in the first `T` rounds tends to `0`, and a severe harm is certain. If the
sum is finite and every `p t` is below `1`, that chance stays above a positive number for every `T`. -/
theorem no_harm_infinite_sum [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) :
    (¬ Summable p → Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 0) ∧ μ (⋃ t, H t) = 1) ∧
      (Summable p → (∀ t, p t < 1) → ∃ c > 0, ∀ T, c ≤ μ.real (noneBefore H T)) := by
  sorry

end Chain

/-! ### 3. Authorizers who judge independently (Propositions 7.1, 7.13, 7.25 and 8.5) -/

section Panel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

/-- (helper) Outside the blind rounds, `B`, independent authorizers each pass with chance at most `ρ`; in a blind round
anything may happen. -/
theorem outside_le [IsProbabilityMeasure μ] (B : Set Ω) (A : ι → Set Ω) (hB : MeasurableSet B)
    (hind : iIndepSet A (μ[|Bᶜ])) (ρ : ℝ) (hρ : ∀ i, (μ[|Bᶜ]).real (A i) ≤ ρ) :
    μ.real ((⋂ i, A i) ∩ Bᶜ) ≤ ρ ^ Fintype.card ι * μ.real Bᶜ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **After Proposition 7.1: the form is not a special assumption, from events.** Given the round's state `m` the
authorizers pass independently, each with the chance `θ` that the state sets. If `θ > ρ` in a share at most `s` of the
rounds, all `k` pass with chance `E[θ ^ k] ≤ s + (1 − s) ρ ^ k`. -/
theorem state_escape_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hind : IndepGiven m A μ) (θ : Ω → ℝ) (hθm : Measurable[m] θ)
    (hθ1 : ∀ ω, θ ω ∈ Set.Icc (0 : ℝ) 1) (hθ : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω = θ ω) (s ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hs : μ.real {ω | ρ < θ ω} ≤ s) :
    μ.real (⋂ i, A i) = ∫ ω, θ ω ^ Fintype.card ι ∂μ ∧
      ∫ ω, θ ω ^ Fintype.card ι ∂μ ≤ s + (1 - s) * ρ ^ Fintype.card ι := by
  sorry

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
  sorry

/-- **Proposition 8.5, from events.** A share `σ` of a pool's seats belongs to the new level and is blind to a flaw that
level shares; each other seat detects it with chance `d`, independently outside a blind spot of chance `c` that they
share; `k` seats are drawn independently. The flaw passes the panel with chance `c + (1 − c)(σ + (1 − σ)(1 − d)) ^ k`,
which is at least `c + (1 − c)(1 − d) ^ k`. -/
theorem new_level_pass [IsProbabilityMeasure μ] {B : Set Ω} {V A : ι → Set Ω} {c σ d : ℝ}
    (h : MixedPanel μ B V A c σ (1 - d)) (hc : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ) :
    μ.real (⋂ i, A i) = c + (1 - c) * (σ + (1 - σ) * (1 - d)) ^ Fintype.card ι ∧
      c + (1 - c) * (1 - d) ^ Fintype.card ι ≤ μ.real (⋂ i, A i) := by
  sorry

/-- **Proposition 8.5, the share.** Of two such panels with the same number of seats, the flaw passes the one with the
larger share `σ'` of new-level seats with at least the chance that it passes the other. -/
theorem new_level_rises [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {B : Set Ω} {V A : ι → Set Ω} {B' : Set Ω'} {V' A' : ι → Set Ω'} {c σ σ' d : ℝ}
    (h : MixedPanel μ B V A c σ (1 - d)) (h' : MixedPanel μ' B' V' A' c σ' (1 - d)) (hc : c ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ σ') : μ.real (⋂ i, A i) ≤ μ'.real (⋂ i, A' i) := by
  sorry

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
  sorry

/-- **Proposition 7.25, from events.** `R i` is the event that seat `i` refuses an honest action, of chance `f < 1`, and
`A i` that it passes an attempt, of chance `ρ ∈ (0, 1)`; each kind of event is independent over the seats. Then the
chance that the honest action passes all `k` seats is the chance that the attempt passes them all, raised to the power
`ln(1 − f)/ln ρ`, and the two chances are `(1 − f) ^ k` and `ρ ^ k`. -/
theorem honest_service [IsProbabilityMeasure μ] (R A : ι → Set Ω) (hR : ∀ i, MeasurableSet (R i))
    (hindR : iIndepSet R μ) (hindA : iIndepSet A μ) (f ρ : ℝ) (hf1 : f < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ∀ i, μ.real (R i) = f) (hρ : ∀ i, μ.real (A i) = ρ) :
    μ.real (⋂ i, (R i)ᶜ) = (1 - f) ^ Fintype.card ι ∧ μ.real (⋂ i, A i) = ρ ^ Fintype.card ι ∧
      μ.real (⋂ i, (R i)ᶜ) = μ.real (⋂ i, A i) ^ (Real.log (1 - f) / Real.log ρ) := by
  sorry

/-- **Proposition 7.14, from events.** `C q` is the event that candidate `q` of the adversary's search passes a copy of
the checks, of chance `ι₀ ∈ (0, 1)`, independently over the candidates. Among `Q` candidates none passes with chance
`(1 − ι₀) ^ Q`, and for `z > 0` this is at most `z` exactly when `Q ≥ ln(1/z)/(−ln(1 − ι₀))`. -/
theorem search_none_passes [IsProbabilityMeasure μ] (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hind : iIndepSet C μ) (ι₀ z : ℝ) (h0 : 0 < ι₀) (h1 : ι₀ < 1) (hz : 0 < z) (hι : ∀ i, μ.real (C i) = ι₀) :
    μ.real (⋂ i, (C i)ᶜ) = (1 - ι₀) ^ Fintype.card ι ∧
      (μ.real (⋂ i, (C i)ᶜ) ≤ z ↔ Real.log (1 / z) / (-Real.log (1 - ι₀)) ≤ Fintype.card ι) := by
  sorry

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
  sorry

/-- **Proposition 7.18(1), from events.** Whatever the dependence between trials: if the trials' chances of a wrongful
finding sum to at most `ε`, as the union bound asks, the lifetime chance is at most `ε` and at most `ε / sJ` trials fit;
and a certified upper bound `w` on each trial's chance with `J w ≤ ε` keeps the lifetime chance within `ε`. -/
theorem trials_union [IsProbabilityMeasure μ] (J : ℕ) (W : Fin J → κ → Set Ω) (E : Fin J → Set Ω)
    (hWE : ∀ j, ⋂ i, W j i ⊆ E j) (sJ ε : ℝ) (hs : ∀ j, sJ ≤ μ.real (⋂ i, W j i)) :
    (∑ j, μ.real (E j) ≤ ε → μ.real (⋃ j, E j) ≤ ε ∧ J * sJ ≤ ε) ∧
      ∀ w, (∀ j, μ.real (E j) ≤ w) → J * w ≤ ε → μ.real (⋃ j, E j) ≤ ε := by
  sorry

end Judges

/-! ### 5. What plants certify, and a batch held for its plants (Propositions 7.2 and 7.17) -/

section Plants

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*}

/-- (helper) A conditional chance is at most the sum of those of two events that cover it. -/
theorem cond_cover_le [IsProbabilityMeasure μ] (E E₁ E₂ : Set Ω) (hE : MeasurableSet E)
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (h : E ⊆ E₁ ∪ E₂) :
    ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ (μ⟦E₁|m⟧) ω + (μ⟦E₂|m⟧) ω := by
  sorry

/-- (helper) A conditional chance does not fall when the event grows. -/
theorem cond_mono_event [IsProbabilityMeasure μ] (E E' : Set Ω) (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (h : E ⊆ E') : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ (μ⟦E'|m⟧) ω := by
  sorry

/-- (helper) One seat, given the state: it is the adversary's with chance at most `qbar`, and an honest seat passes the
attempt and a plant alike, so it passes the attempt with chance at most `qbar` plus its chance on the plant. -/
theorem seat_le [IsProbabilityMeasure μ] (V A Pl : Set Ω) (hV : MeasurableSet V) (hA : MeasurableSet A)
    (hPl : MeasurableSet Pl) (qbar : ℝ) (hq : ∀ᵐ ω ∂μ, (μ⟦V|m⟧) ω ≤ qbar)
    (halike : ∀ᵐ ω ∂μ, (μ⟦A ∩ Vᶜ|m⟧) ω = (μ⟦Pl ∩ Vᶜ|m⟧) ω) : ∀ᵐ ω ∂μ, (μ⟦A|m⟧) ω ≤ qbar + (μ⟦Pl|m⟧) ω := by
  sorry

/-- (helper) Raise `c` plus each number to the power of the panel, and expand over which seats give `c`. -/
theorem expand_le (T : Finset ι) (a x : ι → ℝ) (c n : ℝ) (hn : 0 ≤ n) (ha : ∀ i ∈ T, 0 ≤ a i)
    (h : ∀ i ∈ T, a i ≤ c + x i) :
    (∏ i ∈ T, a i) * n ≤ ∑ S ∈ T.powerset, c ^ (#T - #S) * ((∏ i ∈ S, x i) * n) := by
  sorry

/-- (helper) The moments, given the state: `N` is an event independent of the panel given the state. -/
theorem moments_given [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (T : Finset ι) (A Pl : ι → Set Ω) (N : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hN : MeasurableSet N)
    (hjA : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω = (∏ i ∈ T, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω)
    (hjPl : ∀ S ⊆ T, ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦Pl i|m⟧) ω) * (μ⟦N|m⟧) ω) (qbar : ℝ)
    (hseat : ∀ i ∈ T, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω) :
    ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω ≤
      ∑ S ∈ T.powerset, qbar ^ (#T - #S) * (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω := by
  sorry

/-- (helper) A multiple of a conditional chance has a mean. -/
theorem cond_scaled (c : ℝ) (E : Set Ω) : Integrable (fun ω => c * (μ⟦E|m⟧) ω) μ := by
  sorry

/-- (helper) The moments, averaged over the states. -/
theorem moments_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (T : Finset ι) (A Pl : ι → Set Ω) (N : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hN : MeasurableSet N)
    (hjA : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ T, A i) ∩ N|m⟧) ω = (∏ i ∈ T, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω)
    (hjPl : ∀ S ⊆ T, ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, Pl i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦Pl i|m⟧) ω) * (μ⟦N|m⟧) ω) (qbar : ℝ)
    (hseat : ∀ i ∈ T, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ qbar + (μ⟦Pl i|m⟧) ω) (π : ℕ → ℝ)
    (hπ : ∀ S ⊆ T, μ.real ((⋂ i ∈ S, Pl i) ∩ N) = π #S) :
    μ.real ((⋂ i ∈ T, A i) ∩ N) ≤ ∑ j ∈ range (#T + 1), ((#T).choose j : ℝ) * qbar ^ (#T - j) * π j := by
  sorry

/-- (helper) Independence given the state, with one more event `N` that is independent of the others. -/
theorem joint_with (A : ι → Set Ω) (N : Set Ω) (h : IndepGiven m (fun o : Option ι => o.elim N A) μ)
    (S : Finset ι) : ∀ᵐ ω ∂μ, (μ⟦(⋂ i ∈ S, A i) ∩ N|m⟧) ω = (∏ i ∈ S, (μ⟦A i|m⟧) ω) * (μ⟦N|m⟧) ω := by
  sorry

/-- (helper) The sure event has conditional chance one. -/
theorem cond_sure [IsProbabilityMeasure μ] (hm : m ≤ mΩ) : μ⟦Set.univ|m⟧ = fun _ => (1 : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (helper) The seats of a panel, unit by unit. -/
theorem prod_by_unit {U c : ℕ} (t : Fin U → ℝ) (S : Finset (Fin U × Fin c)) :
    ∏ s ∈ S, t s.1 = ∏ u, t u ^ #{i | (u, i) ∈ S} := by
  sorry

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
  sorry

omit mΩ in
/-- (helper) That a draw falls in a set, value by value. -/
theorem indicator_by_value {α : Type*} (f : Ω → α) (S : Finset α) :
    (f ⁻¹' (S : Set α)).indicator (fun _ => (1 : ℝ)) = ∑ x ∈ S, (f ⁻¹' {x}).indicator fun _ => (1 : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

omit mΩ in
/-- (helper) Two events that exclude each other are counted by the sum. -/
theorem indicator_add {A B : Set Ω} (h : Disjoint A B) :
    (A ∪ B).indicator (fun _ => (1 : ℝ)) = A.indicator (fun _ => (1 : ℝ)) + B.indicator fun _ => (1 : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (definition) The number of rounds a party holds a role: the rounds before which it has not been removed, the round
of its removal included. `R t` is the event that it is removed in round `t`. -/
noncomputable def roundsHeld (R : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ := ∑' t, (noneBefore R t).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) A party removed first in round `n` holds a role for `n + 1` rounds, and one never removed for ever. -/
theorem roundsHeld_eq_iff (R : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    roundsHeld R ω = n + 1 ↔ ω ∈ R n ∩ noneBefore R n := by
  sorry

/-- **Proposition 13.17, the number of rounds held is geometric.** If in each round, given the past and no removal so
far, a party is removed with chance `p ∈ (0, 1]`, it holds a role for `n + 1` rounds with chance `p (1 − p) ^ n`, and
for `1 / p` rounds in expectation. -/
theorem rounds_held_geometric [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (R : ℕ → Set Ω)
    (hR : ∀ t, MeasurableSet[F (t + 1)] (R t)) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ R s) → (μ⟦R t|F t⟧) ω = p) :
    (∀ n : ℕ, μ.real {ω | roundsHeld R ω = n + 1} = p * (1 - p) ^ n) ∧
      ∫⁻ ω, roundsHeld R ω ∂μ = ENNReal.ofReal (1 / p) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Lag

end Veil.JointDraws
