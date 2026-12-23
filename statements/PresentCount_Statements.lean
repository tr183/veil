/-
veil: release 57, the harmful units present are a Poisson count, and removal bounds a unit's harm on any probability
space (Propositions 10.18, 10.21(b), 10.22(d), and 10.24(b) and (e)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/PresentCount.lean` repeats every statement word for word.
Helper lemmas carry docstrings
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
  sorry

/-- (helper) The chance that `V` is present and `A ⊆ V` keeps its seats. -/
theorem kept_joint [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t : ℕ) (A V : Finset ℕ) (hAV : A ⊆ V) :
    μ.real ({ω | K t ω = A} ∩ {ω | U t ω = V}) = (1 - τ) ^ #A * τ ^ (#V - #A) * μ.real {ω | U t ω = V} := by
  sorry

/-- (helper) The binomial chance that `k` of `n` units keep their seats. -/
noncomputable def keepChance (τ : ℝ≥0) (k n : ℕ) : ℝ := (n.choose k : ℝ) * ((1 - τ) ^ k * τ ^ (n - k))

/-- (helper) The binomial chance is not negative. -/
theorem keepChance_nonneg (τ : ℝ≥0) (hτ : τ ≤ 1) (k n : ℕ) : 0 ≤ keepChance τ k n := by
  sorry

/-- (helper) The number that keep their seats is binomial given the set present. -/
theorem kept_card_joint [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t k : ℕ) (V : Finset ℕ) :
    μ ({ω | #(K t ω) = k} ∩ {ω | U t ω = V}) = ENNReal.ofReal (keepChance τ k #V) * μ {ω | U t ω = V} := by
  sorry

/-- (helper) `k` units keep their seats: the average of the binomial chance over the number present. -/
theorem kept_card [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ}
    {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (t k : ℕ) :
    μ {ω | #(K t ω) = k} = ∫⁻ ω, ENNReal.ofReal (keepChance τ k #(U t ω)) ∂μ := by
  sorry

/-- (helper) Thinning, with chances in `[0, ∞]`. -/
theorem thinned (τ ν : ℝ≥0) (hτ : τ ≤ 1) (k : ℕ) :
    ∫⁻ n, ENNReal.ofReal (keepChance τ k n) ∂poissonMeasure ν = poissonMeasure ((1 - τ) * ν) {k} := by
  sorry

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
  sorry



/-! ### 2. The chance of a capture (Proposition 10.21(b)) -/

/-- (helper) The mean number present, as a real number. -/
theorem present_coe (τ : ℝ≥0) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) (t : ℕ) :
    (present τ b t : ℝ) = ThreeLines.meanPresent τ (fun s => b s) t := by
  sorry

/-- (helper) A round's own term in the first inequality of Proposition 10.21(b): a round in which a unit enters and
`m` units or more then hold seats has chance at most `b_t Pr(Poisson(μ_{t+1}) ≥ m − 1)`. -/
theorem round_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1) {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m t : ℕ) :
    μ.real {ω | 1 ≤ B t ω ∧ m ≤ #(K t ω) + B t ω} ≤ b t * poissonTail (present τ b (t + 1)) (m - 1) := by
  sorry

/-- (helper) If `m` units are present after round `t`, then `m` were present before round `a ≤ t`, or a unit entered
in some round from `a` to `t` after which `m` were present. -/
theorem capture_needs_entry {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ a t, a ≤ t → m ≤ #(U (t + 1) ω) →
      m ≤ #(U a ω) ∨ ∃ s, a ≤ s ∧ s ≤ t ∧ 1 ≤ B s ω ∧ m ≤ #(K s ω) + B s ω := by
  sorry

/-- (helper) From no harmful unit at the start, a capture has a round in which a unit entered and `m` were then
present. -/
theorem capture_from_none {F : Filtration ℕ mΩ} {τ : ℝ≥0} {b : ℕ → ℝ≥0}
    {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t, m ≤ #(U (t + 1) ω) → ∃ s ≤ t, 1 ≤ B s ω ∧ m ≤ #(K s ω) + B s ω := by
  sorry

/-- (helper) A Poisson tail is at most its power bound, `Pr(Poisson(r) ≥ k) ≤ r ^ k / k!`. -/
theorem poissonTail_le (r : ℝ≥0) (k : ℕ) : poissonTail r k ≤ (r : ℝ) ^ k / k.factorial := by
  sorry

/-- (helper) The second and the third inequality of Proposition 10.21(b), over the first `T` rounds. -/
theorem terms_bounds {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) (m : ℕ) (hm : 1 ≤ m) (T : ℕ) :
    termsCharge τ b m T ≤ ∑ t ∈ range T, (b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial ∧
      ∑ t ∈ range T, (b t : ℝ) * present τ b (t + 1) ^ (m - 1) / (m - 1).factorial ≤
        (∑ t ∈ range T, (b t : ℝ) ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := by
  sorry

/-- **The first inequality of Proposition 10.21(b), over a horizon (Proposition 10.24(e)).** Under `TermsEnd` with
`τ ≤ 1` and `m ≥ 1`, the chance that `m` harmful units hold seats at once after one of the first `T` rounds is at most
`termsCharge τ b m T = ∑_{t<T} b_t Pr(Poisson(μ_{t+1}) ≥ m − 1)`. -/
theorem capture_within_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ : τ ≤ 1)
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m) (T : ℕ) :
    μ.real {ω | ∃ t < T, m ≤ #(U (t + 1) ω)} ≤ termsCharge τ b m T := by
  sorry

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
  sorry


/-- (helper) When the means of the entries tend to zero, so does the mean number present. -/
theorem present_tendsto {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0)
    (hb : Tendsto (fun t => (b t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t => (present τ b t : ℝ)) atTop (𝓝 0) := by
  sorry

/-- (helper) A round's own entries, `m` or more of them, whatever the past. -/
theorem entries_given_past [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m t : ℕ) (S : Set Ω)
    (hS : MeasurableSet[F t] S) :
    μ.real ({ω | m ≤ B t ω} ∩ S) = poissonTail (b t) m * μ.real S := by
  sorry

/-- (helper) Entries of `m` or more units capture at once. -/
theorem enough_entries {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, m ≤ B t ω → m ≤ #(U (t + 1) ω) := by
  sorry

/-- **Proposition 10.21(b), the bound below.** Under `TermsEnd`, the chance that no capture comes in the first `T`
rounds is at most `∏_{t<T} (1 − Pr(Poisson(b_t) ≥ m))`: `m` entries in one round capture by themselves. -/
theorem no_capture_le [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m T : ℕ) :
    μ.real {ω | ∀ t < T, #(U (t + 1) ω) < m} ≤ ∏ t ∈ range T, (1 - poissonTail (b t) m) := by
  sorry

/-- **Proposition 10.21(b), where capture is certain.** Under `TermsEnd` with bounded means `b_t` and `∑ b_t ^ m = ∞`,
almost surely there is, after every round, a later round in which `m` harmful units or more enter, and so hold seats
at once. A constant `b > 0` is a case. -/
theorem capture_after_every_round [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0}
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (bbar : ℝ≥0)
    (hb : ∀ t, b t ≤ bbar) (hdiv : ¬ Summable fun t => (b t : ℝ) ^ m) :
    ∀ᵐ ω ∂μ, ∀ a, ∃ t, a ≤ t ∧ m ≤ B t ω ∧ m ≤ #(U (t + 1) ω) := by
  sorry

/-- **Proposition 10.21(b), where captures end.** Under `TermsEnd` with `0 < τ ≤ 1`, `m ≥ 1`, and `∑ b_t ^ m` finite,
the chance that `m` harmful units or more are present before round `a` or before any later one tends to zero as `a`
grows. -/
theorem capture_after_tendsto [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ} {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1)
    {b : ℕ → ℝ≥0} {U K : ℕ → Ω → Finset ℕ} {B : ℕ → Ω → ℕ} (h : TermsEnd μ F τ b U K B) (m : ℕ) (hm : 1 ≤ m)
    (hs : Summable fun t => (b t : ℝ) ^ m) :
    Tendsto (fun a => μ {ω | ∃ t, a ≤ t ∧ m ≤ #(U t ω)}) atTop (𝓝 0) := by
  sorry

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
  sorry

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
  sorry

/-- (helper) The number that entered before round `t` is known before round `t`. -/
theorem entered_known (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (t : ℕ) : Measurable[drawPast B L hB hL t] (enteredBefore B t) := by
  sorry

omit mΩ in
/-- (helper) Which units of a fixed set `V` are kept is known from their lots. -/
theorem lot_set {m : MeasurableSpace Ω} (L : ℕ → Ω → Bool) (hL : ∀ j, Measurable[m] (L j)) (V A : Finset ℕ) :
    MeasurableSet[m] {ω | V.filter (fun j => L j ω = true) = A} := by
  sorry

/-- (helper) The units present before round `t` are known then, and those that keep their seats a round later. -/
theorem seated_known (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (t : ℕ) :
    (∀ A, MeasurableSet[drawPast B L hB hL t] {ω | seated B L t ω = A}) ∧
      ∀ A, MeasurableSet[drawPast B L hB hL (t + 1)] {ω | keepers B L t ω = A} := by
  sorry

omit mΩ in
/-- (helper) The units present before round `t` have numbers below the number that entered. -/
theorem seated_sub (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    seated B L t ω ⊆ range (enteredBefore B t ω) := by
  sorry

/-- **Lots give terms that end (Proposition 10.21(b)).** Let the entries `B t` be Poisson with means `b t`, let the
lot `L t j` keep unit `j` in its seats in round `t` with chance `1 − τ`, and let all these draws be independent.
Number the units in the order of entry. The units present then meet `TermsEnd`, given the draws of all earlier rounds.
-/
theorem lots_terms_end [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ) (L : ℕ → ℕ → Ω → Bool) (hB : ∀ t, Measurable (B t))
    (hL : ∀ t j, Measurable (L t j)) (τ : ℝ≥0) (b : ℕ → ℝ≥0)
    (hlaw : ∀ t, HasLaw (B t) (poissonMeasure (b t)) μ) (hkeep : ∀ t j, μ.real {ω | L t j ω = true} = 1 - τ)
    (hind : iIndep (drawAlg B L) μ) :
    TermsEnd μ (drawPast B L hB hL) τ b (seated B L) (keepers B L) B := by
  sorry

/-- **Such a process exists.** For every `τ ≤ 1` and all means `b t` there is a probability space with a process that
meets `TermsEnd`, so the theorems above are about something. -/
theorem terms_end_exists (τ : ℝ≥0) (hτ : τ ≤ 1) (b : ℕ → ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (F : Filtration ℕ ‹_›)
      (U K : ℕ → Ω → Finset ℕ) (B : ℕ → Ω → ℕ), TermsEnd μ F τ b U K B := by
  sorry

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
  sorry


/-- **Batches on top of other entries, over all time (Proposition 10.24(b)).** As `batches_add`, with the sum over all
rounds. -/
theorem batches_add_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Cap Bt Ot : ℕ → Set Ω)
    (hCap : ∀ t, MeasurableSet[F (t + 1)] (Cap t)) (hBt : ∀ t, MeasurableSet (Bt t)) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ Cap s) → (μ⟦Bt t|F t⟧) ω ≤ β t)
    (hother : ∀ t, ∀ ω ∈ Cap t, (∀ s ≤ t, ω ∉ Bt s) → ω ∈ Ot t) :
    μ {ω | ∃ t, ω ∈ Cap t} ≤ ∑' t, ENNReal.ofReal (β t) + μ {ω | ∃ t, ω ∈ Ot t} := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- (helper) If on every part `S` of a known event `E` an event has chance at most `r` times that of `S`, its chance
given the past is at most `r` on `E`. -/
theorem cond_le_of_sets {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (A E : Set Ω)
    (hA : MeasurableSet A) (hE : MeasurableSet[m] E) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ S, MeasurableSet[m] S → S ⊆ E → μ (A ∩ S) ≤ ENNReal.ofReal r * μ S) :
    ∀ᵐ ω ∂μ, ω ∈ E → (μ⟦A|m⟧) ω ≤ r := by
  sorry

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
  sorry

/-- (helper) The clause on removal with the units that ever enter counted one by one. -/
theorem removal_units [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (ent H C : ℕ → ℕ → Set Ω)
    (hent : ∀ j t, MeasurableSet[F t] (ent j t)) (hH : ∀ j t, MeasurableSet[F (t + 1)] (H j t))
    (hC : ∀ j t, MeasurableSet[F (t + 1)] (C j t)) (hHE : ∀ j t, H j t ⊆ ent j t) (η κ : ℕ → ℝ) (ρ : ℝ)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hrace : ∀ j t, ∀ᵐ ω ∂μ, ω ∈ ent j t → (∀ s < t, ω ∉ C j s ∧ ω ∉ H j s) →
      κ t * (μ⟦H j t|F t⟧) ω ≤ η t * (μ⟦C j t \ H j t|F t⟧) ω) :
    μ (⋃ j, harmsUnremoved (H j) (C j)) ≤ ENNReal.ofReal ρ * ∫⁻ ω, ∑' j, (⋃ t, ent j t).indicator 1 ω ∂μ := by
  sorry

omit mΩ in
/-- **The number of units that ever enter (Proposition 10.18).** It is `N_0 + ∑_t B_t`: those in before round `0`, and
in each round `t` those that enter in it. -/
theorem units_entered (ent : ℕ → ℕ → Set Ω) (hmono : ∀ j, Monotone (ent j)) (ω : Ω) :
    ∑' j, (⋃ t, ent j t).indicator (1 : Ω → ℝ≥0∞) ω =
      ∑' j, (ent j 0).indicator 1 ω + ∑' t, ∑' j, (ent j (t + 1) \ ent j t).indicator 1 ω := by
  sorry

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
  sorry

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
  sorry


end Veil.PresentCount
