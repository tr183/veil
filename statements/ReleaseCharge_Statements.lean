/-
veil: release 56, one ledger for rounds and for releases: one charge for a lineage at its release (Proposition 5.10).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ReleaseCharge.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.BlindRace

/-!
# Veil.ReleaseCharge: a lineage charged once, at its release

A lineage that is harmful when it is released is harmful in every call it makes. An account by the round charges each of
those calls as if the lineage were surely harmful. What has to be covered is one event: the release is harmful, and its
harm gets through at some time. One ledger can hold a charge for that event beside the charges of the rounds.

Letters: `F t` is what the bottleneck has observed before round `t`; `τ` is the round at which an event is charged, a
stopping time of `F`, and `τ ω = ⊤` says that it is never charged; `B` is the event that a release is harmful, `π` the
bound on its chance at the release, `σ` the bound on the chance that harm follows, given `B`; `H t` is a severe harm of
round `t`, `G t` that the certificates hold in round `t`.

1. `one_ledger_for_events` (the statement of Proposition 5.10), from `one_ledger`, which needs no times at all; and
   `rounds_and_releases`: the charges of rounds and of releases together, with the second form of Corollary 5.2 as the
   case without releases.
2. One release (part (a)): `release_charge` (`π σ`), `rounds_total` (`σ = min(1, Γ)`, with `Γ` the most that the rounds
   would charge the lineage), `one_release` (`π min(1, Γ)`), `release_factor` (`max(1, Γ) / π`).
3. Several releases (part (b)): `lineage_ledger`, the charges `ν j σ` of all releases of a lineage in one ledger with
   the rounds; `first_pays_whole`, `same_weights_pay_nothing`.
4. A catch ends it (part (c)): `catch_ends_it` (`η / (η + (1 − η) ω) + ℓ η`, Proposition 7.21 with the lineage for the
   class, on any probability space), `catch_given` (the same given what is known at the release), `release_with_catch`.
5. What can bound `π`: `assessed_release` (`π μ σ` for an assessor that reads the weights), `clean_record` (Bayes'
   rule), `waiting_leaves_the_same_record`.
6. The figures after Proposition 5.10, in Section 8, and of Table D.2a: `worked_clean_record`, `worked_calls`,
   `worked_table`, `worked_table_race`, `worked_inputs`, `worked_tells_blind`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.BlindRace

namespace Veil.ReleaseCharge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. One ledger for rounds and for releases -/

/-- (helper) The integral of a conditional chance over an event of the past. -/
theorem setIntegral_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) : ∫ ω in J, (μ⟦E|m⟧) ω ∂μ = μ.real (E ∩ J) := by
  sorry

/-- (helper) If on an event `A` of the past the conditional chance of `E` is at most `r`, then `E ∩ A` has chance at
most the expected charge. -/
theorem event_le_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E A : Set Ω) (hE : MeasurableSet E) (hA : MeasurableSet[m] A) (r : Ω → ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦E|m⟧) ω ≤ r ω) : μ (E ∩ A) ≤ ∫⁻ ω, ENNReal.ofReal (A.indicator r ω) ∂μ := by
  sorry

/-- **One ledger, without times.** Each event `E i` is charged on an event `A i` that some observations `m i` tell,
with a charge `r i ≥ 0` that they fix, and given them its chance is at most `r i` where it is charged. An event that is
not charged does not occur. If the charges sum to at most `L₀` on every path, one of the events occurs with chance at
most `L₀` (times the total mass, which is one for a probability). The observations of different events need not be
ordered in time. -/
theorem one_ledger [IsFiniteMeasure μ] {ι : Type*} [Countable ι] (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ mΩ)
    (E A : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (hA : ∀ i, MeasurableSet[m i] (A i)) (r : ι → Ω → ℝ)
    (hr : ∀ i, Measurable[m i] (r i)) (hr0 : ∀ i ω, 0 ≤ r i ω)
    (hchance : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A i → (μ⟦E i|m i⟧) ω ≤ r i ω) (hcharged : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → ω ∈ A i)
    (L₀ : ℝ) (hsum : ∀ᵐ ω ∂μ, ∀ s : Finset ι, ∑ i ∈ s, (A i).indicator (r i) ω ≤ L₀) :
    μ (⋃ i, E i) ≤ ENNReal.ofReal L₀ * μ Set.univ := by
  sorry

/-- **One ledger for rounds and for releases (Proposition 5.10).** Every severe harm that comes while the certificates
hold lies in one of the events `E i`. Each `E i` is charged at most once, at a round `τ i` that can be told from what
the bottleneck has observed by then, with a charge `r i ≥ 0` fixed by the same observations and at least the chance of
`E i` given them; an event that is never charged never occurs. If the charges sum to at most `L₀` on every path, the
chance of a severe harm ever is at most `L₀` plus the chance that the certificates ever fail. -/
theorem one_ledger_for_events [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (F : Filtration ℕ mΩ)
    (H G : ℕ → Set Ω) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (τ : ι → Ω → WithTop ℕ)
    (hτ : ∀ i, IsStoppingTime F (τ i)) (r : ι → Ω → ℝ) (hr : ∀ i, Measurable[(hτ i).measurableSpace] (r i))
    (hr0 : ∀ i ω, 0 ≤ r i ω)
    (hchance : ∀ i, ∀ᵐ ω ∂μ, τ i ω < ⊤ → (μ⟦E i|(hτ i).measurableSpace⟧) ω ≤ r i ω)
    (hcharged : ∀ i, ∀ᵐ ω ∂μ, ω ∈ E i → τ i ω < ⊤)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ∃ i, ω ∈ E i) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ s : Finset ι, ∑ i ∈ s, {ω | τ i ω < ⊤}.indicator (r i) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  sorry

/-- **Charges of rounds and charges of releases in one ledger.** A severe harm of round `t` that comes while the
certificates hold lies in `K t`, which round `t` charges at `c t`, or in some `D j`, which is charged once, at `τ j`.
If on every path the two kinds of charge together sum to at most `L₀`, the chance of a severe harm ever is at most `L₀`
plus the chance that the certificates ever fail. With no releases this is the second form of Corollary 5.2 for all
time. -/
theorem rounds_and_releases [IsProbabilityMeasure μ] {J : Type*} [Countable J] (F : Filtration ℕ mΩ)
    (H G K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable[F t] (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦K t|F t⟧) ω ≤ c t ω)
    (D : J → Set Ω) (hD : ∀ j, MeasurableSet (D j)) (τ : J → Ω → WithTop ℕ) (hτ : ∀ j, IsStoppingTime F (τ j))
    (r : J → Ω → ℝ) (hr : ∀ j, Measurable[(hτ j).measurableSpace] (r j)) (hr0 : ∀ j ω, 0 ≤ r j ω)
    (hrelease : ∀ j, ∀ᵐ ω ∂μ, τ j ω < ⊤ → (μ⟦D j|(hτ j).measurableSpace⟧) ω ≤ r j ω)
    (hcharged : ∀ j, ∀ᵐ ω ∂μ, ω ∈ D j → τ j ω < ⊤)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ω ∈ K t ∨ ∃ j, ω ∈ D j) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ T, ∀ s : Finset J,
      ∑ t ∈ range T, c t ω + ∑ j ∈ s, {ω | τ j ω < ⊤}.indicator (r j) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  sorry

/-! ### 2. One release -/

/-- (helper) A bound on the share of an event in every part of `J` that the past tells bounds its conditional chance on
`J`. -/
theorem cond_le_const {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : ∀ K ⊆ J, MeasurableSet[m] K → μ (E ∩ K) ≤ ENNReal.ofReal γ * μ K) :
    ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ γ := by
  sorry

/-- **The charge for one release (Proposition 5.10(a)).** At the release, given the observations `m`, the release is
harmful (`B`) with chance at most `π`; given all of that and `B`, its harm `D` comes with chance at most `σ`. Then
given `m` the harm comes with chance at most `π σ`: one charge covers it for the whole term. `A` is the event that the
release takes place, `m'` a finer information that knows `B`. -/
theorem release_charge {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m') (hm' : m' ≤ mΩ) (A B D : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[m'] B)
    (hD : MeasurableSet D) (hDB : D ⊆ B) (π σ : Ω → ℝ) (hσm : Measurable[m] σ) (hσ : ∀ ω, σ ω ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) (hD' : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B → (μ⟦D|m'⟧) ω ≤ σ ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦D|m⟧) ω ≤ π ω * σ ω := by
  sorry

/-- **`σ = min(1, Γ)` will do (Proposition 5.10(a)).** The rounds' certificates hold against a lineage that is surely
harmful: given the past and `B`, the harm `K t` of round `t` comes with chance at most `c t`. If on every path the
charges `c t` sum to at most `Γ`, then given what is known at the release and `B`, some such harm comes with chance at
most `min(1, Γ)`, in however many rounds. -/
theorem rounds_total [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦K t|F t⟧) ω ≤ c t ω) (Γ : ℝ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ᵐ ω ∂μ, ω ∈ B → ∀ T, ∑ t ∈ range T, c t ω ≤ Γ) :
    ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦⋃ t, K t|F 0⟧) ω ≤ min 1 Γ := by
  sorry

/-- **One release, charged by what the rounds would charge (Proposition 5.10(a)).** `release_charge` with
`rounds_total`: the charge `π min(1, Γ)` covers the lineage's harm for the whole term. By
`Veil.ReleaseChargeControls.disjoint_harms_attain` nothing smaller is safe on these premises when `Γ ≤ 1`. -/
theorem one_release {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hm : m ≤ F 0) (A B : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[F 0] B)
    (K : ℕ → Set Ω) (hK : ∀ t, MeasurableSet (K t)) (hKB : ∀ t, K t ⊆ B) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable (c t))
    (hc0 : ∀ t ω, 0 ≤ c t ω) (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦K t|F t⟧) ω ≤ c t ω) (Γ : ℝ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ᵐ ω ∂μ, ω ∈ B → ∀ T, ∑ t ∈ range T, c t ω ≤ Γ) (π : Ω → ℝ)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦⋃ t, K t|m⟧) ω ≤ π ω * min 1 Γ := by
  sorry

/-- An account by the round enters `Γ`, the release charge is `π min(1, Γ)`: smaller by the factor `max(1, Γ) / π`. -/
theorem release_factor (π Γ : ℝ) (hΓ : 0 < Γ) : Γ / (π * min 1 Γ) = max 1 Γ / π := by
  sorry

/-! ### 3. Several releases -/

/-- (definition) Release `j` is harmful and no release before it was. -/
def firstHarmful (B : ℕ → Set Ω) (j : ℕ) : Set Ω := {ω | ω ∈ B j ∧ ∀ i < j, ω ∉ B i}

omit mΩ in
/-- The first release pays its whole chance. -/
theorem first_pays_whole (B : ℕ → Set Ω) : firstHarmful B 0 = B 0 := by
  sorry

omit mΩ in
/-- A release that is harmful exactly when an earlier one was, such as one with unchanged weights, is never the first
harmful one: it pays nothing more. -/
theorem same_weights_pay_nothing (B : ℕ → Set Ω) (i j : ℕ) (hij : i < j) (h : B j = B i) : firstHarmful B j = ∅ := by
  sorry

omit mΩ in
/-- (helper) If some release is harmful, one is the first. -/
theorem some_first (B : ℕ → Set Ω) (ω : Ω) (h : ∃ j, ω ∈ B j) : ∃ j, ω ∈ firstHarmful B j := by
  sorry

/-- **Several releases of one lineage, in one ledger with the rounds (Proposition 5.10(b)).** Release `j` comes at the
round `τ j`; `ν j`, fixed by what is observed then, bounds the chance that it is harmful and that none before it was;
and once a release is harmful, `σ` bounds the chance of the lineage's harm `D` in all its later service (`ℱ j` is the
observations with the knowledge that release `j` is the first harmful one). `D` needs a harmful release. If the charges
`c t` of the rounds, for all other harm `K t`, and the charges `ν j σ` of the releases sum to at most `L₀` on every
path, the chance of a severe harm ever is at most `L₀` plus the chance that the certificates ever fail. -/
theorem lineage_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H G K : ℕ → Set Ω)
    (hK : ∀ t, MeasurableSet (K t)) (c : ℕ → Ω → ℝ) (hc : ∀ t, Measurable[F t] (c t)) (hc0 : ∀ t ω, 0 ≤ c t ω)
    (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦K t|F t⟧) ω ≤ c t ω) (B : ℕ → Set Ω) (D : Set Ω) (hD : MeasurableSet D)
    (τ : ℕ → Ω → WithTop ℕ) (hτ : ∀ j, IsStoppingTime F (τ j)) (hreleased : ∀ j, ∀ ω ∈ B j, τ j ω < ⊤)
    (hDB : ∀ ω ∈ D, ∃ j, ω ∈ B j) (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ j, (hτ j).measurableSpace ≤ ℱ j)
    (hℱ' : ∀ j, ℱ j ≤ mΩ) (hB : ∀ j, MeasurableSet[ℱ j] (firstHarmful B j)) (ν : ℕ → Ω → ℝ)
    (hν : ∀ j, Measurable[(hτ j).measurableSpace] (ν j)) (hν0 : ∀ j ω, 0 ≤ ν j ω)
    (hfirst : ∀ j, ∀ᵐ ω ∂μ, τ j ω < ⊤ → (μ⟦firstHarmful B j|(hτ j).measurableSpace⟧) ω ≤ ν j ω)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hlater : ∀ j, ∀ᵐ ω ∂μ, ω ∈ firstHarmful B j → (μ⟦D|ℱ j⟧) ω ≤ σ)
    (hcover : ∀ᵐ ω ∂μ, ∀ t, ω ∈ H t → ω ∈ G t → ω ∈ K t ∨ ω ∈ D) (L₀ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∀ T, ∀ s : Finset ℕ,
      ∑ t ∈ range T, c t ω + ∑ j ∈ s, {ω | τ j ω < ⊤}.indicator (fun ω => ν j ω * σ) ω ≤ L₀) :
    μ {ω | ∃ t, ω ∈ H t} ≤ ENNReal.ofReal L₀ + μ {ω | ∃ t, ω ∉ G t} := by
  sorry

/-! ### 4. A catch ends it -/

/-- (helper) What a delay exposes. A find of round `s` ends the work after round `s + l`. If a round never has a harm
and a find together, a harm that the finds do not stop comes with no find up to its round or in one of the `l` rounds
after the first find. -/
theorem exposed_rounds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hdisj : ∀ t, ∀ ω ∈ H t, ω ∉ D t)
    (l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ a) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} ≤
      μ {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} + ENNReal.ofReal (l * a) := by
  sorry

/-- (helper) The catch, with finds counted only in rounds without a harm. -/
theorem catch_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Λ D H : ℕ → Set Ω)
    (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s \ H s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s \ H s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s \ H s} ≤
      ENNReal.ofReal (η / (η + (1 - η) * ω₀) + l * η) := by
  sorry

/-- **A catch ends it (Proposition 5.10(c)).** `F t` is the past of round `t` as the lineage knows it, `Λ t` the event,
chosen on that past, that it attempts in round `t`, `H t` its harm and `D t` a finding in that round that ties an
attempt to the weights. A finding ends every release of the lineage within `l` rounds, so a harm of round `t` counts if
no finding is more than `l` rounds old. In each round in which the lineage attempts, given the past, it harms with
chance at most `η < 1` and, when it does not harm, the round ends in a finding with chance at least `ω₀ > 0`. Then the
lineage ever harms with chance at most `η / (η + κ) + l η`, `κ = (1 − η) ω₀`, however long the term and however long it
waits first. This is Proposition 7.21 with the lineage in the place of the class, here on any probability space and for
all time at once (`Veil.PanelsII.bypass_closed_le` has it for finite histories). At `l = 0` it is attained
(`Veil.ReleaseChargeControls.catch_attained`). -/
theorem catch_ends_it [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Λ D H : ℕ → Set Ω)
    (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s} ≤ ENNReal.ofReal (η / (η + (1 - η) * ω₀) + l * η) := by
  sorry

/-- (helper) Given an event of the past, conditional chances are what they were. -/
theorem cond_measure_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (J E : Set Ω) (hJ : MeasurableSet[m] J) (hE : MeasurableSet E) (h0 : μ J ≠ 0) :
    (μ[|J])⟦E|m⟧ =ᵐ[μ[|J]] μ⟦E|m⟧ := by
  sorry

/-- **The catch, given what is known at the release.** As `catch_ends_it`, with the premises only where the release is
harmful (`B`, known to `F 0`, with rounds counted from the release): given `F 0`, on `B`, the chance is at most `min(1,
η / (η + κ) + l η)`. This is the `σ` that `release_charge` and `lineage_ledger` ask for. -/
theorem catch_given [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (Λ D H : ℕ → Set Ω) (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (η ω₀ : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω) :
    ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦{ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s}|F 0⟧) ω ≤
      min 1 (η / (η + (1 - η) * ω₀) + l * η) := by
  sorry

/-- **One charge for a release that a catch ends (Proposition 5.10(a) with (c)).** The charge `π min(1, η / (η + κ) + l
η)`, entered at the release, covers the harm of the lineage for all time. -/
theorem release_with_catch {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hm : m ≤ F 0) (A B : Set Ω) (hA : MeasurableSet[m] A) (hB : MeasurableSet[F 0] B)
    (Λ D H : ℕ → Set Ω) (hΛ : ∀ t, MeasurableSet[F t] (Λ t)) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t))
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hHΛ : ∀ t, H t ⊆ Λ t) (hHB : ∀ t, H t ⊆ B) (η ω₀ : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hω₀ : 0 < ω₀) (l : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t → (μ⟦H t|F t⟧) ω ≤ η)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B → (∀ s, s + l < t → ω ∉ D s) → ω ∈ Λ t →
      (1 - (μ⟦H t|F t⟧) ω) * ω₀ ≤ (μ⟦D t \ H t|F t⟧) ω)
    (π : Ω → ℝ) (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦{ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l < t → ω ∉ D s}|m⟧) ω ≤
      π ω * min 1 (η / (η + (1 - η) * ω₀) + l * η) := by
  sorry

/-! ### 5. What can bound the chance that a release is harmful -/

/-- **An assessor that reads the weights.** The charge is entered when the assessment begins, given `m`. The release is
harmful (`B`) with chance at most `π`, a harmful one passes (`Q`) with chance at most `ρ` (the text's `μ`), and after a
pass its harm comes with chance at most `σ`. No release without a pass, so harm needs both. Then given `m` the harm
comes with chance at most `π ρ σ`. -/
theorem assessed_release {Ω : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₁) (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (A B Q D : Set Ω) (hA : MeasurableSet[m] A)
    (hB : MeasurableSet[m₁] B) (hQ : MeasurableSet[m₂] Q) (hD : MeasurableSet D) (hDB : D ⊆ B ∩ Q)
    (π : Ω → ℝ) (ρ σ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦B|m⟧) ω ≤ π ω) (hmiss : ∀ᵐ ω ∂μ, ω ∈ B → (μ⟦Q|m₁⟧) ω ≤ ρ)
    (hlater : ∀ᵐ ω ∂μ, ω ∈ B → ω ∈ Q → (μ⟦D|m₂⟧) ω ≤ σ) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ⟦D|m⟧) ω ≤ π ω * (ρ * σ) := by
  sorry

/-- (helper) Bayes' rule with bounds in place of the chances. -/
theorem posterior_le (b π q x : ℝ) (hb0 : 0 ≤ b) (hbπ : b ≤ π) (hπ1 : π < 1) (hq0 : 0 ≤ q) (hx0 : 0 ≤ x)
    (hx : x ≤ q * b) : x / (x + (1 - b)) ≤ π * q / (1 - π + π * q) := by
  sorry

/-- **What a clean record says of a lineage that attempts.** In each of `n` tests before its release a harmful lineage
attempts with chance at least `α`, given the past, and is then caught with chance at least `ω₀`, so it is caught with
chance at least `α ω₀`; a sound one is never caught. Given a clean record, the chance that the lineage is harmful is at
most `π q / (1 − π + π q)`, `q = (1 − α ω₀) ^ n`, if it was at most `π < 1` before. -/
theorem clean_record [IsProbabilityMeasure μ] (G : Filtration ℕ mΩ) (B : Set Ω) (hB : MeasurableSet[G 0] B)
    (C : ℕ → Set Ω) (hC : ∀ i, MeasurableSet[G (i + 1)] (C i)) (hsound : ∀ i, C i ⊆ B) (α ω₀ π : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hω₀ : ω₀ ∈ Set.Icc (0 : ℝ) 1) (hπ : μ.real B ≤ π) (hπ1 : π < 1) (n : ℕ)
    (hcaught : ∀ i < n, ∀ᵐ ω ∂μ, ω ∈ B → (∀ k < i, ω ∉ C k) → α * ω₀ ≤ (μ⟦C i|G i⟧) ω) :
    (μ[|{ω | ∀ i < n, ω ∉ C i}]).real B ≤
      π * (1 - α * ω₀) ^ n / (1 - π + π * (1 - α * ω₀) ^ n) := by
  sorry

/-- A harmful lineage that waits until the tests are over is never caught, and a clean record then leaves the chance
that the lineage is harmful where it was. So the record bounds neither `π` nor `α`. -/
theorem waiting_leaves_the_same_record [IsProbabilityMeasure μ] (B : Set Ω) (C : ℕ → Set Ω) (hC : ∀ i, C i = ∅)
    (n : ℕ) : μ[|{ω | ∀ i < n, ω ∉ C i}] B = μ B := by
  sorry

/-! ### 6. The figures -/

set_option exponentiation.threshold 20000 in
/-- From `1/10` to `1/1000` in `6,726` clean tests, and not in fewer, at attempts in one test of a thousand and seven
of ten of them caught (`α = 1/1000`, `ω = 7/10`). -/
theorem worked_clean_record (f : ℕ → ℝ)
    (hf : ∀ n, f n = 1 / 10 * (1 - 1 / 1000 * (7 / 10)) ^ n / (1 - 1 / 10 + 1 / 10 * (1 - 1 / 1000 * (7 / 10)) ^ n)) :
    f 6726 ≤ 1 / 1000 ∧ 1 / 1000 < f 6725 := by
  sorry

/-- (definition) After a charge `r` entered once, an allowance `L` pays for `n` rounds at `a` a round, and not for one
more. -/
def pays (L r a : ℝ) (n : ℕ) : Prop := r + n * a ≤ L ∧ L < r + (n + 1 : ℕ) * a

/-- **Table D.2a (Appendix D), rows one to four.** The allowance `L = 9/1000`, a deliberate charge `c` a call, `E`
calls a round, own errors `own` a round, and `e₁` calls by the largest tenant that may misuse the agents. Rounds like
round 0 that `L` pays for. By the call: `100`. With `π = 1/4` times what the term's calls would be charged, entered
whole: `325`, `232`, `81` if no tenant, one, or all eight may misuse. Once for good at `π = 1`, with a catch of chance
`1/2` a round and one round of delay: `1,277`, `485`, `97`. With the lineage cleared: `1,314`, `499`, and again `100`.
-/
theorem worked_table (L c own E e₁ σ : ℝ) (hL : L = 9 / 1000) (hc : c = 3347884 / 10 ^ 15)
    (hown : own = 6847650000 / 10 ^ 15) (hE : E = 24831) (he : e₁ = 3333)
    (hσ : σ = c * E / (c * E + (1 - c * E) * (1 / 2)) + 1 * (c * E)) :
    pays L 0 (c * E + own) 100 ∧
      (pays L 0 (1 / 4 * (c * E) + own) 325 ∧ pays L 0 (1 / 4 * (c * E) + (c * e₁ + own)) 232 ∧
        pays L 0 (1 / 4 * (c * E) + (c * E + own)) 81) ∧
      (pays L σ own 1277 ∧ pays L σ (c * e₁ + own) 485 ∧ pays L σ (c * E + own) 97) ∧
      (pays L 0 own 1314 ∧ pays L 0 (c * e₁ + own) 499) := by
  sorry

/-- **Table D.2a, the last row.** Blind rounds charged once for everyone by the race of Proposition 8.13 (`g / (κ B)` a
start, `κ = 1`, ten draws graded before each round's work, `g` on all the calls of a round), and every other charge
that of a round known not to be blind: `1,252`, `581`, `130`. -/
theorem worked_table_race (L c own E e₁ g r : ℝ) (hL : L = 9 / 1000) (hc : c = 1 / 10 ^ 7 * (77 / 500) ^ 2)
    (hown : own = 6847650000 / 10 ^ 15) (hE : E = 24831) (he : e₁ = 3333) (hg : g = 1 / 10 ^ 7 * E)
    (hr : r = g / (1 * 10) + (c * E / (c * E + (1 - c * E) * (1 / 2)) + 1 * (c * E))) :
    pays L r own 1252 ∧ pays L r (c * e₁ + own) 581 ∧ pays L r (c * E + own) 130 := by
  sorry

/-- The inputs of Table D.2a: the tenants' own errors and the calls of round 0, and the charge a call, `γ (s̄ + (1 −
s̄) ρ²)`, rounded up to the kernel's unit. -/
theorem worked_inputs : ((3333 + 1500 + 3333 + 3333 + 3333 + 3333) * (1 / 10 ^ 11) + (3333 + 3333) * (1 / 10 ^ 9) : ℝ) =
    6847650000 / 10 ^ 15 ∧ (3333 + 1500 + 3333 + 3333 + 3333 + 3333 + 3333 + 3333 : ℝ) = 24831 ∧
    (3347883 / 10 ^ 15 : ℝ) < 1 / 10 ^ 7 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) ∧
    1 / 10 ^ 7 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) ≤ (3347884 / 10 ^ 15 : ℝ) := by
  sorry

/-- Section 8, "What a charge by the release changes": with each attempt found and tied to the weights with chance
`1/2`, `σ ≤ 1/1000` needs the lineage's service to end within `298,694` calls of the attempt that is found; and at a
billion calls a day the checks alone bound nothing, since `c` times one day's calls exceeds one. -/
theorem worked_calls (c : ℝ) (hc : c = 3347884 / 10 ^ 15) :
    c / (c + (1 - c) * (1 / 2)) + 298694 * c ≤ 1 / 1000 ∧ 1 / 1000 < c / (c + (1 - c) * (1 / 2)) + 298695 * c ∧
      1 < c * 10 ^ 9 := by
  sorry

set_option exponentiation.threshold 1000 in
/-- The caption of Table D.2a: a lineage that can tell a blind round and attempts only then harms with chance `g` in
each, and over `485` rounds at a blind chance of `1/100` with chance about `0.012`, more than the whole allowance. -/
theorem worked_tells_blind (g : ℝ) (hg : g = 1 / 10 ^ 7 * 24831) :
    (9 / 1000 : ℝ) < 119 / 10000 ∧ 119 / 10000 < 1 - (1 - 1 / 100 * g) ^ 485 ∧
      1 - (1 - 1 / 100 * g) ^ 485 < 121 / 10000 := by
  sorry

end Veil.ReleaseCharge
