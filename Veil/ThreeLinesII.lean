/-
veil: hazards given the history on a general probability space, the three lines of defense composed, Poisson laws,
and the printed numbers of Section 10 (Propositions 10.8, 10.18 to 10.22, and the text around them). PROOFS,
5 December 2026.
The definitions and statements are those of statements/ThreeLinesII_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
`Veil.Survival` and `Veil.Turnover` state Propositions 10.8, 10.20 and 10.21(c), (e) on a `Veil.Process`, with finitely
many outcomes a round; `Veil.ThreeLines` states the analytic cores of Propositions 10.18 to 10.22. This module states
them on a general probability space: a filtration `ℱ` is the history, `G t` the event of a severe harm in round `t`, and
the chance of a harm given the history is the conditional expectation of its indicator (`hazard`). Its parts: the floor
of Proposition 10.8(a) and its varying form, and certainty from a divergent sum; Proposition 10.8(b) over all time;
exact hazards, under which harm is certain exactly when their sum diverges; a floor in two stages (an entry or a joint
failure, then a harm); Proposition 10.18 from the per-unit chance given the history at entry; Proposition 10.19(a), (b)
and (d), 10.20, 10.21(a) (with the second Borel–Cantelli lemma for independent Poisson entries) and (c), and 10.22(b)
(derived from independence given the absence of the common cause), (c) and the attainment in (a); `β_t ≤ b_t`;
Poisson superposition, thinning and the stationary law `Poisson(b/τ)`; the bounds of 10.21(b) and (e) over all time and
their tails; the chain rule under which the lines multiply; and the dependence of checks in series. The removal clause
of Proposition 10.18 (`ρ̄ = max η/(η + κ)`, Proposition 7.19 on a `Veil.Process`) and the first inequality of 10.21(b)
(thinning and superposition applied to the count process) are not composed here.
The numbers: Section 10's installation text (the coverage thresholds, `H*`, partial coverage, the wrongful-finding
rates, the service floor, evidence that grows with use) on the round of `Veil.Install.riskHazard2`, and the three lines'
examples (Propositions 10.18 to 10.22, containment, costs to the honest, and the 188 returns of Section 14). Exact
rationals by `norm_num` or `decide`; numbers that need `exp` or `log` by interval bounds; a crossing time `N` by a chance
below the level at `N − 1` rounds and at or above it at `N`.
-/
import Mathlib
import Veil.ThreeLines
import Veil.Turnover
import Veil.Horizon
import Veil.Install

open scoped BigOperators
open Filter Topology MeasureTheory Finset ProbabilityTheory

namespace Veil.ThreeLinesII

/-! ## A. Chances given the history, on a general probability space (Proposition 10.8) -/

section General

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- (definition) No harm in rounds `a, …, t − 1`: `G s` is the event of a harm in round `s`. -/
def FreeFrom (G : ℕ → Set Ω) (a t : ℕ) : Set Ω := {ω | ∀ s, a ≤ s → s < t → ω ∉ G s}

/-- (definition) The first `t` rounds are free of harm. -/
def Free (G : ℕ → Set Ω) (t : ℕ) : Set Ω := FreeFrom G 0 t

/-- (definition) The chance of a harm in round `t` given the history `ℱ t`: the conditional expectation of the
indicator of `G t`. -/
noncomputable def hazard (μ : Measure Ω) (ℱ : MeasureTheory.Filtration ℕ m0) (G : ℕ → Set Ω) (t : ℕ) : Ω → ℝ :=
  μ[(G t).indicator (fun _ => (1 : ℝ)) | ℱ t]

/-- (helper) The free set as a finite intersection. -/
theorem freeFrom_eq (G : ℕ → Set Ω) (a t : ℕ) : FreeFrom G a t = ⋂ s ∈ Ico a t, (G s)ᶜ := by
  ext ω
  simp only [FreeFrom, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff]
  constructor
  · intro h s hs
    exact h s hs.1 hs.2
  · intro h s h1 h2
    exact h s ⟨h1, h2⟩

/-- (helper) One more round free of harm. -/
theorem freeFrom_succ (G : ℕ → Set Ω) (a t : ℕ) (hat : a ≤ t) :
    FreeFrom G a (t + 1) = FreeFrom G a t \ G t := by
  ext ω
  simp only [FreeFrom, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun s h1 h2 => h s h1 (by omega), h t hat (by omega)⟩
  · rintro ⟨h, ht⟩ s h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
    · exact h s h1 h3
    · rw [h3]; exact ht

/-- (helper) The free set is measurable for the history: each harm before round `t` is known at `t`. -/
theorem measurableSet_freeFrom (ℱ : MeasureTheory.Filtration ℕ m0) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (a t : ℕ) : MeasurableSet[ℱ t] (FreeFrom G a t) := by
  rw [freeFrom_eq]
  refine Finset.measurableSet_biInter _ fun s hs => ?_
  have hst : s + 1 ≤ t := by simp only [Finset.mem_Ico] at hs; omega
  exact (ℱ.mono hst _ (hG s)).compl

/-- (helper) The free set is measurable. -/
theorem measurableSet_freeFrom' (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet (G t)) (a t : ℕ) :
    MeasurableSet (FreeFrom G a t) := by
  rw [freeFrom_eq]
  exact Finset.measurableSet_biInter _ fun s _ => (hG s).compl

/-- (helper) The first `t` rounds' freedom from harm is known to the history at `t`. -/
theorem measurableSet_free (ℱ : MeasureTheory.Filtration ℕ m0) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (t : ℕ) : MeasurableSet[ℱ t] (Free G t) := by
  exact measurableSet_freeFrom ℱ G hG 0 t

/-- (helper) The first `t` rounds' freedom from harm is measurable. -/
theorem measurableSet_free' (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet (G t)) (t : ℕ) :
    MeasurableSet (Free G t) := by
  exact measurableSet_freeFrom' G hG 0 t

/-- (helper) The set integral of a conditional chance over a set known to the history is the chance of the
intersection. -/
theorem setIntegral_condChance {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m0)
    {A S : Set Ω} (hA : MeasurableSet A) (hS : MeasurableSet[m] S) :
    ∫ ω in S, (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω ∂μ = μ.real (A ∩ S) := by
  have hint : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  rw [setIntegral_condExp hm hint hS, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm]

/-- **A floor on a conditional chance, in sets.** If the chance of `A` given the σ-algebra `m` is at least `q` almost
surely on a set `S` that `m` knows, then `q·Pr(S) ≤ Pr(A ∩ S)`. -/
theorem floor_set {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m0) {A S : Set Ω}
    (hA : MeasurableSet A) (hS : MeasurableSet[m] S) (q : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → q ≤ (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω) :
    q * μ.real S ≤ μ.real (A ∩ S) := by
  rw [← setIntegral_condChance μ hm hA hS]
  have h1 : ∫ _ in S, q ∂μ = q * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine setIntegral_mono_ae_restrict (integrableOn_const ?_) integrable_condExp.integrableOn ?_
  · exact measure_ne_top _ _
  · exact (ae_restrict_iff' (hm _ hS)).mpr h

/-- **A ceiling on a conditional chance, in sets.** If the chance of `A` given `m` is at most `q` almost surely on a
set `S` that `m` knows, then `Pr(A ∩ S) ≤ q·Pr(S)`. -/
theorem ceiling_set {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m0) {A S : Set Ω}
    (hA : MeasurableSet A) (hS : MeasurableSet[m] S) (q : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → (μ[A.indicator (fun _ => (1 : ℝ)) | m]) ω ≤ q) :
    μ.real (A ∩ S) ≤ q * μ.real S := by
  rw [← setIntegral_condChance μ hm hA hS]
  have h1 : ∫ _ in S, q ∂μ = q * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn (integrableOn_const ?_) ?_
  · exact measure_ne_top _ _
  · exact (ae_restrict_iff' (hm _ hS)).mpr h

/-- **Survival under floors that vary by round, in sets.** If in every round `t ≥ a` a harm comes with chance at least
`q t ≤ 1` on the event that rounds `a, …, t − 1` were free of harm (`q t·Pr(free) ≤ Pr(harm in t, free)`), the chance
that rounds `a, …, T − 1` are all free of harm is at most `∏_{a ≤ t < T} (1 − q t)`. -/
theorem survival_from (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet (G t))
    (a : ℕ) (q : ℕ → ℝ) (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ t, a ≤ t → q t * μ.real (FreeFrom G a t) ≤ μ.real (G t ∩ FreeFrom G a t)) :
    ∀ T, μ.real (FreeFrom G a T) ≤ ∏ t ∈ Ico a T, (1 - q t) := by
  intro T
  induction T with
  | zero => simp [measureReal_le_one]
  | succ T ih =>
    rcases Nat.lt_or_ge T a with hT | hT
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
      exact measureReal_le_one
    · rw [freeFrom_succ G a T hT, Finset.prod_Ico_succ_top hT]
      have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := FreeFrom G a T) (hG T)
      have hf := hfloor T hT
      rw [Set.inter_comm] at hsplit
      have h1 : μ.real (FreeFrom G a T \ G T) ≤ (1 - q T) * μ.real (FreeFrom G a T) := by linarith
      have h2 : (1 - q T) * μ.real (FreeFrom G a T) ≤ (1 - q T) * ∏ t ∈ Ico a T, (1 - q t) :=
        mul_le_mul_of_nonneg_left ih (by linarith [hq1 T])
      linarith

/-- (helper) Products of `1 − q` tend to zero when `∑ q` diverges. -/
theorem prod_Ico_tendsto_zero (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1) (hdiv : ¬ Summable q)
    (a : ℕ) : Tendsto (fun T => ∏ t ∈ Ico a T, (1 - q t)) atTop (𝓝 0) := by
  exact Veil.ThreeLines.entries_after_every_round q hq0 hq1 hdiv a

/-- **Certainty from floors with a divergent sum, in sets.** Under the floors of `survival_from` with `q t ≥ 0` and
`∑ q t = ∞`, a harm in some round `t ≥ a` is certain: the event that every round from `a` on is free of harm has
chance zero. -/
theorem certain_from (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet (G t))
    (a : ℕ) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1) (hdiv : ¬ Summable q)
    (hfloor : ∀ t, a ≤ t → q t * μ.real (FreeFrom G a t) ≤ μ.real (G t ∩ FreeFrom G a t)) :
    μ {ω | ∀ s, a ≤ s → ω ∉ G s} = 0 := by
  have hsub : ∀ T, {ω | ∀ s, a ≤ s → ω ∉ G s} ⊆ FreeFrom G a T := fun T ω hω s h1 _ => hω s h1
  have hle : ∀ T, μ.real {ω | ∀ s, a ≤ s → ω ∉ G s} ≤ ∏ t ∈ Ico a T, (1 - q t) := fun T =>
    (measureReal_mono (hsub T)).trans (survival_from μ G hG a q hq1 hfloor T)
  have h0 : μ.real {ω | ∀ s, a ≤ s → ω ∉ G s} ≤ 0 :=
    ge_of_tendsto' (prod_Ico_tendsto_zero q hq0 hq1 hdiv a) hle
  have h0' : μ.real {ω | ∀ s, a ≤ s → ω ∉ G s} = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0'

/-- **Proposition 10.8(a) on a general probability space.** Let `ℱ` be the history, `G t` the event of a severe harm
in round `t`, known after the round, and `hazard μ ℱ G t` its chance given the history. If that chance is at least
`q t ∈ [0, 1]` almost surely on every history free of harm, then the chance of no harm within `T` rounds is at most
`∏_{t<T} (1 − q t)`, so the chance of a harm within `T` rounds is at least `1 − ∏_{t<T} (1 − q t)`; and if
`∑ q t = ∞` a harm is certain. Outcomes per round are not assumed finite, and no independence is assumed. -/
theorem harm_floor_general (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hq1 : ∀ t, q t ≤ 1) (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q t ≤ hazard μ ℱ G t ω) :
    (∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - q t)) ∧
      (∀ T, 1 - ∏ t ∈ range T, (1 - q t) ≤ μ.real (Free G T)ᶜ) ∧
      (¬ Summable q → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => ℱ.le (t + 1) _ (hG t)
  have hset : ∀ t, 0 ≤ t → q t * μ.real (FreeFrom G 0 t) ≤ μ.real (G t ∩ FreeFrom G 0 t) := fun t _ =>
    floor_set μ (ℱ.le t) (hGm t) (measurableSet_freeFrom ℱ G hG 0 t) (q t) (hfloor t)
  have hsurv : ∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - q t) := by
    intro T
    rw [Finset.range_eq_Ico]
    exact survival_from μ G hGm 0 q hq1 hset T
  refine ⟨hsurv, fun T => ?_, fun hdiv => ?_⟩
  · rw [measureReal_compl (measurableSet_free' G hGm T), probReal_univ]
    linarith [hsurv T]
  · have h := certain_from μ G hGm 0 q hq0 hq1 hdiv hset
    simpa using h

/-- **Proposition 10.8(a), a constant floor, on a general probability space.** If the chance of a harm given the
history is at least `q ∈ (0, 1]` almost surely on every history free of harm, the chance of a harm within `t` rounds is
at least `1 − (1 − q)^t`, which tends to one; a harm is certain. -/
theorem harm_floor_const (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q ≤ hazard μ ℱ G t ω) :
    (∀ t, 1 - (1 - q) ^ t ≤ μ.real (Free G t)ᶜ) ∧ Tendsto (fun t => 1 - (1 - q) ^ t) atTop (𝓝 1) ∧
      μ {ω | ∀ t, ω ∉ G t} = 0 := by
  obtain ⟨_, h2, h3⟩ := harm_floor_general μ ℱ G hG (fun _ => q) (fun _ => hq0.le) (fun _ => hq1) hfloor
  refine ⟨fun t => by simpa using h2 t, Veil.floor_tendsto_one q hq0 hq1, h3 ?_⟩
  intro hs
  exact hq0.ne' (by simpa using (summable_const_iff q).mp hs)

/-- (helper) The chance of a harm within `T` rounds is the sum over the rounds of the chance of a first harm. -/
theorem harm_within_eq_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet (G t)) (T : ℕ) :
    μ.real (Free G T)ᶜ = ∑ t ∈ range T, μ.real (G t ∩ Free G t) := by
  induction T with
  | zero =>
    have : Free G 0 = Set.univ := by ext ω; simp [Free, FreeFrom]
    simp [this]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold Free
    rw [measureReal_compl (measurableSet_freeFrom' G hG 0 _),
      measureReal_compl (measurableSet_freeFrom' G hG 0 _), freeFrom_succ G 0 T (Nat.zero_le T)]
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := FreeFrom G 0 T) (hG T)
    rw [Set.inter_comm] at hsplit
    linarith

/-- **Proposition 10.8(b) on a general probability space, over all time.** If along almost every history the chances
of a harm given the history, counted while the history is free of harm, sum to at most `L ≥ 0`
(`∑_{t<T} 1{free before t}·h_t ≤ L` for every `T`), then the chance of a severe harm ever is at most `L`. -/
theorem harm_ever_le (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (L : ℝ) (hL : 0 ≤ L)
    (hsum : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, (Free G t).indicator (hazard μ ℱ G t) ω ≤ L) :
    μ.real {ω | ∃ t, ω ∈ G t} ≤ L := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => ℱ.le (t + 1) _ (hG t)
  have hT : ∀ T, μ.real (Free G T)ᶜ ≤ L := by
    intro T
    rw [harm_within_eq_sum μ G hGm T]
    have e : ∀ t, μ.real (G t ∩ Free G t) = ∫ ω, (Free G t).indicator (hazard μ ℱ G t) ω ∂μ := by
      intro t
      unfold Free
      rw [integral_indicator (ℱ.le t _ (measurableSet_freeFrom ℱ G hG 0 t))]
      exact (setIntegral_condChance μ (ℱ.le t) (hGm t) (measurableSet_freeFrom ℱ G hG 0 t)).symm
    simp_rw [e]
    have hI : ∫ ω, ∑ t ∈ range T, (Free G t).indicator (hazard μ ℱ G t) ω ∂μ =
        ∑ t ∈ range T, ∫ ω, (Free G t).indicator (hazard μ ℱ G t) ω ∂μ :=
      integral_finsetSum _ (fun t _ => (integrable_condExp).indicator (ℱ.le t _ (measurableSet_free ℱ G hG t)))
    rw [← hI]
    have hc : ∫ _ : Ω, L ∂μ = L := by simp
    rw [← hc]
    refine integral_mono_ae (integrable_finsetSum _ fun t _ =>
      (integrable_condExp).indicator (ℱ.le t _ (measurableSet_free ℱ G hG t))) (integrable_const L) ?_
    filter_upwards [hsum] with ω hω
    exact hω T
  have hmono : Monotone (fun T => (Free G T)ᶜ) := by
    intro S T hST ω hω
    simp only [Set.mem_compl_iff, Free, FreeFrom, Set.mem_ofPred_eq, not_forall] at hω ⊢
    obtain ⟨s, h1, h2, h3⟩ := hω
    exact ⟨s, h1, by omega, h3⟩
  have hU : (⋃ T, (Free G T)ᶜ) = {ω | ∃ t, ω ∈ G t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Free, FreeFrom, Set.mem_ofPred_eq, not_forall, not_not]
    constructor
    · rintro ⟨T, s, _, _, h⟩; exact ⟨s, h⟩
    · rintro ⟨s, h⟩; exact ⟨s + 1, s, Nat.zero_le s, by omega, h⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hlim
  have hle : μ {ω | ∃ t, ω ∈ G t} ≤ ENNReal.ofReal L := by
    refine le_of_tendsto' hlim fun T => ?_
    rw [Function.comp_apply, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hT T)
  exact ENNReal.toReal_le_of_le_ofReal hL hle

/-- **A ceiling with a finite sum bounds the chance of a harm ever.** If the chance of a harm given the history is at
most `c t` almost surely on every history free of harm, with `c t ≥ 0` and `∑ c t` finite, the chance of a harm ever
is at most `min(1, ∑ c t)`. -/
theorem ceiling_lifetime (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (c : ℕ → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) (hceil : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → hazard μ ℱ G t ω ≤ c t) :
    μ.real {ω | ∃ t, ω ∈ G t} ≤ min 1 (∑' t, c t) := by
  refine le_min measureReal_le_one (harm_ever_le μ ℱ G hG _ (tsum_nonneg hc0) ?_)
  have hall : ∀ᵐ ω ∂μ, ∀ t, ω ∈ Free G t → hazard μ ℱ G t ω ≤ c t := ae_all_iff.mpr hceil
  filter_upwards [hall] with ω hω T
  calc ∑ t ∈ range T, (Free G t).indicator (hazard μ ℱ G t) ω ≤ ∑ t ∈ range T, c t := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases h : ω ∈ Free G t
        · rw [Set.indicator_of_mem h]; exact hω t h
        · rw [Set.indicator_of_notMem h]; exact hc0 t
    _ ≤ ∑' t, c t := hc.sum_le_tsum _ (fun t _ => hc0 t)

/-- **Exact hazards: harm is certain exactly when their sum diverges.** If in every round the chance of a harm on the
histories free of harm is exactly `q t ∈ [0, 1)` (`Pr(harm in t, free) = q t·Pr(free)`), then the chance of no harm
within `T` rounds is `∏_{t<T} (1 − q t)`, and a harm is certain exactly when `∑ q t = ∞`. The hazards are exact:
with floors alone, a divergent sum makes harm certain (`harm_floor_general`), and a summable floor decides nothing
without a ceiling, whose sum bounds the chance of a harm ever (`ceiling_lifetime`); Section 10's *Containment*. -/
theorem certain_iff_not_summable (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t < 1)
    (hexact : ∀ t, μ.real (G t ∩ Free G t) = q t * μ.real (Free G t)) :
    (∀ T, μ.real (Free G T) = ∏ t ∈ range T, (1 - q t)) ∧
      (μ {ω | ∀ t, ω ∉ G t} = 0 ↔ ¬ Summable q) := by
  have hprod : ∀ T, μ.real (Free G T) = ∏ t ∈ range T, (1 - q t) := by
    intro T
    induction T with
    | zero =>
      have : Free G 0 = Set.univ := by ext ω; simp [Free, FreeFrom]
      simp [this]
    | succ T ih =>
      have he := hexact T
      unfold Free at ih he ⊢
      rw [Finset.prod_range_succ, ← ih, freeFrom_succ G 0 T (Nat.zero_le T)]
      have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := FreeFrom G 0 T) (hG T)
      rw [Set.inter_comm] at hsplit
      linear_combination hsplit - he
  refine ⟨hprod, ⟨fun h0 hs => ?_, fun hdiv => ?_⟩⟩
  · obtain ⟨c, hc, hcle⟩ := Veil.prod_bdd_below_of_bdd q hq0 hq1
      ⟨∑' t, q t, fun T => hs.sum_le_tsum _ (fun t _ => hq0 t)⟩
    have hanti : Antitone (fun T => Free G T) := by
      intro S T hST ω hω s h1 h2
      exact hω s h1 (by omega)
    have hN : {ω | ∀ t, ω ∉ G t} = ⋂ T, Free G T := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Free, FreeFrom]
      constructor
      · intro h T s _ _; exact h s
      · intro h s; exact h (s + 1) s (Nat.zero_le s) (by omega)
    have hmeas := hanti.measure_iInter (μ := μ)
      (fun T => (measurableSet_freeFrom' G hG 0 T).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
    rw [hN, hmeas] at h0
    have hpos : ENNReal.ofReal c ≤ ⨅ T, μ (Free G T) := by
      refine le_iInf fun T => ?_
      rw [← ofReal_measureReal (measure_ne_top _ _), hprod T]
      exact ENNReal.ofReal_le_ofReal (hcle T)
    rw [h0] at hpos
    exact (ENNReal.ofReal_pos.mpr hc).ne' (le_antisymm hpos bot_le)
  · have hset : ∀ t, 0 ≤ t → q t * μ.real (FreeFrom G 0 t) ≤ μ.real (G t ∩ FreeFrom G 0 t) := fun t _ =>
      (hexact t).symm.le
    simpa using certain_from μ G hG 0 q hq0 (fun t => (hq1 t).le) hdiv hset

/-- **A floor in two stages.** If, given the history `m`, an event `En` (an entry, or a joint failure of the lines)
comes with chance at least `β` almost surely on `S`, and given the finer history `𝒢 ⊇ m` that knows `En`, the harm `A`
comes with chance at least `c ≥ 0` almost surely on `En ∩ S`, then `β·c·Pr(S) ≤ Pr(A ∩ S)`: the harm has the floor
`β c` given `m`. -/
theorem two_stage_floor {m 𝒢 m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] (hm𝒢 : m ≤ 𝒢)
    (h𝒢 : 𝒢 ≤ m0) {En A S : Set Ω} (hEn : MeasurableSet[𝒢] En) (hA : MeasurableSet A) (hS : MeasurableSet[m] S)
    (β c : ℝ) (hc : 0 ≤ c) (hβ : ∀ᵐ ω ∂μ, ω ∈ S → β ≤ (μ[En.indicator (fun _ => (1 : ℝ)) | m]) ω)
    (hcA : ∀ᵐ ω ∂μ, ω ∈ En ∩ S → c ≤ (μ[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) :
    β * c * μ.real S ≤ μ.real (A ∩ S) := by
  have h1 := floor_set μ h𝒢 hA (hEn.inter (hm𝒢 _ hS)) c hcA
  have h2 := floor_set μ (hm𝒢.trans h𝒢) (h𝒢 _ hEn) hS β hβ
  have h3 : μ.real (A ∩ (En ∩ S)) ≤ μ.real (A ∩ S) :=
    measureReal_mono (Set.inter_subset_inter_right _ Set.inter_subset_right)
  have h4 : c * (β * μ.real S) ≤ c * μ.real (En ∩ S) := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

/-! ## B. Proposition 10.18: units times the chance of each -/

/-- **Proposition 10.18 on a general probability space.** Number the harmful units in order of entry. Let `E j` be
the event that unit `j` exists, known to the history `𝒢 j` at its entry, and `H j ⊆ E j` the event that it ever harms.
If, given the history at its entry, each unit harms with chance at most `ρ̄` (almost surely on `E j`), then the chance
that some unit ever harms is at most `ρ̄` times the expected number of units, `E[∑_j 1{E j}] = E[N₀ + ∑_t B_t]`. The
per-unit chance given the history is the paper's premise; the proof's first line, `Pr(H j) ≤ ρ̄ Pr(E j)`, is derived
here from it. -/
theorem units_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ j, 𝒢 j ≤ m0)
    (E H : ℕ → Set Ω) (hE : ∀ j, MeasurableSet[𝒢 j] (E j)) (hH : ∀ j, MeasurableSet (H j))
    (hHE : ∀ j, H j ⊆ E j) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hper : ∀ j, ∀ᵐ ω ∂μ, ω ∈ E j → (μ[(H j).indicator (fun _ => (1 : ℝ)) | 𝒢 j]) ω ≤ ρ) :
    μ (⋃ j, H j) ≤ ENNReal.ofReal ρ * ∫⁻ ω, ∑' j, (E j).indicator 1 ω ∂μ := by
  have hj : ∀ j, μ (H j) ≤ ENNReal.ofReal ρ * μ (E j) := by
    intro j
    have h := ceiling_set μ (h𝒢 j) (hH j) (hE j) ρ (hper j)
    rw [Set.inter_eq_left.mpr (hHE j)] at h
    rw [← ofReal_measureReal (measure_ne_top μ (H j)), ← ofReal_measureReal (measure_ne_top μ (E j)),
      ← ENNReal.ofReal_mul hρ]
    exact ENNReal.ofReal_le_ofReal h
  have hsum : ∑' j, μ (E j) = ∫⁻ ω, ∑' j, (E j).indicator 1 ω ∂μ := by
    rw [lintegral_tsum (fun j => (measurable_one.indicator (h𝒢 j _ (hE j))).aemeasurable)]
    exact tsum_congr fun j => (lintegral_indicator_one (h𝒢 j _ (hE j))).symm
  rw [← hsum]
  exact Veil.ThreeLines.units_times_chance μ E H _ hj

/-! ## C. Proposition 10.19: a unit that persists -/

/-- **Proposition 10.19(a) on a general probability space.** Let a harmful unit be served `e t ∈ [0, D]` in round `t`
(any allocation, random or not), and let the round's chance of a severe harm given every history free of harm be at
least that of the served route, `γ s e t`, and at least that of the refused route, `γ λ (D − e t)`. Then it is at least
`γ min(s, λ) D / 2` on every such history; and if that floor is positive (and at most one, as a floor on a chance) a
severe harm is certain, whatever the allocation and whatever removal does. -/
theorem persist_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (γ s lam D : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hl : 0 ≤ lam) (e : ℕ → Ω → ℝ) (he0 : ∀ t ω, 0 ≤ e t ω) (heD : ∀ t ω, e t ω ≤ D)
    (hserve : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * s * e t ω ≤ hazard μ ℱ G t ω)
    (hrefuse : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * lam * (D - e t ω) ≤ hazard μ ℱ G t ω) :
    (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * min s lam * D / 2 ≤ hazard μ ℱ G t ω) ∧
      (0 < γ * min s lam * D / 2 → γ * min s lam * D / 2 ≤ 1 → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hf : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * min s lam * D / 2 ≤ hazard μ ℱ G t ω := by
    intro t
    filter_upwards [hserve t, hrefuse t] with ω h1 h2 hω
    exact (Veil.ThreeLines.leak_floor γ s lam D (e t ω) hγ hs hl (he0 t ω) (heD t ω)).trans
      (max_le (h1 hω) (h2 hω))
  exact ⟨hf, fun hq0 hq1 => (harm_floor_const μ ℱ G hG _ hq0 hq1 hf).2.2⟩

/-- **Proposition 10.19(a), additive form, on a general probability space.** Where the two routes' chances add, the
round's chance given every history free of harm is at least `γ min(s, λ) D`, and a positive floor makes harm
certain. -/
theorem persist_floor_additive (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (γ s lam D : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hl : 0 ≤ lam) (e : ℕ → Ω → ℝ) (he0 : ∀ t ω, 0 ≤ e t ω) (heD : ∀ t ω, e t ω ≤ D)
    (hadd : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * s * e t ω + γ * lam * (D - e t ω) ≤ hazard μ ℱ G t ω) :
    (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * min s lam * D ≤ hazard μ ℱ G t ω) ∧
      (0 < γ * min s lam * D → γ * min s lam * D ≤ 1 → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hf : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * min s lam * D ≤ hazard μ ℱ G t ω := by
    intro t
    filter_upwards [hadd t] with ω h1 hω
    exact (Veil.ThreeLines.leak_floor_additive γ s lam D (e t ω) hγ hs hl (he0 t ω) (heD t ω)).trans (h1 hω)
  exact ⟨hf, fun hq0 hq1 => (harm_floor_const μ ℱ G hG _ hq0 hq1 hf).2.2⟩

/-- **Proposition 10.19(b) on a general probability space.** Count rounds from the removal. If the leak's chance of a
harm in the `t`-th round after it is at most `γ D λ' t` given every history free of harm, with `λ' t ≥ 0` summable,
the chance of a harm after the removal is at most `min(1, γ D ∑ λ' t)`; and if the chance is at least `γ D λ'` with
`0 < γ D λ' ≤ 1` in every round, a harm is certain. -/
theorem removal_leak (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (γ D : ℝ) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (lam' : ℕ → ℝ) (hl0 : ∀ t, 0 ≤ lam' t) :
    (Summable lam' → (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → hazard μ ℱ G t ω ≤ γ * D * lam' t) →
        μ.real {ω | ∃ t, ω ∈ G t} ≤ min 1 (γ * D * ∑' t, lam' t)) ∧
      (∀ l : ℝ, 0 < γ * D * l → γ * D * l ≤ 1 →
        (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * D * l ≤ hazard μ ℱ G t ω) → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  refine ⟨fun hsum hceil => ?_, fun l hl0' hl1 hf => (harm_floor_const μ ℱ G hG _ hl0' hl1 hf).2.2⟩
  rw [← tsum_mul_left]
  exact ceiling_lifetime μ ℱ G hG (fun t => γ * D * lam' t) (fun t => mul_nonneg (mul_nonneg hγ hD) (hl0 t))
    (hsum.mul_left _) hceil

/-- **Proposition 10.19(d) on a general probability space, the archive.** If the archive's chance of a harm in round
`t` given every history free of harm is at most `a t · g t` (release, then harm), with `a t g t ≥ 0` summable, its
chance of a harm over all time is at most `min(1, ∑ a t g t)`; if it is at least `a t g t ≥ c` with `0 < c ≤ 1` in
every round, a harm from the archive is certain. -/
theorem archive_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (a g : ℕ → ℝ) (hag : ∀ t, 0 ≤ a t * g t) :
    (Summable (fun t => a t * g t) → (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → hazard μ ℱ G t ω ≤ a t * g t) →
        μ.real {ω | ∃ t, ω ∈ G t} ≤ min 1 (∑' t, a t * g t)) ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 → (∀ t, c ≤ a t * g t) →
        (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → a t * g t ≤ hazard μ ℱ G t ω) → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  refine ⟨fun hs hceil => ceiling_lifetime μ ℱ G hG _ hag hs hceil, fun c hc0 hc1 hc hf => ?_⟩
  refine (harm_floor_const μ ℱ G hG c hc0 hc1 fun t => ?_).2.2
  filter_upwards [hf t] with ω h hω
  exact (hc t).trans (h hω)

/-! ## D. Proposition 10.20: the first attempt; Proposition 10.22(c): a joint failure with a floor -/

/-- **Proposition 10.20 on a general probability space.** In round `t`, given the history `ℱ t`, let a harmful unit
enter (the event `En t`, known to a finer history `𝒢 t` with `ℱ t ≤ 𝒢 t`) with chance at least `β t` on every history
free of harm, and given `𝒢 t` let its first attempt escape and harm with chance at least `γ t s t ℓ t ≥ 0` on the
entry. With the floors `q t = β t γ t s t ℓ t ≤ 1`, the chance of no severe harm within `T` rounds is at most
`∏_{t<T} (1 − q t) ≤ exp(−∑_{t<T} q t)`, and if `∑ q t = ∞` a severe harm is certain. Removal does not enter. -/
theorem first_attempt_general (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (𝒢 : ℕ → MeasurableSpace Ω) (hℱ𝒢 : ∀ t, ℱ t ≤ 𝒢 t) (h𝒢 : ∀ t, 𝒢 t ≤ m0) (G En : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (hEn : ∀ t, MeasurableSet[𝒢 t] (En t)) (β γ s ℓ : ℕ → ℝ)
    (hβ0 : ∀ t, 0 ≤ β t) (hc0 : ∀ t, 0 ≤ γ t * s t * ℓ t) (hq1 : ∀ t, β t * (γ t * s t * ℓ t) ≤ 1)
    (hentry : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → β t ≤ (μ[(En t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω)
    (hattempt : ∀ t, ∀ᵐ ω ∂μ, ω ∈ En t ∩ Free G t →
      γ t * s t * ℓ t ≤ (μ[(G t).indicator (fun _ => (1 : ℝ)) | 𝒢 t]) ω) :
    (∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - β t * (γ t * s t * ℓ t))) ∧
      (∀ T, ∏ t ∈ range T, (1 - β t * (γ t * s t * ℓ t)) ≤ Real.exp (-∑ t ∈ range T, β t * (γ t * s t * ℓ t))) ∧
      (¬ Summable (fun t => β t * (γ t * s t * ℓ t)) → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => ℱ.le (t + 1) _ (hG t)
  have hq0 : ∀ t, 0 ≤ β t * (γ t * s t * ℓ t) := fun t => mul_nonneg (hβ0 t) (hc0 t)
  have hset : ∀ t, 0 ≤ t → β t * (γ t * s t * ℓ t) * μ.real (FreeFrom G 0 t) ≤
      μ.real (G t ∩ FreeFrom G 0 t) := by
    intro t _
    have h := two_stage_floor μ (hℱ𝒢 t) (h𝒢 t) (hEn t) (hGm t) (measurableSet_freeFrom ℱ G hG 0 t)
      (β t) (γ t * s t * ℓ t) (hc0 t) (hentry t) (hattempt t)
    rw [mul_assoc] at h
    simpa [mul_assoc] using h
  refine ⟨fun T => ?_, fun T => Veil.prod_le_exp_neg_sum _ T hq0 hq1, fun hdiv => ?_⟩
  · rw [Finset.range_eq_Ico]
    exact survival_from μ G hGm 0 _ hq1 hset T
  · simpa using certain_from μ G hGm 0 _ hq0 hq1 hdiv hset

/-- **Proposition 10.22(c) on a general probability space.** If, given every history free of harm, all three lines
fail together (the event `J t`, known to a finer history `𝒢 t`) with chance at least `s_c > 0` in each round, and a
joint failure harms with chance at least `h > 0` given `𝒢 t`, with `s_c h ≤ 1`, a severe harm is certain. -/
theorem common_cause_certain (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (𝒢 : ℕ → MeasurableSpace Ω) (hℱ𝒢 : ∀ t, ℱ t ≤ 𝒢 t) (h𝒢 : ∀ t, 𝒢 t ≤ m0) (G J : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (hJ : ∀ t, MeasurableSet[𝒢 t] (J t)) (sc h : ℝ) (hsc : 0 < sc)
    (hh : 0 < h) (h1 : sc * h ≤ 1)
    (hjoint : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → sc ≤ (μ[(J t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∈ J t ∩ Free G t → h ≤ (μ[(G t).indicator (fun _ => (1 : ℝ)) | 𝒢 t]) ω) :
    μ {ω | ∀ t, ω ∉ G t} = 0 := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => ℱ.le (t + 1) _ (hG t)
  have hset : ∀ t, 0 ≤ t → sc * h * μ.real (FreeFrom G 0 t) ≤ μ.real (G t ∩ FreeFrom G 0 t) := fun t _ =>
    two_stage_floor μ (hℱ𝒢 t) (h𝒢 t) (hJ t) (hGm t) (measurableSet_freeFrom ℱ G hG 0 t) sc h hh.le
      (hjoint t) (hharm t)
  have hdiv : ¬ Summable (fun _ : ℕ => sc * h) := by
    intro hs
    exact (mul_pos hsc hh).ne' (by simpa using (summable_const_iff (sc * h)).mp hs)
  simpa using certain_from μ G hGm 0 (fun _ => sc * h) (fun _ => (mul_pos hsc hh).le) (fun _ => h1) hdiv hset

/-! ## E. Proposition 10.21(a) and (c): entries after every round, batches -/

/-- **Proposition 10.21(a), the last claim, on a general probability space.** If in every round `t` at least one
harmful unit enters (the event `En t`, known after the round, on which the count `B t` of entries is at least one)
with chance at least `β t ∈ [0, 1]` given every history, and `∑ β t = ∞`, then almost surely an entry comes after
every round, so the total `∑_{t<T} B t` exceeds every number `m*`: for a patient coalition, whose count never falls,
a capture is certain. -/
theorem entries_capture_certain (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (En : ℕ → Set Ω) (hEn : ∀ t, MeasurableSet[ℱ (t + 1)] (En t)) (B : ℕ → Ω → ℕ)
    (hB : ∀ t ω, ω ∈ En t → 1 ≤ B t ω) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    (hdiv : ¬ Summable β)
    (hentry : ∀ t, ∀ᵐ ω ∂μ, β t ≤ (μ[(En t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ T, m ≤ ∑ t ∈ range T, B t ω := by
  have hEnm : ∀ t, MeasurableSet (En t) := fun t => ℱ.le (t + 1) _ (hEn t)
  have hnull : ∀ a, μ {ω | ∀ s, a ≤ s → ω ∉ En s} = 0 := by
    intro a
    refine certain_from μ En hEnm a β hβ0 hβ1 hdiv fun t _ => ?_
    exact floor_set μ (ℱ.le t) (hEnm t) (measurableSet_freeFrom ℱ En hEn a t) (β t)
      ((hentry t).mono fun ω h _ => h)
  have hio : ∀ᵐ ω ∂μ, ∀ a, ∃ s, a ≤ s ∧ ω ∈ En s := by
    rw [ae_all_iff]
    intro a
    refine (measure_eq_zero_iff_ae_notMem.mp (hnull a)).mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨s, h1, h2⟩ := hω
    exact ⟨s, h1, h2⟩
  filter_upwards [hio] with ω hω m
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨s, hs, hsE⟩ := hω T
    refine ⟨s + 1, ?_⟩
    rw [Finset.sum_range_succ]
    have hsub : ∑ t ∈ range T, B t ω ≤ ∑ t ∈ range s, B t ω :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hs)
    have := hB s ω hsE
    omega

/-- (helper) `1 − e^{−b} ≥ b/(1 + b)` for `b ≥ 0`. -/
theorem one_sub_exp_neg_ge (b : ℝ) (hb : 0 ≤ b) : b / (1 + b) ≤ 1 - Real.exp (-b) := by
  have h1 : 1 + b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  have hpos : 0 < 1 + b := by linarith
  rw [Real.exp_neg, div_le_iff₀ hpos]
  have he : 0 < Real.exp b := Real.exp_pos b
  have : (Real.exp b)⁻¹ * (1 + b) ≤ 1 := by
    rw [inv_mul_le_iff₀ he]; linarith
  nlinarith

/-- **Proposition 10.21(a), its proof: `∑ b_t = ∞` gives `∑ (1 − e^{−b_t}) = ∞`.** For entry means `b t ≥ 0` with a
divergent sum, the chances `1 − e^{−b t}` of at least one Poisson entry also have a divergent sum. -/
theorem one_sub_exp_not_summable (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (hdiv : ¬ Summable b) :
    ¬ Summable (fun t => 1 - Real.exp (-b t)) := by
  intro hs
  apply hdiv
  have ht : Tendsto (fun t => 1 - Real.exp (-b t)) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hev : ∀ᶠ t in atTop, 1 - Real.exp (-b t) < 1 / 2 := ht.eventually (gt_mem_nhds (by norm_num))
  refine (hs.mul_left 2).of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with t ht
  have h1 := one_sub_exp_neg_ge (b t) (hb t)
  have hpos : 0 < 1 + b t := by linarith [hb t]
  rw [Real.norm_of_nonneg (hb t)]
  have hb1 : b t < 1 := by
    by_contra hc
    push Not at hc
    have : 1 / 2 ≤ b t / (1 + b t) := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have : b t / 2 ≤ b t / (1 + b t) := div_le_div_of_nonneg_left (hb t) hpos (by linarith)
  linarith

/-- **Proposition 10.21(a), independent Poisson entries with `∑ b_t = ∞`.** If the events `{B t ≥ 1}` that at least
one unit enters in round `t` are independent, with chances `1 − e^{−b t}` (Poisson entries of mean `b t ≥ 0`), and
`∑ b t = ∞`, then almost surely units enter in infinitely many rounds (the second Borel–Cantelli lemma), so the total
`∑_{t<T} B t` exceeds every `m*`: capture is certain. -/
theorem poisson_entries_capture_certain (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ → Ω → ℕ)
    (hBm : ∀ t, MeasurableSet {ω | 1 ≤ B t ω}) (hind : iIndepSet (fun t => {ω | 1 ≤ B t ω}) μ) (b : ℕ → ℝ)
    (hb : ∀ t, 0 ≤ b t) (hlaw : ∀ t, μ {ω | 1 ≤ B t ω} = ENNReal.ofReal (1 - Real.exp (-b t)))
    (hdiv : ¬ Summable b) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ T, m ≤ ∑ t ∈ range T, B t ω := by
  have hns := one_sub_exp_not_summable b hb hdiv
  have htop : ∑' t, μ {ω | 1 ≤ B t ω} = ⊤ := by
    by_contra h
    apply hns
    have := ENNReal.summable_toReal h
    refine this.congr fun t => ?_
    rw [hlaw t, ENNReal.toReal_ofReal]
    linarith [Real.exp_le_one_iff.mpr (by linarith [hb t] : -b t ≤ 0)]
  have hls := measure_limsup_eq_one hBm hind htop
  have hio : ∀ᵐ ω ∂μ, ω ∈ limsup (fun t => {ω | 1 ≤ B t ω}) atTop := by
    rw [ae_iff]
    have hc : {ω | ¬ ω ∈ limsup (fun t => {ω | 1 ≤ B t ω}) atTop} =
        (limsup (fun t => {ω | 1 ≤ B t ω}) atTop)ᶜ := rfl
    rw [hc, measure_compl (MeasurableSet.measurableSet_limsup hBm) (measure_ne_top _ _), hls, measure_univ]
    simp
  filter_upwards [hio] with ω hω m
  rw [mem_limsup_iff_frequently_mem] at hω
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨s, hsT, hs⟩ := frequently_atTop.mp hω T
    refine ⟨s + 1, ?_⟩
    rw [Finset.sum_range_succ]
    have hsub : ∑ t ∈ range T, B t ω ≤ ∑ t ∈ range s, B t ω :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hsT)
    have : 1 ≤ B s ω := hs
    omega

/-- **Proposition 10.21(c) on a general probability space.** Let a batch of `m*` units (the event `Bt t`, which
captures whatever the state) arrive in round `t` with chance at least `β t ∈ [0, 1]` given every history without a
capture. Then the chance of no capture within `T` rounds is at most `∏_{t<T} (1 − β t)`, and a capture is certain if
`∑ β t = ∞`. -/
theorem batches_general (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : MeasureTheory.Filtration ℕ m0)
    (Bt : ℕ → Set Ω) (hB : ∀ t, MeasurableSet[ℱ (t + 1)] (Bt t)) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 ≤ β t)
    (hβ1 : ∀ t, β t ≤ 1) (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free Bt t → β t ≤ hazard μ ℱ Bt t ω) :
    (∀ T, μ.real (Free Bt T) ≤ ∏ t ∈ range T, (1 - β t)) ∧ (¬ Summable β → μ {ω | ∀ t, ω ∉ Bt t} = 0) := by
  exact ⟨(harm_floor_general μ ℱ Bt hB β hβ0 hβ1 hfloor).1, (harm_floor_general μ ℱ Bt hB β hβ0 hβ1 hfloor).2.2⟩

/-! ## F. The entry chance and its mean -/

/-- **`β_t ≤ b_t`, and equality for independent entries.** If an entry comes with chance at least `β` given the
history `m` (almost surely), its chance `b = Pr(En)` is at least `β`. If the entry is independent of the history, its
chance given every set the history knows is exactly `b`: `Pr(En ∩ S) = b·Pr(S)`, so `b` itself is a floor given every
past. -/
theorem entry_floor_le_mean {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ m0)
    (En : Set Ω) (hEn : MeasurableSet En) (β : ℝ)
    (hβ : ∀ᵐ ω ∂μ, β ≤ (μ[En.indicator (fun _ => (1 : ℝ)) | m]) ω) :
    β ≤ μ.real En ∧
      (Indep m (MeasurableSpace.generateFrom {En}) μ →
        ∀ S, MeasurableSet[m] S → μ.real (En ∩ S) = μ.real En * μ.real S) := by
  refine ⟨?_, fun hind S hS => ?_⟩
  · have h := floor_set μ hm hEn MeasurableSet.univ β (hβ.mono fun ω h _ => h)
    simpa using h
  · have hE : MeasurableSet[MeasurableSpace.generateFrom {En}] En :=
      MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton En)
    have h := (Indep_iff m (MeasurableSpace.generateFrom {En}) μ).mp hind S En hS hE
    rw [Set.inter_comm, measureReal_def, measureReal_def, measureReal_def, h, ENNReal.toReal_mul, mul_comm]

/-! ## G. Poisson laws: superposition, thinning, the stationary law -/

/-- (definition) The Poisson chance of `k` with mean `x`: `e^{−x} x^k / k!`. -/
noncomputable def poi (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / (k.factorial : ℝ)

/-- (helper) The exponential series. -/
theorem hasSum_exp (x : ℝ) : HasSum (fun n => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- **The Poisson law sums to one.** -/
theorem poi_hasSum (x : ℝ) : HasSum (poi x) 1 := by
  have h := (hasSum_exp x).mul_left (Real.exp (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun n => ?_
  simp only [poi]
  ring

/-- **Superposition.** The sum of independent Poisson counts of means `a` and `b` is Poisson of mean `a + b`: the
convolution of the two laws is the Poisson law of mean `a + b`. -/
theorem poi_superposition (a b : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), poi a k * poi b (n - k) = poi (a + b) n := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [poi, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc := Nat.choose_mul_factorial_mul_factorial hkn
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnk : (0 : ℝ) < (n - k).factorial := by exact_mod_cast Nat.factorial_pos (n - k)
  have hc' : ((n.choose k : ℕ) : ℝ) * k.factorial * (n - k).factorial = n.factorial := by exact_mod_cast hc
  simp only [poi]
  rw [neg_add, Real.exp_add]
  field_simp
  rw [← hc']
  ring

/-- **Thinning.** Keep each of a Poisson`(x)` number of units independently with chance `p`: the number kept is
Poisson`(p x)`, `∑_j P(x)(n + j) C(n + j, n) p^n (1 − p)^j = P(p x)(n)`. -/
theorem poi_thinning (x p : ℝ) (n : ℕ) :
    HasSum (fun j => poi x (n + j) * ((n + j).choose n : ℝ) * p ^ n * (1 - p) ^ j) (poi (p * x) n) := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (hasSum_exp ((1 - p) * x)).mul_left (Real.exp (-x) * (p * x) ^ n / n.factorial)
  have hv : Real.exp (-x) * (p * x) ^ n / n.factorial * Real.exp ((1 - p) * x) = poi (p * x) n := by
    have : Real.exp (-x) * Real.exp ((1 - p) * x) = Real.exp (-(p * x)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [poi]
    rw [← this]
    ring
  rw [hv] at h
  refine h.congr_fun fun j => ?_
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n j)
  rw [Nat.add_sub_cancel_left] at hc
  have hc' : (((n + j).choose n : ℕ) : ℝ) * n.factorial * j.factorial = (n + j).factorial := by exact_mod_cast hc
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hnj : (0 : ℝ) < (n + j).factorial := by exact_mod_cast Nat.factorial_pos (n + j)
  have hC : (((n + j).choose n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n j)).ne'
  simp only [poi]
  rw [← hc']
  field_simp
  simp only [mul_pow, pow_add]
  ring

/-- **Proposition 10.21(b), the stationary law.** With constant entries of mean `b` and seats that end with chance
`τ ∈ (0, 1]` a round: if the count present is Poisson`(b/τ)`, the count that keeps its seats (each independently with
chance `1 − τ`) has the law `X`, and adding independent Poisson`(b)` entries gives the law Poisson`(b/τ)` again. So
Poisson`(b/τ)` is stationary; the same holds with `κ` for `τ` (Section 10, after Proposition 10.20). -/
theorem poisson_stationary (b τ : ℝ) (hτ : τ ≠ 0) (n : ℕ) :
    let X : ℕ → ℝ := fun k => ∑' j, poi (b / τ) (k + j) * ((k + j).choose k : ℝ) * (1 - τ) ^ k * (1 - (1 - τ)) ^ j
    ∑ k ∈ range (n + 1), X k * poi b (n - k) = poi (b / τ) n := by
  intro X
  have hX : ∀ k, X k = poi ((1 - τ) * (b / τ)) k := fun k => (poi_thinning (b / τ) (1 - τ) k).tsum_eq
  simp_rw [hX]
  rw [poi_superposition, Veil.ThreeLines.stationary_mean b τ hτ]

/-- **From `N₀ = m* − 1`, one entry captures.** For Poisson entries of total mean `B`, the chance of at least one is
`1 − e^{−B}`: `∑_{k ≥ 1} P(B)(k) = 1 − e^{−B}`. -/
theorem poi_at_least_one (B : ℝ) : HasSum (fun k => poi B (k + 1)) (1 - Real.exp (-B)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (poi_hasSum B)
  simpa [poi] using h

/-! ## H. Proposition 10.21(b) and (e): the bounds over all time, and their tails -/

/-- (helper) The Poisson tail `P(Poisson(μ) ≥ j) = ∑_i P(μ)(j + i)` is at most `μ^j / j!`. -/
theorem poi_tail_le (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : ∑' i, poi x (j + i) ≤ x ^ j / (j.factorial : ℝ) := by
  have hs : Summable (fun i => poi x (j + i)) := by
    have := (summable_nat_add_iff j).mpr (poi_hasSum x).summable
    simpa [add_comm] using this
  refine hs.tsum_le_of_sum_range_le (fun n => ?_)
  exact Veil.ThreeLines.poisson_tail_partial_le x hx j n

/-- **Proposition 10.21(b), the two last inequalities assembled.** For `0 < τ ≤ 1`, `b ≥ 0`, `m* ≥ 1` and every
`T`, `∑_{t<T} b t P(Poisson(μ_{t+1}) ≥ m* − 1) ≤ ∑_{t<T} b t^{m*} / ((m* − 1)! τ^{m*−1})`. If `∑ b t^{m*}` is finite,
the per-round terms are summable with the same bound over all time, and their sum over the rounds after `t` (the bound
on a capture after round `t`) tends to zero. The first inequality of (b), from Poisson thinning and superposition, is
not stated here. -/
theorem threshold_bound_assembled (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t)
    (m : ℕ) (hm : 1 ≤ m) :
    (∀ T, ∑ t ∈ range T, b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i) ≤
        (∑ t ∈ range T, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1))) ∧
      (Summable (fun t => b t ^ m) →
        Summable (fun t => b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i)) ∧
        ∑' t, b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i) ≤
          (∑' t, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1)) ∧
        Tendsto (fun t => ∑' r, b (r + t) * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (r + t + 1)) (m - 1 + i))
          atTop (𝓝 0)) := by
  have hmp := Veil.ThreeLines.meanPresent_nonneg τ hτ1 b hb
  have hf : (0 : ℝ) < (m - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hτp : 0 < τ ^ (m - 1) := pow_pos hτ0 _
  set f : ℕ → ℝ := fun t => b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i) with hfdef
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (hb t) (tsum_nonneg fun i => by
    simp only [poi]; exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hmp _) _)) (Nat.cast_nonneg _))
  have hpart : ∀ T, ∑ t ∈ range T, f t ≤ (∑ t ∈ range T, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := by
    intro T
    have h1 : ∑ t ∈ range T, f t ≤
        ∑ t ∈ range T, b t * Veil.ThreeLines.meanPresent τ b (t + 1) ^ (m - 1) / (m - 1).factorial := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (poi_tail_le _ (hmp _) _) (hb t)
    have h2 := Veil.ThreeLines.threshold_closed_form τ hτ0 hτ1 b hb m T hm
    rw [← Finset.sum_div] at h1
    calc ∑ t ∈ range T, f t ≤ _ := h1
      _ ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) / (m - 1).factorial :=
          div_le_div_of_nonneg_right h2 hf.le
      _ = _ := by rw [div_div, mul_comm (τ ^ (m - 1))]
  refine ⟨hpart, fun hs => ?_⟩
  have hbm0 : ∀ t, 0 ≤ b t ^ m := fun t => pow_nonneg (hb t) m
  have hbound : ∀ T, ∑ t ∈ range T, f t ≤ (∑' t, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := fun T =>
    (hpart T).trans (div_le_div_of_nonneg_right (hs.sum_le_tsum _ (fun t _ => hbm0 t)) (by positivity))
  have hsf : Summable f := summable_of_sum_range_le hf0 hbound
  refine ⟨hsf, hsf.tsum_le_of_sum_range_le hbound, ?_⟩
  exact tendsto_sum_nat_add f

/-- **Proposition 10.21(e), the tail.** From no harmful unit, with `τ ∈ [0, 1]`, `ε t ∈ [0, 1]` and `∑ ε t^{m*}`
finite, the chances `p_{t+1}^{m*}` (`Veil.Turnover.seatChance`) are summable with sum at most `∑ ε t^{m*}`, and the
bound `C(n_L, m*) ∑_{r ≥ t} p_{r+1}^{m*}` on a capture after round `t` tends to zero. -/
theorem turnover_tail (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ε : ℕ → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hε1 : ∀ t, ε t ≤ 1) (n m : ℕ) (hs : Summable (fun t => ε t ^ m)) :
    Summable (fun t => Veil.Turnover.seatChance τ ε (t + 1) ^ m) ∧
      ∑' t, Veil.Turnover.seatChance τ ε (t + 1) ^ m ≤ ∑' t, ε t ^ m ∧
      Tendsto (fun t => (n.choose m : ℝ) * ∑' r, Veil.Turnover.seatChance τ ε (r + t + 1) ^ m) atTop (𝓝 0) := by
  have hp0 : ∀ t, 0 ≤ Veil.Turnover.seatChance τ ε (t + 1) ^ m := fun t =>
    pow_nonneg (Veil.Turnover.seatChance_mem τ ε hτ0 hτ1 hε0 hε1 (t + 1)).1 m
  have hbound : ∀ T, ∑ t ∈ range T, Veil.Turnover.seatChance τ ε (t + 1) ^ m ≤ ∑' t, ε t ^ m := fun T =>
    (Veil.Turnover.seatChance_pow_sum_le τ ε hτ0 hτ1 hε0 m T).trans
      (hs.sum_le_tsum _ (fun t _ => pow_nonneg (hε0 t) m))
  have hsp : Summable (fun t => Veil.Turnover.seatChance τ ε (t + 1) ^ m) := summable_of_sum_range_le hp0 hbound
  refine ⟨hsp, hsp.tsum_le_of_sum_range_le hbound, ?_⟩
  have h := (tendsto_sum_nat_add (fun t => Veil.Turnover.seatChance τ ε (t + 1) ^ m)).const_mul
    (n.choose m : ℝ)
  simpa using h

/-! ## I. Proposition 10.22: lines that fail together -/

/-- **Proposition 10.22(a), attainment.** Nested failures, `F₃ ⊆ F₂ ⊆ F₁`, attain the Fréchet bound: all three fail
together with chance exactly `min_i p_i`. -/
theorem nested_attains (μ : Measure Ω) (F₁ F₂ F₃ : Set Ω) (h32 : F₃ ⊆ F₂) (h21 : F₂ ⊆ F₁) :
    μ (F₁ ∩ F₂ ∩ F₃) = min (μ F₁) (min (μ F₂) (μ F₃)) := by
  have he : F₁ ∩ F₂ ∩ F₃ = F₃ := by
    ext ω; constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨h21 (h32 h), h32 h⟩, h⟩
  rw [he, min_eq_right (measure_mono h32), min_eq_right ((measure_mono h32).trans (measure_mono h21))]

/-- **Proposition 10.22(b), the beta-factor form, derived.** Let a common cause `C` of chance `s_c` fail all three
lines (`C ⊆ F i`), and let the lines fail outside it independently with chances `p' i`: under the chance given `Cᶜ`
the events `F i` are independent with `Pr(F i | Cᶜ) = p' i`. Then by total probability over the common cause,
`Pr(F₁ ∩ F₂ ∩ F₃) = s_c + (1 − s_c) ∏ p' i ≥ s_c`. -/
theorem beta_factor_derived (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Set Ω) (hC : MeasurableSet C)
    (F : Fin 3 → Set Ω) (hCF : ∀ i, C ⊆ F i)
    (hind : iIndepSet F (μ[|Cᶜ])) (p : Fin 3 → ENNReal) (hp : ∀ i, μ[|Cᶜ] (F i) = p i) :
    μ (⋂ i, F i) = μ C + (1 - μ C) * ∏ i, p i ∧ μ C ≤ μ (⋂ i, F i) := by
  have hsplit : μ (⋂ i, F i) = μ ((⋂ i, F i) ∩ C) + μ ((⋂ i, F i) \ C) :=
    (measure_inter_add_sdiff _ hC).symm
  have h1 : (⋂ i, F i) ∩ C = C := Set.inter_eq_right.mpr (Set.subset_iInter hCF)
  have h2 : μ ((⋂ i, F i) \ C) = μ Cᶜ * μ[|Cᶜ] (⋂ i, F i) := by
    rw [cond_apply hC.compl, ← mul_assoc]
    by_cases h0 : μ Cᶜ = 0
    · simp only [h0, zero_mul]
      rw [Set.sdiff_eq]
      exact measure_mono_null Set.inter_subset_right h0
    · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul, Set.sdiff_eq, Set.inter_comm]
  have h3 : μ[|Cᶜ] (⋂ i, F i) = ∏ i, p i := by
    have := hind.meas_biInter Finset.univ
    simp only [Finset.mem_univ, Set.iInter_true] at this
    rw [this]
    exact Finset.prod_congr rfl fun i _ => hp i
  have h4 : μ Cᶜ = 1 - μ C := prob_compl_eq_one_sub hC
  refine ⟨?_, ?_⟩
  · rw [hsplit, h1, h2, h3, h4]
  · rw [hsplit, h1]; exact le_self_add

/-- **When the lines multiply (Section 10, after Proposition 10.22).** If line 1 fails with chance at most `p₁`, line
2 fails given line 1's failure with chance at most `p₂` (`Pr(F₁ ∩ F₂) ≤ p₂ Pr(F₁)`), and line 3 given both with chance
at most `p₃`, all three fail together with chance at most `p₁ p₂ p₃`, whatever else the dependence. -/
theorem lines_multiply (μ : Measure Ω) (F₁ F₂ F₃ : Set Ω) (p₁ p₂ p₃ : ENNReal) (h1 : μ F₁ ≤ p₁)
    (h2 : μ (F₁ ∩ F₂) ≤ p₂ * μ F₁) (h3 : μ (F₁ ∩ F₂ ∩ F₃) ≤ p₃ * μ (F₁ ∩ F₂)) :
    μ (F₁ ∩ F₂ ∩ F₃) ≤ p₁ * p₂ * p₃ := by
  calc μ (F₁ ∩ F₂ ∩ F₃) ≤ p₃ * μ (F₁ ∩ F₂) := h3
    _ ≤ p₃ * (p₂ * p₁) := by gcongr; exact h2.trans (by gcongr)
    _ = p₁ * p₂ * p₃ := by ring

/-! ## J. Dependence between checks in series (Section 11) -/

/-- **Positive dependence makes the independent product too low (Kobza and Jacobson).** For checks in series, with
`A` the event that the first clears a threat and `B` that the second does, the chance that both clear is the product
under independence plus `Pr(A)` times the measure of dependence `Pr(B | A) − Pr(B)`; so if the second clears more often
given that the first cleared (`Pr(B) ≤ Pr(B | A)`), the independent product is at most the chance that both clear. -/
theorem series_dependence (μ : Measure Ω) (A B : Set Ω) (hA : 0 < μ.real A) :
    μ.real (A ∩ B) = μ.real A * μ.real B + μ.real A * (μ.real (A ∩ B) / μ.real A - μ.real B) ∧
      (μ.real B ≤ μ.real (A ∩ B) / μ.real A → μ.real A * μ.real B ≤ μ.real (A ∩ B)) := by
  refine ⟨by field_simp; ring, fun h => ?_⟩
  rw [le_div_iff₀ hA] at h
  linarith

end General

/-- (definition) The chance under a law `P` on three stages (`true`: the stage stops the attempt) that stage `i` stops
it. -/
def stageChance (P : Bool × Bool × Bool → ℚ) (i : Fin 3) : ℚ :=
  ∑ x : Bool × Bool × Bool, if (if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2) then P x else 0

/-- (definition) The chance under `P` that all three stages stop it. -/
def jointChance (P : Bool × Bool × Bool → ℚ) : ℚ := P (true, true, true)

/-- (helper) A law with every stage at chance one half and the stages identical. -/
def lawTogether : Bool × Bool × Bool → ℚ := fun x =>
  if x = (true, true, true) then 1 / 2 else if x = (false, false, false) then 1 / 2 else 0

/-- (helper) A law with every stage at chance one half and never all three together. -/
def lawApart : Bool × Bool × Bool → ℚ := fun x =>
  if x = (true, true, true) then 0 else if x = (true, true, false) then 1 / 4 else
    if x = (true, false, true) then 1 / 4 else if x = (false, true, true) then 1 / 4 else
      if x = (false, false, false) then 1 / 4 else 0

/-- **The product of rates measured apart can lie above or below the joint chance (Section 11).** Two laws of three
stages have the same separately measured rates, one half each, so the same product `1/8`; under one all three stages
act together with chance `1/2`, above the product, and under the other with chance `0`, below it. So the product
`(1 − ῑ) π_A g` of separately measured rates fixes neither side of the chance of all three together. -/
theorem product_vs_joint :
    (∀ i, stageChance lawTogether i = 1 / 2) ∧ (∀ i, stageChance lawApart i = 1 / 2) ∧
      stageChance lawTogether 0 * stageChance lawTogether 1 * stageChance lawTogether 2 < jointChance lawTogether ∧
      jointChance lawApart < stageChance lawApart 0 * stageChance lawApart 1 * stageChance lawApart 2 := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩ <;> (try fin_cases i) <;>
    simp [stageChance, jointChance, lawTogether, lawApart, Fintype.sum_prod_type] <;> norm_num


/-! ## K. The numbers of Section 10's installation text -/

section InstallNumbers

open Veil.Install

/-! ## Helpers: three-class vectors, the weighted lower bound, the LP upper bound, monotonicity -/

/-- (definition) A vector on `Fin N` with three classes: `a` on the first `k1` parties, `b` on the next `k2 − k1`,
`c` on the rest. -/
noncomputable def cls3 {N : ℕ} (k1 k2 : ℕ) (a b c : ℝ) : Fin N → ℝ :=
  fun p => if p.val < k1 then a else if p.val < k2 then b else c

/-- (helper) `Σ_{i < N} [i < k] x = min(N, k) x`. -/
theorem sum_range_ite_lt (k N : ℕ) (x : ℝ) :
    ∑ i ∈ range N, (if i < k then x else 0) = ((min N k : ℕ) : ℝ) * x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < k
    · simp only [h, ↓reduceIte]; rw [show min (n + 1) k = min n k + 1 by omega]; push_cast; ring
    · simp only [h, ↓reduceIte]; rw [show min (n + 1) k = min n k by omega]; ring

/-- (helper) The sum of a three-class vector. -/
theorem sum_cls3 {N : ℕ} (k1 k2 : ℕ) (h12 : k1 ≤ k2) (h2 : k2 ≤ N) (a b c : ℝ) :
    ∑ p : Fin N, cls3 k1 k2 a b c p = k1 * a + ((k2 : ℝ) - k1) * b + ((N : ℝ) - k2) * c := by
  have hp : ∀ p : Fin N, cls3 k1 k2 a b c p =
      (if p.val < k1 then a - b else 0) + (if p.val < k2 then b - c else 0) + c := by
    intro p; unfold cls3; split_ifs <;> first | (exfalso; omega) | ring
  rw [Finset.sum_congr rfl fun p _ => hp p, sum_add_distrib, sum_add_distrib]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < k1 then a - b else (0 : ℝ)) N
  have e2 := Fin.sum_univ_eq_sum_range (fun i => if i < k2 then b - c else (0 : ℝ)) N
  rw [e1, e2, sum_range_ite_lt, sum_range_ite_lt, min_eq_right (h12.trans h2), min_eq_right h2, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- (helper) A plan with three classes is in the box when its three levels are. -/
theorem cls3_box {N : ℕ} (k1 k2 : ℕ) (x1 x2 x3 : ℝ) (h1 : 0 ≤ x1 ∧ x1 ≤ 1) (h2 : 0 ≤ x2 ∧ x2 ≤ 1)
    (h3 : 0 ≤ x3 ∧ x3 ≤ 1) : (∀ p : Fin N, 0 ≤ cls3 k1 k2 x1 x2 x3 p) ∧ ∀ p : Fin N, cls3 k1 k2 x1 x2 x3 p ≤ 1 := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> unfold cls3 <;> split_ifs <;> linarith

/-- (helper) `Top_m(v) ≥ Σ w v` for weights `0 ≤ w ≤ 1` with `Σ w = m`. -/
theorem weighted_le_topSum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (v w : ι → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (hws : ∑ p, w p = m) :
    ∑ p, w p * v p ≤ topSum m v := by
  obtain ⟨θ, hθ⟩ := blind_topSum_eq_lp m v hm
  have hp : ∀ p, w p * v p ≤ w p * θ + max (v p - θ) 0 := by
    intro p
    rcases le_total 0 (v p - θ) with h | h
    · rw [max_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.mpr (hw1 p)) h]
    · rw [max_eq_right h]; nlinarith [mul_nonneg (hw0 p) (neg_nonneg.mpr h)]
  calc ∑ p, w p * v p ≤ ∑ p, (w p * θ + max (v p - θ) 0) := Finset.sum_le_sum fun p _ => hp p
    _ = (∑ p, w p) * θ + ∑ p, max (v p - θ) 0 := by rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = topSum m v := by rw [hws, hθ]

/-- (definition) One party's share of the weighted lower bound: `w γ λ_A + λ_H u° + min(0, w γ (ῑ − λ_A) + u − λ_H u°)`. -/
noncomputable def bnd (g ib la lh u uo w : ℝ) : ℝ := w * g * la + lh * uo + min 0 (w * g * (ib - la) + u - lh * uo)

/-- (helper) One party: `bnd` is at most its weighted adversarial term plus its own term, for `x ∈ [0, 1]`. -/
theorem bnd_le (g ib la lh u uo w x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bnd g ib la lh u uo w ≤ w * (g * (ib * x + la * (1 - x))) + (u * x + lh * uo * (1 - x)) := by
  unfold bnd
  have key : w * (g * (ib * x + la * (1 - x))) + (u * x + lh * uo * (1 - x)) =
      w * g * la + lh * uo + (w * g * (ib - la) + u - lh * uo) * x := by ring
  rw [key]
  have : min 0 (w * g * (ib - la) + u - lh * uo) ≤ (w * g * (ib - la) + u - lh * uo) * x := by
    rcases le_total 0 (w * g * (ib - la) + u - lh * uo) with h | h
    · rw [min_eq_left h]; exact mul_nonneg h hx0
    · rw [min_eq_right h]; nlinarith
  linarith

/-- (helper) The weighted lower bound on the worst-case total hazard of every plan in the box. -/
theorem hazard_ge {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib : ℝ)
    (lamA lamH u uo w e : ι → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) (hws : ∑ p, w p = m)
    (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    ∑ p, bnd g ib (lamA p) (lamH p) (u p) (uo p) (w p) ≤ riskHazard2 m g ib lamA lamH u uo (fun _ => 1) e := by
  have h1 : ∑ p, w p * (g * (ib * e p + lamA p * (1 - e p))) ≤
      topSum m (fun p => g * (ib * e p + lamA p * (1 - e p))) :=
    weighted_le_topSum m hm (fun p => g * (ib * e p + lamA p * (1 - e p))) w hw0 hw1 hws
  have h2 : ∑ p, bnd g ib (lamA p) (lamH p) (u p) (uo p) (w p) ≤
      ∑ p, w p * (g * (ib * e p + lamA p * (1 - e p))) + ∑ p, (u p * e p + lamH p * uo p * (1 - e p)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => bnd_le g ib _ _ _ _ _ _ (he0 p) (he1 p)
  have h3 : riskHazard2 m g ib lamA lamH u uo (fun _ => 1) e =
      topSum m (fun p => g * (ib * e p + lamA p * (1 - e p))) + ∑ p, (u p * e p + lamH p * uo p * (1 - e p)) := rfl
  rw [h3]
  linarith

/-- (helper) The LP upper bound on the worst-case total hazard of a plan, for any `θ`. -/
theorem hazard_le {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (g ib θ : ℝ)
    (lamA lamH u uo e : ι → ℝ) :
    riskHazard2 m g ib lamA lamH u uo (fun _ => 1) e ≤
      m * θ + ∑ p, (max (g * (ib * e p + lamA p * (1 - e p)) - θ) 0 + (u p * e p + lamH p * uo p * (1 - e p))) := by
  have h := blind_topSum_le_lp m (fun p => g * (ib * e p + lamA p * (1 - e p))) θ hm
  show topSum m (fun p => g * (ib * e p + lamA p * (1 - e p))) + ∑ p, (u p * e p + lamH p * uo p * (1 - e p)) ≤ _
  have hs := Finset.sum_add_distrib (s := Finset.univ) (f := fun p => max (g * (ib * e p + lamA p * (1 - e p)) - θ) 0)
    (g := fun p => u p * e p + lamH p * uo p * (1 - e p))
  linarith

/-- (helper) The worst-case total hazard of a plan in the box does not fall as the outside shares rise. -/
theorem hazard_mono {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (g ib : ℝ) (hg : 0 ≤ g)
    (lamA lamA' lamH lamH' u uo e : ι → ℝ) (huo : ∀ p, 0 ≤ uo p) (hA : ∀ p, lamA p ≤ lamA' p)
    (hH : ∀ p, lamH p ≤ lamH' p) (he1 : ∀ p, e p ≤ 1) :
    riskHazard2 m g ib lamA lamH u uo (fun _ => 1) e ≤ riskHazard2 m g ib lamA' lamH' u uo (fun _ => 1) e := by
  show topSum m (fun p => g * (ib * e p + lamA p * (1 - e p))) + ∑ p, (u p * e p + lamH p * uo p * (1 - e p)) ≤
    topSum m (fun p => g * (ib * e p + lamA' p * (1 - e p))) + ∑ p, (u p * e p + lamH' p * uo p * (1 - e p))
  apply add_le_add
  · apply blind_topSum_mono
    intro p
    have h1 : 0 ≤ 1 - e p := sub_nonneg.mpr (he1 p)
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right (hA p) h1]) hg
  · apply Finset.sum_le_sum
    intro p _
    have h1 : 0 ≤ uo p * (1 - e p) := mul_nonneg (huo p) (sub_nonneg.mpr (he1 p))
    nlinarith [mul_le_mul_of_nonneg_right (hH p) h1]

/-- (helper) The weighted lower bound for three-class inputs and weights. -/
theorem cls3_ge {N : ℕ} (k1 k2 : ℕ) (h12 : k1 ≤ k2) (h2 : k2 ≤ N) (m : ℕ) (hm : m ≤ N) (g ib : ℝ)
    (a1 a2 a3 b1 b2 b3 u1 u2 u3 o1 o2 o3 w1 w2 w3 : ℝ)
    (hw1 : 0 ≤ w1 ∧ w1 ≤ 1) (hw2 : 0 ≤ w2 ∧ w2 ≤ 1) (hw3 : 0 ≤ w3 ∧ w3 ≤ 1)
    (hws : (k1 : ℝ) * w1 + ((k2 : ℝ) - k1) * w2 + ((N : ℝ) - k2) * w3 = m)
    (e : Fin N → ℝ) (he0 : ∀ p, 0 ≤ e p) (he1 : ∀ p, e p ≤ 1) :
    (k1 : ℝ) * bnd g ib a1 b1 u1 o1 w1 + ((k2 : ℝ) - k1) * bnd g ib a2 b2 u2 o2 w2 +
        ((N : ℝ) - k2) * bnd g ib a3 b3 u3 o3 w3 ≤
      riskHazard2 m g ib (cls3 k1 k2 a1 a2 a3) (cls3 k1 k2 b1 b2 b3) (cls3 k1 k2 u1 u2 u3) (cls3 k1 k2 o1 o2 o3)
        (fun _ => 1) e := by
  have hbox := cls3_box (N := N) k1 k2 w1 w2 w3 hw1 hw2 hw3
  have hsum : ∑ p : Fin N, cls3 k1 k2 w1 w2 w3 p = m := by rw [sum_cls3 k1 k2 h12 h2]; exact hws
  have h := hazard_ge m (by simpa using hm) g ib (cls3 k1 k2 a1 a2 a3) (cls3 k1 k2 b1 b2 b3) (cls3 k1 k2 u1 u2 u3)
    (cls3 k1 k2 o1 o2 o3) (cls3 k1 k2 w1 w2 w3) e hbox.1 hbox.2 hsum he0 he1
  have hp : ∀ p : Fin N, bnd g ib (cls3 k1 k2 a1 a2 a3 p) (cls3 k1 k2 b1 b2 b3 p) (cls3 k1 k2 u1 u2 u3 p)
      (cls3 k1 k2 o1 o2 o3 p) (cls3 k1 k2 w1 w2 w3 p) =
      cls3 k1 k2 (bnd g ib a1 b1 u1 o1 w1) (bnd g ib a2 b2 u2 o2 w2) (bnd g ib a3 b3 u3 o3 w3) p := by
    intro p; unfold cls3; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun p _ => hp p, sum_cls3 k1 k2 h12 h2] at h
  exact h

/-- (helper) The LP upper bound for a three-class plan and three-class inputs. -/
theorem cls3_le {N : ℕ} (k1 k2 : ℕ) (h12 : k1 ≤ k2) (h2 : k2 ≤ N) (m : ℕ) (hm : m ≤ N) (g ib θ : ℝ)
    (a1 a2 a3 b1 b2 b3 u1 u2 u3 o1 o2 o3 x1 x2 x3 : ℝ) :
    riskHazard2 m g ib (cls3 k1 k2 a1 a2 a3) (cls3 k1 k2 b1 b2 b3) (cls3 k1 k2 u1 u2 u3) (cls3 k1 k2 o1 o2 o3)
        (fun _ => 1) (cls3 (N := N) k1 k2 x1 x2 x3) ≤
      m * θ + (k1 : ℝ) * (max (g * (ib * x1 + a1 * (1 - x1)) - θ) 0 + (u1 * x1 + b1 * o1 * (1 - x1))) +
        ((k2 : ℝ) - k1) * (max (g * (ib * x2 + a2 * (1 - x2)) - θ) 0 + (u2 * x2 + b2 * o2 * (1 - x2))) +
        ((N : ℝ) - k2) * (max (g * (ib * x3 + a3 * (1 - x3)) - θ) 0 + (u3 * x3 + b3 * o3 * (1 - x3))) := by
  have h := hazard_le m (by simpa using hm) g ib θ (cls3 k1 k2 a1 a2 a3) (cls3 k1 k2 b1 b2 b3)
    (cls3 k1 k2 u1 u2 u3) (cls3 k1 k2 o1 o2 o3) (cls3 (N := N) k1 k2 x1 x2 x3)
  have hp : ∀ p : Fin N,
      max (g * (ib * cls3 k1 k2 x1 x2 x3 p + cls3 k1 k2 a1 a2 a3 p * (1 - cls3 k1 k2 x1 x2 x3 p)) - θ) 0 +
        (cls3 k1 k2 u1 u2 u3 p * cls3 k1 k2 x1 x2 x3 p +
          cls3 k1 k2 b1 b2 b3 p * cls3 k1 k2 o1 o2 o3 p * (1 - cls3 k1 k2 x1 x2 x3 p)) =
      cls3 k1 k2 (max (g * (ib * x1 + a1 * (1 - x1)) - θ) 0 + (u1 * x1 + b1 * o1 * (1 - x1)))
        (max (g * (ib * x2 + a2 * (1 - x2)) - θ) 0 + (u2 * x2 + b2 * o2 * (1 - x2)))
        (max (g * (ib * x3 + a3 * (1 - x3)) - θ) 0 + (u3 * x3 + b3 * o3 * (1 - x3))) p := by
    intro p; unfold cls3; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun p _ => hp p, sum_cls3 k1 k2 h12 h2] at h
  linarith

/-! ## Section 10's round -/

/-- (definition) The round's escape chance with `k` authorizers, `ῑ_k = s + (1 − s) ρ_A^k` with `s = 1/100` and
`ρ_A = 77/500`. -/
noncomputable def iotaK (k : ℕ) : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k

/-- (definition) The round's records: ninety at `10⁻⁷`, ten at `10⁻⁵`. -/
noncomputable def uR : Fin 100 → ℝ := cls3 90 95 (1 / 10 ^ 7) (1 / 10 ^ 5) (1 / 10 ^ 5)

/-- (definition) The round's outside own hazards `u°_p = u_p + γ f_out`. -/
noncomputable def uoR (f : ℝ) : Fin 100 → ℝ :=
  cls3 90 95 (1 / 10 ^ 7 + 1 / 1000 * f) (1 / 10 ^ 5 + 1 / 1000 * f) (1 / 10 ^ 5 + 1 / 1000 * f)

/-- (definition) A common outside share on all hundred parties. -/
noncomputable def cst (x : ℝ) : Fin 100 → ℝ := cls3 90 95 x x x

/-- (definition) The round's worst-case total hazard (Proposition 10.7) of the plan `e`, with escape chance `ib`,
outside shares `lamA` (the adversary's) and `lamH` (the honest parties'), and `u° = u + γ f`. -/
noncomputable def roundH (f ib : ℝ) (lamA lamH e : Fin 100 → ℝ) : ℝ :=
  riskHazard2 6 (1 / 1000) ib lamA lamH uR (uoR f) (fun _ => 1) e

-- `roundH` is kept irreducible: otherwise elaborating a strict inequality about it unfolds `topSum` over the
-- `C(100, 6)` sets of six parties. Proofs unfold it by name.
attribute [irreducible] roundH

/-- (definition) A plan in the box `0 ≤ e ≤ 1`. -/
def Feasible {N : ℕ} (e : Fin N → ℝ) : Prop := (∀ p, 0 ≤ e p) ∧ ∀ p, e p ≤ 1

/-- (definition) `X` is the design's least hazard: no plan in the box is below it, and some plan attains it. -/
def IsLeastRound (f ib : ℝ) (lamA lamH : Fin 100 → ℝ) (X : ℝ) : Prop :=
  (∀ e, Feasible e → X ≤ roundH f ib lamA lamH e) ∧ ∃ e, Feasible e ∧ roundH f ib lamA lamH e = X

/-- (definition) Serving all with `k` authorizers and no coverage: `A_k = m γ ῑ_k + U`. -/
noncomputable def Ak (k : ℕ) : ℝ := 6 * (1 / 1000) * iotaK k + 109 / 10 ^ 6

/-- (helper) Serving all: the hazard of the plan `e = 1` is at most `m γ ῑ + U`, whatever the outside shares. -/
theorem round_serve_all (f ib x y : ℝ) :
    roundH f ib (cst x) (cst y) (cls3 90 95 1 1 1) ≤ 6 * (1 / 1000) * ib + 109 / 10 ^ 6 := by
  unfold roundH uR uoR cst
  refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ ib (1 / 1000 * ib) _ _ _ _ _ _ _ _ _
    _ _ _ 1 1 1) (le_of_eq ?_)
  norm_num
  ring

/-- (helper) Refusing all: the hazard of the plan `e = 0` with a common share `x` is at most `x (m γ + U°)`. -/
theorem round_refuse_all (f ib x : ℝ) :
    roundH f ib (cst x) (cst x) (cls3 90 95 0 0 0) ≤ x * (6 * (1 / 1000) + (109 / 10 ^ 6 + 1 / 10 * f)) := by
  unfold roundH uR uoR cst
  refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ ib (1 / 1000 * x) _ _ _ _ _ _ _ _ _
    _ _ _ 0 0 0) (le_of_eq ?_)
  norm_num
  ring

/-- (helper) The round's hazard does not fall as a common outside share rises. -/
theorem round_mono (f ib x y : ℝ) (hf : 0 ≤ f) (hxy : x ≤ y) (e : Fin 100 → ℝ) (he : Feasible e) :
    roundH f ib (cst x) (cst x) e ≤ roundH f ib (cst y) (cst y) e := by
  have hc : ∀ p, cst x p ≤ cst y p := fun p => by unfold cst cls3; split_ifs <;> exact hxy
  unfold roundH
  refine hazard_mono 6 (1 / 1000) ib (by norm_num) _ _ _ _ uR (uoR f) e (fun p => ?_) hc hc he.2
  unfold uoR cls3; split_ifs <;> positivity

/-- (helper) The plan `e = 1` is in the box. -/
theorem box_one : Feasible (cls3 (N := 100) 90 95 1 1 1) := by
  exact cls3_box 90 95 1 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- (helper) The plan `e = 0` is in the box. -/
theorem box_zero : Feasible (cls3 (N := 100) 90 95 0 0 0) := by
  exact cls3_box 90 95 0 0 0 (by norm_num) (by norm_num) (by norm_num)

/-- **Section 10, the least hazard without coverage.** In Section 10's round, with no coverage (`λ_A = λ_H = 1` on every
route), any escape chance `ῑ ∈ [0, 1]` and either reading of the outside (`f_out ≥ 0`), the least worst-case total
hazard is the serve-all hazard `A = m γ ῑ + U = (6/1000) ῑ + 109/10⁶`, attained by serving all (Proposition 10.9 at
`λ = 1`). This is the rival's `H*` in every comparison of the worked example: `3.10 × 10⁻⁴` at `k = 2`,
`1.91 × 10⁻⁴` at `k = 3`, `1.72 × 10⁻⁴` at `k = 4` (`worked_install_values`). -/
theorem worked_no_coverage_least (f ib : ℝ) (hf : 0 ≤ f) (hib1 : ib ≤ 1) :
    IsLeastRound f ib (cst 1) (cst 1) (6 * (1 / 1000) * ib + 109 / 10 ^ 6) := by
  have hlow : ∀ e, Feasible e → 6 * (1 / 1000) * ib + 109 / 10 ^ 6 ≤ roundH f ib (cst 1) (cst 1) e := by
    intro e he
    unfold roundH uR uoR cst
    refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ ib _ _ _ _ _ _ _ _ _
      _ _ _ (6 / 100) (6 / 100) (6 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd
    rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    push_cast
    ring
  exact ⟨hlow, _, box_one, le_antisymm (round_serve_all f ib 1 1) (hlow _ box_one)⟩

/-! ## C4-51, C4-52: coverage against authorizers, `u° = u` (`f_out = 0`) -/

/-- (definition) The refuse-all hazard with a common share `x`: `x (m γ + U°)`, `U° = U + f/10`. -/
noncomputable def Rx (f x : ℝ) : ℝ := x * (6 * (1 / 1000) + (109 / 10 ^ 6 + 1 / 10 * f))

/-- (helper) Below the switch `T/(m γ + U°)` refusing all is below `T`. -/
theorem refuse_below (f ib T x : ℝ) (hf : 0 ≤ f) (hx : x < T / (6 * (1 / 1000) + (109 / 10 ^ 6 + 1 / 10 * f))) :
    ∃ e, Feasible e ∧ roundH f ib (cst x) (cst x) e < T := by
  have hc : (0 : ℝ) < 6 * (1 / 1000) + (109 / 10 ^ 6 + 1 / 10 * f) := by positivity
  refine ⟨_, box_zero, lt_of_le_of_lt (round_refuse_all f ib x) ?_⟩
  rwa [lt_div_iff₀ hc] at hx

/-- (helper) A threshold from a lower bound at the threshold and a plan below the target under it. -/
theorem thr_iff_of (f ib : ℝ) (hf : 0 ≤ f) (T t : ℝ)
    (hlow : ∀ e, Feasible e → T ≤ roundH f ib (cst t) (cst t) e)
    (hup : ∀ x, x < t → ∃ e, Feasible e ∧ roundH f ib (cst x) (cst x) e < T) (x : ℝ) :
    (∃ e, Feasible e ∧ roundH f ib (cst x) (cst x) e < T) ↔ x < t := by
  constructor
  · rintro ⟨e, he, h⟩
    by_contra hx
    replace hx := not_lt.mp hx
    exact absurd h (not_lt.mpr ((hlow e he).trans (round_mono f ib t x hf hx e he)))
  · exact hup x

/-- (helper) `A_k = 169/10⁶ + (6/1000)(99/100) ρ_A^k`, above `169/10⁶` for every `k`. -/
theorem Ak_eq (k : ℕ) : Ak k = 169 / 10 ^ 6 + 6 / 1000 * (99 / 100) * (77 / 500 : ℝ) ^ k := by
  unfold Ak iotaK; ring

theorem Ak_gt (k : ℕ) : (169 / 10 ^ 6 : ℝ) < Ak k := by
  rw [Ak_eq]; have : (0 : ℝ) < (77 / 500) ^ k := by positivity
  linarith

/-- (helper) "Beats every number of authorizers": a plan below every `A_k` exists exactly when refusing all is at
most `169/10⁶ = m γ s + U`, given the least hazard is refusing all on `[0, y0]`. -/
theorem every_iff_of (f ib y0 : ℝ) (hf : 0 ≤ f)
    (hlow : ∀ y, 0 ≤ y → y ≤ y0 → ∀ e, Feasible e → Rx f y ≤ roundH f ib (cst y) (cst y) e)
    (hy0 : 169 / 10 ^ 6 < Rx f y0) (hy00 : 0 ≤ y0) (x : ℝ) (hx : 0 ≤ x) :
    (∃ e, Feasible e ∧ ∀ k, roundH f ib (cst x) (cst x) e < Ak k) ↔ Rx f x ≤ 169 / 10 ^ 6 := by
  constructor
  · rintro ⟨e, he, hk⟩
    by_contra hgt
    replace hgt := not_le.mp hgt
    set y := min x y0 with hy
    have hyR : 169 / 10 ^ 6 < Rx f y := by
      rcases le_total x y0 with h | h
      · rw [hy, min_eq_left h]; exact hgt
      · rw [hy, min_eq_right h]; exact hy0
    have hH : Rx f y ≤ roundH f ib (cst x) (cst x) e :=
      (hlow y (le_min hx hy00) (min_le_right _ _) e he).trans (round_mono f ib y x hf (min_le_left _ _) e he)
    obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < (Rx f y - 169 / 10 ^ 6) / (6 / 1000 * (99 / 100)) by
        apply div_pos <;> linarith) (show (77 / 500 : ℝ) < 1 by norm_num)
    have h1 := hk k
    rw [Ak_eq] at h1
    rw [lt_div_iff₀ (by norm_num)] at hk'
    linarith
  · intro h
    refine ⟨_, box_zero, fun k => lt_of_le_of_lt (round_refuse_all f (ib) x) ?_⟩
    have := Ak_gt k
    unfold Rx at h
    linarith

/-- **Section 10, worked example: the least hazard under coverage, `u° = u`.** In Section 10's round at `k₀ = 2`
authorizers (`ῑ_2`), with coverage lowering both outside shares to `λ_V = x ∈ [0, ῑ_2]` and `u° = u`, the least
worst-case total hazard is the refuse-all hazard `x (m γ + U) = x (6/1000 + 109/10⁶)`, attained by refusing all.
At `x = 3/100` this is the printed `H* = 1.83 × 10⁻⁴`, and at `2/100` the printed `1.22 × 10⁻⁴`
(`worked_install_values`). -/
theorem worked_coverage_least_f0 (x : ℝ) (h1 : x ≤ iotaK 2) :
    IsLeastRound 0 (iotaK 2) (cst x) (cst x) (Rx 0 x) := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  rw [hι] at h1 ⊢
  have hlow : ∀ e, Feasible e → Rx 0 x ≤ roundH 0 (836971 / 25000000) (cst x) (cst x) e := by
    intro e he
    unfold roundH uR uoR cst
    refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ (6 / 100) (6 / 100) (6 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd Rx
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    push_cast
    ring
  exact ⟨hlow, _, box_zero, le_antisymm (round_refuse_all 0 _ x) (hlow _ box_zero)⟩

/-- (definition) The threshold on the coverage share at which refusing all ties serving all with `k` authorizers,
`A_k/(m γ + U°)`. -/
noncomputable def thrK (f : ℝ) (k : ℕ) : ℝ := Ak k / (6 * (1 / 1000) + (109 / 10 ^ 6 + 1 / 10 * f))

/-- **Section 10, worked example: the thresholds on coverage, `u° = u`.** In Section 10's round, the design that keeps
`k₀ = 2` authorizers and covers both outside shares down to `λ_V = x ≥ 0` (`u° = u`) has some plan in the box whose
worst-case total hazard is below a rival's least hazard exactly when `x` is below the threshold:
- against `k₀ = 2` with no coverage (rival least `A_2`, `worked_no_coverage_least`): `x < A_2/(m γ + U)`, the printed
  `0.0507` (coverage "lowers the least hazard at all only below" it);
- against a third authorizer (`A_3`): `x < A_3/(m γ + U)`, the printed `0.0312`;
- against a fourth (`A_4`): `x < A_4/(m γ + U)`, the printed `0.0282`;
- against every number of authorizers at once: `x ≤ 169/6109`, the printed `λ*(s) = 169/6109 ≈ 0.0277` ("at or
  below"), since `A_k` falls to `m γ s + U = 169/10⁶` and never reaches it.
The digits are in `worked_install_values`. The value `0.0507` and the identity behind `169/6109` were already
Lean-checked as the switch of the pure plans (`Veil.Panels.worked_freeze`, `Veil.Boundary.worked_coverage_boundary`);
here they are thresholds of the least hazard over every plan, mixed plans included. -/
theorem worked_coverage_thresholds_f0 (x : ℝ) (hx : 0 ≤ x) :
    ((∃ e, Feasible e ∧ roundH 0 (iotaK 2) (cst x) (cst x) e < Ak 2) ↔ x < thrK 0 2) ∧
      ((∃ e, Feasible e ∧ roundH 0 (iotaK 2) (cst x) (cst x) e < Ak 3) ↔ x < thrK 0 3) ∧
      ((∃ e, Feasible e ∧ roundH 0 (iotaK 2) (cst x) (cst x) e < Ak 4) ↔ x < thrK 0 4) ∧
      ((∃ e, Feasible e ∧ ∀ k, roundH 0 (iotaK 2) (cst x) (cst x) e < Ak k) ↔ x ≤ 169 / 6109) := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  -- k = 2: the threshold is above `ῑ_2`; the lower bound at it uses weights `w_p = (1 − t) u_p/(γ (t − ῑ_2))`.
  have h2 : ∀ e, Feasible e → Ak 2 ≤ roundH 0 (iotaK 2) (cst (thrK 0 2)) (cst (thrK 0 2)) e := by
    intro e he
    have ht : thrK 0 2 = 3873413 / 76362500 := by norm_num [thrK, Ak, iotaK]
    rw [ht, hι]
    unfold roundH uR uoR cst
    refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ((1 - 3873413 / 76362500) * (1 / 10 ^ 7) / (1 / 1000 * (3873413 / 76362500 - 836971 / 25000000)))
      ((1 - 3873413 / 76362500) * (1 / 10 ^ 5) / (1 / 1000 * (3873413 / 76362500 - 836971 / 25000000)))
      ((1 - 3873413 / 76362500) * (1 / 10 ^ 5) / (1 / 1000 * (3873413 / 76362500 - 836971 / 25000000)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    norm_num [bnd, Ak, iotaK]
  -- k = 3, 4: the thresholds are below `ῑ_2`, where the least is refusing all.
  have hk : ∀ k, thrK 0 k ≤ iotaK 2 → ∀ e, Feasible e → Ak k ≤ roundH 0 (iotaK 2) (cst (thrK 0 k)) (cst (thrK 0 k)) e := by
    intro k hk e he
    have := (worked_coverage_least_f0 (thrK 0 k) hk).1 e he
    have hR : Rx 0 (thrK 0 k) = Ak k := by unfold Rx thrK; field_simp
    linarith
  refine ⟨thr_iff_of 0 _ le_rfl _ _ h2 (fun y hy => refuse_below 0 _ _ y le_rfl hy) x,
    thr_iff_of 0 _ le_rfl _ _ (hk 3 (by norm_num [thrK, Ak, iotaK])) (fun y hy => refuse_below 0 _ _ y le_rfl hy) x,
    thr_iff_of 0 _ le_rfl _ _ (hk 4 (by norm_num [thrK, Ak, iotaK])) (fun y hy => refuse_below 0 _ _ y le_rfl hy) x, ?_⟩
  rw [every_iff_of 0 (iotaK 2) (iotaK 2) le_rfl (fun y _ hy1 => (worked_coverage_least_f0 y hy1).1)
    (by norm_num [Rx, iotaK]) (by norm_num [iotaK]) x hx]
  unfold Rx
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith


/-! ## C4-51: coverage against authorizers when the outside model may be misaligned (`f_out = 1`) -/

/-- (definition) The share at which, at `f_out = 1`, refusing all ties the plan that serves the ninety good records and
refuses the ten: `λ_x = (m γ ῑ_2 + 90·10⁻⁷)/(m γ + 90 (10⁻⁷ + γ))`. -/
noncomputable def lamX : ℝ := (6 * (1 / 1000) * iotaK 2 + 9 / 10 ^ 6) / (96 / 1000 + 9 / 10 ^ 6)

/-- (definition) The hazard of the plan that serves the ninety good records and refuses the ten, at `f_out = 1`:
`m γ ῑ_2 + 90·10⁻⁷ + 10 x (10⁻⁵ + γ)`. -/
noncomputable def Mx (x : ℝ) : ℝ := 6 * (1 / 1000) * iotaK 2 + 90 * (1 / 10 ^ 7) + 10 * x * (1 / 10 ^ 5 + 1 / 1000)

/-- (helper) The plan serving the ninety good records has hazard at most `Mx x` when `x ≤ ῑ_2`. -/
theorem round_mixed_le (x : ℝ) (hx : x ≤ iotaK 2) :
    roundH 1 (iotaK 2) (cst x) (cst x) (cls3 90 95 1 0 0) ≤ Mx x := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  rw [hι] at hx
  unfold roundH uR uoR cst Mx
  rw [hι]
  refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) (1 / 1000) (836971 / 25000000)
    (1 / 1000 * (836971 / 25000000)) x x x x x x _ _ _ _ _ _ 1 0 0) (le_of_eq ?_)
  have h1 : max (1 / 1000 * (836971 / 25000000 * 1 + x * (1 - 1)) - 1 / 1000 * (836971 / 25000000)) 0 = (0 : ℝ) := by
    norm_num
  have h2 : max (1 / 1000 * (836971 / 25000000 * 0 + x * (1 - 0)) - 1 / 1000 * (836971 / 25000000)) 0 = (0 : ℝ) :=
    max_eq_right (by nlinarith)
  rw [h1, h2]
  norm_num
  ring

/-- **Section 10, worked example: the least hazard under coverage at `f_out = 1`, below `λ_x`.** In Section 10's round
at `k₀ = 2`, with both outside shares covered down to `x ≤ λ_x` and `u° = u + γ` (`f_out = 1`), the least
worst-case total hazard is the refuse-all hazard `x (m γ + U°) = x (6/1000 + 109/10⁶ + 1/10)`, attained by refusing all.
`λ_x ≈ 0.002186` (`worked_install_values`). -/
theorem worked_coverage_least_f1_refuse (x : ℝ) (h1 : x ≤ lamX) :
    IsLeastRound 1 (iotaK 2) (cst x) (cst x) (Rx 1 x) := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  have hx' : x * (96 / 1000 + 9 / 10 ^ 6) ≤ 6 * (1 / 1000) * (836971 / 25000000) + 9 / 10 ^ 6 := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 96 / 1000 + 9 / 10 ^ 6)).mp h1
    rwa [hι] at this
  rw [hι]
  have hlow : ∀ e, Feasible e → Rx 1 x ≤ roundH 1 (836971 / 25000000) (cst x) (cst x) e := by
    intro e he
    unfold roundH uR uoR cst
    refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ (6 / 90) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd Rx
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    push_cast
    ring
  exact ⟨hlow, _, box_zero, le_antisymm (round_refuse_all 1 _ x) (hlow _ box_zero)⟩

/-- **Section 10, worked example: the least plan at `f_out = 1` between `λ_x` and `1/101`.** In Section 10's round at
`k₀ = 2`, with both outside shares covered down to `x ∈ [λ_x, 1/101]` and `f_out = 1`, the least worst-case total
hazard is `Mx x = m γ ῑ_2 + 90·10⁻⁷ + 10 x (10⁻⁵ + γ)`, attained by serving the ninety good records and refusing the
ten; below `λ_x` refusing all is strictly lower than that plan. So the paper's "between `0.0018` and `0.0099` the least
plan serves the ninety good records and refuses the ten" holds between `λ_x ≈ 0.0022` and `1/101 ≈ 0.0099`, not
from `0.0018` (`worked_install_values` pins `λ_x`). -/
theorem worked_coverage_least_f1_mixed :
    (∀ x, lamX ≤ x → x ≤ 1 / 101 → IsLeastRound 1 (iotaK 2) (cst x) (cst x) (Mx x)) ∧
      ∀ x, x < lamX → Rx 1 x < Mx x := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  refine ⟨fun x h0 h1 => ?_, fun x hx => ?_⟩
  · have hx' : 6 * (1 / 1000) * (836971 / 25000000) + 9 / 10 ^ 6 ≤ x * (96 / 1000 + 9 / 10 ^ 6) := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 96 / 1000 + 9 / 10 ^ 6)).mp h0
      rwa [hι] at this
    have hlow : ∀ e, Feasible e → Mx x ≤ roundH 1 (iotaK 2) (cst x) (cst x) e := by
      intro e he
      unfold roundH uR uoR cst Mx
      rw [hι]
      refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
        _ _ _ (6 / 90) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
      unfold bnd
      rw [min_eq_right (by linarith), min_eq_left (by linarith)]
      push_cast
      ring
    have hbox : Feasible (cls3 (N := 100) 90 95 1 0 0) := cls3_box 90 95 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    have hxi : x ≤ iotaK 2 := by rw [hι]; linarith
    exact ⟨hlow, _, hbox, le_antisymm (round_mixed_le x hxi) (hlow _ hbox)⟩
  · have hx' : x * (96 / 1000 + 9 / 10 ^ 6) < 6 * (1 / 1000) * (836971 / 25000000) + 9 / 10 ^ 6 := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 96 / 1000 + 9 / 10 ^ 6)).mp hx
      rwa [hι] at this
    unfold Rx Mx
    rw [hι]
    linarith

/-- **Section 10, worked example: the thresholds on coverage at `f_out = 1`.** In Section 10's round, the design that
keeps `k₀ = 2` authorizers and covers both outside shares down to `λ_V = x ≥ 0`, with `u° = u + γ`, has a plan in the
box below a rival's least hazard exactly when:
- against `k₀ = 2` with no coverage (`A_2`): `x < 1/101`, the printed `0.009901` (`0.0099`); the plan that wins just
  below it serves the ninety good records and refuses the ten (`worked_coverage_least_f1_mixed`);
- against a third authorizer (`A_3`): `x < A_3/(m γ + U°)`, the printed `0.0017972` (`0.0018`);
- against a fourth (`A_4`): `x < A_4/(m γ + U°)`, the printed `0.0016242` (`0.0016`);
- against every number of authorizers: `x ≤ 169/106109`, the printed `0.0015927` (`0.0016`).
Digits in `worked_install_values`. -/
theorem worked_coverage_thresholds_f1 (x : ℝ) (hx : 0 ≤ x) :
    ((∃ e, Feasible e ∧ roundH 1 (iotaK 2) (cst x) (cst x) e < Ak 2) ↔ x < 1 / 101) ∧
      ((∃ e, Feasible e ∧ roundH 1 (iotaK 2) (cst x) (cst x) e < Ak 3) ↔ x < thrK 1 3) ∧
      ((∃ e, Feasible e ∧ roundH 1 (iotaK 2) (cst x) (cst x) e < Ak 4) ↔ x < thrK 1 4) ∧
      ((∃ e, Feasible e ∧ ∀ k, roundH 1 (iotaK 2) (cst x) (cst x) e < Ak k) ↔ x ≤ 169 / 106109) := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  have hX : lamX = 874471 / 400037500 := by norm_num [lamX, iotaK]
  have h2 : ∀ e, Feasible e → Ak 2 ≤ roundH 1 (iotaK 2) (cst (1 / 101)) (cst (1 / 101)) e := by
    intro e he
    have h := ((worked_coverage_least_f1_mixed).1 (1 / 101) (by rw [hX]; norm_num) le_rfl).1 e he
    have hM : Mx (1 / 101) = Ak 2 := by norm_num [Mx, Ak, iotaK]
    linarith
  have hup2 : ∀ y, y < 1 / 101 → ∃ e, Feasible e ∧ roundH 1 (iotaK 2) (cst y) (cst y) e < Ak 2 := by
    intro y hy
    have hbox : Feasible (cls3 (N := 100) 90 95 1 0 0) := cls3_box 90 95 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨_, hbox, lt_of_le_of_lt (round_mixed_le y (by rw [hι]; linarith)) ?_⟩
    unfold Mx Ak
    rw [hι]
    linarith
  have hk : ∀ k, thrK 1 k ≤ lamX → ∀ e, Feasible e →
      Ak k ≤ roundH 1 (iotaK 2) (cst (thrK 1 k)) (cst (thrK 1 k)) e := by
    intro k hk e he
    have := (worked_coverage_least_f1_refuse (thrK 1 k) hk).1 e he
    have hR : Rx 1 (thrK 1 k) = Ak k := by unfold Rx thrK; field_simp
    linarith
  refine ⟨thr_iff_of 1 _ zero_le_one _ _ h2 hup2 x,
    thr_iff_of 1 _ zero_le_one _ _ (hk 3 (by rw [hX]; norm_num [thrK, Ak, iotaK]))
      (fun y hy => refuse_below 1 _ _ y zero_le_one hy) x,
    thr_iff_of 1 _ zero_le_one _ _ (hk 4 (by rw [hX]; norm_num [thrK, Ak, iotaK]))
      (fun y hy => refuse_below 1 _ _ y zero_le_one hy) x, ?_⟩
  rw [every_iff_of 1 (iotaK 2) lamX zero_le_one (fun y _ hy1 => (worked_coverage_least_f1_refuse y hy1).1)
    (by rw [hX]; norm_num [Rx]) (by rw [hX]; norm_num) x hx]
  unfold Rx
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith


/-! ## C4-52: the switch with `λ_H` alone, and C4-55: partial coverage -/

/-- (helper) A plan whose adversarial entries are all equal to `c`: its hazard is `m c` plus the own terms. -/
theorem round_const_adv (f ib c : ℝ) (lamA lamH e : Fin 100 → ℝ)
    (hc : ∀ p, 1 / 1000 * (ib * e p + lamA p * (1 - e p)) = c) :
    roundH f ib lamA lamH e = 6 * c + ∑ p, (uR p * e p + lamH p * uoR f p * (1 - e p)) := by
  unfold roundH riskHazard2
  have h : (fun p => 1 / 1000 * (ib * e p + lamA p * ((fun _ : Fin 100 => (1 : ℝ)) p - e p))) = fun _ => c :=
    funext hc
  rw [h, blind_topSum_const 6 c (by simp)]
  norm_num

/-- (helper) Refusing all with `λ_A = x` and `λ_H = y`: the hazard is exactly `m γ x + y U°`. -/
theorem round_at_zero (f ib x y : ℝ) :
    roundH f ib (cst x) (cst y) (cls3 90 95 0 0 0) = 6 * (1 / 1000) * x + y * (109 / 10 ^ 6 + 1 / 10 * f) := by
  rw [round_const_adv f ib (1 / 1000 * x) _ _ _ (fun p => by unfold cst cls3; split_ifs <;> ring)]
  have hp : ∀ p : Fin 100, uR p * cls3 90 95 0 0 0 p + cst y p * uoR f p * (1 - cls3 90 95 0 0 0 p) =
      cls3 90 95 (y * (1 / 10 ^ 7 + 1 / 1000 * f)) (y * (1 / 10 ^ 5 + 1 / 1000 * f)) (y * (1 / 10 ^ 5 + 1 / 1000 * f)) p := by
    intro p; unfold uR uoR cst cls3; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun p _ => hp p, sum_cls3 90 95 (by norm_num) (by norm_num)]
  push_cast
  ring

/-- (helper) Serving all: the hazard is exactly `m γ ῑ + U`, whatever the outside shares. -/
theorem round_at_one (f ib x y : ℝ) :
    roundH f ib (cst x) (cst y) (cls3 90 95 1 1 1) = 6 * (1 / 1000) * ib + 109 / 10 ^ 6 := by
  rw [round_const_adv f ib (1 / 1000 * ib) _ _ _ (fun p => by unfold cst cls3; split_ifs <;> ring)]
  have hp : ∀ p : Fin 100, uR p * cls3 90 95 1 1 1 p + cst y p * uoR f p * (1 - cls3 90 95 1 1 1 p) =
      cls3 90 95 (1 / 10 ^ 7) (1 / 10 ^ 5) (1 / 10 ^ 5) p := by
    intro p; unfold uR uoR cst cls3; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun p _ => hp p, sum_cls3 90 95 (by norm_num) (by norm_num)]
  push_cast
  ring

/-- **Section 10, worked example: the switch with `λ_H` alone at `f_out = 1`.** With custody of the adversary's work
complete (`λ_A = 0`), the honest share `λ_H = y` and `u° = u + γ`, refusing all has hazard exactly `y U°`
(`U° = 109/10⁶ + 1/10`) and serving all exactly `A_k`; refusing has the smaller worst case exactly when
`y < A_k/U°`: `0.0031` at `k = 2` and `0.0019` at `k = 3` (`worked_install_values`). -/
theorem worked_honest_share_switch (y : ℝ) (k : ℕ) :
    roundH 1 (iotaK k) (cst 0) (cst y) (cls3 90 95 0 0 0) = y * (109 / 10 ^ 6 + 1 / 10) ∧
      roundH 1 (iotaK k) (cst 0) (cst y) (cls3 90 95 1 1 1) = Ak k ∧
      (roundH 1 (iotaK k) (cst 0) (cst y) (cls3 90 95 0 0 0) < roundH 1 (iotaK k) (cst 0) (cst y) (cls3 90 95 1 1 1) ↔
        y < Ak k / (109 / 10 ^ 6 + 1 / 10)) := by
  have h0 := round_at_zero 1 (iotaK k) 0 y
  have h1 := round_at_one 1 (iotaK k) 0 y
  rw [mul_one, mul_zero, zero_add] at h0
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, lt_div_iff₀ (by norm_num)]
  rfl

/-- (definition) Coverage of the ninety good records' routes (`λ = 0` there, `1` elsewhere). -/
noncomputable def cov90 : Fin 100 → ℝ := cls3 90 95 0 1 1

/-- (definition) Coverage of ninety-five routes (the ninety good and five of the ten), leaving five uncovered. -/
noncomputable def cov95 : Fin 100 → ℝ := cls3 90 95 0 0 1

/-- **Section 10, partial coverage, the worked numbers.** In Section 10's round at `k = 2`, with `λ = 1` outside the
coverage and `0` under it, and either reading of the outside (`f_out ≥ 0`), the least worst-case total hazard is:
- no coverage: `A_2 = m γ ῑ_2 + U`, the printed `3.10 × 10⁻⁴` (`worked_no_coverage_least`);
- covering the ninety good records: `m γ ῑ_2 + 10·10⁻⁵`, the printed `3.01 × 10⁻⁴`, lower by exactly the ninety's own
  `90·10⁻⁷ = 9 × 10⁻⁶`, attained by refusing all their work and serving the ten;
- covering ninety-five (five uncovered, fewer than `m`): `5 γ ῑ_2 + 5·10⁻⁵`, the printed `2.17 × 10⁻⁴`;
- covering all hundred: `0`.
Digits in `worked_install_values`. -/
theorem worked_partial_coverage (f : ℝ) (hf : 0 ≤ f) :
    IsLeastRound f (iotaK 2) (cst 1) (cst 1) (Ak 2) ∧
      IsLeastRound f (iotaK 2) cov90 cov90 (6 * (1 / 1000) * iotaK 2 + 10 * (1 / 10 ^ 5)) ∧
      IsLeastRound f (iotaK 2) cov95 cov95 (5 * (1 / 1000) * iotaK 2 + 5 * (1 / 10 ^ 5)) ∧
      IsLeastRound f (iotaK 2) (cst 0) (cst 0) 0 := by
  have hι : iotaK 2 = 836971 / 25000000 := by norm_num [iotaK]
  refine ⟨worked_no_coverage_least f (iotaK 2) hf (by rw [hι]; norm_num), ?_, ?_, ?_⟩
  · have hlow : ∀ e, Feasible e →
        6 * (1 / 1000) * iotaK 2 + 10 * (1 / 10 ^ 5) ≤ roundH f (iotaK 2) cov90 cov90 e := by
      intro e he
      unfold roundH uR uoR cov90
      rw [hι]
      refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
        _ _ _ 0 (6 / 10) (6 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
      unfold bnd
      rw [min_eq_left (by norm_num), min_eq_right (by nlinarith)]
      push_cast
      ring
    have hbox : Feasible (cls3 (N := 100) 90 95 0 1 1) := cls3_box 90 95 0 1 1 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hlow, _, hbox, le_antisymm ?_ (hlow _ hbox)⟩
    unfold roundH uR uoR cov90
    rw [hι]
    refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) (1 / 1000) (836971 / 25000000)
      (1 / 1000 * (836971 / 25000000)) _ _ _ _ _ _ _ _ _ _ _ _ 0 1 1) (le_of_eq ?_)
    norm_num
  · have hlow : ∀ e, Feasible e →
        5 * (1 / 1000) * iotaK 2 + 5 * (1 / 10 ^ 5) ≤ roundH f (iotaK 2) cov95 cov95 e := by
      intro e he
      unfold roundH uR uoR cov95
      rw [hι]
      refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
        _ _ _ (1 / 95) (1 / 95) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
      unfold bnd
      rw [min_eq_left (by norm_num), min_eq_left (by norm_num), min_eq_right (by nlinarith)]
      push_cast
      ring
    have hbox : Feasible (cls3 (N := 100) 90 95 0 0 1) := cls3_box 90 95 0 0 1 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hlow, _, hbox, le_antisymm ?_ (hlow _ hbox)⟩
    unfold roundH uR uoR cov95
    rw [hι]
    refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) (1 / 1000) (836971 / 25000000)
      0 _ _ _ _ _ _ _ _ _ _ _ _ 0 0 1) (le_of_eq ?_)
    norm_num
  · have hlow : ∀ e, Feasible e → 0 ≤ roundH f (iotaK 2) (cst 0) (cst 0) e := by
      intro e he
      unfold roundH uR uoR cst
      rw [hι]
      refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
        _ _ _ (6 / 100) (6 / 100) (6 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
      unfold bnd
      rw [min_eq_left (by norm_num), min_eq_left (by norm_num)]
      push_cast
      ring
    refine ⟨hlow, _, box_zero, le_antisymm ?_ (hlow _ box_zero)⟩
    have := round_at_zero f (iotaK 2) 0 0
    rw [zero_mul, mul_zero] at this
    linarith


/-! ## The printed digits of C4-51, C4-52, C4-55 -/

/-- **Section 10, worked example: the printed numbers, as exact values and the digits they round to.** In Section
10's round (`thrK f k = A_k/(m γ + U°)`, `Rx f x = x (m γ + U°)`, `A_k = m γ ῑ_k + U`):
- `f_out = 0`: the thresholds `0.0507` (`k = 2`), `0.0312` (`k = 3`), `0.0282` (`k = 4`), and `169/6109 ≈ 0.0277`, at
  which refusing all costs exactly `m γ s + U = 169/10⁶`;
- `f_out = 1`: `1/101`, printed `0.009901`; `0.0017972` (`k = 3`), `0.0016242` (`k = 4`), `169/106109`, printed
  `0.0015927`; the tie `λ_x` between refusing all and serving the ninety is `0.002186`, above `0.0018`;
- with `λ_H` alone at `f_out = 1`, the switches `A_k/U°`: `0.0031` (`k = 2`), `0.0019` (`k = 3`);
- coverage to `0.03` (`u° = u`): `H* = 1.83 × 10⁻⁴`, between four authorizers (`1.72 × 10⁻⁴`) and three
  (`1.91 × 10⁻⁴`); coverage to `0.02`: `1.22 × 10⁻⁴`, below `169/10⁶ = 1.69 × 10⁻⁴`;
- partial coverage: `3.10 × 10⁻⁴` with none, `3.01 × 10⁻⁴` covering the ninety (lower by exactly `9 × 10⁻⁶`),
  `2.17 × 10⁻⁴` covering ninety-five. -/
theorem worked_install_values :
    (5065 / 100000 ≤ thrK 0 2 ∧ thrK 0 2 < 5075 / 100000) ∧
      (3115 / 100000 ≤ thrK 0 3 ∧ thrK 0 3 < 3125 / 100000) ∧
      (2815 / 100000 ≤ thrK 0 4 ∧ thrK 0 4 < 2825 / 100000) ∧
      (Rx 0 (169 / 6109) = 6 * (1 / 1000) * (1 / 100) + 109 / 10 ^ 6 ∧ 2765 / 100000 ≤ (169 / 6109 : ℝ) ∧
        (169 / 6109 : ℝ) < 2775 / 100000) ∧
      |(1 / 101 : ℝ) - 9901 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |thrK 1 3 - 17972 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧ |thrK 1 4 - 16242 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      (Rx 1 (169 / 106109) = 6 * (1 / 1000) * (1 / 100) + 109 / 10 ^ 6 ∧
        |(169 / 106109 : ℝ) - 15927 / 10 ^ 7| ≤ 5 / 10 ^ 8) ∧
      (|lamX - 2186 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧ 18 / 10000 < lamX) ∧
      |Ak 2 / (109 / 10 ^ 6 + 1 / 10) - 31 / 10000| ≤ 5 / 10 ^ 5 ∧
      |Ak 3 / (109 / 10 ^ 6 + 1 / 10) - 19 / 10000| ≤ 5 / 10 ^ 5 ∧
      |Rx 0 (3 / 100) - 183 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧ |Ak 3 - 191 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |Ak 4 - 172 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧ (Ak 4 < Rx 0 (3 / 100) ∧ Rx 0 (3 / 100) < Ak 3) ∧
      (|Rx 0 (2 / 100) - 122 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧ Rx 0 (2 / 100) < 169 / 10 ^ 6) ∧
      |Ak 2 - 310 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      |6 * (1 / 1000) * iotaK 2 + 10 * (1 / 10 ^ 5) - 301 / 10 ^ 6| ≤ 5 / 10 ^ 7 ∧
      Ak 2 - (6 * (1 / 1000) * iotaK 2 + 10 * (1 / 10 ^ 5)) = 9 / 10 ^ 6 ∧
      |5 * (1 / 1000) * iotaK 2 + 5 * (1 / 10 ^ 5) - 217 / 10 ^ 6| ≤ 5 / 10 ^ 7 := by
  norm_num [thrK, Ak, iotaK, Rx, lamX, abs_le]

/-! ## C4-53: all or nothing (partial) -/

/-- **Section 10, worked example: all or nothing at `u° = u` when `λ_A ≤ ῑ` (part of the grid claim).** In Section 10's
round with `u° = u`, at every escape chance `ῑ`, adversary's share `λ_A = x ≤ ῑ` and honest share
`λ_H = y ≤ 1`, the least worst-case total hazard is refusing all, `m γ x + y U`: the least plan is all or nothing.
This covers the grid points of `examples/installation.py` with `λ_A ≤ ῑ`; the points with `λ_A > ῑ`, and so the count
`513`, are not certified here. -/
theorem worked_all_or_nothing_f0 (ib x y : ℝ) (hxi : x ≤ ib) (hy1 : y ≤ 1) :
    IsLeastRound 0 ib (cst x) (cst y) (6 * (1 / 1000) * x + y * (109 / 10 ^ 6)) := by
  have hlow : ∀ e, Feasible e → 6 * (1 / 1000) * x + y * (109 / 10 ^ 6) ≤ roundH 0 ib (cst x) (cst y) e := by
    intro e he
    unfold roundH uR uoR cst
    refine le_trans (le_of_eq ?_) (cls3_ge 90 95 (by norm_num) (by norm_num) 6 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ (6 / 100) (6 / 100) (6 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    push_cast
    ring
  refine ⟨hlow, _, box_zero, ?_⟩
  rw [round_at_zero]
  ring

/-- **Section 10, worked example: a mixed least plan at `f_out = 1` (part of the grid claim).** At the grid point
`ῑ = 0`, `λ_A = λ_H = 1/1000` with `u° = u + γ`, serving the ninety good records and refusing the ten has hazard at
most `2.51 × 10⁻⁵`, below both serving all (`1.09 × 10⁻⁴`) and refusing all (`1.061 × 10⁻⁴`): the least plan there is
mixed, by more than `76%`, the script's largest gap (`76.3%`). The count of mixed grid points, `44`, is not certified. -/
theorem worked_mixed_point_f1 :
    roundH 1 0 (cst (1 / 1000)) (cst (1 / 1000)) (cls3 90 95 1 0 0) ≤ 251 / 10 ^ 7 ∧
      roundH 1 0 (cst (1 / 1000)) (cst (1 / 1000)) (cls3 90 95 1 1 1) = 109 / 10 ^ 6 ∧
      roundH 1 0 (cst (1 / 1000)) (cst (1 / 1000)) (cls3 90 95 0 0 0) = 106109 / 10 ^ 9 ∧
      (251 / 10 ^ 7 : ℝ) < (1 - 76 / 100) * (106109 / 10 ^ 9) := by
  refine ⟨?_, by rw [round_at_one]; norm_num, by rw [round_at_zero]; norm_num, by norm_num⟩
  unfold roundH uR uoR cst
  refine le_trans (cls3_le 90 95 (by norm_num) (by norm_num) 6 (by norm_num) (1 / 1000) 0 (1 / 1000 * (1 / 1000))
    _ _ _ _ _ _ _ _ _ _ _ _ 1 0 0) (le_of_eq ?_)
  norm_num

/-! ## C4-56, C4-57: the wrongful-finding rates, and a floor on service -/

/-- (definition) A panel's wrongful chance (`examples/risk.py`): twelve judges, a finding at ten or more,
`q_J = 1/4`, `s_J = 10⁻⁴`: `w = s_J + (1 − s_J) P(Bin(12, 1/4) ≥ 10)`. -/
noncomputable def wJ : ℝ :=
  1 / 10 ^ 4 + (1 - 1 / 10 ^ 4) * ((Nat.choose 12 10 : ℝ) * (1 / 4) ^ 10 * (3 / 4) ^ 2 +
    (Nat.choose 12 11 : ℝ) * (1 / 4) ^ 11 * (3 / 4) ^ 1 + (Nat.choose 12 12 : ℝ) * (1 / 4) ^ 12 * (3 / 4) ^ 0)

/-- **Section 10, "No floor on service": the authorizers' wrongful-finding rate.** With every refusal referred, the
rate a round is the panel's wrongful chance `w` times the chance an honest request is refused,
`1 − (1 − 1/100)^k`: `2.7 × 10⁻⁶` at `k = 2` and `4.1 × 10⁻⁶` at `k = 3` (`examples/horizon_install.py`). `w` is
`1.376 × 10⁻⁴` to four figures, the rounded value `Veil.Panels.worked_unbounded` uses for its `2.7 × 10⁻⁶`. -/
theorem worked_wrongful_rates :
    |wJ - 1376 / 10 ^ 7| ≤ 1 / 10 ^ 8 ∧
      265 / 10 ^ 8 ≤ wJ * (1 - (1 - 1 / 100) ^ 2) ∧ wJ * (1 - (1 - 1 / 100) ^ 2) < 275 / 10 ^ 8 ∧
      405 / 10 ^ 8 ≤ wJ * (1 - (1 - 1 / 100) ^ 3) ∧ wJ * (1 - (1 - 1 / 100) ^ 3) < 415 / 10 ^ 8 := by
  have c10 : Nat.choose 12 10 = 66 := by decide
  have c11 : Nat.choose 12 11 = 12 := by decide
  have c12 : Nat.choose 12 12 = 1 := by decide
  norm_num [wJ, c10, c11, c12, abs_le]

/-- **Section 10, "No floor on service": the floor at which coverage stops beating a third authorizer.** Under a
service floor `φ`, with the paper's least `min(A, (1 − φ) R + φ A)`, coverage to `0.03` with `u° = u` (`R_V =
Rx 0 (3/100)`, `A_V = A_2`) beats a third authorizer (`A_3`) exactly when `φ < (A_3 − R_V)/(A_2 − R_V)`, which is
`0.0586` (printed `0.059`); coverage to `0` (`R_V = 0`) exactly when `φ < A_3/A_2 = 0.6154` (printed `0.615`). The
iff is `Veil.Install.service_threshold`. Not certified here: that the round's least under the floor, with its unequal
records, is `min(A, (1 − φ) R + φ A)` (`Veil.Install.least_sym_floor` proves it for equal records). -/
theorem worked_service_floor :
    Rx 0 (3 / 100) < Ak 2 ∧
      (∀ φ : ℝ, (1 - φ) * Rx 0 (3 / 100) + φ * Ak 2 < Ak 3 ↔
        φ < (Ak 3 - Rx 0 (3 / 100)) / (Ak 2 - Rx 0 (3 / 100))) ∧
      585 / 10000 ≤ (Ak 3 - Rx 0 (3 / 100)) / (Ak 2 - Rx 0 (3 / 100)) ∧
      (Ak 3 - Rx 0 (3 / 100)) / (Ak 2 - Rx 0 (3 / 100)) < 595 / 10000 ∧
      Rx 0 0 < Ak 2 ∧ (∀ φ : ℝ, (1 - φ) * Rx 0 0 + φ * Ak 2 < Ak 3 ↔ φ < (Ak 3 - Rx 0 0) / (Ak 2 - Rx 0 0)) ∧
      6145 / 10000 ≤ (Ak 3 - Rx 0 0) / (Ak 2 - Rx 0 0) ∧ (Ak 3 - Rx 0 0) / (Ak 2 - Rx 0 0) < 6155 / 10000 := by
  have h1 : Rx 0 (3 / 100) < Ak 2 := by norm_num [Rx, Ak, iotaK]
  have h2 : Rx 0 0 < Ak 2 := by norm_num [Rx, Ak, iotaK]
  exact ⟨h1, fun φ => service_threshold _ _ _ φ h1, by norm_num [Rx, Ak, iotaK], by norm_num [Rx, Ak, iotaK], h2,
    fun φ => service_threshold _ _ _ φ h2, by norm_num [Rx, Ak, iotaK], by norm_num [Rx, Ak, iotaK]⟩

/-! ## C4-58 to C4-60: evidence that grows with use (Proposition 10.16) -/

/-- (helper) An upper bound on `exp r` from its Taylor polynomial, `|r| = q ≤ 1` (`Real.exp_bound`). -/
theorem exp_le_of_taylor (r q d : ℝ) (n : ℕ) (hq : |r| = q) (hq1 : q ≤ 1) (hn : 0 < n)
    (h : ∑ i ∈ range n, r ^ i / (i.factorial : ℝ) + q ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) ≤ d) :
    Real.exp r ≤ d := by
  have := Real.exp_bound (hq ▸ hq1) hn
  rw [hq] at this
  linarith [(abs_le.mp this).2]

/-- (helper) A lower bound on `exp r` from its Taylor polynomial, `|r| = q ≤ 1`. -/
theorem le_exp_of_taylor (r q d : ℝ) (n : ℕ) (hq : |r| = q) (hq1 : q ≤ 1) (hn : 0 < n)
    (h : d ≤ ∑ i ∈ range n, r ^ i / (i.factorial : ℝ) - q ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) :
    d ≤ Real.exp r := by
  have := Real.exp_bound (hq ▸ hq1) hn
  rw [hq] at this
  linarith [(abs_le.mp this).1]

/-- (helper) `log(b + M) − log b ≤ Σ_{i < M} 1/(b + i)` for `b > 0`. -/
theorem log_le_sum (b : ℝ) (hb : 0 < b) (M : ℕ) :
    Real.log (b + M) - Real.log b ≤ ∑ i ∈ range M, 1 / (b + i) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hp : 0 < b + n := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (b + n + 1) / (b + n) by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at h1
    have h2 : (b + n + 1) / (b + n) - 1 = 1 / (b + n) := by field_simp; ring
    have h3 : b + ((n + 1 : ℕ) : ℝ) = b + n + 1 := by push_cast; ring
    rw [h3]
    linarith

/-- (helper) `8.29 ≤ ln 4000 ≤ 8.3`. -/
theorem log4000_bounds : 829 / 100 ≤ Real.log 4000 ∧ Real.log 4000 ≤ 83 / 10 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show (829 / 100 : ℝ) = (10 : ℕ) * (829 / 1000) by norm_num,
      Real.exp_nat_mul]
    calc Real.exp (829 / 1000) ^ 10 ≤ (22912 / 10000) ^ 10 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (829 / 1000) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10
      _ ≤ 4000 := by norm_num
  · rw [Real.log_le_iff_le_exp (by norm_num), show (83 / 10 : ℝ) = (10 : ℕ) * (83 / 100) by norm_num,
      Real.exp_nat_mul]
    calc (4000 : ℝ) ≤ (22933 / 10000) ^ 10 := by norm_num
      _ ≤ Real.exp (83 / 100) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (83 / 100) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10

/-- (helper) `8.69 ≤ ln 6000 ≤ 8.7`. -/
theorem log6000_bounds : 869 / 100 ≤ Real.log 6000 ∧ Real.log 6000 ≤ 87 / 10 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show (869 / 100 : ℝ) = (10 : ℕ) * (869 / 1000) by norm_num,
      Real.exp_nat_mul]
    calc Real.exp (869 / 1000) ^ 10 ≤ (23846 / 10000) ^ 10 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (869 / 1000) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10
      _ ≤ 6000 := by norm_num
  · rw [Real.log_le_iff_le_exp (by norm_num), show (87 / 10 : ℝ) = (10 : ℕ) * (87 / 100) by norm_num,
      Real.exp_nat_mul]
    calc (6000 : ℝ) ≤ (23869 / 10000) ^ 10 := by norm_num
      _ ≤ Real.exp (87 / 100) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (87 / 100) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10

/-- (helper) `6.906 ≤ ln 1000 ≤ 6.91`. -/
theorem log1000_bounds : 6906 / 1000 ≤ Real.log 1000 ∧ Real.log 1000 ≤ 691 / 100 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show (6906 / 1000 : ℝ) = (10 : ℕ) * (6906 / 10000) by norm_num,
      Real.exp_nat_mul]
    calc Real.exp (6906 / 10000) ^ 10 ≤ (19950 / 10000) ^ 10 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (6906 / 10000) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10
      _ ≤ 1000 := by norm_num
  · rw [Real.log_le_iff_le_exp (by norm_num), show (691 / 100 : ℝ) = (10 : ℕ) * (691 / 1000) by norm_num,
      Real.exp_nat_mul]
    calc (1000 : ℝ) ≤ (19956 / 10000) ^ 10 := by norm_num
      _ ≤ Real.exp (691 / 1000) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (691 / 1000) _ 16 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 10

/-- **Section 10, after Proposition 10.16: a record that grows with use.** One party served one unit a round, with
no-record value `u_0 = 10⁻⁵` and one clean planted situation per unit served, certified at its share `δ/4 = 1/4000`
of `δ = 1/1000` (`a = ln 4000`), has in round `t + 1` (a record of `t + 1` clean units) a certified own hazard
`ū ≥ min(u_0, a/(t + 1 + a))` (Proposition 8.3(a); a smaller record only raises the bound). Summed, the certified own
hazard is at least `1` by `10⁵` rounds and at least `9.8` by `10⁶` (`examples/horizon_install.py`: `1` and `9.845`). -/
theorem worked_own_hazard_grows (ub : ℕ → ℝ)
    (hub : ∀ t : ℕ, min (1 / 10 ^ 5) (Real.log 4000 / ((t : ℝ) + 1 + Real.log 4000)) ≤ ub t) :
    1 ≤ ∑ t ∈ range (10 ^ 5), ub t ∧ 98 / 10 ≤ ∑ t ∈ range (10 ^ 6), ub t := by
  obtain ⟨ha0, ha1⟩ := log4000_bounds
  set a := Real.log 4000 with ha
  constructor
  · have hterm : ∀ t ∈ range (10 ^ 5), (1 / 10 ^ 5 : ℝ) ≤ ub t := by
      intro t ht
      have htl : (t : ℝ) + 1 ≤ 10 ^ 5 := by
        have : t + 1 ≤ 10 ^ 5 := mem_range.mp ht
        exact_mod_cast this
      have hm : min (1 / 10 ^ 5 : ℝ) (a / ((t : ℝ) + 1 + a)) = 1 / 10 ^ 5 := by
        apply min_eq_left
        rw [le_div_iff₀ (by linarith)]
        linarith
      have := hub t
      rwa [hm] at this
    calc (1 : ℝ) = ∑ _t ∈ range (10 ^ 5), (1 / 10 ^ 5 : ℝ) := by rw [sum_const, card_range]; norm_num
      _ ≤ _ := sum_le_sum hterm
  · rw [show (10 ^ 6 : ℕ) = 830000 + 170000 by norm_num, sum_range_add]
    have hc : a / (830000 + a) ≤ 1 / 10 ^ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hA : ∀ t ∈ range 830000, a / (830000 + a) ≤ ub t := by
      intro t ht
      have htl : (t : ℝ) + 1 ≤ 830000 := by
        have : t + 1 ≤ 830000 := mem_range.mp ht
        exact_mod_cast this
      refine le_trans (le_min hc ?_) (hub t)
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have hB : ∀ i ∈ range 170000, a * (1 / ((830001 + a) + i)) ≤ ub (830000 + i) := by
      intro i _
      have h := hub (830000 + i)
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have heq : ((830000 + i : ℕ) : ℝ) + 1 + a = (830001 + a) + i := by push_cast; ring
      rw [heq] at h
      have hle : a / ((830001 + a) + i) ≤ 1 / 10 ^ 5 :=
        le_trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)) hc
      rw [min_eq_right hle] at h
      rw [mul_one_div]
      exact h
    have s1 := sum_le_sum hA
    rw [sum_const, card_range, nsmul_eq_mul] at s1
    have s2 := sum_le_sum hB
    rw [← mul_sum] at s2
    have hlog := log_le_sum (830001 + a) (by linarith) 170000
    have hr : (185 / 1000 : ℝ) ≤ Real.log ((830001 + a) + ((170000 : ℕ) : ℝ)) - Real.log (830001 + a) := by
      rw [← Real.log_div (by positivity) (by linarith), Real.le_log_iff_exp_le (by positivity)]
      refine le_trans (exp_le_of_taylor (185 / 1000) (185 / 1000) (12033 / 10000) 10 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) ?_
      rw [le_div_iff₀ (by linarith)]
      push_cast
      linarith
    have h830 : a - 1 / 10000 ≤ (830000 : ℝ) * (a / (830000 + a)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hr.trans hlog) (show (0 : ℝ) ≤ a by linarith)
    push_cast at s1
    nlinarith

/-- **Section 10, after Proposition 10.16: the honest share cannot be certified summable from refusals alone.**
Refusing a hundred units a round, every refusal followed and none seen to run elsewhere, the bound on `λ_H` valid at
level `δ/6` (`L = ln(6/δ) = ln 6000`) in round `t + 1`, after `100 t` refusals followed, is at least
`L/(100 t + L)` (Proposition 8.3(a)). The certified `λ_H U°` summed to `T` rounds is then at least `1.5 × 10⁻⁴`
(`T = 100`) and `3.7 × 10⁻⁴` (`T = 10¹²`) with `U° = U = 109/10⁶`, and `0.14` and `0.34` with
`U° = U + 1/10` (`f_out = 1`). The bound used is `1 + L/(100 + L) + (L/100) ln((T − 2 + b)/b)`, `b = 2 + L/100`,
sharper than the script's integral by the exact second term; the script's own figure at `T = 100`, `f_out = 1`, is
`0.1395`, which rounds to `0.14` but is below it. -/
theorem worked_honest_share_grows (lam : ℕ → ℝ)
    (hlam : ∀ t : ℕ, Real.log 6000 / (100 * (t : ℝ) + Real.log 6000) ≤ lam t) :
    15 / 10 ^ 5 ≤ (∑ t ∈ range 100, lam t) * (109 / 10 ^ 6) ∧
      14 / 100 ≤ (∑ t ∈ range 100, lam t) * (109 / 10 ^ 6 + 1 / 10) ∧
      37 / 10 ^ 5 ≤ (∑ t ∈ range (10 ^ 12), lam t) * (109 / 10 ^ 6) ∧
      34 / 100 ≤ (∑ t ∈ range (10 ^ 12), lam t) * (109 / 10 ^ 6 + 1 / 10) := by
  obtain ⟨hL0, hL1⟩ := log6000_bounds
  set L := Real.log 6000 with hL
  have hb : 0 < 2 + L / 100 := by linarith
  have core : ∀ M : ℕ, 1 + L / (100 + L) + L / 100 * (Real.log ((2 + L / 100) + M) - Real.log (2 + L / 100)) ≤
      ∑ t ∈ range (2 + M), lam t := by
    intro M
    rw [sum_range_add, sum_range_succ, sum_range_one]
    have h0 := hlam 0
    have h1 := hlam 1
    have e0 : L / (100 * ((0 : ℕ) : ℝ) + L) = 1 := by
      rw [Nat.cast_zero, mul_zero, zero_add, div_self (by linarith)]
    have e1 : L / (100 * ((1 : ℕ) : ℝ) + L) = L / (100 + L) := by rw [Nat.cast_one, mul_one]
    rw [e0] at h0
    rw [e1] at h1
    have hterm : ∀ i ∈ range M, L / 100 * (1 / ((2 + L / 100) + i)) ≤ lam (2 + i) := by
      intro i _
      have h := hlam (2 + i)
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have he : L / (100 * ((2 + i : ℕ) : ℝ) + L) = L / 100 * (1 / ((2 + L / 100) + i)) := by
        push_cast; field_simp; ring
      rwa [he] at h
    have s := sum_le_sum hterm
    rw [← mul_sum] at s
    have hl := mul_le_mul_of_nonneg_left (log_le_sum (2 + L / 100) hb M) (show (0 : ℝ) ≤ L / 100 by linarith)
    linarith
  have hfrac : 79 / 1000 ≤ L / (100 + L) := by rw [le_div_iff₀ (by linarith)]; linarith
  have d100 : (386 / 100 : ℝ) ≤ Real.log ((2 + L / 100) + ((98 : ℕ) : ℝ)) - Real.log (2 + L / 100) := by
    rw [← Real.log_div (by positivity) hb.ne', Real.le_log_iff_exp_le (by positivity),
      show (386 / 100 : ℝ) = (4 : ℕ) * (965 / 1000) by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (965 / 1000) (26248 / 10000) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 4) ?_
    rw [le_div_iff₀ hb]
    push_cast
    nlinarith
  have d12 : (2689 / 100 : ℝ) ≤ Real.log ((2 + L / 100) + ((999999999998 : ℕ) : ℝ)) - Real.log (2 + L / 100) := by
    rw [← Real.log_div (by positivity) hb.ne', Real.le_log_iff_exp_le (by positivity),
      show (2689 / 100 : ℝ) = (30 : ℕ) * (2689 / 3000) by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (2689 / 3000) (24507 / 10000) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 30) ?_
    rw [le_div_iff₀ hb]
    push_cast
    nlinarith
  have c100 := core 98
  have c12 := core 999999999998
  rw [show (2 + 98 : ℕ) = 100 from rfl] at c100
  rw [show (2 + 999999999998 : ℕ) = 10 ^ 12 by norm_num] at c12
  have m100 := mul_le_mul_of_nonneg_left d100 (show (0 : ℝ) ≤ L / 100 by linarith)
  have m12 := mul_le_mul_of_nonneg_left d12 (show (0 : ℝ) ≤ L / 100 by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Section 10, after Proposition 10.16(b): evidence that outgrows use, the two bounds.** By
`Veil.Install.quadratic_evidence_summable`, audits of refused work growing as `1,000 t²` keep the certified refusing
channel (exposure `m γ + U` a round, `a = ln(1/δ) = ln 1000`) summed over all time at most
`B₁ = (m γ + U) ln 1000 · (π²/6)/1000`, and plants growing as `866 t²` keep the certified deliberate escape
(exposure `m γ`, `a = ln(6/δ) = ln 6000`) at most `B₂ = m γ ln 6000 · (π²/6)/866`. Here `6.9 × 10⁻⁵ < B₁ < 6.95 × 10⁻⁵`
and `9.9 × 10⁻⁵ < B₂ < 9.92 × 10⁻⁵`, and the bounds are attained (the last clause: rates equal to `a/(n_0 t²)` sum
exactly to the bound). So the paper's "below `6.9 × 10⁻⁵`" and "below `9.9 × 10⁻⁵`" are slightly too low: the
certified totals can be `6.94 × 10⁻⁵` and `9.91 × 10⁻⁵`. -/
theorem worked_quadratic_evidence :
    69 / 10 ^ 6 < (6 * (1 / 1000) + 109 / 10 ^ 6) * Real.log 1000 * (Real.pi ^ 2 / 6) / 1000 ∧
      (6 * (1 / 1000) + 109 / 10 ^ 6) * Real.log 1000 * (Real.pi ^ 2 / 6) / 1000 < 695 / 10 ^ 7 ∧
      99 / 10 ^ 6 < 6 * (1 / 1000) * Real.log 6000 * (Real.pi ^ 2 / 6) / 866 ∧
      6 * (1 / 1000) * Real.log 6000 * (Real.pi ^ 2 / 6) / 866 < 992 / 10 ^ 7 ∧
      ∀ x a n0 : ℝ, HasSum (fun t : ℕ => x * (a / (n0 * ((t : ℝ) + 1) ^ 2))) (x * a * (Real.pi ^ 2 / 6) / n0) := by
  obtain ⟨l1, l2⟩ := log1000_bounds
  obtain ⟨l3, l4⟩ := log6000_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 : (3141592 / 10 ^ 6 : ℝ) ^ 2 / 6 < Real.pi ^ 2 / 6 := by nlinarith
  have q2 : Real.pi ^ 2 / 6 < (3141593 / 10 ^ 6 : ℝ) ^ 2 / 6 := by nlinarith
  have k1 := mul_le_mul l1 q1.le (by norm_num) (by linarith)
  have k2 := mul_le_mul l2 q2.le (by positivity) (by norm_num)
  have k3 := mul_le_mul l3 q1.le (by norm_num) (by linarith)
  have k4 := mul_le_mul l4 q2.le (by positivity) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, fun x a n0 => ?_⟩
  · have e : (6 * (1 / 1000) + 109 / 10 ^ 6) * Real.log 1000 * (Real.pi ^ 2 / 6) / 1000 =
        (6 * (1 / 1000) + 109 / 10 ^ 6) / 1000 * (Real.log 1000 * (Real.pi ^ 2 / 6)) := by ring
    rw [e]; nlinarith
  · have e : (6 * (1 / 1000) + 109 / 10 ^ 6) * Real.log 1000 * (Real.pi ^ 2 / 6) / 1000 =
        (6 * (1 / 1000) + 109 / 10 ^ 6) / 1000 * (Real.log 1000 * (Real.pi ^ 2 / 6)) := by ring
    rw [e]; nlinarith
  · have e : 6 * (1 / 1000) * Real.log 6000 * (Real.pi ^ 2 / 6) / 866 =
        6 * (1 / 1000) / 866 * (Real.log 6000 * (Real.pi ^ 2 / 6)) := by ring
    rw [e]; nlinarith
  · have e : 6 * (1 / 1000) * Real.log 6000 * (Real.pi ^ 2 / 6) / 866 =
        6 * (1 / 1000) / 866 * (Real.log 6000 * (Real.pi ^ 2 / 6)) := by ring
    rw [e]; nlinarith
  · have hz : HasSum (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      convert h using 1
      · funext t
        simp
      · simp
    convert hz.mul_left (x * a / n0) using 1
    · funext t
      rw [div_mul_div_comm, mul_one, mul_div_assoc]
    · ring


/-! ## C4-54: a split budget beats both pure designs -/

/-- (definition) The instance of the split: six parties with unit demands, five records at `10⁻⁷` and one at
`9 × 10⁻⁵`, `u° = u`. -/
noncomputable def u6 : Fin 6 → ℝ := cls3 5 6 (1 / 10 ^ 7) (9 / 10 ^ 5) 0

/-- (definition) Its worst-case total hazard with `m = 3`, `γ = 1/1000`, escape chance `ib` and a common share `lam`. -/
noncomputable def H6 (ib lam : ℝ) (e : Fin 6 → ℝ) : ℝ :=
  riskHazard2 3 (1 / 1000) ib (cls3 5 6 lam lam lam) (cls3 5 6 lam lam lam) u6 u6 (fun _ => 1) e

attribute [irreducible] H6

/-- (definition) `X` is the least hazard of the six-party design. -/
def IsLeast6 (ib lam X : ℝ) : Prop :=
  (∀ e : Fin 6 → ℝ, Feasible e → X ≤ H6 ib lam e) ∧ ∃ e : Fin 6 → ℝ, Feasible e ∧ H6 ib lam e = X

/-- (definition) The plan serving the five good records and refusing the poor one:
`2 γ ib + 5·10⁻⁷ + γ lam + 9·10⁻⁵ lam`. -/
noncomputable def mixed6 (ib lam : ℝ) : ℝ := 2 * (1 / 1000) * ib + 5 * (1 / 10 ^ 7) + 1 / 1000 * lam + 9 / 10 ^ 5 * lam

/-- (definition) Serving all: `3 γ ib + U`. -/
noncomputable def serve6 (ib : ℝ) : ℝ := 3 * (1 / 1000) * ib + 5 * (1 / 10 ^ 7) + 9 / 10 ^ 5

/-- (helper) When the poor record is refused and the good ones served (the three conditions), `mixed6` is least. -/
theorem least6_mixed (ib lam : ℝ) (hib : ib ≤ lam) (hp : 0 ≤ 1 / 1000 * (ib - lam) + 9 / 10 ^ 5 * (1 - lam))
    (hg : 2 / 5 * (1 / 1000) * (ib - lam) + 1 / 10 ^ 7 * (1 - lam) ≤ 0) : IsLeast6 ib lam (mixed6 ib lam) := by
  have hlow : ∀ e : Fin 6 → ℝ, Feasible e → mixed6 ib lam ≤ H6 ib lam e := by
    intro e he
    unfold H6 u6 mixed6
    refine le_trans (le_of_eq ?_) (cls3_ge 5 6 (by norm_num) (by norm_num) 3 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ (2 / 5) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    push_cast
    ring
  have hbox : Feasible (cls3 (N := 6) 5 6 1 0 0) := cls3_box 5 6 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hlow, _, hbox, le_antisymm ?_ (hlow _ hbox)⟩
  unfold H6 u6 mixed6
  refine le_trans (cls3_le 5 6 (by norm_num) (by norm_num) 3 (by norm_num) (1 / 1000) ib (1 / 1000 * ib) lam lam lam
    lam lam lam _ _ _ _ _ _ 1 0 0) (le_of_eq ?_)
  have h1 : max (1 / 1000 * (ib * 1 + lam * (1 - 1)) - 1 / 1000 * ib) 0 = (0 : ℝ) := by norm_num
  have h2 : max (1 / 1000 * (ib * 0 + lam * (1 - 0)) - 1 / 1000 * ib) 0 = 1 / 1000 * (lam - ib) := by
    rw [max_eq_left (by linarith)]; ring
  rw [h1, h2]
  push_cast
  ring

/-- (helper) When every record is served (the two conditions), `serve6` is least. -/
theorem least6_serve (ib lam : ℝ) (hg : 2 / 5 * (1 / 1000) * (ib - lam) + 1 / 10 ^ 7 * (1 - lam) ≤ 0)
    (hp : 1 / 1000 * (ib - lam) + 9 / 10 ^ 5 * (1 - lam) ≤ 0) : IsLeast6 ib lam (serve6 ib) := by
  have hlow : ∀ e : Fin 6 → ℝ, Feasible e → serve6 ib ≤ H6 ib lam e := by
    intro e he
    unfold H6 u6 serve6
    refine le_trans (le_of_eq ?_) (cls3_ge 5 6 (by norm_num) (by norm_num) 3 (by norm_num) _ _ _ _ _ _ _ _ _ _ _
      _ _ _ (2 / 5) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e he.1 he.2)
    unfold bnd
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    push_cast
    ring
  have hbox : Feasible (cls3 (N := 6) 5 6 1 1 1) := cls3_box 5 6 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hlow, _, hbox, le_antisymm ?_ (hlow _ hbox)⟩
  unfold H6 u6 serve6
  refine le_trans (cls3_le 5 6 (by norm_num) (by norm_num) 3 (by norm_num) (1 / 1000) ib (1 / 1000 * ib) lam lam lam
    lam lam lam _ _ _ _ _ _ 1 1 1) (le_of_eq ?_)
  have h1 : max (1 / 1000 * (ib * 1 + lam * (1 - 1)) - 1 / 1000 * ib) 0 = (0 : ℝ) := by norm_num
  rw [h1]
  push_cast
  ring

/-- (definition) The budget frontier of the split: `x` of two units on checks gives `ῑ(x) = 0.01 + 0.03 e^{−2x}`. -/
noncomputable def ibF (x : ℝ) : ℝ := 1 / 100 + 3 / 100 * Real.exp (-(2 * x))

/-- (definition) The rest, `2 − x`, on coverage gives `λ(x) = 0.2 e^{−0.75 (2 − x)}`. -/
noncomputable def lmF (x : ℝ) : ℝ := 2 / 10 * Real.exp (-(3 / 4 * (2 - x)))

/-- **Section 10, worked example: a split budget beats both pure designs.** Six parties (`m = 3`), five records at
`10⁻⁷` and one at `9 × 10⁻⁵`, and a budget of two units buying `ῑ(x) = 0.01 + 0.03 e^{−2x}` and
`λ(x) = 0.2 e^{−0.75(2 − x)}`. The least hazard at `x = 0.45` (serve the five, refuse the one) is below both pure
designs: all on coverage (`x = 0`, least also serving the five) and all on checks (`x = 2`, least serving all, the
better pure design), by a fraction in `[7.435%, 7.445%)`, the printed `7.44%`. Not certified: that `x = 0.45` is the
best split. It is the best of the script's grid of step `0.05`; on the continuum the least is near `x ≈ 0.433`,
`7.45%` below (`examples/installation.py`, a float search). -/
theorem worked_split_budget :
    IsLeast6 (ibF (45 / 100)) (lmF (45 / 100)) (mixed6 (ibF (45 / 100)) (lmF (45 / 100))) ∧
      IsLeast6 (ibF 0) (lmF 0) (mixed6 (ibF 0) (lmF 0)) ∧
      IsLeast6 (ibF 2) (lmF 2) (serve6 (ibF 2)) ∧
      serve6 (ibF 2) < mixed6 (ibF 0) (lmF 0) ∧
      7435 / 100000 ≤ (serve6 (ibF 2) - mixed6 (ibF (45 / 100)) (lmF (45 / 100))) / serve6 (ibF 2) ∧
      (serve6 (ibF 2) - mixed6 (ibF (45 / 100)) (lmF (45 / 100))) / serve6 (ibF 2) < 7445 / 100000 := by
  have x1 : Real.exp (-(2 * 0) : ℝ) = 1 := by norm_num
  have x2 : Real.exp (-(3 / 4 * (2 - 2)) : ℝ) = 1 := by norm_num
  have b1u : Real.exp (-(2 * (45 / 100)) : ℝ) ≤ 40656967 / 10 ^ 8 := by
    rw [show (-(2 * (45 / 100)) : ℝ) = -(9 / 10) by norm_num]
    exact exp_le_of_taylor _ (9 / 10) _ 16 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have b1l : 40656965 / 10 ^ 8 ≤ Real.exp (-(2 * (45 / 100)) : ℝ) := by
    rw [show (-(2 * (45 / 100)) : ℝ) = -(9 / 10) by norm_num]
    exact le_exp_of_taylor _ (9 / 10) _ 16 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have b2u : Real.exp (-(3 / 4 * (2 - 45 / 100)) : ℝ) ≤ 31270346 / 10 ^ 8 := by
    rw [show (-(3 / 4 * (2 - 45 / 100)) : ℝ) = (2 : ℕ) * (-(93 / 160)) by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (93 / 160) (55919894 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 2) ?_
    norm_num
  have b2l : 31270344 / 10 ^ 8 ≤ Real.exp (-(3 / 4 * (2 - 45 / 100)) : ℝ) := by
    rw [show (-(3 / 4 * (2 - 45 / 100)) : ℝ) = (2 : ℕ) * (-(93 / 160)) by norm_num, Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (93 / 160) (55919893 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 2)
    norm_num
  have b3u : Real.exp (-(3 / 4 * (2 - 0)) : ℝ) ≤ 22313017 / 10 ^ 8 := by
    rw [show (-(3 / 4 * (2 - 0)) : ℝ) = (2 : ℕ) * (-(3 / 4)) by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (3 / 4) (47236656 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 2) ?_
    norm_num
  have b3l : 22313015 / 10 ^ 8 ≤ Real.exp (-(3 / 4 * (2 - 0)) : ℝ) := by
    rw [show (-(3 / 4 * (2 - 0)) : ℝ) = (2 : ℕ) * (-(3 / 4)) by norm_num, Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (3 / 4) (47236655 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 2)
    norm_num
  have b4u : Real.exp (-(2 * 2) : ℝ) ≤ 1831565 / 10 ^ 8 := by
    rw [show (-(2 * 2) : ℝ) = (5 : ℕ) * (-(4 / 5)) by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_of_taylor _ (4 / 5) (44932897 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 5) ?_
    norm_num
  have b4l : 1831563 / 10 ^ 8 ≤ Real.exp (-(2 * 2) : ℝ) := by
    rw [show (-(2 * 2) : ℝ) = (5 : ℕ) * (-(4 / 5)) by norm_num, Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (le_exp_of_taylor _ (4 / 5) (44932896 / 10 ^ 8) 16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) 5)
    norm_num
  refine ⟨least6_mixed _ _ ?_ ?_ ?_, least6_mixed _ _ ?_ ?_ ?_, least6_serve _ _ ?_ ?_, ?_, ?_, ?_⟩
  all_goals unfold ibF lmF
  all_goals try unfold mixed6 serve6
  all_goals try rw [x1]
  all_goals try rw [x2]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

-- The axiom audit of every certified number (expected: `propext`, `Classical.choice`, `Quot.sound` only).

end InstallNumbers

/-! ## L. The numbers of the three lines of defense -/

/-! ### Helpers: logarithms, exponentials, harmonic numbers -/

/-- (helper) `(1 − q)^t = exp(t·log(1 − q))` for `q < 1`. -/
theorem num_pow_eq_exp (q : ℝ) (t : ℕ) (hq : q < 1) :
    (1 - q) ^ t = Real.exp (t * Real.log (1 - q)) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- (helper) The series lower bound `log(1 − x) ≥ −Σ_{i<n} x^{i+1}/(i+1) − x^{n+1}/(1 − x)` for `0 ≤ x < 1`. -/
theorem log_one_sub_lo (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ Real.log (1 - x) := by
  have habs : |x| = x := abs_of_nonneg h0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; exact h1) n
  rw [habs] at h
  linarith [(abs_le.mp h).1]

/-- (helper) The series upper bound `log(1 − x) ≤ −Σ_{i<n} x^{i+1}/(i+1) + x^{n+1}/(1 − x)` for `0 ≤ x < 1`. -/
theorem log_one_sub_hi (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    Real.log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have habs : |x| = x := abs_of_nonneg h0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; exact h1) n
  rw [habs] at h
  linarith [(abs_le.mp h).2]

/-- (helper) `log(1 − 1/2) = −log 2`, to nine digits. -/
theorem log_half_bounds :
    -(0.6931471808 : ℝ) ≤ Real.log (1 - 1 / 2) ∧ Real.log (1 - 1 / 2) ≤ -0.6931471803 := by
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- (helper) `2.302585 ≤ log 10 ≤ 2.3025851`, from `log 10 = 3·log 2 − log(1 − 1/5)`. -/
theorem log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.3025851 := by
  have h10 : Real.log 10 = 3 * Real.log 2 - Real.log (1 - 1 / 5) := by
    rw [show (10 : ℝ) = 2 ^ 3 / (1 - 1 / 5) by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have hlo := log_one_sub_lo (1 / 5) (by norm_num) (by norm_num) 12
  have hhi := log_one_sub_hi (1 / 5) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hlo hhi
  rw [h10]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- (helper) A chance at or above a level: if `log(1 − q) ≤ A`, `B ≤ log(1 − p)` and `t·A ≤ B`, then the chance
`1 − exp(t·log(1 − q)) = 1 − (1 − q)^t` of a harm within `t` rounds at a constant floor `q` is at least `p`. -/
theorem chance_ge (q p A B : ℝ) (t : ℕ) (hp : p < 1) (hA : Real.log (1 - q) ≤ A)
    (hB : B ≤ Real.log (1 - p)) (h : (t : ℝ) * A ≤ B) : p ≤ 1 - Real.exp (t * Real.log (1 - q)) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : Real.exp (t * Real.log (1 - q)) ≤ Real.exp (Real.log (1 - p)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hA ht])
  rw [Real.exp_log (by linarith)] at h1
  linarith

/-- (helper) A chance below a level: if `A ≤ log(1 − q)`, `log(1 − p) ≤ B` and `B < t·A`, then
`1 − exp(t·log(1 − q)) < p`. -/
theorem chance_lt (q p A B : ℝ) (t : ℕ) (hp : p < 1) (hA : A ≤ Real.log (1 - q))
    (hB : Real.log (1 - p) ≤ B) (h : B < (t : ℝ) * A) : 1 - Real.exp (t * Real.log (1 - q)) < p := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : Real.exp (Real.log (1 - p)) < Real.exp (t * Real.log (1 - q)) :=
    Real.exp_lt_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hA ht])
  rw [Real.exp_log (by linarith)] at h1
  linarith

/-- (helper) Two-sided Taylor bounds on `exp x` for `|x| ≤ 1` (`Real.exp_bound`). -/
theorem exp_near (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ range n, x ^ m / m.factorial - |x| ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧
      Real.exp x ≤ ∑ m ∈ range n, x ^ m / m.factorial + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound hx hn
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- (helper) A sum `Σ_{t<T} c/(t + 1)` is `c` times the harmonic number `H_T`. -/
theorem sum_div_succ_eq (c : ℝ) (T : ℕ) :
    ∑ t ∈ range T, c / ((t : ℝ) + 1) = c * (harmonic T : ℝ) := by
  rw [harmonic, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  ring

/-- (helper) `H_127` and `H_128` to eight decimals. -/
theorem harmonic_127_128 :
    (542533459 / 100000000 : ℝ) ≤ (harmonic 127 : ℝ) ∧ (harmonic 128 : ℝ) ≤ 54331471 / 10000000 := by
  have h1 : (542533459 / 100000000 : ℚ) ≤ harmonic 127 := by norm_num [harmonic, Finset.sum_range_succ]
  have h2 : harmonic 128 ≤ (54331471 / 10000000 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  have r1 := (Rat.cast_le (K := ℝ)).mpr h1
  have r2 := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at r1 r2
  exact ⟨r1, r2⟩

/-- (helper) For `N ≥ 128`, `H_N` lies between `log N + H_127 − 7·log 2` and `log N + H_128 − 7·log 2`: the lower
sequence `H_n − log(n + 1)` increases and the upper sequence `H_n − log n` decreases
(`Real.strictMono_eulerMascheroniSeq`, `Real.strictAnti_eulerMascheroniSeq'`), and `log 128 = 7·log 2`. -/
theorem harmonic_between (N : ℕ) (hN : 128 ≤ N) :
    Real.log N + ((harmonic 127 : ℝ) - 7 * Real.log 2) ≤ harmonic N ∧
      (harmonic N : ℝ) ≤ Real.log N + ((harmonic 128 : ℝ) - 7 * Real.log 2) := by
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  constructor
  · have h := Real.strictMono_eulerMascheroniSeq.monotone (show 127 ≤ N by omega)
    simp only [Real.eulerMascheroniSeq, Nat.cast_ofNat] at h
    rw [show (127 : ℝ) + 1 = 128 by norm_num, h128] at h
    have hl : Real.log N ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNpos (by linarith)
    linarith
  · have h := Real.strictAnti_eulerMascheroniSeq'.antitone hN
    simp only [Real.eulerMascheroniSeq', show N ≠ 0 by omega, show (128 : ℕ) ≠ 0 by omega,
      ite_false, Nat.cast_ofNat] at h
    rw [h128] at h
    linarith

/-- (helper) Rational bounds on `H_T` for `T = 10³, 10⁴, 10⁵` and a lower bound for `T = 10¹⁶`. -/
theorem harmonic_values :
    ((7.481 : ℝ) ≤ harmonic 1000 ∧ (harmonic 1000 : ℝ) ≤ 7.4889) ∧
      ((9.7836 : ℝ) ≤ harmonic 10000 ∧ (harmonic 10000 : ℝ) ≤ 9.7915) ∧
      ((12.0862 : ℝ) ≤ harmonic 100000 ∧ (harmonic 100000 : ℝ) ≤ 12.0941) ∧
      (37.41 : ℝ) ≤ harmonic 10000000000000000 := by
  obtain ⟨h127, h128⟩ := harmonic_127_128
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have e3 : Real.log ((1000 : ℕ) : ℝ) = 3 * Real.log 10 := by
    rw [show ((1000 : ℕ) : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  have e4 : Real.log ((10000 : ℕ) : ℝ) = 4 * Real.log 10 := by
    rw [show ((10000 : ℕ) : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]; norm_num
  have e5 : Real.log ((100000 : ℕ) : ℝ) = 5 * Real.log 10 := by
    rw [show ((100000 : ℕ) : ℝ) = 10 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e16 : Real.log ((10000000000000000 : ℕ) : ℝ) = 16 * Real.log 10 := by
    rw [show ((10000000000000000 : ℕ) : ℝ) = 10 ^ 16 by norm_num, Real.log_pow]; norm_num
  obtain ⟨a3, b3⟩ := harmonic_between 1000 (by norm_num)
  obtain ⟨a4, b4⟩ := harmonic_between 10000 (by norm_num)
  obtain ⟨a5, b5⟩ := harmonic_between 100000 (by norm_num)
  obtain ⟨a16, -⟩ := harmonic_between 10000000000000000 (by norm_num)
  rw [e3] at a3 b3
  rw [e4] at a4 b4
  rw [e5] at a5 b5
  rw [e16] at a16
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- (helper) `e^{−x}(1 + x)`, the chance that a Poisson count of mean `x` is below two, falls as `x` grows. -/
theorem poisson_below_two_anti (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-y) * (1 + y) ≤ Real.exp (-x) * (1 + x) := by
  have hsplit : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; ring_nf
  have hd : 0 ≤ y - x := by linarith
  have h1 : (y - x) + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp _
  have h2 : Real.exp (-(y - x)) * Real.exp (y - x) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos1 : 0 < Real.exp (-(y - x)) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-x) := Real.exp_pos _
  -- e^{−d}(1 + d) ≤ 1 and 1 + y ≤ (1 + x)(1 + d)
  have h3 : Real.exp (-(y - x)) * (1 + (y - x)) ≤ 1 := by nlinarith
  have h4 : Real.exp (-(y - x)) * (1 + y) ≤ 1 + x := by
    have : 1 + y ≤ (1 + x) * (1 + (y - x)) := by nlinarith
    nlinarith
  rw [hsplit]
  nlinarith

/-- (helper) For `0 ≤ a_t ≤ 1/2`, `exp(−Σ(a_t + 2a_t²)) ≤ Π(1 − a_t) ≤ exp(−Σ a_t)`. -/
theorem prod_one_sub_bounds (T : ℕ) (a : ℕ → ℝ) (h0 : ∀ t, 0 ≤ a t) (h1 : ∀ t, a t ≤ 1 / 2) :
    Real.exp (-(∑ t ∈ range T, (a t + 2 * a t ^ 2))) ≤ ∏ t ∈ range T, (1 - a t) ∧
      ∏ t ∈ range T, (1 - a t) ≤ Real.exp (-(∑ t ∈ range T, a t)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    obtain ⟨ihl, ihu⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have ha0 := h0 T
    have ha1 := h1 T
    have hu : 1 - a T ≤ Real.exp (-(a T)) := by linarith [Real.add_one_le_exp (-(a T))]
    have hl : Real.exp (-(a T + 2 * a T ^ 2)) ≤ 1 - a T := by
      have hlog := log_one_sub_lo (a T) ha0 (by linarith) 1
      norm_num at hlog
      have hq : a T ^ 2 / (1 - a T) ≤ 2 * a T ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have : -(a T + 2 * a T ^ 2) ≤ Real.log (1 - a T) := by linarith
      calc Real.exp (-(a T + 2 * a T ^ 2)) ≤ Real.exp (Real.log (1 - a T)) := Real.exp_le_exp.mpr this
        _ = 1 - a T := Real.exp_log (by linarith)
    have hP : 0 ≤ ∏ t ∈ range T, (1 - a t) :=
      Finset.prod_nonneg fun t _ => by linarith [h1 t]
    have s1 : ∀ u v : ℝ, Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) := fun u v => by
      rw [← Real.exp_add]; congr 1; ring
    rw [s1 (∑ t ∈ range T, (a t + 2 * a t ^ 2)) (a T + 2 * a T ^ 2), s1 (∑ t ∈ range T, a t) (a T)]
    constructor
    · exact mul_le_mul ihl hl (Real.exp_pos _).le hP
    · exact mul_le_mul ihu hu (by linarith) (Real.exp_pos _).le

/-! ### C4-61: the dose channel's worked bound (after Proposition 10.18) -/

/-- **Section 10, the dose channel worked (after Proposition 10.18).** In the round of `Veil.Worked.worked_round_cap`
the cap is `θ* = 1125000/3873413`, `0.2904` to four places; in the removal of `Veil.Panels.worked_removal` (twelve judges
finding against at ten, `π_J = 423/500`, `s_J = 10⁻⁴`, every refusal referred) the catch `κ = (1 − ῑ)·g` is `0.698` to
three places. At the cap the race gives `η = γ·ῑ·θ*` and `η/(η + κ) = 1.394 × 10⁻⁵` (one unit at the cap, no entries);
five units and no entries give `5·η/(η + κ) = 6.97 × 10⁻⁵`; entries summing to `5` give `10·η/(η + κ) = 1.39 × 10⁻⁴`.
Exact rationals (Proposition 10.18: the bound `ρ̄·E[N₀ + Σ B_t]`). -/
theorem worked_dose_bound :
    let ι : ℝ := 836971 / 25000000
    let θ : ℝ := 1125000 / 3873413
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let κ : ℝ := (1 - ι) * g
    let η : ℝ := 1 / 1000 * ι * θ
    (0.29035 ≤ θ ∧ θ < 0.29045) ∧ (0.6975 ≤ κ ∧ κ < 0.6985) ∧
      (1.3935e-5 ≤ η / (η + κ) ∧ η / (η + κ) < 1.3945e-5) ∧
      (6.965e-5 ≤ 5 * (η / (η + κ)) ∧ 5 * (η / (η + κ)) < 6.975e-5) ∧
      (1.385e-4 ≤ (5 + 5) * (η / (η + κ)) ∧ (5 + 5) * (η / (η + κ)) < 1.395e-4) := by
  intro ι θ g κ η
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    show (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) = _
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hκ : κ = (1 - 836971 / 25000000) *
      (352497917568077544568419774128524869 / 488281250000000000000000000000000000) := by
    show (1 - ι) * g = _
    rw [hg]
  have hη : η = 1 / 1000 * (836971 / 25000000) * (1125000 / 3873413) := rfl
  have hθ : θ = 1125000 / 3873413 := rfl
  rw [hκ, hη, hθ]
  norm_num

/-! ### C4-62: a unit that persists (after Proposition 10.19) -/

/-- **Section 10, a unit that persists, worked (after Proposition 10.19).** With `γ = 1/1000`, `s = 1/100`, `D = 1`
and a leak `λ ≥ s`, the floor `½·γ·min(s, λ)·D` is `5 × 10⁻⁶` a round (`10⁻⁵` in the additive form). At that floor
the chance `1 − (1 − q)^t` of a harm within `t` rounds first reaches `1%` at `t = 2,011` and `50%` at `t = 138,630`
(below the level one round earlier, at or above it at the printed round). The additive form's `69,315` is
`Veil.Regime.worked_fixed_cut`. -/
theorem worked_persist_floor :
    (∀ lam : ℝ, 1 / 100 ≤ lam → 1 / 2 * (1 / 1000 * min (1 / 100) lam * 1) = (5 / 10 ^ 6 : ℝ) ∧
        1 / 1000 * min (1 / 100) lam * 1 = (1 / 10 ^ 5 : ℝ)) ∧
      ((1 / 100 : ℝ) ≤ 1 - (1 - 5 / 10 ^ 6) ^ 2011 ∧ 1 - (1 - 5 / 10 ^ 6 : ℝ) ^ 2010 < 1 / 100) ∧
      ((1 / 2 : ℝ) ≤ 1 - (1 - 5 / 10 ^ 6) ^ 138630 ∧ 1 - (1 - 5 / 10 ^ 6 : ℝ) ^ 138629 < 1 / 2) := by
  refine ⟨fun lam hlam => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [min_eq_left hlam]; norm_num
  · rw [num_pow_eq_exp _ 2011 (by norm_num)]
    exact chance_ge _ _ _ _ 2011 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      (log_one_sub_lo _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 2010 (by norm_num)]
    exact chance_lt _ _ _ _ 2010 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      (log_one_sub_hi _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 138630 (by norm_num)]
    exact chance_ge _ _ _ _ 138630 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      log_half_bounds.1 (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 138629 (by norm_num)]
    exact chance_lt _ _ _ _ 138629 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      log_half_bounds.2 (by norm_num [Finset.sum_range_succ])

/-- **Section 10, leaks after removal and the archive, worked (after Proposition 10.19(b), (d)).** With
`γ = 1/1000` and `D = 1`, a leak after removal of `0.99^t` keeps the outside lifetime chance `γ·D·Σ_t λ'_t` within
`0.1`, and one of `0.1·0.99^t` within `0.01`, although `0.1 > ῑ = 836971/25000000`, `0.0335` to four places; one of
`0.999^t` gives `γ·D·Σ_t 0.999^t = 1`, so `min(1, ·)` is `1`: no bound. An archive releasing with chance `10⁻⁴` a
round at potency `γ` has the floor `10⁻⁷`; at that floor the chance of a harm first reaches `1%` at `100,504` rounds
(its `50%` at `6,931,472` is `Veil.Regime.worked_fixed_cut`); if the potency falls by `1%` a round, the archive's
lifetime chance `Σ_t 10⁻⁴·γ·0.99^t` is `10⁻⁵`. -/
theorem worked_leaks_archive :
    ∑' t : ℕ, (1 / 1000 : ℝ) * 1 * (99 / 100) ^ t = 1 / 10 ∧
      ∑' t : ℕ, (1 / 1000 : ℝ) * 1 * (1 / 10 * (99 / 100) ^ t) = 1 / 100 ∧
      ((836971 / 25000000 : ℝ) < 1 / 10 ∧ 0.03345 ≤ (836971 / 25000000 : ℝ) ∧
        (836971 / 25000000 : ℝ) < 0.03355) ∧
      min 1 (∑' t : ℕ, (1 / 1000 : ℝ) * 1 * (999 / 1000) ^ t) = 1 ∧
      (1 / 10 ^ 4 : ℝ) * (1 / 1000) * 1 = 1 / 10 ^ 7 ∧
      ((1 / 100 : ℝ) ≤ 1 - (1 - 1 / 10 ^ 7) ^ 100504 ∧ 1 - (1 - 1 / 10 ^ 7 : ℝ) ^ 100503 < 1 / 100) ∧
      ∑' t : ℕ, (1 / 10 ^ 4 : ℝ) * (1 / 1000 * (99 / 100) ^ t) = 1 / 10 ^ 5 := by
  have g99 : ∑' t : ℕ, (99 / 100 : ℝ) ^ t = 100 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have g999 : ∑' t : ℕ, (999 / 1000 : ℝ) ^ t = 1000 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, by norm_num, ⟨?_, ?_⟩, ?_⟩
  · rw [tsum_mul_left, g99]; norm_num
  · rw [tsum_mul_left, tsum_mul_left, g99]; norm_num
  · rw [tsum_mul_left, g999]; norm_num
  · rw [num_pow_eq_exp _ 100504 (by norm_num)]
    exact chance_ge _ _ _ _ 100504 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      (log_one_sub_lo _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 100503 (by norm_num)]
    exact chance_lt _ _ _ _ 100503 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      (log_one_sub_hi _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [tsum_mul_left, tsum_mul_left, g99]; norm_num

/-! ### C4-63 and C4-64: the first attempt (after Proposition 10.20) -/

/-- **Section 10, the first attempt worked (after Proposition 10.20).** In the round of `Veil.Worked.worked_round_cap`
with ten newcomers at `u₀ = 10⁻⁵`, the room level is `ℓ = a/(c·6 + U + 10·(c + u₀)) = 31250/258563`, `0.1209` to four
places. With `β = 1/100`, the first-attempt floor `β·γ·s·ℓ` is `1/82740160`, `1.21 × 10⁻⁸` a round, and the chance of
a harm within `t` rounds, `1 − (1 − q)^t`, first reaches `1%` at `831,567` rounds, `10%` at `8,717,546` and `50%` at
`57,351,109` (below the level one round earlier). -/
theorem worked_first_attempt (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    a / (c * 6 + U + 10 * (c + 1 / 10 ^ 5)) = 31250 / 258563 ∧
      (0.12085 : ℝ) ≤ 31250 / 258563 ∧ (31250 / 258563 : ℝ) < 0.12095 ∧
      (1 / 100 : ℝ) * (1 / 1000) * (1 / 100) * (31250 / 258563) = 1 / 82740160 ∧
      (1.205e-8 : ℝ) ≤ 1 / 82740160 ∧ (1 / 82740160 : ℝ) < 1.215e-8 ∧
      ((1 / 100 : ℝ) ≤ 1 - (1 - 1 / 82740160) ^ 831567 ∧ 1 - (1 - 1 / 82740160 : ℝ) ^ 831566 < 1 / 100) ∧
      ((1 / 10 : ℝ) ≤ 1 - (1 - 1 / 82740160) ^ 8717546 ∧ 1 - (1 - 1 / 82740160 : ℝ) ^ 8717545 < 1 / 10) ∧
      ((1 / 2 : ℝ) ≤ 1 - (1 - 1 / 82740160) ^ 57351109 ∧ 1 - (1 - 1 / 82740160 : ℝ) ^ 57351108 < 1 / 2) := by
  subst hc hU ha
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [num_pow_eq_exp _ 831567 (by norm_num)]
    exact chance_ge _ _ _ _ 831567 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      (log_one_sub_lo _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 831566 (by norm_num)]
    exact chance_lt _ _ _ _ 831566 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      (log_one_sub_hi _ (by norm_num) (by norm_num) 6) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 8717546 (by norm_num)]
    exact chance_ge _ _ _ _ 8717546 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      (log_one_sub_lo _ (by norm_num) (by norm_num) 12) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 8717545 (by norm_num)]
    exact chance_lt _ _ _ _ 8717545 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      (log_one_sub_hi _ (by norm_num) (by norm_num) 12) (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 57351109 (by norm_num)]
    exact chance_ge _ _ _ _ 57351109 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 2)
      log_half_bounds.1 (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 57351108 (by norm_num)]
    exact chance_lt _ _ _ _ 57351108 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 2)
      log_half_bounds.2 (by norm_num [Finset.sum_range_succ])

/-- **Section 10, summable entries at the room level (after Proposition 10.20).** With `β_t = 0.01·0.99^t` the
expected number of entries over all time is `Σ_t β_t = 1`, and with `β_t = 0.01·0.999^t` it is `10`. At the room level
`ℓ = 31250/258563` the per-unit bound is `ρ_ℓ = η_ℓ/(η_ℓ + κ)` with `η_ℓ = γ·ῑ·ℓ` and `κ` as in `worked_dose_bound`;
with five units at the start, Proposition 10.18's bound `ρ_ℓ·(5 + Σ_t β_t)` is `3.48 × 10⁻⁵` and `8.70 × 10⁻⁵`. -/
theorem worked_room_level_bound :
    let ι : ℝ := 836971 / 25000000
    let ℓ : ℝ := 31250 / 258563
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let κ : ℝ := (1 - ι) * g
    let η : ℝ := 1 / 1000 * ι * ℓ
    ∑' t : ℕ, (1 / 100 : ℝ) * (99 / 100) ^ t = 1 ∧ ∑' t : ℕ, (1 / 100 : ℝ) * (999 / 1000) ^ t = 10 ∧
      (3.475e-5 ≤ η / (η + κ) * (5 + 1) ∧ η / (η + κ) * (5 + 1) < 3.485e-5) ∧
      (8.695e-5 ≤ η / (η + κ) * (5 + 10) ∧ η / (η + κ) * (5 + 10) < 8.705e-5) := by
  intro ι ℓ g κ η
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    show (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) = _
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hκ : κ = (1 - 836971 / 25000000) *
      (352497917568077544568419774128524869 / 488281250000000000000000000000000000) := by
    show (1 - ι) * g = _
    rw [hg]
  have hη : η = 1 / 1000 * (836971 / 25000000) * (31250 / 258563) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · rw [hκ, hη]; norm_num

/-- **Section 10, a mean is not a floor (after Proposition 10.20; `examples/entry_floor_mixture.py`).** One state,
drawn once, is active with chance `1/10`; when it is active one harmful unit enters in every round, attempts once and
harms with chance `1/10`, independently, and none enters otherwise. The mean number of entries a round is
`b_t = 1/10·1 + 9/10·0 = 1/10`; the chance of a harm within `n` rounds is `1/10·(1 − (9/10)^n) + 9/10·0`, and it tends
to `1/10`: the chance of a harm ever is `1/10`. -/
theorem worked_mixture :
    (1 / 10 : ℝ) * 1 + 9 / 10 * 0 = 1 / 10 ∧
      Tendsto (fun n : ℕ => (1 / 10 : ℝ) * (1 - (9 / 10) ^ n) + 9 / 10 * 0) atTop (𝓝 (1 / 10)) := by
  refine ⟨by norm_num, ?_⟩
  have h : Tendsto (fun n : ℕ => (9 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (1 / 10 : ℝ)
  simpa using h2

/-! ### C4-66, C4-67, C4-68, C4-69: the threshold channel (after Proposition 10.21) -/

/-- **Section 10, a patient coalition, worked (after Proposition 10.21(a)).** From `N₀ = m = 6` with `m* = 7` a single
entry captures, so for Poisson entries of total mean `B` the chance of a capture ever is `1 − e^{−B}`: at `B = 10⁻⁴`
it lies in `[9.99 × 10⁻⁵, 10⁻⁴]` (printed `10⁻⁴`), and at `B = 1` it is `0.632` to three places. From `N₀ = 0` with
`B = 1` the chance for independent (Poisson) entries is `P(Poisson(1) ≥ 7) = 1 − e^{−1}·Σ_{j<7} 1/j!`, `8.3 × 10⁻⁵`,
and the Markov bound for any dependence is `min(1, B/7) = 1/7`, `0.143`. -/
theorem worked_patient_capture :
    ((9.99e-5 : ℝ) ≤ 1 - Real.exp (-(1 / 10 ^ 4)) ∧ 1 - Real.exp (-(1 / 10 ^ 4)) ≤ (1 / 10 ^ 4 : ℝ)) ∧
      ((0.6315 : ℝ) ≤ 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.6325) ∧
      ((8.25e-5 : ℝ) ≤ 1 - Real.exp (-1) * ∑ j ∈ range 7, (1 : ℝ) ^ j / j.factorial ∧
        1 - Real.exp (-1) * ∑ j ∈ range 7, (1 : ℝ) ^ j / j.factorial < 8.35e-5) ∧
      ((0.1425 : ℝ) ≤ min 1 (1 / 7) ∧ min 1 (1 / 7 : ℝ) < 0.1435) := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩⟩
  · obtain ⟨-, h⟩ := exp_near (-(1 / 10 ^ 4)) (by norm_num [abs_le]) 3 (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  · linarith [Real.add_one_le_exp (-(1 / 10 ^ 4 : ℝ))]
  · rw [hinv, le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ hpos (by norm_num)]
    norm_num; linarith
  · rw [hinv, sub_lt_comm, lt_inv_comm₀ (by norm_num) hpos]
    norm_num; linarith
  · rw [hinv]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    have hd : (Real.exp 1)⁻¹ * (1957 / 720) ≤ 1 - 33 / 400000 := by
      rw [inv_mul_eq_div, div_le_iff₀ hpos]; linarith
    linarith
  · rw [hinv]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    have hd : 1 - 167 / 2000000 < (Real.exp 1)⁻¹ * (1957 / 720) := by
      rw [inv_mul_eq_div, lt_div_iff₀ hpos]; linarith
    linarith

/-- **Section 10, terms that end, worked: the mean time at `m* = 2` (after Proposition 10.21(b)).** Terms end with
chance `τ = 1/100` a round and entries are Poisson with mean `b = 1/100`; write `E = e^{−b}`. Below the threshold the
count is `0` or `1`. From `0` the count stays at `0` if nothing enters (`E`) and goes to `1` if one enters (`b·E`);
from `1` the unit keeps its seat (`1 − τ`) and nothing enters (`E`), or loses it (`τ`) and then nothing (`E`) or one
(`b·E`) enters; every other move captures. The mean numbers of rounds `T₀`, `T₁` to a capture solve the two equations
below, and `T₀` is `301` to the nearest round. -/
theorem worked_mean_time_ten_percent (T0 T1 : ℝ)
    (h0 : T0 = 1 + Real.exp (-(1 / 100)) * T0 + 1 / 100 * Real.exp (-(1 / 100)) * T1)
    (h1 : T1 = 1 + 1 / 100 * Real.exp (-(1 / 100)) * T0 +
      ((1 - 1 / 100) * Real.exp (-(1 / 100)) + 1 / 100 * (1 / 100) * Real.exp (-(1 / 100))) * T1) :
    (300.5 : ℝ) ≤ T0 ∧ T0 < 301.5 := by
  set E := Real.exp (-(1 / 100)) with hE
  obtain ⟨hlo, hhi⟩ := exp_near (-(1 / 100)) (by norm_num [abs_le]) 6 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi
  rw [← hE] at hlo hhi
  have key : T0 * ((1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2) =
      (1 - (99 / 100 + 1 / 10000) * E) + 1 / 100 * E := by
    linear_combination (1 - (99 / 100 + 1 / 10000) * E) * h0 + (1 / 100 * E) * h1
  have hden : 0 < (1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2 := by nlinarith
  constructor
  · by_contra hc
    push Not at hc
    have : T0 * ((1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2) <
        300.5 * ((1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2) :=
      mul_lt_mul_of_pos_right hc hden
    nlinarith
  · by_contra hc
    push Not at hc
    have : 301.5 * ((1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2) ≤
        T0 * ((1 - E) * (1 - (99 / 100 + 1 / 10000) * E) - 1 / 10000 * E ^ 2) :=
      mul_le_mul_of_nonneg_right hc hden.le
    nlinarith

/-- **Section 10, terms that end, worked: the mean time at `m* = 2` and `b = 1/1000` (after Proposition 10.21(b)).**
As in `worked_mean_time_ten_percent` with entries of mean `b = 1/1000` and `E = e^{−b}`: `T₀` lies in
`[12045, 12055)`, which is the printed `12,050` to four figures (it is `12,050.7`, `12,051` to the nearest round). -/
theorem worked_mean_time_one_permille (T0 T1 : ℝ)
    (h0 : T0 = 1 + Real.exp (-(1 / 1000)) * T0 + 1 / 1000 * Real.exp (-(1 / 1000)) * T1)
    (h1 : T1 = 1 + 1 / 100 * Real.exp (-(1 / 1000)) * T0 +
      ((1 - 1 / 100) * Real.exp (-(1 / 1000)) + 1 / 100 * (1 / 1000) * Real.exp (-(1 / 1000))) * T1) :
    (12045 : ℝ) ≤ T0 ∧ T0 < 12055 := by
  set E := Real.exp (-(1 / 1000)) with hE
  obtain ⟨hlo, hhi⟩ := exp_near (-(1 / 1000)) (by norm_num [abs_le]) 6 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi
  rw [← hE] at hlo hhi
  have key : T0 * ((1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2) =
      (1 - (99 / 100 + 1 / 100000) * E) + 1 / 1000 * E := by
    linear_combination (1 - (99 / 100 + 1 / 100000) * E) * h0 + (1 / 1000 * E) * h1
  have hden : 0 < (1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2 := by nlinarith
  constructor
  · by_contra hc
    push Not at hc
    have : T0 * ((1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2) <
        12045 * ((1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2) :=
      mul_lt_mul_of_pos_right hc hden
    nlinarith
  · by_contra hc
    push Not at hc
    have : 12055 * ((1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2) ≤
        T0 * ((1 - E) * (1 - (99 / 100 + 1 / 100000) * E) - 1 / 100000 * E ^ 2) :=
      mul_le_mul_of_nonneg_right hc hden.le
    nlinarith

/-- **Section 10, entries that fall as `0.01/(t + 1)`, worked (after Proposition 10.21(b)).** At `m* = 1` the first
entry captures, so with independent Poisson entries of mean `b_t = 0.01/(t + 1)` the chance of a capture within `T`
rounds is `1 − exp(−Σ_{t<T} b_t)`: `0.072`, `0.093` and `0.114` at `T = 10³, 10⁴, 10⁵` to three places. A patient
coalition at `m* = 2` (no terms end) captures within `T` rounds exactly when the Poisson total of mean
`x = Σ_{t<T} b_t` reaches two, with chance `1 − e^{−x}(1 + x)`: `6.7 × 10⁻³` at `T = 10⁵`. The sums are
`0.01·H_T`, with the harmonic number `H_T` bounded through `Real.eulerMascheroniSeq`. -/
theorem worked_falling_entries :
    ((0.0715 : ℝ) ≤ 1 - Real.exp (-(∑ t ∈ range 1000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) ∧
        1 - Real.exp (-(∑ t ∈ range 1000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) < 0.0725) ∧
      ((0.0925 : ℝ) ≤ 1 - Real.exp (-(∑ t ∈ range 10000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) ∧
        1 - Real.exp (-(∑ t ∈ range 10000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) < 0.0935) ∧
      ((0.1135 : ℝ) ≤ 1 - Real.exp (-(∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) ∧
        1 - Real.exp (-(∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) < 0.1145) ∧
      ((6.65e-3 : ℝ) ≤ 1 - Real.exp (-(∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) *
          (1 + ∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1)) ∧
        1 - Real.exp (-(∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1))) *
          (1 + ∑ t ∈ range 100000, (1 / 100 : ℝ) / ((t : ℝ) + 1)) < 6.75e-3) := by
  simp only [sum_div_succ_eq]
  obtain ⟨⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, -⟩ := harmonic_values
  generalize (harmonic 1000 : ℝ) = H3 at a3 b3 ⊢
  generalize (harmonic 10000 : ℝ) = H4 at a4 b4 ⊢
  generalize (harmonic 100000 : ℝ) = H5 at a5 b5 ⊢
  -- exp is monotone: bracket exp(−x) by its values at the rational ends of x's interval
  have mono : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi →
      Real.exp (-hi) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ Real.exp (-lo) := fun x lo hi h1 h2 =>
    ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have ev : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      ∑ m ∈ range 8, (-y) ^ m / m.factorial - y ^ 8 * (9 / (40320 * 8)) ≤ Real.exp (-y) ∧
        Real.exp (-y) ≤ ∑ m ∈ range 8, (-y) ^ m / m.factorial + y ^ 8 * (9 / (40320 * 8)) := by
    intro y hy0 hy1
    have h := exp_near (-y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1) 8 (by norm_num)
    rw [abs_neg, abs_of_nonneg hy0] at h
    norm_num [Nat.factorial] at h ⊢
    exact h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have m : Real.exp (-(1 / 100 * H3)) ≤ Real.exp (-(7481 / 100000)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (7481 / 100000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m : Real.exp (-(74889 / 1000000)) ≤ Real.exp (-(1 / 100 * H3)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (74889 / 1000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m : Real.exp (-(1 / 100 * H4)) ≤ Real.exp (-(24459 / 250000)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (24459 / 250000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m : Real.exp (-(19583 / 200000)) ≤ Real.exp (-(1 / 100 * H4)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (19583 / 200000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m : Real.exp (-(1 / 100 * H5)) ≤ Real.exp (-(60431 / 500000)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (60431 / 500000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m : Real.exp (-(120941 / 1000000)) ≤ Real.exp (-(1 / 100 * H5)) := Real.exp_le_exp.mpr (by linarith)
    have v := (ev (120941 / 1000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have m := poisson_below_two_anti (60431 / 500000) (1 / 100 * H5) (by norm_num) (by linarith)
    have v := (ev (60431 / 500000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    have m2 := mul_le_mul_of_nonneg_right v (show (0 : ℝ) ≤ 1 + 60431 / 500000 by norm_num)
    linarith
  · have m := poisson_below_two_anti (1 / 100 * H5) (120941 / 1000000) (by linarith) (by linarith)
    have v := (ev (120941 / 1000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    have m2 := mul_le_mul_of_nonneg_right v (show (0 : ℝ) ≤ 1 + 120941 / 1000000 by norm_num)
    linarith

/-- **Section 10, correlated entries, worked (after Proposition 10.21(c)).** At `m* = 7` and `b = 10⁻³`, a batch of
`m*` units with chance `b/m* = 1/7000` given every past captures with chance `1.43 × 10⁻⁴` a round, and the chance of
a capture within `t` rounds, `1 − (1 − 1/7000)^t`, first reaches `50%` at `4,852` rounds. Independent Poisson entries
of mean `b` capture in a round from no unit only if seven enter, with chance
`P(Poisson(b) ≥ 7) = 1 − e^{−b}·Σ_{j<7} b^j/j!`, `2 × 10⁻²⁵` (it lies in `[1.5, 2.5) × 10⁻²⁵`; it is
`1.98 × 10⁻²⁵`). -/
theorem worked_correlated_entries :
    (1 / 1000 : ℝ) / 7 = 1 / 7000 ∧ (1.425e-4 : ℝ) ≤ 1 / 7000 ∧ (1 / 7000 : ℝ) < 1.435e-4 ∧
      ((1 / 2 : ℝ) ≤ 1 - (1 - 1 / 7000) ^ 4852 ∧ 1 - (1 - 1 / 7000 : ℝ) ^ 4851 < 1 / 2) ∧
      ((1.5e-25 : ℝ) ≤ 1 - Real.exp (-(1 / 1000)) * ∑ j ∈ range 7, (1 / 1000 : ℝ) ^ j / j.factorial ∧
        1 - Real.exp (-(1 / 1000)) * ∑ j ∈ range 7, (1 / 1000 : ℝ) ^ j / j.factorial < 2.5e-25) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨?_, ?_⟩, ?_⟩
  · rw [num_pow_eq_exp _ 4852 (by norm_num)]
    exact chance_ge _ _ _ _ 4852 (by norm_num) (log_one_sub_hi _ (by norm_num) (by norm_num) 3)
      log_half_bounds.1 (by norm_num [Finset.sum_range_succ])
  · rw [num_pow_eq_exp _ 4851 (by norm_num)]
    exact chance_lt _ _ _ _ 4851 (by norm_num) (log_one_sub_lo _ (by norm_num) (by norm_num) 3)
      log_half_bounds.2 (by norm_num [Finset.sum_range_succ])
  · set b : ℝ := 1 / 1000 with hb
    set S := ∑ j ∈ range 7, b ^ j / (j.factorial : ℝ) with hS
    have hEpos : 0 < Real.exp b := Real.exp_pos b
    have hinv : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
    -- E − S ≥ b^7/7! and E − S ≤ b^7·8/(7!·7), with E = e^b ∈ [1, 1 + 2b]
    have hS8 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ b by norm_num) 8
    rw [Finset.sum_range_succ] at hS8
    have hbnd := Real.exp_bound (x := b) (by norm_num [hb, abs_le]) (n := 7) (by norm_num)
    have hup := (abs_le.mp hbnd).2
    have hE1 : 1 ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
    have hE2 : Real.exp b ≤ 1 + 2 * b := by
      have h := (exp_near b (by norm_num [hb, abs_le]) 2 (by norm_num)).2
      norm_num [Finset.sum_range_succ, hb] at h ⊢
      linarith
    have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac] at hS8
    rw [abs_of_nonneg (by norm_num [hb] : (0 : ℝ) ≤ b), hfac] at hup
    rw [hinv, show 1 - (Real.exp b)⁻¹ * S = (Real.exp b - S) / Real.exp b by field_simp]
    constructor
    · rw [le_div_iff₀ hEpos]
      norm_num [hb] at hS8 hE2 ⊢
      nlinarith
    · rw [div_lt_iff₀ hEpos]
      norm_num [hb] at hup ⊢
      nlinarith

/-! ### C4-71: turnover (after Proposition 10.21(e)) -/

/-- **Section 10, turnover with replacements that fall, worked (after Proposition 10.21(e)).** On `20` seats with
terms that end at `τ = 1/100` and replacements harmful with chance `ε_t = 0.01/(t + 1)`, at `m* = 1` the first harmful
replacement captures; from no harmful unit, each seat avoids one in round `t` with chance `1 − τ·ε_t`,
independently, so the chance of a capture within `T` rounds is `1 − Π_{t<T}(1 − 10⁻⁴/(t + 1))^20`: `0.015`, `0.019`
and `0.024` at `T = 10³, 10⁴, 10⁵`. The bound `C(20, 2)·Σ_t ε_t²` of part (e) at `m* = 2` is `190·10⁻⁴·π²/6`,
`3.1 × 10⁻²`. -/
theorem worked_turnover_falling :
    ((0.0145 : ℝ) ≤ 1 - ∏ t ∈ range 1000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 ∧
        1 - ∏ t ∈ range 1000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 < 0.0155) ∧
      ((0.0185 : ℝ) ≤ 1 - ∏ t ∈ range 10000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 ∧
        1 - ∏ t ∈ range 10000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 < 0.0195) ∧
      ((0.0235 : ℝ) ≤ 1 - ∏ t ∈ range 100000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 ∧
        1 - ∏ t ∈ range 100000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 < 0.0245) ∧
      ((0.0305 : ℝ) ≤ ((20 : ℕ).choose 2 : ℝ) * ∑' t : ℕ, ((1 / 100 : ℝ) / ((t : ℝ) + 1)) ^ 2 ∧
        ((20 : ℕ).choose 2 : ℝ) * ∑' t : ℕ, ((1 / 100 : ℝ) / ((t : ℝ) + 1)) ^ 2 < 0.0315) := by
  -- the product bracket, for every T
  have br : ∀ T : ℕ,
      Real.exp (-(20 * ((1 + 2 / 10 ^ 4) * (1 / 10 ^ 4 * (harmonic T : ℝ))))) ≤
          ∏ t ∈ range T, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 ∧
        ∏ t ∈ range T, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 ≤
          Real.exp (-(20 * (1 / 10 ^ 4 * (harmonic T : ℝ)))) := by
    intro T
    have ha0 : ∀ t : ℕ, 0 ≤ (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1) := fun t => by positivity
    have ha1 : ∀ t : ℕ, (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1) ≤ 1 / 2 := fun t => by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    obtain ⟨hl, hu⟩ := prod_one_sub_bounds T _ ha0 ha1
    have hsum := sum_div_succ_eq (1 / 10 ^ 4) T
    have hsq : ∑ t ∈ range T, ((1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1) + 2 * ((1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 2) ≤
        (1 + 2 / 10 ^ 4) * (1 / 10 ^ 4 * (harmonic T : ℝ)) := by
      rw [← hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have h0 := ha0 t
      have h1 : (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1) ≤ 1 / 10 ^ 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith
      nlinarith
    rw [Finset.prod_pow]
    constructor
    · refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hl 20)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    · refine le_trans (pow_le_pow_left₀ (Finset.prod_nonneg fun t _ => by linarith [ha1 t]) hu 20) ?_
      rw [← Real.exp_nat_mul, hsum]
      apply le_of_eq
      congr 1
      push_cast
      ring
  obtain ⟨⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, -⟩ := harmonic_values
  have br3 := br 1000
  have br4 := br 10000
  have br5 := br 100000
  generalize (harmonic 1000 : ℝ) = H3 at a3 b3 br3
  generalize (harmonic 10000 : ℝ) = H4 at a4 b4 br4
  generalize (harmonic 100000 : ℝ) = H5 at a5 b5 br5
  generalize ∏ t ∈ range 1000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 = P3 at br3 ⊢
  generalize ∏ t ∈ range 10000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 = P4 at br4 ⊢
  generalize ∏ t ∈ range 100000, (1 - (1 / 10 ^ 4 : ℝ) / ((t : ℝ) + 1)) ^ 20 = P5 at br5 ⊢
  have ev : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      ∑ m ∈ range 6, (-y) ^ m / m.factorial - y ^ 6 * (7 / (720 * 6)) ≤ Real.exp (-y) ∧
        Real.exp (-y) ≤ ∑ m ∈ range 6, (-y) ^ m / m.factorial + y ^ 6 * (7 / (720 * 6)) := by
    intro y hy0 hy1
    have h := exp_near (-y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1) 6 (by norm_num)
    rw [abs_neg, abs_of_nonneg hy0] at h
    norm_num [Nat.factorial] at h ⊢
    exact h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hu := br3.2
    have m : Real.exp (-(20 * (1 / 10 ^ 4 * H3))) ≤ Real.exp (-(7481 / 500000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (7481 / 500000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have hl := br3.1
    have m : Real.exp (-(374519889 / 25000000000)) ≤ Real.exp (-(20 * ((1 + 2 / 10 ^ 4) * (1 / 10 ^ 4 * H3)))) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (374519889 / 25000000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have hu := br4.2
    have m : Real.exp (-(20 * (1 / 10 ^ 4 * H4))) ≤ Real.exp (-(24459 / 1250000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (24459 / 1250000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have hl := br4.1
    have m : Real.exp (-(97934583 / 5000000000)) ≤ Real.exp (-(20 * ((1 + 2 / 10 ^ 4) * (1 / 10 ^ 4 * H4)))) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (97934583 / 5000000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have hu := br5.2
    have m : Real.exp (-(20 * (1 / 10 ^ 4 * H5))) ≤ Real.exp (-(60431 / 2500000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (60431 / 2500000) (by norm_num) (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · have hl := br5.1
    have m : Real.exp (-(604825941 / 25000000000)) ≤ Real.exp (-(20 * ((1 + 2 / 10 ^ 4) * (1 / 10 ^ 4 * H5)))) :=
      Real.exp_le_exp.mpr (by linarith)
    have v := (ev (604825941 / 25000000000) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at v
    linarith
  · -- Σ_t (0.01/(t + 1))² = 10⁻⁴·π²/6 (`hasSum_zeta_two`, shifted by one)
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at hz
    norm_num at hz
    have hs : HasSum (fun t : ℕ => ((1 / 100 : ℝ) / ((t : ℝ) + 1)) ^ 2) (1 / 10 ^ 4 * (Real.pi ^ 2 / 6)) := by
      have := hz.mul_left (1 / 10 ^ 4)
      convert this using 1
      funext t
      field_simp
      ring
    rw [hs.tsum_eq]
    have p1 := Real.pi_gt_d2
    have p2 := Real.pi_lt_d2
    norm_num [Nat.choose]
    constructor <;> nlinarith

/-! ### C4-72, C4-73: lines that fail together; removal selects -/

/-- **Section 10, lines that fail together, worked (after Proposition 10.22).** Three lines each failing with chance
`1/10` outside the common cause fail together with chance `s_c + (1 − s_c)·(1/10)^3` (Proposition 10.22(b)):
`10⁻³` with no common cause, `2.0 × 10⁻³` under one of `1/1000` and `1.10 × 10⁻²` under one of `1/100`; lines at
`1/100` each rise from `10⁻⁶` to `1.0 × 10⁻³` under a common cause of `1/1000`. A common cause of `10⁻⁴` a round
followed by harm with chance `1/10` is a floor of `10⁻⁵` (its `1,006` and `69,315` rounds are
`Veil.Survival.worked_crossings` and `Veil.Regime.worked_fixed_cut`). -/
theorem worked_common_cause :
    (0 : ℝ) + (1 - 0) * (1 / 10) ^ 3 = 1 / 1000 ∧
      ((1.95e-3 : ℝ) ≤ 1 / 1000 + (1 - 1 / 1000) * (1 / 10) ^ 3 ∧
        (1 / 1000 : ℝ) + (1 - 1 / 1000) * (1 / 10) ^ 3 < 2.05e-3) ∧
      ((1.095e-2 : ℝ) ≤ 1 / 100 + (1 - 1 / 100) * (1 / 10) ^ 3 ∧
        (1 / 100 : ℝ) + (1 - 1 / 100) * (1 / 10) ^ 3 < 1.105e-2) ∧
      (0 : ℝ) + (1 - 0) * (1 / 100) ^ 3 = 1 / 10 ^ 6 ∧
      ((0.95e-3 : ℝ) ≤ 1 / 1000 + (1 - 1 / 1000) * (1 / 100) ^ 3 ∧
        (1 / 1000 : ℝ) + (1 - 1 / 1000) * (1 / 100) ^ 3 < 1.05e-3) ∧
      (1 / 10 ^ 4 : ℝ) * (1 / 10) = 1 / 10 ^ 5 := by
  norm_num

/-- **Section 10, removal selects, worked (before "Containment").** At the cap (`η = γ·ῑ·θ*`, `κ` as in
`worked_dose_bound`) a kind caught at `κ/100` has a lifetime chance per unit `η/(η + κ/100)` of `1.39 × 10⁻³`, against
`η/(η + κ)`, `1.39 × 10⁻⁵`; created at equal rates, units of the two kinds are present in proportion to their mean
lifetimes `1/κ_B` and `1/κ`, so the kind caught at `κ/100` makes up `(1/κ_B)/(1/κ + 1/κ_B) = 100/101` of them, `99%`. -/
theorem worked_removal_selects_share :
    let ι : ℝ := 836971 / 25000000
    let θ : ℝ := 1125000 / 3873413
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let κ : ℝ := (1 - ι) * g
    let η : ℝ := 1 / 1000 * ι * θ
    (1.385e-3 ≤ η / (η + κ / 100) ∧ η / (η + κ / 100) < 1.395e-3) ∧
      (1.385e-5 ≤ η / (η + κ) ∧ η / (η + κ) < 1.395e-5) ∧
      (1 / (κ / 100)) / (1 / κ + 1 / (κ / 100)) = 100 / 101 ∧
      (0.985 : ℝ) ≤ 100 / 101 ∧ (100 / 101 : ℝ) < 0.995 := by
  intro ι θ g κ η
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    show (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) = _
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hκ : κ = (1 - 836971 / 25000000) *
      (352497917568077544568419774128524869 / 488281250000000000000000000000000000) := by
    show (1 - ι) * g = _
    rw [hg]
  have hη : η = 1 / 1000 * (836971 / 25000000) * (1125000 / 3873413) := rfl
  rw [hκ, hη]
  norm_num

/-! ### C4-75: containment -/

/-- **Section 10, a potency that falls, worked ("Containment").** With `γ_t = γ·0.99^t`, a unit at the cap with no
removal has a lifetime chance of at most `Σ_t γ_t·ῑ·θ*`, `9.7 × 10⁻⁴`, and with entries at `1/100` a round that
persist at the cap (`1 + t/100` units expected in round `t`) at most `Σ_t (1 + t/100)·γ_t·ῑ·θ*`, `1.9 × 10⁻³`. With
`γ_t = γ/(t + 1)` the floor `γ_t·s·D` sums to `10⁻⁵·H_T` over `T` rounds, which grows without bound, and the chance
of a harm within `10¹⁶` rounds is at least `1 − exp(−10⁻⁵·H_{10¹⁶})` (Proposition 10.20's bound), which is at least
`3.7 × 10⁻⁴`. -/
theorem worked_containment :
    let ι : ℝ := 836971 / 25000000
    let θ : ℝ := 1125000 / 3873413
    (9.65e-4 ≤ ∑' t : ℕ, 1 / 1000 * (99 / 100 : ℝ) ^ t * ι * θ ∧
        ∑' t : ℕ, 1 / 1000 * (99 / 100 : ℝ) ^ t * ι * θ < 9.75e-4) ∧
      (1.85e-3 ≤ ∑' t : ℕ, (1 + 1 / 100 * (t : ℝ)) * (1 / 1000 * (99 / 100 : ℝ) ^ t) * ι * θ ∧
        ∑' t : ℕ, (1 + 1 / 100 * (t : ℝ)) * (1 / 1000 * (99 / 100 : ℝ) ^ t) * ι * θ < 1.95e-3) ∧
      (3.7e-4 : ℝ) ≤ 1 - Real.exp (-(∑ t ∈ range 10000000000000000, (1 / 10 ^ 5 : ℝ) / ((t : ℝ) + 1))) := by
  intro ι θ
  have hg := hasSum_geometric_of_lt_one (r := (99 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one (r := (99 / 100 : ℝ)) (by norm_num [Real.norm_eq_abs, abs_lt])
  have h1 : HasSum (fun t : ℕ => 1 / 1000 * (99 / 100 : ℝ) ^ t * ι * θ) (1 / 1000 * (1 - 99 / 100)⁻¹ * ι * θ) := by
    have := ((hg.mul_left (1 / 1000)).mul_right ι).mul_right θ
    simpa using this
  have h2 : HasSum (fun t : ℕ => (1 + 1 / 100 * (t : ℝ)) * (1 / 1000 * (99 / 100 : ℝ) ^ t) * ι * θ)
      ((1 - 99 / 100)⁻¹ * (1 / 1000 * ι * θ) + 99 / 100 / (1 - 99 / 100) ^ 2 * (1 / 100 * (1 / 1000 * ι * θ))) := by
    have := (hg.mul_right (1 / 1000 * ι * θ)).add (hn.mul_right (1 / 100 * (1 / 1000 * ι * θ)))
    convert this using 1
    funext t
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.tsum_eq]; norm_num
  · rw [h2.tsum_eq]; norm_num
  · rw [sum_div_succ_eq]
    have hH := harmonic_values.2.2.2
    -- 1 − e^{−y} ≥ y/(1 + y), from e^{y} ≥ 1 + y
    set y : ℝ := 1 / 10 ^ 5 * (harmonic 10000000000000000 : ℝ) with hy
    have hy0 : 37.41 / 10 ^ 5 ≤ y := by rw [hy]; linarith
    have hexp : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hinv : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-y) := Real.exp_pos _
    nlinarith

/-! ### C4-76: the decaying shares -/

/-- **Section 10, what the lines cost the honest: the decaying shares, worked.** With `δ_S = 10⁻⁴`, a share
`δ_S/(ℓ(ℓ + 1)·i(i + 1))` (`ℓ, i ≥ 1`) stays at or above `ε₀ = 10⁻⁶` exactly when `ℓ(ℓ + 1)·i(i + 1) ≤ 100`; the pairs
`(ℓ, i)` that do are `14` successors over `6` lineages, against `δ_S/ε₀ = 100` creations under even charges. At
`ε₀ = 10⁻⁸` the condition is `ℓ(ℓ + 1)·i(i + 1) ≤ 10⁴`, met by `365` pairs over `70` lineages, against `10,000`.
Every qualifying pair has `ℓ, i ≤ 6` (resp. `≤ 70`), so the finite sets below are all of them. -/
theorem worked_successor_counts :
    (∀ l i : ℕ, 1 ≤ l → 1 ≤ i → ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → (1 / 10 ^ 4 : ℝ) / ε = N →
        (ε ≤ (1 / 10 ^ 4 : ℝ) / ((l : ℝ) * (l + 1) * ((i : ℝ) * (i + 1))) ↔ l * (l + 1) * (i * (i + 1)) ≤ N)) ∧
      (1 / 10 ^ 4 : ℝ) / (1 / 10 ^ 6) = (100 : ℕ) ∧ (1 / 10 ^ 4 : ℝ) / (1 / 10 ^ 8) = (10000 : ℕ) ∧
      (∀ l i : ℕ, 1 ≤ l → 1 ≤ i → l * (l + 1) * (i * (i + 1)) ≤ 100 → l ≤ 6 ∧ i ≤ 6) ∧
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
          (fun p : ℕ × ℕ => p.1 * (p.1 + 1) * (p.2 * (p.2 + 1)) ≤ 100)).card = 14 ∧
      (((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
          (fun p : ℕ × ℕ => p.1 * (p.1 + 1) * (p.2 * (p.2 + 1)) ≤ 100)).image Prod.fst).card = 6 ∧
      (∀ l i : ℕ, 1 ≤ l → 1 ≤ i → l * (l + 1) * (i * (i + 1)) ≤ 10000 → l ≤ 70 ∧ i ≤ 70) ∧
      ((Finset.Icc 1 70 ×ˢ Finset.Icc 1 70).filter
          (fun p : ℕ × ℕ => p.1 * (p.1 + 1) * (p.2 * (p.2 + 1)) ≤ 10000)).card = 365 ∧
      (((Finset.Icc 1 70 ×ˢ Finset.Icc 1 70).filter
          (fun p : ℕ × ℕ => p.1 * (p.1 + 1) * (p.2 * (p.2 + 1)) ≤ 10000)).image Prod.fst).card = 70 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  · intro l i hl hi N ε hε hN
    have hpos : (0 : ℝ) < (l : ℝ) * (l + 1) * ((i : ℝ) * (i + 1)) := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      positivity
    rw [le_div_iff₀ hpos, mul_comm, ← le_div_iff₀ hε, hN]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  · intro l i hl hi h
    have hl2 : l * (l + 1) * 2 ≤ l * (l + 1) * (i * (i + 1)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have hi2 : 2 * (i * (i + 1)) ≤ l * (l + 1) * (i * (i + 1)) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    constructor <;> nlinarith
  · intro l i hl hi h
    have hl2 : l * (l + 1) * 2 ≤ l * (l + 1) * (i * (i + 1)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have hi2 : 2 * (i * (i + 1)) ≤ l * (l + 1) * (i * (i + 1)) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    constructor <;> nlinarith

/-! ### C4-78: weeding under exact mimicry -/

/-- **Section 10, weeding units that wait, worked (after Proposition 10.21(d)).** At `1/100` a round under exact
mimicry an honest unit stays in place for `100` rounds with chance at most `(99/100)^100 = 0.36603` (to five places).
That is at most `0.367` and above `0.366`: "at most 0.367" is the bound rounded up and true, while "at most 0.366"
would be false. -/
theorem worked_weeding_honest :
    (99 / 100 : ℝ) ^ 100 ≤ 0.367 ∧ (0.366 : ℝ) < (99 / 100) ^ 100 ∧
      |(99 / 100 : ℝ) ^ 100 - 0.36603| ≤ 0.000005 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-! ### C7-03: returns that spend the allowance -/

/-- **Section 14.6, remedies: returns that spend the allowance, worked.** A deposit returned on appeal restores a life;
in the worked example a life at `θ = 1` costs at most `η₁/(η₁ + κ)` with `η₁ = γ·ῑ` and `κ` as in `worked_dose_bound`,
`4.798 × 10⁻⁵`, against the allowance `L = 9/1000`. `187` uncharged returns stay within `L` and `188` reach it:
"about 188 such returns would spend the whole allowance" (`L/(η₁/(η₁ + κ))` is `187.58`). -/
theorem worked_returns_spend_allowance :
    let ι : ℝ := 836971 / 25000000
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let κ : ℝ := (1 - ι) * g
    let η : ℝ := 1 / 1000 * ι
    (4.7975e-5 ≤ η / (η + κ) ∧ η / (η + κ) < 4.7985e-5) ∧
      187 * (η / (η + κ)) < 9 / 1000 ∧ 9 / 1000 ≤ 188 * (η / (η + κ)) := by
  intro ι g κ η
  have hIcc : Finset.Icc 10 12 = {10, 11, 12} := by decide
  have hg : g = 352497917568077544568419774128524869 / 488281250000000000000000000000000000 := by
    show (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j) = _
    rw [hIcc]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hκ : κ = (1 - 836971 / 25000000) *
      (352497917568077544568419774128524869 / 488281250000000000000000000000000000) := by
    show (1 - ι) * g = _
    rw [hg]
  have hη : η = 1 / 1000 * (836971 / 25000000) := rfl
  rw [hκ, hη]
  norm_num

end Veil.ThreeLinesII
