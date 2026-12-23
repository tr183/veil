/-
veil: release 57, a unit that persists: the exact constant of its floor, and factors that change from round to round
(Proposition 10.19(a) and the text after it). PROOFS, 23 December 2026.
The statements are those of statements/UnitsPersist_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ThreeLinesII

/-!
# Veil.UnitsPersist: a harmful unit that keeps asking for as much

A harmful unit is present in every round and asks for as much each time. The regime serves a part of what it asks and
refuses the rest. What it serves can harm if the checks all miss together; what it refuses can harm if the work runs
elsewhere. Whatever the division, the round's chance of a severe harm is at least a floor, and when the floors have no
finite sum a severe harm is certain.

Letters: `F t` is the history before round `t`, `G t` a severe harm in round `t`, `hazard μ F G t` its chance given
the history, and `Free G t` the event that no harm came before round `t`. `γ` is the potency, `s` the floor on the
chance that all checks miss, `lam` (`λ`) the leak, `D` the demand, and `e t` the exposure served in round `t`, any
function of the state. The premises are the two floors of the paper: served work harms with chance at least `γ s e`,
refused work with chance at least `γ λ (D − e)`, given every history free of harm.

1. `twoRouteFloor γ s λ D = γ D · s λ / (s + λ)`: `least_of_larger` (it is the least value of the larger route, taken
   where the two are equal, at `e = λ D / (s + λ)`), `half_min_le` and `floor_le_min` (it lies between
   `γ min(s, λ) D / 2` and `γ min(s, λ) D`).
2. Proposition 10.19(a): `persist_constant` with this constant; `persist_varying`, where `γ`, `s`, `λ`, and `D` change
   from round to round as numbers fixed in advance; `persist_varying_additive`, where the two routes' chances add.
   `neither_need_close`: the floors can have a finite sum although neither opening closes for good.
3. The text after Proposition 10.19: `floors_sum_le` (to keep the chance of a harm ever within `δ` the floors must add
   up to at most `−ln(1 − δ)`), `must_fall` (floors that fall by a constant factor), and the figures `worked_halving`,
   `worked_halving_sharp`, and `worked_floor`.

The theorems of release 24 (`Veil.ThreeLinesII.persist_floor`) have the constant `min(s, λ) / 2`, and ask that the
floor be at most one; that premise is not needed here, since a floor above one leaves no history free of harm.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Veil.UnitsPersist

open ThreeLinesII

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The floor of Proposition 10.19(a): `γ D · s λ / (s + λ)`. Where `s + λ = 0` it is zero. -/
noncomputable def twoRouteFloor (γ s lam D : ℝ) : ℝ := γ * D * (s * lam / (s + lam))

/-- **The least value of the larger route (Proposition 10.19(a)).** For `s + λ > 0`, however the demand is divided,
one of the two routes harms with chance at least `γ D · s λ / (s + λ)`; and at `e = λ D / (s + λ)` both harm with
exactly that chance, so no larger constant holds. -/
theorem least_of_larger (γ s lam D : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ lam) (hsl : 0 < s + lam) :
    (∀ e : ℝ, twoRouteFloor γ s lam D ≤ max (γ * s * e) (γ * lam * (D - e))) ∧
      γ * s * (lam * D / (s + lam)) = twoRouteFloor γ s lam D ∧
      γ * lam * (D - lam * D / (s + lam)) = twoRouteFloor γ s lam D := by
  refine ⟨fun e => ?_, ?_, ?_⟩
  · set M := max (γ * s * e) (γ * lam * (D - e)) with hM
    have h1 : γ * s * e ≤ M := le_max_left _ _
    have h2 : γ * lam * (D - e) ≤ M := le_max_right _ _
    have h3 : γ * D * (s * lam) ≤ M * (s + lam) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hl, mul_le_mul_of_nonneg_left h2 hs]
    rw [twoRouteFloor, ← mul_div_assoc, div_le_iff₀ hsl]
    exact h3
  · rw [twoRouteFloor]; field_simp
  · rw [twoRouteFloor]; field_simp; ring

/-- **The floor is at least half of the smaller opening (Proposition 10.19(a)).**
`γ min(s, λ) D / 2 ≤ γ D · s λ / (s + λ)`. -/
theorem half_min_le (γ s lam D : ℝ) (hγD : 0 ≤ γ * D) (hs : 0 ≤ s) (hl : 0 ≤ lam) :
    γ * min s lam * D / 2 ≤ twoRouteFloor γ s lam D := by
  rcases (add_nonneg hs hl).eq_or_lt with h | h
  · have h1 : s = 0 := by linarith
    simp [twoRouteFloor, h1, hl]
  · have h1 : min s lam / 2 ≤ s * lam / (s + lam) := by
      rw [div_le_div_iff₀ two_pos h]
      rcases le_total s lam with h2 | h2
      · rw [min_eq_left h2]; nlinarith
      · rw [min_eq_right h2]; nlinarith
    calc γ * min s lam * D / 2 = γ * D * (min s lam / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hγD

/-- **The floor is at most the smaller opening (after Proposition 10.19).** So its sum is finite where that of
`γ min(s, λ) D` is. -/
theorem floor_le_min (γ s lam D : ℝ) (hγD : 0 ≤ γ * D) (hs : 0 ≤ s) (hl : 0 ≤ lam) :
    twoRouteFloor γ s lam D ≤ γ * min s lam * D := by
  rcases (add_nonneg hs hl).eq_or_lt with h | h
  · have h1 : s = 0 := by linarith
    simp [twoRouteFloor, h1, hl]
  · have h1 : s * lam / (s + lam) ≤ min s lam := by
      rw [div_le_iff₀ h]
      rcases le_total s lam with h2 | h2
      · rw [min_eq_left h2]; nlinarith
      · rw [min_eq_right h2]; nlinarith
    calc twoRouteFloor γ s lam D ≤ γ * D * min s lam := mul_le_mul_of_nonneg_left h1 hγD
      _ = _ := by ring

/-- (helper) A conditional chance is at most one. -/
theorem hazard_le_one [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (t : ℕ) : ∀ᵐ ω ∂μ, hazard μ F G t ω ≤ 1 := by
  have h1 : (μ⟦G t|F t⟧) ≤ᵐ[μ] μ[fun _ => (1 : ℝ)|F t] :=
    condExp_mono ((integrable_const _).indicator (F.le _ _ (hG t))) (integrable_const _)
      (Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  filter_upwards [h1] with ω h2
  rwa [condExp_const (F.le t)] at h2

/-- (helper) Floors on the chance of a harm given every history free of harm, which need not be at most one: the
chance that `T` rounds are free of harm is at most `exp(−∑_{t<T} q_t)`, and at most the product where every floor is
at most one; and a harm is certain when the floors have no finite sum. -/
theorem floors_certain [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q t ≤ hazard μ F G t ω) :
    ((∀ t, q t ≤ 1) → ∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - q t)) ∧
      (∀ T, μ.real (Free G T) ≤ Real.exp (-∑ t ∈ range T, q t)) ∧
      (¬ Summable q → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hcert := harm_floor_general μ F G hG (fun t => min (q t) 1) (fun t => le_min (hq0 t) zero_le_one)
    (fun t => min_le_right _ _) fun t => (hfloor t).mono fun ω h1 h2 => (min_le_left _ _).trans (h1 h2)
  refine ⟨fun hq1 => (harm_floor_general μ F G hG q hq0 hq1 hfloor).1, fun T => ?_, fun hdiv => hcert.2.2 ?_⟩
  · by_cases h : ∀ t < T, q t ≤ 1
    · refine (hcert.1 T).trans ?_
      rw [← sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun t _ => sub_nonneg.2 (min_le_right _ _)) fun t ht => ?_
      rw [min_eq_left (h t (mem_range.1 ht))]
      linarith [Real.add_one_le_exp (-q t)]
    · push Not at h
      obtain ⟨t, ht, hqt⟩ := h
      have h1 : μ (Free G t) = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hfloor t, hazard_le_one (μ := μ) F G hG t] with ω h2 h3 h4
        linarith [h2 h4]
      have h2 : Free G T ⊆ Free G t := fun ω h3 s h4 h5 => h3 s h4 (h5.trans ht)
      rw [measureReal_def, measure_mono_null h2 h1]
      exact (Real.exp_pos _).le
  · intro hs
    refine hdiv ?_
    have h1 : ∀ᶠ t in atTop, min (q t) 1 < 1 := hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)
    refine (summable_congr_atTop ?_).1 hs
    filter_upwards [h1] with t h2
    exact min_eq_left (by by_contra h3; rw [min_eq_right (not_le.1 h3).le] at h2; exact lt_irrefl _ h2)

/-- **A unit that persists, with factors that change from round to round (Proposition 10.19(a)).** The numbers `γ t`,
`s t`, `λ t`, and `D t` are fixed in advance and not negative; the exposure `e t` is any function. Given every history
free of harm, let the chance of a harm in round `t` be at least that of the served route, `γ_t s_t e_t`, and at least
that of the refused one, `γ_t λ_t (D_t − e_t)`. Then it is at least `q_t = γ_t D_t · s_t λ_t / (s_t + λ_t)`; the first
`T` rounds are free of harm with chance at most `∏_{t<T} (1 − q_t)`, where the `q_t` are at most one, and at most
`exp(−∑_{t<T} q_t)`; and if the floors `γ_t min(s_t, λ_t) D_t / 2` have no finite sum, a severe harm is certain,
whatever the allocation and whatever removal does. -/
theorem persist_varying [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (γ s lam D : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hs : ∀ t, 0 ≤ s t)
    (hl : ∀ t, 0 ≤ lam t) (hD : ∀ t, 0 ≤ D t) (e : ℕ → Ω → ℝ)
    (hserve : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ t * s t * e t ω ≤ hazard μ F G t ω)
    (hrefuse : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ t * lam t * (D t - e t ω) ≤ hazard μ F G t ω) :
    (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → twoRouteFloor (γ t) (s t) (lam t) (D t) ≤ hazard μ F G t ω) ∧
      (∀ T, μ.real (Free G T) ≤ Real.exp (-∑ t ∈ range T, twoRouteFloor (γ t) (s t) (lam t) (D t))) ∧
      ((∀ t, twoRouteFloor (γ t) (s t) (lam t) (D t) ≤ 1) →
        ∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - twoRouteFloor (γ t) (s t) (lam t) (D t))) ∧
      (¬ Summable (fun t => γ t * min (s t) (lam t) * D t / 2) → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have h0 : ∀ t, 0 ≤ γ t * min (s t) (lam t) * D t / 2 := fun t =>
    div_nonneg (mul_nonneg (mul_nonneg (hγ t) (le_min (hs t) (hl t))) (hD t)) two_pos.le
  have hhalf := fun t => half_min_le (γ t) (s t) (lam t) (D t) (mul_nonneg (hγ t) (hD t)) (hs t) (hl t)
  have hq0 : ∀ t, 0 ≤ twoRouteFloor (γ t) (s t) (lam t) (D t) := fun t => (h0 t).trans (hhalf t)
  have hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → twoRouteFloor (γ t) (s t) (lam t) (D t) ≤ hazard μ F G t ω := by
    intro t
    have h2 : 0 ≤ᵐ[μ] hazard μ F G t :=
      condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (by simp) _)
    filter_upwards [hserve t, hrefuse t, h2] with ω h3 h4 h5 h6
    rcases (add_nonneg (hs t) (hl t)).eq_or_lt with h | h
    · have h7 : s t = 0 := by linarith [hs t, hl t]
      rw [twoRouteFloor, h7, zero_mul, zero_div, mul_zero]; exact h5
    · exact ((least_of_larger (γ t) (s t) (lam t) (D t) (hs t) (hl t) h).1 (e t ω)).trans (max_le (h3 h6) (h4 h6))
  obtain ⟨h1, h2, h3⟩ := floors_certain F G hG _ hq0 hfloor
  exact ⟨hfloor, h2, h1, fun hdiv => h3 fun hs => hdiv (Summable.of_nonneg_of_le h0 hhalf hs)⟩

/-- **The same where the two routes add (Proposition 10.19(a)).** If given every history free of harm the chance of a
harm is at least `γ_t s_t e_t + γ_t λ_t (D_t − e_t)`, with `0 ≤ e_t ≤ D_t`, the floor of round `t` is
`γ_t min(s_t, λ_t) D_t`, and a severe harm is certain when these floors have no finite sum. -/
theorem persist_varying_additive [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (γ s lam D : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (hs : ∀ t, 0 ≤ s t)
    (hl : ∀ t, 0 ≤ lam t) (e : ℕ → Ω → ℝ) (he0 : ∀ t ω, 0 ≤ e t ω) (heD : ∀ t ω, e t ω ≤ D t)
    (hadd : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t →
      γ t * s t * e t ω + γ t * lam t * (D t - e t ω) ≤ hazard μ F G t ω) :
    (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ t * min (s t) (lam t) * D t ≤ hazard μ F G t ω) ∧
      (∀ T, μ.real (Free G T) ≤ Real.exp (-∑ t ∈ range T, γ t * min (s t) (lam t) * D t)) ∧
      (¬ Summable (fun t => γ t * min (s t) (lam t) * D t) → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  have hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ t * min (s t) (lam t) * D t ≤ hazard μ F G t ω := by
    intro t
    filter_upwards [hadd t] with ω h1 h2
    refine le_trans ?_ (h1 h2)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left (s t) (lam t)) (he0 t ω)) (hγ t)
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right (s t) (lam t))
      (sub_nonneg.2 (heD t ω))) (hγ t)
    linarith
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  have hq0 : ∀ t, 0 ≤ γ t * min (s t) (lam t) * D t := fun t =>
    mul_nonneg (mul_nonneg (hγ t) (le_min (hs t) (hl t))) ((he0 t ω₀).trans (heD t ω₀))
  obtain ⟨-, h2, h3⟩ := floors_certain F G hG _ hq0 hfloor
  exact ⟨hfloor, h2, h3⟩

/-- **A unit that persists (Proposition 10.19(a)), with the exact constant.** Under the two floors, the round's chance
of a severe harm given every history free of harm is at least `γ D · s λ / (s + λ)`, which is at least
`γ min(s, λ) D / 2`; and when `γ min(s, λ) D > 0` a severe harm is certain, whatever the allocation and whatever
removal does. -/
theorem persist_constant [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (γ s lam D : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hl : 0 ≤ lam)
    (hD : 0 ≤ D) (e : ℕ → Ω → ℝ)
    (hserve : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * s * e t ω ≤ hazard μ F G t ω)
    (hrefuse : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * lam * (D - e t ω) ≤ hazard μ F G t ω) :
    (∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → γ * D * (s * lam / (s + lam)) ≤ hazard μ F G t ω) ∧
      γ * min s lam * D / 2 ≤ γ * D * (s * lam / (s + lam)) ∧
      (0 < γ * min s lam * D → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  obtain ⟨h1, -, -, h2⟩ := persist_varying F G hG (fun _ => γ) (fun _ => s) (fun _ => lam) (fun _ => D) (fun _ => hγ)
    (fun _ => hs) (fun _ => hl) (fun _ => hD) e hserve hrefuse
  refine ⟨h1, half_min_le γ s lam D (mul_nonneg hγ hD) hs hl, fun h3 => h2 fun h4 => ?_⟩
  have h5 := (summable_const_iff (γ * min s lam * D / 2)).1 h4
  linarith

/-- **What the floors may add up to (after Proposition 10.19).** If the chance that a severe harm ever comes is at
most `δ < 1`, floors on the round's chance given every history free of harm have a finite sum, at most `−ln(1 − δ)`.
-/
theorem floors_sum_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q t ≤ hazard μ F G t ω) (δ : ℝ) (hδ : δ < 1)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ δ) : Summable q ∧ ∑' t, q t ≤ -Real.log (1 - δ) := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => F.le _ _ (hG t)
  have h1 : ∀ T, ∑ t ∈ range T, q t ≤ -Real.log (1 - δ) := by
    intro T
    have h2 := (floors_certain F G hG q hq0 hfloor).2.1 T
    have h3 : 1 - δ ≤ μ.real (Free G T) := by
      have h4 : (Free G T)ᶜ ⊆ {ω | ∃ t, ω ∈ G t} := by
        intro ω h5
        simp only [Free, FreeFrom, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at h5
        obtain ⟨t, _, _, h6⟩ := h5
        exact ⟨t, h6⟩
      have h5 := probReal_compl_eq_one_sub (μ := μ) (measurableSet_free' G hGm T)
      have h6 := measureReal_mono (μ := μ) h4
      linarith
    have h4 := Real.log_le_log (by linarith) (h3.trans h2)
    rw [Real.log_exp] at h4
    linarith
  exact ⟨summable_of_sum_range_le hq0 h1, Real.tsum_le_of_sum_range_le hq0 h1⟩

/-- **Floors that fall by a constant factor (after Proposition 10.19).** If the floor of round `t` is `q₀ r ^ t` and
the chance that a severe harm ever comes is at most `δ`, then `r ≤ 1 − q₀ / (−ln(1 − δ))`. -/
theorem must_fall [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q₀ r : ℝ) (hq₀ : 0 < q₀) (hr0 : 0 ≤ r)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q₀ * r ^ t ≤ hazard μ F G t ω) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ δ) : r ≤ 1 - q₀ / -Real.log (1 - δ) := by
  obtain ⟨h1, h2⟩ := floors_sum_le F G hG (fun t => q₀ * r ^ t) (fun t => by positivity) hfloor δ hδ hever
  have h3 : r < 1 := by
    have h4 : Summable fun t => r ^ t := (summable_mul_left_iff hq₀.ne').1 h1
    have h5 := summable_geometric_iff_norm_lt_one.1 h4
    rwa [Real.norm_of_nonneg hr0] at h5
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 h3, ← div_eq_mul_inv] at h2
  have h4 : 0 < -Real.log (1 - δ) := by linarith [Real.log_neg (by linarith : 0 < 1 - δ) (by linarith)]
  rw [div_le_iff₀ (by linarith)] at h2
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h4]
  linarith

/-- (helper) `−ln(99/100)` to eight places. -/
theorem log_bounds : 1005033 / 100000000 ≤ -Real.log (1 - 1 / 100) ∧ -Real.log (1 - 1 / 100) ≤ 1005034 / 100000000 := by
  constructor
  · have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 100) (by rw [abs_of_pos] <;> norm_num)
    refine le_trans ?_ (sum_le_hasSum (range 3) (fun i _ => by positivity) h1)
    norm_num [sum_range_succ]
  · rw [← Real.log_inv, Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]

/-- **The worked figure after Proposition 10.19.** From a floor of `5 × 10⁻⁶`, falling by a constant factor, to keep
the chance of a severe harm ever within `1/100` the floors must have halved by round `1,393` (`3.8` years if a round
is a day). -/
theorem worked_halving [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (r : ℝ) (hr0 : 0 ≤ r)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → 5 / 1000000 * r ^ t ≤ hazard μ F G t ω)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ 1 / 100) : r ^ 1393 ≤ 1 / 2 := by
  have h1 := must_fall F G hG (5 / 1000000) r (by norm_num) hr0 hfloor (1 / 100) (by norm_num) (by norm_num) hever
  have h2 : r ≤ 9995025044 / 10000000000 := by
    refine h1.trans ?_
    have h3 : (5 / 1000000 : ℝ) / (1005034 / 100000000) ≤ 5 / 1000000 / -Real.log (1 - 1 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith [log_bounds.1]) log_bounds.2
    norm_num at h3 ⊢
    linarith
  have h4 : (9995025044 / 10000000000 : ℝ) ^ 199 ≤ 90572 / 100000 := by norm_num
  calc r ^ 1393 = (r ^ 199) ^ 7 := by rw [← pow_mul]
    _ ≤ (90572 / 100000) ^ 7 := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ hr0 h2 199).trans h4) 7
    _ ≤ 1 / 2 := by norm_num

/-- **The figure is exact in whole rounds.** At the factor `0.9995025` the floors add up to no more than
`−ln(99/100)`, and after `1,392` rounds more than half of the first floor is left. -/
theorem worked_halving_sharp :
    ∑' t : ℕ, 5 / 1000000 * (9995025 / 10000000 : ℝ) ^ t ≤ -Real.log (1 - 1 / 100) ∧
      1 / 2 < (9995025 / 10000000 : ℝ) ^ 1392 := by
  constructor
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    refine le_trans ?_ log_bounds.1
    norm_num
  · have h1 : (917055 / 1000000 : ℝ) ≤ (9995025 / 10000000) ^ 174 := by norm_num
    calc (1 / 2 : ℝ) < (917055 / 1000000) ^ 8 := by norm_num
      _ ≤ ((9995025 / 10000000) ^ 174) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = _ := by rw [← pow_mul]

/-- **The worked floors after Proposition 10.19.** With `γ = 1/1000`, `s = 1/100`, and `D = 1`, any leak `λ ≥ s` gives
a floor of at least `5 × 10⁻⁶`, and `λ = 1` gives `1/101,000`, or `9.9 × 10⁻⁶`. -/
theorem worked_floor :
    (∀ lam : ℝ, 1 / 100 ≤ lam → 5 / 1000000 ≤ twoRouteFloor (1 / 1000) (1 / 100) lam 1) ∧
      twoRouteFloor (1 / 1000) (1 / 100) 1 1 = 1 / 101000 := by
  constructor
  · intro lam h
    rw [twoRouteFloor, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith
  · norm_num [twoRouteFloor]

/-- **Neither opening need close for good (Proposition 10.19(a)).** There are `s_t` and `λ_t` in `(0, 1]` whose
smaller one has a finite sum, while each of the two is fully open in rounds without end. -/
theorem neither_need_close :
    ∃ s lam : ℕ → ℝ, (∀ t, 0 < s t ∧ s t ≤ 1) ∧ (∀ t, 0 < lam t ∧ lam t ≤ 1) ∧ Summable (fun t => min (s t) (lam t)) ∧
      (∀ a, ∃ t ≥ a, s t = 1) ∧ ∀ a, ∃ t ≥ a, lam t = 1 := by
  refine ⟨fun t => if Even t then 1 else (1 / 2) ^ t, fun t => if Even t then (1 / 2) ^ t else 1, fun t => ?_,
    fun t => ?_, ?_, fun a => ⟨2 * a, by omega, by simp⟩, fun a => ⟨2 * a + 1, by omega, ?_⟩⟩
  · dsimp only; split_ifs
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · dsimp only; split_ifs
    · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    · exact ⟨one_pos, le_rfl⟩
  · refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) summable_geometric_two
    · dsimp only; split_ifs <;> exact le_min (by positivity) (by positivity)
    · dsimp only; split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
  · have : ¬ Even (2 * a + 1) := by simp
    simp only [this, ite_false]

end Veil.UnitsPersist
