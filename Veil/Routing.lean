/-
veil: a record carried at a certified ratio, on any trace space (Proposition 8.7, parts 1, 2 and 4). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Routing_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
A. Part 4 (a change confined by routing). `Veil.Levers.routed_bound` is the arithmetic
`(1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0` from `hold ≤ up`, where `hold` is the chance of the harm among the
units the route keeps on the certified configuration. The record `up` bounds that configuration's chance on the units as
they arrive, before the route, so `hold ≤ up` is a premise about the route. The statements here are on a finite outcome
space: under any route the chance per unit is at most `up + r * u0`; under a route independent of the certified
configuration's outcome on the unit it is at most `(1 - r) * up + r * u0`; and a route that selects exceeds the second
bound.
B. Part 1 (the amplification bound). `Veil.Levers.amplification` is for a finite set of traces. On a countable set the
per-trace premise still gives the bound; on a general measurable space the premise must be for events (or a density),
and the per-trace premise gives nothing.
C. Part 2 for traces of any kind. `Veil.Levers.record_carry` and `Veil.Levers.record_carry_round` also keep the traces
in a finite type. The trace space enters them only through the chance of the harm under each law, so they are restated
here on those chances (`record_carry_round_events`), and for a density (`record_carry_density`).
-/
import Mathlib
import Veil.TopSum
import Veil.Round

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.Routing
noncomputable section

open Classical

/-! ## A. Routing (Proposition 8.7, part 4) -/

variable {Ω : Type} [Fintype Ω]

/-- The weight of an event on a finite outcome space with weights `w` (its chance, when `w` is a law). -/
def prob (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ o ∈ Finset.univ.filter E, w o

/-- (helper) The weight of an event as a sum over all outcomes. -/
theorem prob_eq (w : Ω → ℝ) (E : Ω → Prop) : prob w E = ∑ o, if E o then w o else 0 := by
  unfold prob
  rw [Finset.sum_filter]

/-- (helper) An event is split by another into two parts whose weights add. -/
theorem prob_split (w : Ω → ℝ) (E R : Ω → Prop) :
    prob w E = prob w (fun o => R o ∧ E o) + prob w (fun o => ¬ R o ∧ E o) := by
  rw [prob_eq, prob_eq, prob_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hR : R o <;> by_cases hE : E o <;> simp [hR, hE]

/-- (helper) With nonnegative weights, a smaller event weighs less. -/
theorem prob_mono (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (E E' : Ω → Prop) (h : ∀ o, E o → E' o) :
    prob w E ≤ prob w E' := by
  rw [prob_eq, prob_eq]
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases hE : E o
  · simp [hE, h o hE]
  · by_cases hE' : E' o <;> simp [hE, hE', hw o]

/-- **A change confined by routing, under any route (Proposition 8.7, part 4, first form).** An outcome fixes the unit
of exposure, whether the enforcement point routes it to the changed part (`R`), whether the certified configuration
would harm on it (`H0`), and whether a harm occurs (`H`). A unit that is not routed harms only if the certified
configuration harms on it. If the certified configuration's chance of the harm on the units as they arrive is at most
its record `up`, a share `r` of the units is routed, and a routed unit harms with chance at most `u0`, then the
chance of the harm per unit is at most `up + r * u0`, whatever the route looks at. -/
theorem routed_any (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ)
    (hr : prob w R = r)
    (hkept : ∀ o, ¬ R o → H o → H0 o)
    (hrec : prob w H0 ≤ up)
    (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r) :
    prob w H ≤ up + r * u0 := by
  have hs := prob_split w H R
  have hm : prob w (fun o => ¬ R o ∧ H o) ≤ prob w H0 :=
    prob_mono w hw _ _ fun o ho => hkept o ho.1 ho.2
  linarith

/-- **A change confined by an independent route (Proposition 8.7, part 4, second form).** Under the premises of
`routed_any`, with `w` a law, if the route is independent of the certified configuration's outcome on the unit (the
chance that a unit is kept and the certified configuration harms on it is `(1 - r)` times that configuration's chance
of the harm), then the chance of the harm per unit is at most `(1 - r) * up + r * u0`, the paper's charge. -/
theorem routed_independent (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop)
    (r up u0 : ℝ)
    (hr : prob w R = r)
    (hkept : ∀ o, ¬ R o → H o → H0 o)
    (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
    (hrec : prob w H0 ≤ up)
    (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r) :
    prob w H ≤ (1 - r) * up + r * u0 := by
  have hs := prob_split w H R
  have hm : prob w (fun o => ¬ R o ∧ H o) ≤ prob w (fun o => ¬ R o ∧ H0 o) :=
    prob_mono w hw _ _ fun o ho => ⟨ho.1, hkept o ho.1 ho.2⟩
  have hr1 : r ≤ 1 := by
    rw [← hr, ← hw1]
    have := prob_mono w hw R (fun _ => True) (fun _ _ => trivial)
    simpa [prob_eq] using this
  have hk : (1 - r) * prob w H0 ≤ (1 - r) * up := mul_le_mul_of_nonneg_left hrec (by linarith)
  linarith

/-- **A route that selects exceeds the independent charge, and attains the other (control).** There are a law on four
outcomes and a route of share `1/2` that meet every premise of `routed_any` with `up = 1/10` and `u0 = 1/5`, in which
the chance of the harm per unit is `1/5`: above `(1 - r) * up + r * u0 = 3/20`, and equal to `up + r * u0`. (Half the
units carry the certified configuration's whole chance of the harm; the route keeps those and sends the others to the
changed part.) -/
theorem routed_selection_exceeds :
    ∃ (w : Fin 4 → ℝ) (R H0 H : Fin 4 → Prop),
      (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1 ∧ prob w R = 1 / 2 ∧
      (∀ o, ¬ R o → H o → H0 o) ∧ prob w H0 ≤ 1 / 10 ∧ prob w (fun o => R o ∧ H o) ≤ 1 / 5 * (1 / 2) ∧
      prob w H = 1 / 5 ∧ (1 - 1 / 2 : ℝ) * (1 / 10) + 1 / 2 * (1 / 5) < prob w H ∧
      prob w H = 1 / 10 + 1 / 2 * (1 / 5) := by
  refine ⟨![1 / 10, 2 / 5, 1 / 10, 2 / 5], fun o => o = 2 ∨ o = 3, fun o => o = 0, fun o => o = 0 ∨ o = 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o; fin_cases o <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · simp [prob_eq, Fin.sum_univ_four]; norm_num
  · intro o; fin_cases o <;> simp
  · simp [prob_eq, Fin.sum_univ_four]
  · simp [prob_eq, Fin.sum_univ_four]; norm_num
  · simp [prob_eq, Fin.sum_univ_four]; norm_num
  · simp [prob_eq, Fin.sum_univ_four]; norm_num
  · simp [prob_eq, Fin.sum_univ_four]; norm_num

/-! ## B. The amplification bound beyond finite trace sets (Proposition 8.7, part 1) -/

/-- **The amplification bound on a countable set of traces (Proposition 8.7, part 1).** On a countable set of traces
in which every single trace is an event, if the law `P` gives each trace at most `K` times its chance under `P0`,
every event has chance at most `K` times its chance under `P0`, and at most `1`. -/
theorem amplification_countable {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (P P0 : Measure τ) [IsProbabilityMeasure P] (K : ℝ≥0∞) (hK : ∀ t, P {t} ≤ K * P0 {t}) (H : Set τ) :
    P H ≤ min 1 (K * P0 H) := by
  have hm : MeasurableSet H := (Set.to_countable H).measurableSet
  refine le_min prob_le_one ?_
  rw [← Measure.tsum_indicator_apply_singleton P H hm, ← Measure.tsum_indicator_apply_singleton P0 H hm,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun t => ?_
  by_cases ht : t ∈ H <;> simp [Set.indicator, ht, hK t]

/-- **The amplification bound from a density (Proposition 8.7, part 1, general traces).** On any measurable space of
traces, a law with density `f` with respect to `P0`, where `f ≤ K` almost surely under `P0`, gives every event at
most `K` times its chance under `P0`. -/
theorem amplification_density {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K : ℝ≥0∞)
    (hfK : ∀ᵐ t ∂P0, f t ≤ K) (H : Set τ) (hH : MeasurableSet H) :
    (P0.withDensity f) H ≤ K * P0 H := by
  rw [withDensity_apply _ hH]
  calc ∫⁻ t in H, f t ∂P0 ≤ ∫⁻ _ in H, K ∂P0 := lintegral_mono_ae (ae_restrict_of_ae hfK)
    _ = K * P0 H := setLIntegral_const H K

/-- **A ratio on single traces is not enough when traces are not atoms (control).** There are two laws on the real
line under which every single trace has chance `0`, so that the per-trace premise holds with `K = 1`, and an event
with chance `1` under the first and `0` under the second. -/
theorem singleton_ratio_insufficient :
    ∃ (P P0 : Measure ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure P0 ∧ (∀ t, P {t} ≤ 1 * P0 {t}) ∧
      ∃ H : Set ℝ, MeasurableSet H ∧ P H = 1 ∧ P0 H = 0 := by
  have hd : Set.Icc (0 : ℝ) 1 ∩ Set.Icc 2 3 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1.2, h.2.1]
  refine ⟨volume.restrict (Set.Icc (0 : ℝ) 1), volume.restrict (Set.Icc (2 : ℝ) 3), ⟨?_⟩, ⟨?_⟩, ?_,
    Set.Icc 0 1, measurableSet_Icc, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  · rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  · intro t
    have h0 : volume.restrict (Set.Icc (0 : ℝ) 1) {t} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
    rw [h0]
    exact bot_le
  · rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num
  · rw [Measure.restrict_apply measurableSet_Icc, hd, measure_empty]

/-! ## C. The carried record for traces of any kind (Proposition 8.7, part 2) -/

/-- **A record carried at a certified ratio, from a density (Proposition 8.7, part 2, general traces).** If the
changed configuration's law has density `f ≤ K` (almost surely) with respect to the certified configuration's law
`P0`, the certified configuration's chance of the harm `H` is at most its record `up`, and the no-record bound `u0`
holds for the changed configuration, then the changed configuration's chance of the harm is at most
`min u0 (K * up)`. -/
theorem record_carry_density {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞)
    (hfK : ∀ᵐ t ∂P0, f t ≤ K) (H : Set τ) (hH : MeasurableSet H) (hrec : P0 H ≤ up)
    (hnone : (P0.withDensity f) H ≤ u0) :
    (P0.withDensity f) H ≤ min u0 (K * up) := by
  exact le_min hnone ((amplification_density P0 f K hfK H hH).trans (by gcongr))

/-- **Proposition 8.7, part 2, in the round, on the chances of the harm (traces of any kind).** As
`Veil.Levers.record_carry_round`, with the trace space taken out. One round: parties `ι`, exposures `e ≥ 0`, an
adversary holding a set `A` of at most `m ≤ n` parties, whose harm per unit of exposure `d p` is at most the deliberate
charge `c ≥ 0`. For a party `p` outside `A`, `x p` is the changed configuration's chance of the harm per unit of
exposure and `x0 p` the certified configuration's, with `x p ≤ K * x0 p` (the conclusion of part 1 in whichever form the
traces allow: `Veil.Levers.amplification` for a finite set, `amplification_countable`, `amplification_density`),
`x0 p ≤ u p` (the record) and `x p ≤ u0` (the no-record bound). Then the round's harm is at most the certified hazard
with the carried charge `min u0 (K * u p)` in the non-deliberate term and the deliberate term `c * Top_m(e)` unchanged.
-/
theorem record_carry_round_events {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (c K u0 : ℝ) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p)
    (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c)
    (hK : ∀ p, p ∉ A → x p ≤ K * x0 p)
    (hrec : ∀ p, p ∉ A → x0 p ≤ u p) (hnone : ∀ p, p ∉ A → x p ≤ u0) :
    ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
      Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  obtain ⟨B, hAB, hB⟩ := Finset.exists_superset_card_eq hA hm
  have h1 : ∑ p ∈ A, d p * e p ≤ c * Veil.topSum m e := by
    calc ∑ p ∈ A, d p * e p ≤ ∑ p ∈ A, c * e p :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hd p hp) (he p)
      _ = c * ∑ p ∈ A, e p := (Finset.mul_sum A e c).symm
      _ ≤ c * ∑ p ∈ B, e p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hAB fun p _ _ => he p) hc
      _ ≤ c * Veil.topSum m e := mul_le_mul_of_nonneg_left (Veil.le_topSum m e B hB) hc
  have h2 : ∑ p ∈ Finset.univ \ A, x p * e p ≤ ∑ p, min u0 (K * u p) * e p := by
    calc ∑ p ∈ Finset.univ \ A, x p * e p ≤ ∑ p ∈ Finset.univ \ A, min u0 (K * u p) * e p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpA : p ∉ A := (Finset.mem_sdiff.mp hp).2
          exact mul_le_mul_of_nonneg_right
            (le_min (hnone p hpA) ((hK p hpA).trans (mul_le_mul_of_nonneg_left (hrec p hpA) hK0))) (he p)
      _ ≤ ∑ p, min u0 (K * u p) * e p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
            mul_nonneg (le_min hu0 (mul_nonneg hK0 (hu p))) (he p)
  unfold Veil.hazard
  linarith

end

end Veil.Routing
