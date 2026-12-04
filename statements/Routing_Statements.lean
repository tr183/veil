/-
veil: a record carried at a certified ratio, on any trace space (Proposition 8.7, parts 1, 2 and 4). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Routing.lean` repeats every definition and statement word for word.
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
  sorry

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
  sorry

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
  sorry

/-! ## B. The amplification bound beyond finite trace sets (Proposition 8.7, part 1) -/

/-- **The amplification bound on a countable set of traces (Proposition 8.7, part 1).** On a countable set of traces
in which every single trace is an event, if the law `P` gives each trace at most `K` times its chance under `P0`,
every event has chance at most `K` times its chance under `P0`, and at most `1`. -/
theorem amplification_countable {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (P P0 : Measure τ) [IsProbabilityMeasure P] (K : ℝ≥0∞) (hK : ∀ t, P {t} ≤ K * P0 {t}) (H : Set τ) :
    P H ≤ min 1 (K * P0 H) := by
  sorry

/-- **The amplification bound from a density (Proposition 8.7, part 1, general traces).** On any measurable space of
traces, a law with density `f` with respect to `P0`, where `f ≤ K` almost surely under `P0`, gives every event at
most `K` times its chance under `P0`. -/
theorem amplification_density {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K : ℝ≥0∞)
    (hfK : ∀ᵐ t ∂P0, f t ≤ K) (H : Set τ) (hH : MeasurableSet H) :
    (P0.withDensity f) H ≤ K * P0 H := by
  sorry

/-- **A ratio on single traces is not enough when traces are not atoms (control).** There are two laws on the real
line under which every single trace has chance `0`, so that the per-trace premise holds with `K = 1`, and an event
with chance `1` under the first and `0` under the second. -/
theorem singleton_ratio_insufficient :
    ∃ (P P0 : Measure ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure P0 ∧ (∀ t, P {t} ≤ 1 * P0 {t}) ∧
      ∃ H : Set ℝ, MeasurableSet H ∧ P H = 1 ∧ P0 H = 0 := by
  sorry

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
  sorry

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
  sorry

end

end Veil.Routing
