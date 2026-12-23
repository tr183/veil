/-
veil: release 57, a unit that persists: the exact constant of its floor, and factors that change from round to round
(Proposition 10.19(a) and the text after it). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/UnitsPersist.lean` repeats every statement word for word.
Helper lemmas carry docstrings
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
  sorry

/-- **The floor is at least half of the smaller opening (Proposition 10.19(a)).**
`γ min(s, λ) D / 2 ≤ γ D · s λ / (s + λ)`. -/
theorem half_min_le (γ s lam D : ℝ) (hγD : 0 ≤ γ * D) (hs : 0 ≤ s) (hl : 0 ≤ lam) :
    γ * min s lam * D / 2 ≤ twoRouteFloor γ s lam D := by
  sorry

/-- **The floor is at most the smaller opening (after Proposition 10.19).** So its sum is finite where that of
`γ min(s, λ) D` is. -/
theorem floor_le_min (γ s lam D : ℝ) (hγD : 0 ≤ γ * D) (hs : 0 ≤ s) (hl : 0 ≤ lam) :
    twoRouteFloor γ s lam D ≤ γ * min s lam * D := by
  sorry

/-- (helper) A conditional chance is at most one. -/
theorem hazard_le_one [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (t : ℕ) : ∀ᵐ ω ∂μ, hazard μ F G t ω ≤ 1 := by
  sorry

/-- (helper) Floors on the chance of a harm given every history free of harm, which need not be at most one: the
chance that `T` rounds are free of harm is at most `exp(−∑_{t<T} q_t)`, and at most the product where every floor is
at most one; and a harm is certain when the floors have no finite sum. -/
theorem floors_certain [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q t ≤ hazard μ F G t ω) :
    ((∀ t, q t ≤ 1) → ∀ T, μ.real (Free G T) ≤ ∏ t ∈ range T, (1 - q t)) ∧
      (∀ T, μ.real (Free G T) ≤ Real.exp (-∑ t ∈ range T, q t)) ∧
      (¬ Summable q → μ {ω | ∀ t, ω ∉ G t} = 0) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **What the floors may add up to (after Proposition 10.19).** If the chance that a severe harm ever comes is at
most `δ < 1`, floors on the round's chance given every history free of harm have a finite sum, at most `−ln(1 − δ)`.
-/
theorem floors_sum_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q t ≤ hazard μ F G t ω) (δ : ℝ) (hδ : δ < 1)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ δ) : Summable q ∧ ∑' t, q t ≤ -Real.log (1 - δ) := by
  sorry

/-- **Floors that fall by a constant factor (after Proposition 10.19).** If the floor of round `t` is `q₀ r ^ t` and
the chance that a severe harm ever comes is at most `δ`, then `r ≤ 1 − q₀ / (−ln(1 − δ))`. -/
theorem must_fall [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (q₀ r : ℝ) (hq₀ : 0 < q₀) (hr0 : 0 ≤ r)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → q₀ * r ^ t ≤ hazard μ F G t ω) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ δ) : r ≤ 1 - q₀ / -Real.log (1 - δ) := by
  sorry

/-- (helper) `−ln(99/100)` to eight places. -/
theorem log_bounds : 1005033 / 100000000 ≤ -Real.log (1 - 1 / 100) ∧ -Real.log (1 - 1 / 100) ≤ 1005034 / 100000000 := by
  sorry

/-- **The worked figure after Proposition 10.19.** From a floor of `5 × 10⁻⁶`, falling by a constant factor, to keep
the chance of a severe harm ever within `1/100` the floors must have halved by round `1,393` (`3.8` years if a round
is a day). -/
theorem worked_halving [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F (t + 1)] (G t)) (r : ℝ) (hr0 : 0 ≤ r)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Free G t → 5 / 1000000 * r ^ t ≤ hazard μ F G t ω)
    (hever : μ.real {ω | ∃ t, ω ∈ G t} ≤ 1 / 100) : r ^ 1393 ≤ 1 / 2 := by
  sorry

/-- **The figure is exact in whole rounds.** At the factor `0.9995025` the floors add up to no more than
`−ln(99/100)`, and after `1,392` rounds more than half of the first floor is left. -/
theorem worked_halving_sharp :
    ∑' t : ℕ, 5 / 1000000 * (9995025 / 10000000 : ℝ) ^ t ≤ -Real.log (1 - 1 / 100) ∧
      1 / 2 < (9995025 / 10000000 : ℝ) ^ 1392 := by
  sorry

/-- **The worked floors after Proposition 10.19.** With `γ = 1/1000`, `s = 1/100`, and `D = 1`, any leak `λ ≥ s` gives
a floor of at least `5 × 10⁻⁶`, and `λ = 1` gives `1/101,000`, or `9.9 × 10⁻⁶`. -/
theorem worked_floor :
    (∀ lam : ℝ, 1 / 100 ≤ lam → 5 / 1000000 ≤ twoRouteFloor (1 / 1000) (1 / 100) lam 1) ∧
      twoRouteFloor (1 / 1000) (1 / 100) 1 1 = 1 / 101000 := by
  sorry

/-- **Neither opening need close for good (Proposition 10.19(a)).** There are `s_t` and `λ_t` in `(0, 1]` whose
smaller one has a finite sum, while each of the two is fully open in rounds without end. -/
theorem neither_need_close :
    ∃ s lam : ℕ → ℝ, (∀ t, 0 < s t ∧ s t ≤ 1) ∧ (∀ t, 0 < lam t ∧ lam t ≤ 1) ∧ Summable (fun t => min (s t) (lam t)) ∧
      (∀ a, ∃ t ≥ a, s t = 1) ∧ ∀ a, ∃ t ≥ a, lam t = 1 := by
  sorry

end Veil.UnitsPersist
