/-
veil: release 56, a level that can grow by itself (Proposition 11.25) and a ledger of expected numbers
(Proposition 11.15(d)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GrowingLevel.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Recovering

/-!
# Veil.GrowingLevel: a level of harm that can grow by itself

Copies that copy, an outbreak, and a run on a bank add to themselves. The level after a round is `f t ω` of the level
before it. The maps `f t` are random, independent over the rounds, of one law, nondecreasing, and continuous from the
left; a map holds the round's recovery, its growth, and the constant work, with nothing refused. Levels are nonnegative
numbers (`ℝ≥0`) in parts (a) and (b), and real numbers in part (c).

1. `block_lemma`, the lemma that Section 11 uses for every certainty: events decided within blocks, whose chances given
   the past before the block have an infinite sum, occur infinitely often almost surely; `no_block_chance_le`, the
   chance that none of them occurs in `n` blocks.
2. Part (a): `never_exceeds`. Part (b): `certain_to_exceed`, by `ladder` (finitely many steps of positive chance lead
   past the threshold; it is here that continuity from the left is used). `crossing_keeps_a_chance`: the same from a
   level `b` instead of from an empty one, with one chance and no certainty; `growth_crosses` and
   `multiplied_level_crosses`: with growth possible at every level above zero, constant work of any size crosses.
   `shrinking_case` and `weakening_case`: the criterion for Propositions 11.21 and 11.20; `worked_doubling`.
3. Part (c): `crossing_chance_le`, for levels that depend on each other in any way; `charge_by_the_unit`, the case
   `κ = 1`.
4. Proposition 11.15(d): `expected_ledger` and, for all time, `expected_ledger_all_time`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.GrowingLevel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The block lemma -/

/-- **The block lemma (Section 11).** `F i` is the past before block `i`, and the event `A i` is decided within block
`i`. If, given every past before the block, `A i` has chance at least `c i ≥ 0`, and the `c i` have an infinite sum,
then almost surely infinitely many of the events occur. It is the second Borel–Cantelli lemma given the past. -/
theorem block_lemma [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (c : ℕ → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : ¬ Summable c)
    (h : ∀ i, ∀ᵐ ω ∂μ, c i ≤ (μ⟦A i|F i⟧) ω) : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, ω ∈ A i := by
  sorry

/-- **How soon (Section 11, with the block lemma).** The chance that none of the events occurs in the `n` blocks from
block `j` on is at most the product of the `1 − c i`, and so at most the exponential of minus their sum. -/
theorem no_block_chance_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (c : ℕ → ℝ) (h : ∀ i, ∀ᵐ ω ∂μ, c i ≤ (μ⟦A i|F i⟧) ω) (j n : ℕ) :
    μ.real (⋂ i ∈ range n, (A (j + i))ᶜ) ≤ ∏ i ∈ range n, (1 - c (j + i)) ∧
      ∏ i ∈ range n, (1 - c (j + i)) ≤ Real.exp (-∑ i ∈ range n, c (j + i)) := by
  sorry

/-! ### 2. Never, or certainly (parts (a) and (b)) -/

/-- (definition) The level after `t` rounds: from `X₀`, each round's map in turn. -/
def level (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) : ℕ → Ω → ℝ≥0
  | 0, ω => X₀ ω
  | t + 1, ω => f t ω (level f X₀ t ω)

/-- **Never (Proposition 11.25(a)).** If the start is at most `y` and `f y ≤ y` almost surely, then almost surely the
level never exceeds `y`. The rounds may depend on each other: only the common law and the order of each map are used.
-/
theorem never_exceeds (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hmono : ∀ t ω, Monotone (f t ω))
    (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (y : ℝ≥0) (hX₀ : ∀ ω, X₀ ω ≤ y) (hy : ∀ᵐ ω ∂μ, f 0 ω y ≤ y) :
    ∀ᵐ ω ∂μ, ∀ t, level f X₀ t ω ≤ y := by
  sorry

omit mΩ in
/-- (helper) If in `N` rounds in a row the maps take each `a i` above `a (i + 1)`, a level that starts at or above `a
0` stands at or above `a i` after `i` of them. -/
theorem run_climbs (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hmono : ∀ t ω, Monotone (f t ω)) (a : ℕ → ℝ≥0) (N s : ℕ)
    (ω : Ω) (hs : a 0 ≤ level f X₀ s ω) (h : ∀ i < N, a (i + 1) < f (s + i) ω (a i)) :
    ∀ i ≤ N, a i ≤ level f X₀ (s + i) ω := by
  sorry

/-- (helper) From `b`, if no level in `[b, x]` is kept almost surely, finitely many steps of positive chance lead past
`x`. The supremum of the levels so reached cannot lie at or below `x`: from it some step of positive chance goes
strictly higher, and continuity from the left gives that step to a level just below it. -/
theorem ladder (f₀ : Ω → ℝ≥0 → ℝ≥0) (hcont : ∀ ω y, ContinuousWithinAt (f₀ ω) (Set.Iic y) y) (b x : ℝ≥0)
    (hno : ∀ y, b ≤ y → y ≤ x → ¬ ∀ᵐ ω ∂μ, f₀ ω y ≤ y) :
    ∃ (N : ℕ) (a : ℕ → ℝ≥0), a 0 = b ∧ x < a N ∧ ∀ i < N, μ {ω | a (i + 1) < f₀ ω (a i)} ≠ 0 := by
  sorry

/-- **Certainly (Proposition 11.25(b)).** The maps are independent, of one law, nondecreasing, and continuous from the
left. If no `y ≤ x` has `f y ≤ y` almost surely, then from every start, a random one included, the level almost surely
exceeds `x` in infinitely many rounds. -/
theorem certain_to_exceed (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (f t))
    (hind : iIndepFun f μ) (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (hmono : ∀ t ω, Monotone (f t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (f t ω) (Set.Iic y) y) (x : ℝ≥0)
    (hno : ∀ y ≤ x, ¬ ∀ᵐ ω ∂μ, f 0 ω y ≤ y) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level f X₀ t ω := by
  sorry

/-- **A crossing keeps a chance (after Proposition 11.25).** From a level of at least `b`, if no `y` in `[b, x]` has `f
y ≤ y` almost surely, the level exceeds `x` at some time with positive chance. With maps that hold no work this is a
gate that refuses everything once something is out. -/
theorem crossing_keeps_a_chance (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0)
    (hind : iIndepFun f μ) (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (hmono : ∀ t ω, Monotone (f t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (f t ω) (Set.Iic y) y) (b x : ℝ≥0) (hX₀ : ∀ ω, b ≤ X₀ ω)
    (hgrow : ∀ y, b ≤ y → y ≤ x → ¬ ∀ᵐ ω ∂μ, f 0 ω y ≤ y) : 0 < μ {ω | ∃ t, x < level f X₀ t ω} := by
  sorry

/-- **Growth at every level (after Proposition 11.25).** `g t` is what a round leaves of a level when no work is
admitted, and growth is possible at every level above zero: no `y` in `(0, x]` has `g y ≤ y` almost surely. Then
constant work that adds any `b > 0` a round takes the level above `x` in infinitely many rounds, almost surely. -/
theorem growth_crosses (g : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (g t)) (hind : iIndepFun g μ)
    (hlaw : ∀ t, IdentDistrib (g t) (g 0) μ μ) (hmono : ∀ t ω, Monotone (g t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (g t ω) (Set.Iic y) y) (b x : ℝ≥0) (hb : 0 < b)
    (hgrow : ∀ y, 0 < y → y ≤ x → ¬ ∀ᵐ ω ∂μ, g 0 ω y ≤ y) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level (fun t ω y => g t ω y + b) X₀ t ω := by
  sorry

/-- **A level that is multiplied (after Proposition 11.25).** Each round multiplies the level by `M t` and adds `b >
0`. If `M t` exceeds one with positive chance, the level almost surely exceeds every `x` in infinitely many rounds,
however small `M t` is on average. -/
theorem multiplied_level_crosses (M : ℕ → Ω → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (M t)) (hind : iIndepFun M μ)
    (hlaw : ∀ t, IdentDistrib (M t) (M 0) μ μ) (hgrow : ¬ ∀ᵐ ω ∂μ, M 0 ω ≤ 1) (b x : ℝ≥0) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level (fun t ω y => M t ω * y + b) X₀ t ω := by
  sorry

/-- **Proposition 11.21 is a case.** For the maps `y ↦ (1 − ϱ) y + A`, with `A` the round's random addition (`ν e`
there), some level in `[0, x]` is kept almost surely exactly when `A ≤ ϱ x` almost surely. -/
theorem shrinking_case (ϱ x : ℝ) (hϱ0 : 0 ≤ ϱ) (hx : 0 ≤ x) (A : Ω → ℝ) :
    (∃ y ∈ Set.Icc 0 x, ∀ᵐ ω ∂μ, (1 - ϱ) * y + A ω ≤ y) ↔ ∀ᵐ ω ∂μ, A ω ≤ ϱ * x := by
  sorry

/-- **Proposition 11.20 is a case.** For the map `y ↦ y − r y + c`, some level in `[0, x]` is kept exactly when
recovery at some level there is at least the constant work `c`. -/
theorem weakening_case (r : ℝ → ℝ) (c x : ℝ) :
    (∃ y ∈ Set.Icc 0 x, y - r y + c ≤ y) ↔ ∃ y ∈ Set.Icc 0 x, c ≤ r y := by
  sorry

/-- **The figures after Proposition 11.25.** A level that halves in nine rounds of ten and doubles in the tenth shrinks
by 35 percent a round on average. With `1/1000` of the threshold added a round, ten doublings in a row carry it from
empty past the threshold, and nine do not. -/
theorem worked_doubling : (9 / 10 : ℝ) * (1 / 2) + 1 / 10 * 2 = 1 - 35 / 100 ∧
    (fun y : ℝ => 2 * y + 1 / 1000)^[10] 0 = 1023 / 1000 ∧ (1 : ℝ) < 1023 / 1000 ∧
      (fun y : ℝ => 2 * y + 1 / 1000)^[9] 0 < 1 := by
  sorry

/-! ### 3. The chance of a crossing (part (c)) -/

/-- (helper) A bounded factor that the past fixes passes through the conditional expectation, under the integral. -/
theorem integral_mul_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z f : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (hf : Integrable f μ) :
    ∫ ω, Z ω * f ω ∂μ = ∫ ω, Z ω * (μ[f|m]) ω ∂μ := by
  sorry

/-- (helper) One round of part (c): a factor with conditional mean at most one does not raise the mean of what the past
fixes, and an addition with conditional mean at most `β` adds at most `β`. -/
theorem one_round {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (Z I M B : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (hI : StronglyMeasurable[m] I) (C : ℝ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZC : ∀ ω, |Z ω| ≤ C) (hI0 : ∀ ω, 0 ≤ I ω) (hI1 : ∀ ω, |I ω| ≤ 1) (hMi : Integrable M μ) (hBi : Integrable B μ)
    (hM : ∀ᵐ ω ∂μ, (μ[M|m]) ω ≤ 1) (β : ℝ) (hβ : 0 ≤ β) (hB : ∀ᵐ ω ∂μ, (μ[B|m]) ω ≤ β) :
    Integrable (fun ω => Z ω * M ω + I ω * B ω) μ ∧ ∫ ω, (Z ω * M ω + I ω * B ω) ∂μ ≤ ∫ ω, Z ω ∂μ + β := by
  sorry

/-- **The chance of a crossing (Proposition 11.25(c)).** The level `X` is known at each round's opening, and `X (t + 1)
≤ M t X t + B t`. The rounds may depend on each other in any way. If for some `κ` in `(0, 1]` the conditional mean of
`M t ^ κ` is at most one and that of `B t ^ κ` at most `β t`, with a finite sum of the `β t` (without one the bound
says nothing), the chance that the level ever reaches `x` is at most `(x₀ ^ κ + Σ β t) / x ^ κ`. -/
theorem crossing_chance_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable[F t] (X t)) (hX0 : ∀ t ω, 0 ≤ X t ω) (hM0 : ∀ t ω, 0 ≤ M t ω) (hB0 : ∀ t ω, 0 ≤ B t ω)
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ : κ ∈ Set.Ioc (0 : ℝ) 1)
    (hMi : ∀ t, Integrable (fun ω => M t ω ^ κ) μ) (hBi : ∀ t, Integrable (fun ω => B t ω ^ κ) μ)
    (hM : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω => M t ω ^ κ|F t]) ω ≤ 1) (β : ℕ → ℝ)
    (hB : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω => B t ω ^ κ|F t]) ω ≤ β t) (hβ : Summable β) (x₀ x : ℝ) (hx₀ : ∀ ω, X 0 ω = x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ ENNReal.ofReal ((x₀ ^ κ + ∑' t, β t) / x ^ κ) := by
  sorry

/-- **A charge by the unit (after Proposition 11.25, `κ = 1`).** Where the level does not grow on average and a unit of
work adds at most `ν` on average, the work `e t` costs `ν / x` a unit: the chance that the level ever reaches `x` is at
most `x₀ / x + (ν / x) Σ e t`. -/
theorem charge_by_the_unit [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable[F t] (X t)) (hX0 : ∀ t ω, 0 ≤ X t ω) (hM0 : ∀ t ω, 0 ≤ M t ω) (hB0 : ∀ t ω, 0 ≤ B t ω)
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (hMi : ∀ t, Integrable (M t) μ)
    (hBi : ∀ t, Integrable (B t) μ) (hM : ∀ t, ∀ᵐ ω ∂μ, (μ[M t|F t]) ω ≤ 1) (ν : ℝ) (e : ℕ → ℝ) (he : Summable e)
    (hB : ∀ t, ∀ᵐ ω ∂μ, (μ[B t|F t]) ω ≤ ν * e t) (x₀ x : ℝ) (hx₀ : ∀ ω, X 0 ω = x₀) (hx : 0 < x) :
    μ {ω | ∃ t, x ≤ X t ω} ≤ ENNReal.ofReal (x₀ / x + ν / x * ∑' t, e t) := by
  sorry

/-! ### 4. A ledger of expected numbers (Proposition 11.15(d)) -/

/-- **Frequent injuries (Proposition 11.15(d)).** `N t` is the number of serious injuries of round `t`, `G t` that the
certificates hold at its opening, and `a t` its allotment, which may depend on the history. If at each history at which
the certificates hold the allotment bounds the expected number in that round, and the allotments through `T` sum to at
most `ε₂` on every path, the expected number by `T`, counted in the rounds that open with the certificates holding, is
at most `ε₂`. `ε₂` may exceed one. -/
theorem expected_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (N : ℕ → Ω → ℝ) (hN : ∀ t, Integrable (N t) μ) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t ω, 0 ≤ a t ω) (T : ℕ)
    (hround : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ[N t|F t]) ω ≤ a t ω) (ε₂ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ ε₂) :
    ∫ ω, ∑ t ∈ range T, (G t).indicator (N t) ω ∂μ ≤ ε₂ := by
  sorry

/-- **Frequent injuries, for all time (Proposition 11.15(d)).** If the allotments through every `T` sum to at most
`ε₂`, the expected number over all rounds that open with the certificates holding is at most `ε₂`. -/
theorem expected_ledger_all_time [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (N : ℕ → Ω → ℝ) (hN : ∀ t, Integrable (N t) μ) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (a : ℕ → Ω → ℝ) (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t ω, 0 ≤ a t ω)
    (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ[N t|F t]) ω ≤ a t ω) (ε₂ : ℝ)
    (hsum : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ ε₂) :
    ∫⁻ ω, ∑' t, ENNReal.ofReal ((G t).indicator (N t) ω) ∂μ ≤ ENNReal.ofReal ε₂ := by
  sorry

end Veil.GrowingLevel
