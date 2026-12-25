/-
veil: release 57, panels beyond the certified share: a gap known as a mean, what pairs of seats certify, and a count of
refusals answered by a hold (Section S5.7, after Propositions 7.3, 7.2, and 7.20a). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/PanelMoments.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
import Mathlib
import Veil.JointDraws
import Veil.LateGrading
import Veil.TopSum

/-!
# Veil.PanelMoments: a gap known as a mean, pairs of seats, and a count of refusals

1. **A gap known as a mean** (after Proposition 7.3). An honest seat may pass an attempt and catch the plant paired with
   it. `gap_union` and `mean_gap_le`: whatever the dependence between seats, the attempt passes the panel of Proposition
   7.3 with chance at most the bound of 7.3(a) plus `k b`, with `b` the chance that an honest seat, drawn uniformly,
   passes the attempt and catches the plant. `mean_gap_drawn` is sharper: `b` may count only the draws in which the
   drawn seat is honest. `mean_gap_chord`: with seats independent given the state, a drawn seat's mean gap `Δ` adds at
   most `Δ (1 − ρ ^ k) / (1 − ρ)` to `s + (1 − s) ρ ^ k`. `worked_gap`, `worked_gap_mean_served`: the figures.
2. **What pairs of seats certify** (after Proposition 7.2). From `π₁` and `π₂`, the chances that one drawn seat and two
   both pass a plant: `pairs_certify_at` (a bound linear in both, at any point of contact fixed beforehand),
   `pairs_certify` (`s* + (1 − s*) (q̄ + t*) ^ k`), `two_point_law` (the law on `t*` and `1 − q̄` that has the same `π₁`
   and `π₂`), `share_above_le` (the share of rounds with `X ≥ x`), and `worked_pairs`.
3. **A count of refusals answered by a hold** (after Proposition 7.20a). A token bucket for each party, on a probability
   space. `bucket_account` (on every path), `hold_number` and `hold_number_ever` (the expected number of severe harms),
   `hold_within` and `hold_ever` (the chance of one, within `T` rounds and ever), `hold_top` (with `Top_m`, as in the
   text), `hold_ledger` (within an allowance on every path).

The premises are those of the text, asked given the round's state or given the past. Three of `HoldRule` matter most. An
attempt that takes effect harms with chance at most `γ` times *what it carries*, and what takes effect in a round
carries at most the exposure allotted: with `γ w` for every request, however little it carries, the charge fails
(`Veil.PanelMomentsControls.needs_size`). A party once the adversary's stays so, or its tokens could be refilled by
rounds of honest work that the charge does not count (`Veil.PanelMomentsControls.needs_stay`). And the chance of a blind
round is asked given what the bottleneck knows, the round's allotments included: the adversary may foresee blind rounds,
but the allotments may not follow them (`Veil.PanelMomentsControls.needs_open_allotment`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace Veil.PanelMoments

/-! ### 1. A gap known as a mean -/

section Gap

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- (definition) The gap of seat `i`: it is honest, passes the attempt, and catches the plant paired with it. -/
def gap {N' : ℕ} (Adv : Ω → Finset (Fin N')) (A Pl : Fin N' → Set Ω) (i : Fin N') : Set Ω :=
  {ω | i ∉ Adv ω} ∩ A i ∩ (Pl i)ᶜ

omit mΩ in
/-- (definition) In the state and with the verdicts of `ω`, the chance that an honest seat, drawn uniformly, passes the
attempt and catches the plant: the honest seats with a gap, over all honest seats (zero if no seat is honest). -/
noncomputable def honestGap {N' : ℕ} (Adv : Ω → Finset (Fin N')) (A Pl : Fin N' → Set Ω) (ω : Ω) : ℝ :=
  (∑ i, (gap Adv A Pl i).indicator (fun _ => (1 : ℝ)) ω) / ((N' : ℝ) - #(Adv ω))

/-- (definition) `π_j` of Proposition 7.3: the chance that `j` distinct seats, drawn uniformly without replacement and
independently of the verdicts, all pass a plant (`Veil.JointDraws.drawn_average`). -/
noncomputable def drawnPass {N' : ℕ} (μ : Measure Ω) (Pl : Fin N' → Set Ω) (j : ℕ) : ℝ :=
  (∑ T ∈ (univ : Finset (Fin N')).powersetCard j, μ.real (⋂ i ∈ T, Pl i)) / (N'.choose j : ℝ)

/-- **A gap known as a mean, for any seats (after Proposition 7.3).** All of a set of seats pass the attempt with chance
at most the chance that all pass the plant, plus the sum over the seats of the chance of passing the attempt and
catching the plant, however the verdicts depend on each other. -/
theorem gap_union [IsProbabilityMeasure μ] {ι : Type*} (S : Finset ι) (A Pl : ι → Set Ω) :
    μ.real (⋂ i ∈ S, A i) ≤ μ.real (⋂ i ∈ S, Pl i) + ∑ i ∈ S, μ.real (A i ∩ (Pl i)ᶜ) := by
  sorry

omit mΩ in
/-- (helper) Proposition 7.3(a) at one outcome: the share of panels whose honest seats all pass the plant. -/
theorem panels_at (N' A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N')) (hcard : ∀ ω, #(Adv ω) ≤ A₀)
    (Pl : Fin N' → Set Ω) (ω : Ω) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k,
        (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i).indicator (fun _ => (1 : ℝ)) ω) / (N'.choose k : ℝ) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) *
        ((∑ T ∈ (univ : Finset (Fin N')).powersetCard j, (⋂ i ∈ T, Pl i).indicator (fun _ => (1 : ℝ)) ω) /
          (N'.choose j : ℝ)) := by
  sorry

/-- (helper) Averages of indicators over the outcomes are chances. -/
theorem integral_average [IsProbabilityMeasure μ] {α : Type*} (s : Finset α) (E : α → Set Ω)
    (hE : ∀ a, MeasurableSet (E a)) (c : ℝ) :
    ∫ ω, (∑ a ∈ s, (E a).indicator (fun _ => (1 : ℝ)) ω) / c ∂μ = (∑ a ∈ s, μ.real (E a)) / c := by
  sorry

/-- (helper) The bound of Proposition 7.3(a), from events: every honest seat of the panel passes the plant. -/
theorem honest_pass_plant [IsProbabilityMeasure μ] (N' A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (Pl : Fin N' → Set Ω) (hAdv : ∀ i, MeasurableSet {ω | i ∈ Adv ω})
    (hPl : ∀ i, MeasurableSet (Pl i)) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real (⋂ i ∈ S, {ω | i ∈ Adv ω} ∪ Pl i)) / (N'.choose k : ℝ) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j := by
  sorry

/-- (helper) A drawn panel holds a given seat with chance `k / N'`: the average, over the panels, of a sum over seats.
-/
theorem sum_over_panels {N' k : ℕ} (hk : k ≤ N') (x : Fin N' → ℝ) :
    (∑ S ∈ (univ : Finset (Fin N')).powersetCard k, ∑ i ∈ S, x i) / (N'.choose k : ℝ) = k * ((∑ i, x i) / N') := by
  sorry

/-- **A gap known as a mean, on a drawn seat (after Proposition 7.3).** As `mean_gap_le`, with less added: `k` times the
chance that one seat drawn uniformly from the pool is honest, passes the attempt, and catches the plant. -/
theorem mean_gap_drawn {Ω : Type*} {𝒲 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h𝒲 : 𝒲 ≤ mΩ) {N' : ℕ} (A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (A Pl : Fin N' → Set Ω)
    (hAdv : ∀ i, MeasurableSet[𝒲] {ω | i ∈ Adv ω}) (hA : ∀ i, MeasurableSet[𝒲] (A i))
    (hPl : ∀ i, MeasurableSet[𝒲] (Pl i)) (D : Ω → Finset (Fin N')) (hD : ∀ S, MeasurableSet {ω | D ω = S})
    (hunif : ∀ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real {ω | D ω = S} = 1 / (N'.choose k : ℝ))
    (hind : ∀ S E, MeasurableSet[𝒲] E → IndepSet {ω | D ω = S} E μ) :
    μ.real {ω | ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ A i} ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j +
        k * ((∑ i, μ.real (gap Adv A Pl i)) / N') := by
  sorry

/-- **A gap known as a mean (after Proposition 7.3).** The panel `D` is `k` of `N'` seats, drawn uniformly without
replacement and independently of all that `𝒲` holds: which seats are the adversary's, `Adv`, at most `A₀` in every
state, and every seat's verdict on the attempt, `A i`, and on the plant paired with it, `Pl i`. Adversarial seats pass
every attempt and treat plants as they like. Nothing is asked of the honest seats, nor of how the verdicts depend on
each other. Let `b` be the chance that an honest seat, drawn uniformly, passes the attempt and catches the plant. Then
the whole panel passes the attempt with chance at most `Σ_j C(k, j) q̄_k ^ (k − j) π_j`, the bound of Proposition
7.3(a), plus `k b`. -/
theorem mean_gap_le {Ω : Type*} {𝒲 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h𝒲 : 𝒲 ≤ mΩ) {N' : ℕ} (A₀ k : ℕ) (hk : k ≤ N') (Adv : Ω → Finset (Fin N'))
    (hcard : ∀ ω, #(Adv ω) ≤ A₀) (A Pl : Fin N' → Set Ω)
    (hAdv : ∀ i, MeasurableSet[𝒲] {ω | i ∈ Adv ω}) (hA : ∀ i, MeasurableSet[𝒲] (A i))
    (hPl : ∀ i, MeasurableSet[𝒲] (Pl i)) (D : Ω → Finset (Fin N')) (hD : ∀ S, MeasurableSet {ω | D ω = S})
    (hunif : ∀ S ∈ (univ : Finset (Fin N')).powersetCard k, μ.real {ω | D ω = S} = 1 / (N'.choose k : ℝ))
    (hind : ∀ S E, MeasurableSet[𝒲] E → IndepSet {ω | D ω = S} E μ) :
    μ.real {ω | ∀ i ∈ D ω, i ∉ Adv ω → ω ∈ A i} ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Panels.qbarK N' A₀ k ^ (k - j) * drawnPass μ Pl j +
        k * ∫ ω, honestGap Adv A Pl ω ∂μ := by
  sorry

/-- (helper) The power lies below its chord up to one. -/
theorem pow_le_chord (k : ℕ) (ρ u : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) (hu1 : ρ + u ≤ 1) :
    (ρ + u) ^ k ≤ ρ ^ k + u * ((1 - ρ ^ k) / (1 - ρ)) := by
  sorry

/-- **A drawn seat's mean gap, with seats independent given the state (after Proposition 7.3).** `m` is the round's
state; in a blind round, `B`, of chance at most `s`, every attempt may pass. Outside blind rounds a drawn seat passes
the attempt with chance at most `ρ + U` given the state, where `ρ` is the bound that plants certify and `U ≥ 0`, with
`ρ + U ≤ 1`, the state's gap, whose mean is at most `Δ`. Then all `k` pass with chance at most
`s + (1 − s) ρ ^ k + Δ (1 − ρ ^ k) / (1 − ρ)`. A gap that is all or nothing attains it
(`Veil.PanelMomentsControls.chord_attained`). -/
theorem mean_gap_chord {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ι : Type*} [Fintype ι]
    (B : Set Ω) (hB : MeasurableSet B) (s : ℝ) (hs : μ.real B ≤ s) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hind : JointDraws.IndepGiven m A μ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (U : Ω → ℝ) (hU : Integrable U μ)
    (hU0 : ∀ ω, 0 ≤ U ω) (hU1 : ∀ ω, ρ + U ω ≤ 1)
    (hseat : ∀ i, ∀ᵐ ω ∂μ, ω ∉ B → (μ⟦A i|m⟧) ω ≤ ρ + U ω) (Δ : ℝ) (hΔ : ∫ ω, U ω ∂μ ≤ Δ) :
    μ.real (⋂ i, A i) ≤ s + (1 - s) * ρ ^ Fintype.card ι +
      Δ * ((1 - ρ ^ Fintype.card ι) / (1 - ρ)) := by
  sorry

/-- **The worked example with a mean gap (after Proposition 7.3).** With `s = 1/100`, `ρ = 0.154`, and an honest gap of
`1/10`, a drawn seat's gap is `0.94/10`: the bound is `0.142` at two seats, `0.124` at three, and above `0.121` at every
number. Whatever the number of seats, a mean gap of a drawn seat above `0.00423` takes it above the target `0.015`. -/
theorem worked_gap : |(1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 +
      94 / 1000 * ((1 - (77 / 500) ^ 2) / (1 - 77 / 500)) : ℝ) - 0.142| < 0.0005 ∧
    |(1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 3 + 94 / 1000 * ((1 - (77 / 500) ^ 3) / (1 - 77 / 500)) : ℝ) - 0.124| <
      0.0005 ∧
    (∀ k : ℕ, (0.121 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k +
      94 / 1000 * ((1 - (77 / 500) ^ k) / (1 - 77 / 500))) ∧
    ∀ (k : ℕ) (Δ : ℝ), (0.00423 : ℝ) ≤ Δ → (0.015 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k +
      Δ * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)) := by
  sorry

/-- (definition) The share of requests served at `k` seats when an honest seat's gap `d` is known as a mean only, in the
model of Section S10, measurement 4: the target `0.015` over the bound of `mean_gap_chord`, capped at one, times the
honest requests that `k` seats pass, each refusing one in a hundred. A drawn seat's gap is `0.94 d`. -/
noncomputable def meanGapServed (d : ℝ) (k : ℕ) : ℝ :=
  min 1 (0.015 / (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k + 94 / 100 * d * ((1 - (77 / 500) ^ k) / (1 - 77 / 500)))) *
    (99 / 100) ^ k

/-- (helper) A bound on the share served from a lower bound `L` on the escape chance and one on the seats. -/
theorem served_tail (d L u : ℝ) (k : ℕ) (hk : 6 ≤ k) (hd1 : d ≤ 1 / 10) (hL : 0 < L)
    (h : L ≤ 1 / 100 + 94 / 100 * d / (1 - 77 / 500)) (hu : 0.015 / L * (99 / 100) ^ 6 ≤ u) :
    meanGapServed d k ≤ u := by
  sorry

/-- **The worked example's served shares with a mean gap (Section S10, measurement 4).** At the best number of seats a
mean gap of `0.03` leaves a served share of `0.3286`, at five seats, and one of `0.1` leaves `0.1185`, at four. -/
theorem worked_gap_mean_served : (∀ k, 1 ≤ k → meanGapServed (3 / 100) k < 0.32857) ∧
    0.32856 < meanGapServed (3 / 100) 5 ∧ (∀ k, 1 ≤ k → meanGapServed (1 / 10) k < 0.11849) ∧
    0.11848 < meanGapServed (1 / 10) 4 := by
  sorry

end Gap

/-! ### 2. What pairs of seats certify -/

/-- (definition) The curvature term of a power at a point of contact `τ`: `y ^ k` is its tangent at `τ` plus `(y − τ) ^
2` times this number (`pow_eq_touch`). -/
def curv (τ y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => y * curv τ y k + k * τ ^ (k - 1)

/-- (definition) The quadratic that touches `y ^ k` at `τ` and is one at `y = 1`. -/
def touch (k : ℕ) (τ y : ℝ) : ℝ := τ ^ k + k * τ ^ (k - 1) * (y - τ) + curv τ 1 k * (y - τ) ^ 2

/-- (helper) A power is its tangent plus a square times the curvature term. -/
theorem pow_eq_touch (k : ℕ) (τ y : ℝ) : y ^ k = τ ^ k + k * τ ^ (k - 1) * (y - τ) + curv τ y k * (y - τ) ^ 2 := by
  sorry

/-- (helper) The curvature term is at least zero and grows with `y`. -/
theorem curv_mono (k : ℕ) (τ y y' : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) (h : y ≤ y') :
    0 ≤ curv τ y k ∧ curv τ y k ≤ curv τ y' k := by
  sorry

/-- (helper) The quadratic is one at one. -/
theorem touch_one (k : ℕ) (τ : ℝ) : touch k τ 1 = 1 := by
  sorry

/-- **The quadratic lies above the capped power (after Proposition 7.2).** For a point of contact `τ` in `[0, 1]` and
any `y ≥ 0`, `min 1 y ^ k` is at most the quadratic that touches `y ^ k` at `τ` and is one at `1`. -/
theorem capped_le_touch (k : ℕ) (τ y : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hy : 0 ≤ y) : min 1 y ^ k ≤ touch k τ y := by
  sorry

/-- (definition) `V = π₂ − π₁ ^ 2`, the variance of the state's chance that a drawn seat passes a plant. -/
def spread (π₁ π₂ : ℝ) : ℝ := π₂ - π₁ ^ 2

/-- (definition) `s* = V / (V + (c − π₁) ^ 2)` with `c = 1 − q̄`: the share of rounds, blind ones, of the worst law. -/
noncomputable def shareStar (qbar π₁ π₂ : ℝ) : ℝ := spread π₁ π₂ / (spread π₁ π₂ + (1 - qbar - π₁) ^ 2)

/-- (definition) `t* = π₁ − V / (c − π₁)`: the chance on a plant in the other rounds of the worst law. -/
noncomputable def lineStar (qbar π₁ π₂ : ℝ) : ℝ := π₁ - spread π₁ π₂ / (1 - qbar - π₁)

/-- **The worst law (after Proposition 7.2).** The law on `t*` and `c = 1 − q̄` with weight `s*` on `c` is a law, with
`t* ≤ π₁ < c`, and has the given moments `π₁` and `π₂`. -/
theorem two_point_law (qbar π₁ π₂ : ℝ) (hV : 0 ≤ spread π₁ π₂) (hc : π₁ < 1 - qbar) :
    0 ≤ shareStar qbar π₁ π₂ ∧ shareStar qbar π₁ π₂ < 1 ∧ lineStar qbar π₁ π₂ ≤ π₁ ∧
      shareStar qbar π₁ π₂ * (1 - qbar) + (1 - shareStar qbar π₁ π₂) * lineStar qbar π₁ π₂ = π₁ ∧
      shareStar qbar π₁ π₂ * (1 - qbar) ^ 2 + (1 - shareStar qbar π₁ π₂) * lineStar qbar π₁ π₂ ^ 2 = π₂ := by
  sorry

section Pairs

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- (helper) The moments of the state's chance `X` that a drawn seat passes a plant are the chances that one drawn seat,
and two, pass a plant. -/
theorem pair_moments [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Pl : ι → Set Ω) (hPl : ∀ i, MeasurableSet (Pl i))
    (hindPl : JointDraws.IndepGiven m Pl μ) (i j : ι) (hij : i ≠ j) (halike : μ⟦Pl j|m⟧ =ᵐ[μ] μ⟦Pl i|m⟧) :
    Integrable (fun ω => (μ⟦Pl i|m⟧) ω ^ 2) μ ∧ ∫ ω, (μ⟦Pl i|m⟧) ω ∂μ = μ.real (Pl i) ∧
      ∫ ω, (μ⟦Pl i|m⟧) ω ^ 2 ∂μ = μ.real (Pl i ∩ Pl j) := by
  sorry

/-- (helper) The chance that a drawn panel passes the attempt is at most the mean of the capped power. -/
theorem capped_mean [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω) (X : Ω → ℝ)
    (hX : ∀ i, μ⟦Pl i|m⟧ =ᵐ[μ] X) (f : Ω → ℝ) (hf : Integrable f μ)
    (h : ∀ᵐ ω ∂μ, min 1 (qbar + X ω) ^ Fintype.card ι ≤ f ω) : μ.real (⋂ i, A i) ≤ ∫ ω, f ω ∂μ := by
  sorry

/-- **What pairs of seats certify, at a point fixed beforehand (after Proposition 7.2).** Premises as in Proposition
7.2, given the round's state `m`: the authorizers are drawn, and give their verdicts on the attempt and on the plant,
independently; each is the adversary's with chance at most `q̄`; an honest one passes the attempt and the plant alike;
and all are drawn the same way, so that each passes a plant with one chance `X`, a quantity of the state. Let `π₁` and
`π₂` be the chances that one drawn seat, and two, pass a plant. For every `τ` in `[0, 1]`, all `k` pass the attempt with
chance at most `τ ^ k + k τ ^ (k − 1) (q̄ + π₁ − τ) + a (π₂ + 2 (q̄ − τ) π₁ + (q̄ − τ) ^ 2)`, the mean of the quadratic
that touches the power at `τ` and is one at one (`a = curv τ 1 k`). It is linear in `π₁` and `π₂`, so with `τ` fixed
before the plants run it is certified as they are. -/
theorem pairs_certify_at [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (hindPl : JointDraws.IndepGiven m Pl μ) (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω)
    (hdrawn : ∀ i j, μ⟦Pl i|m⟧ =ᵐ[μ] μ⟦Pl j|m⟧) (i j : ι) (hij : i ≠ j) (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    μ.real (⋂ i, A i) ≤ τ ^ Fintype.card ι +
      Fintype.card ι * τ ^ (Fintype.card ι - 1) * (qbar + μ.real (Pl i) - τ) +
      curv τ 1 (Fintype.card ι) *
        (μ.real (Pl i ∩ Pl j) + 2 * (qbar - τ) * μ.real (Pl i) + (qbar - τ) ^ 2) := by
  sorry

/-- **What pairs of seats certify (after Proposition 7.2).** Premises as in `pairs_certify_at`. With `π₁` and `π₂` the
chances that one drawn seat, and two, pass a plant, `V = π₂ − π₁ ^ 2`, `c = 1 − q̄ > π₁`, `s* = V / (V + (c − π₁) ^ 2)`,
and `t* = π₁ − V / (c − π₁)`: if `q̄ + t* ≥ 0`, as when `t* ≥ 0`, all `k` pass a deliberate attempt with chance at most
`s* + (1 − s*) (q̄ + t*) ^ k`. So the form of Proposition 7.1 holds with a share and a line that nobody has to state.
The law of `two_point_law` attains it (`Veil.PanelMomentsControls.pairs_attained`). That `V > 0` is not needed. -/
theorem pairs_certify [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (V A Pl : ι → Set Ω) (hV : ∀ i, MeasurableSet (V i))
    (hA : ∀ i, MeasurableSet (A i)) (hPl : ∀ i, MeasurableSet (Pl i)) (hindA : JointDraws.IndepGiven m A μ)
    (hindPl : JointDraws.IndepGiven m Pl μ) (qbar : ℝ) (hq : ∀ i, ∀ᵐ ω ∂μ, (μ⟦V i|m⟧) ω ≤ qbar)
    (halike : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i ∩ (V i)ᶜ|m⟧) ω = (μ⟦Pl i ∩ (V i)ᶜ|m⟧) ω)
    (hdrawn : ∀ i j, μ⟦Pl i|m⟧ =ᵐ[μ] μ⟦Pl j|m⟧) (i j : ι) (hij : i ≠ j) (hc : μ.real (Pl i) < 1 - qbar)
    (ht : 0 ≤ qbar + lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) :
    μ.real (⋂ i, A i) ≤ shareStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) +
      (1 - shareStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) *
        (qbar + lineStar qbar (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) ^ Fintype.card ι := by
  sorry

omit [Fintype ι] in
/-- **The share of rounds above a line, from pairs of seats (after Proposition 7.2).** The state's chance that a drawn
seat passes a plant is at least `x > π₁` in a share of rounds at most `V / (V + (x − π₁) ^ 2)`. -/
theorem share_above_le [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (Pl : ι → Set Ω) (hPl : ∀ i, MeasurableSet (Pl i))
    (hindPl : JointDraws.IndepGiven m Pl μ) (i j : ι) (hij : i ≠ j) (halike : μ⟦Pl j|m⟧ =ᵐ[μ] μ⟦Pl i|m⟧) (x : ℝ)
    (hx : μ.real (Pl i) < x) (hV : 0 < spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j))) :
    μ.real {ω | x ≤ (μ⟦Pl i|m⟧) ω} ≤ spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) /
      (spread (μ.real (Pl i)) (μ.real (Pl i ∩ Pl j)) + (x - μ.real (Pl i)) ^ 2) := by
  sorry

end Pairs

/-- **The worked example from pairs of seats (after Proposition 7.2).** One blind round in a hundred, an honest miss of
`1/10`, and `q̄ = 6/100` with adversarial seats that catch every plant give `π₁ = 0.10246` and `π₂ = 0.01758364`. From
these two the bound reads the share `1/100` and the line `0.154`, whatever the number of seats. The share of rounds in
which a drawn seat passes a plant with chance one half or more is at most `0.043`, which is loose. -/
theorem worked_pairs : shareStar (6 / 100) (10246 / 100000) (1758364 / 100000000) = 1 / 100 ∧
    6 / 100 + lineStar (6 / 100) (10246 / 100000) (1758364 / 100000000) = 154 / 1000 ∧
    (1 / 100 * (94 / 100) + 99 / 100 * (94 / 1000) : ℝ) = 10246 / 100000 ∧
    (1 / 100 * (94 / 100) ^ 2 + 99 / 100 * (94 / 1000) ^ 2 : ℝ) = 1758364 / 100000000 ∧
    |spread (10246 / 100000) (1758364 / 100000000) / (spread (10246 / 100000) (1758364 / 100000000) +
      (1 / 2 - 10246 / 100000) ^ 2) - 0.043| < 0.0005 := by
  sorry

/-! ### 3. A count of refusals answered by a hold -/

section Hold

variable {Ω : Type*} {ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The refusals counted among the first `n` requests of a round: `R i` is the event that request `i` is
refused and that review does not release it in time. -/
noncomputable def refusalsBefore (R : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ range n, (R i).indicator (fun _ => 1) ω

/-- (definition) The refusals counted in a round. -/
noncomputable def refusals (R : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ := ∑' n, (R n).indicator (fun _ => 1) ω

/-- (definition) A party's tokens at the start of each round. The bucket holds at most `b`, is full at the start, loses
a token for each refusal counted in the round, and gains `g t` at the round's end. -/
noncomputable def tokens (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) : ℕ → Ω → ℝ≥0∞
  | 0, _ => b
  | t + 1, ω => min b (tokens b g R t ω - refusals (R t) ω + g t ω)

/-- (definition) `κ = π / (1 − π)`: the attempts that take effect for each that is refused. -/
noncomputable def kap (π : ℝ≥0) : ℝ≥0 := π / (1 - π)

/-- (definition) The premises of a count of refusals answered by a hold. The round's requests are decided one after
another, `n = 0, 1, …`; `G t n` is the history before request `n` of round `t` is decided, and it may hold the round's
state and all that the adversary knows, blind rounds foreseen included; `O t` is what the bottleneck knows when it
allots the round's exposure. `held p t`: party `p` is the adversary's in round `t`. `asks p t n`: request `n` of round
`t` is one of party `p` and is taken; `made p t n`: it is a deliberate attempt; `effect p t n`: it takes effect;
`refused p t n`: it is refused, and review does not release it in time; `harm p t n`: it does the severe harm.
`size p t n` is the exposure that it carries, and `e p t` what party `p` is allotted in the round. -/
structure HoldRule (μ : Measure Ω) (γ s π r w b : ℝ≥0) (O : ℕ → MeasurableSpace Ω) (G : ℕ → ℕ → MeasurableSpace Ω)
    (blind : ℕ → Set Ω) (held : ι → ℕ → Set Ω) (e : ι → ℕ → Ω → ℝ≥0) (asks made effect refused harm : ι → ℕ → ℕ → Set Ω)
    (size : ι → ℕ → ℕ → Ω → ℝ≥0) : Prop where
  /-- What the bottleneck knows is part of all that happens. -/
  known_le : ∀ t, O t ≤ mΩ
  /-- So is the history before a request. -/
  history_le : ∀ t n, G t n ≤ mΩ
  /-- The history before a request holds the round's state, blind or not. -/
  blind_known : ∀ t n, MeasurableSet[G t n] (blind t)
  /-- Given what the bottleneck knows, a round is blind with chance at most `s`. -/
  blind_le : ∀ t, ∀ᵐ ω ∂μ, (μ⟦blind t|O t⟧) ω ≤ s
  /-- Whether a party is the adversary's is an event. -/
  held_event : ∀ p t, MeasurableSet (held p t)
  /-- A party once the adversary's stays so. -/
  stays : ∀ p t, held p t ⊆ held p (t + 1)
  /-- Whether the request is a deliberate attempt is part of the history before it is decided. -/
  made_known : ∀ p t n, MeasurableSet[G t n] (made p t n)
  /-- Whether it takes effect is an event. -/
  effect_event : ∀ p t n, MeasurableSet (effect p t n)
  /-- Whether it is refused and not released is an event. -/
  refused_event : ∀ p t n, MeasurableSet (refused p t n)
  /-- Whether it harms is an event. -/
  harm_event : ∀ p t n, MeasurableSet (harm p t n)
  /-- What it carries is part of the history before it is decided. -/
  size_known : ∀ p t n, Measurable[G t n] (size p t n)
  /-- Attempts are requests, and those counted are of the adversary's parties. -/
  made_asks : ∀ p t n, made p t n ⊆ asks p t n ∩ held p t
  /-- Only requests that were taken are refused. -/
  refused_asks : ∀ p t n, refused p t n ⊆ asks p t n
  /-- The rule: below one token no request of the party is taken until the next refill. The refill is `r e / w`. -/
  rule : ∀ p t n ω, ω ∈ asks p t n →
    1 + refusalsBefore (refused p t) n ω ≤ tokens b (fun t ω => r * e p t ω / w) (refused p) t ω
  /-- Outside blind rounds an attempt takes effect, or it is refused and not released. -/
  effect_or_refused : ∀ p t n, made p t n ∩ (blind t)ᶜ ⊆ effect p t n ∪ refused p t n
  /-- Outside blind rounds, given the history, it takes effect with chance at most `π`. -/
  effect_le : ∀ p t n, ∀ᵐ ω ∂μ, ω ∈ made p t n ∩ (blind t)ᶜ → (μ⟦effect p t n|G t n⟧) ω ≤ π
  /-- Only attempts do deliberate harm. -/
  harm_made : ∀ p t n, harm p t n ⊆ made p t n
  /-- An attempt that takes effect harms with chance at most `γ` times what it carries. -/
  harm_le : ∀ p t n, ∀ᵐ ω ∂μ, ω ∈ made p t n →
    (μ⟦harm p t n|G t n⟧) ω ≤ γ * size p t n ω * (μ⟦effect p t n|G t n⟧) ω
  /-- One request carries at most `w`. -/
  size_le : ∀ p t n ω, size p t n ω ≤ w
  /-- What takes effect in a round carries at most the exposure allotted. -/
  effect_size : ∀ p t ω, ∑' n, (effect p t n).indicator (fun ω => (size p t n ω : ℝ≥0∞)) ω ≤ e p t ω

omit mΩ in
/-- (helper) Under the rule, the refusals counted in a round are at most the tokens at its start. -/
theorem refusals_le (R A : ℕ → Set Ω) (ω : Ω) (K : ℝ≥0∞) (hR : ∀ n, R n ⊆ A n)
    (h : ∀ n, ω ∈ A n → 1 + refusalsBefore R n ω ≤ K) : refusals R ω ≤ K := by
  sorry

omit mΩ in
/-- (helper) The bucket holds at most `b`. -/
theorem tokens_le (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) (t : ℕ) (ω : Ω) : tokens b g R t ω ≤ b := by
  sorry

omit mΩ in
/-- **The bucket's account (after Proposition 7.20a).** On every path on which the rule is kept, the refusals counted
against a party while it is the adversary's, in the first `T` rounds, are at most `b`, once, plus what the bucket gains
in those rounds, if a party once the adversary's stays so. -/
theorem bucket_account (b : ℝ≥0) (g : ℕ → Ω → ℝ≥0) (R : ℕ → ℕ → Set Ω) (held : ℕ → Set Ω)
    (hstay : ∀ t, held t ⊆ held (t + 1)) (ω : Ω) (h : ∀ t, refusals (R t) ω ≤ tokens b g R t ω) (T : ℕ) :
    ∑ t ∈ range T, (held t).indicator (refusals (R t)) ω ≤
      {ω | ∃ t < T, ω ∈ held t}.indicator (fun _ => (b : ℝ≥0∞)) ω +
        ∑ t ∈ range T, (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω := by
  sorry

/-- (helper) One attempt outside a blind round: the chance that it takes effect is at most `κ` times the chance that it
is refused and not released. -/
theorem effect_le_refused {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (E R J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (π : ℝ≥0) (hπ : π < 1)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ π) (hcover : J ⊆ E ∪ R) : μ (E ∩ J) ≤ kap π * μ (R ∩ J) := by
  sorry

/-- (helper) One attempt: the chance that it harms, on an event `J` of its history, is at most `γ` times the mean of
what it carries if it takes effect. -/
theorem harm_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (H E J : Set Ω) (hH : MeasurableSet H) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (γ : ℝ≥0) (z : Ω → ℝ≥0)
    (hz : Measurable[m] z) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦H|m⟧) ω ≤ γ * z ω * (μ⟦E|m⟧) ω) :
    μ (H ∩ J) ≤ γ * ∫⁻ ω, (E ∩ J).indicator (fun ω => (z ω : ℝ≥0∞)) ω ∂μ := by
  sorry

variable {γ s π r w b : ℝ≥0} {O : ℕ → MeasurableSpace Ω} {G : ℕ → ℕ → MeasurableSpace Ω} {blind : ℕ → Set Ω}
  {held : ι → ℕ → Set Ω} {e : ι → ℕ → Ω → ℝ≥0} {asks made effect refused harm : ι → ℕ → ℕ → Set Ω}
  {size : ι → ℕ → ℕ → Ω → ℝ≥0}

/-- (helper) The harms of a blind round: at most `γ s` times the mean of what the adversary's parties are allotted. -/
theorem blind_part [IsProbabilityMeasure μ] [Countable ι]
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (t : ℕ) :
    ∑' p, ∑' n, μ (harm p t n ∩ (made p t n ∩ blind t)) ≤ γ * s * ∫⁻ ω, top t ω ∂μ := by
  sorry

/-- (helper) The harms outside blind rounds: each attempt costs at most `γ κ w` for each refusal that it brings. -/
theorem open_part [IsProbabilityMeasure μ] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (p : ι) (t n : ℕ) :
    μ (harm p t n ∩ (made p t n ∩ (blind t)ᶜ)) ≤ γ * kap π * (w * μ (refused p t n ∩ held p t)) := by
  sorry

/-- (helper) The refusals counted against the adversary's parties in `T` rounds, in the mean: `b` for each party, once,
and the refills. -/
theorem refusals_mean [IsProbabilityMeasure μ] [Countable ι]
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    ∑ t ∈ range T, ∑' p, ∑' n, w * μ (refused p t n ∩ held p t) ≤
      w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} + r * ∑ t ∈ range T, ∫⁻ ω, top t ω ∂μ := by
  sorry

/-- **A count of refusals answered by a hold: the expected number of harms (after Proposition 7.20a).** Under
`HoldRule`, with `top t`, known to the bottleneck when it allots the round, at least what the adversary's parties are
allotted together: the expected number of severe harms by deliberate attempts in `T` rounds is at most the sum of
`γ (s̄ + κ r) E[top t]` over the rounds, plus `γ κ w b` for each party that is the adversary's in one of them. The
adversary may foresee which rounds are blind, and choose and order its requests by all that has happened. -/
theorem hold_number [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    ∑ t ∈ range T, ∑' p, ∑' n, μ (harm p t n) ≤ ∑ t ∈ range T, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} := by
  sorry

/-- (helper) A harm somewhere in the first `T` rounds has at most the expected number of harms as its chance. -/
theorem harm_le_number [Countable ι] (E : ι → ℕ → ℕ → Set Ω) (T : ℕ) :
    μ {ω | ∃ t < T, ∃ p n, ω ∈ E p t n} ≤ ∑ t ∈ range T, ∑' p, ∑' n, μ (E p t n) := by
  sorry

/-- **A count of refusals answered by a hold, within a horizon (after Proposition 7.20a).** Premises as in
`hold_number`. The chance that a deliberate attempt does severe harm within `T` rounds is at most the sum of the
deliberate terms `γ (s̄ + κ r) E[top t]`, plus `γ κ w b` once for each party that is the adversary's by then. -/
theorem hold_within [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (T : ℕ) :
    μ {ω | ∃ t < T, ∃ p n, ω ∈ harm p t n} ≤ ∑ t ∈ range T, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t < T, ω ∈ held p t} := by
  sorry

/-- **The expected number of harms, over all rounds (after Proposition 7.20a).** `hold_number` without a horizon. -/
theorem hold_number_ever [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) :
    ∑' t, ∑' p, ∑' n, μ (harm p t n) ≤ ∑' t, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t, ω ∈ held p t} := by
  sorry

/-- **A count of refusals answered by a hold, ever (after Proposition 7.20a).** Premises as in `hold_number`. The chance
that a deliberate attempt ever does severe harm is at most the sum of the deliberate terms `γ (s̄ + κ r) E[top t]` over
all rounds, plus `γ κ w b` once for each party that is ever the adversary's. -/
theorem hold_ever [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤ ∑' t, γ * (s + kap π * r) * ∫⁻ ω, top t ω ∂μ +
      γ * kap π * w * b * ∑' p, μ {ω | ∃ t, ω ∈ held p t} := by
  sorry

/-- **The ledger's charge with a count of refusals (after Proposition 7.20a).** If the ledger admits a round, or a
party, only while the sum of the deliberate terms `γ (s̄ + κ r) top t` and of `γ κ w b` for each of the adversary's
parties admitted stays within `L` on every path, then a deliberate attempt ever does severe harm with chance at most
`L`. -/
theorem hold_ledger [IsProbabilityMeasure μ] [Countable ι] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size) (top : ℕ → Ω → ℝ≥0)
    (htop : ∀ t, Measurable[O t] (top t))
    (hcov : ∀ t ω, ∑' p, (held p t).indicator (fun ω => (e p t ω : ℝ≥0∞)) ω ≤ top t ω) (L : ℝ≥0∞)
    (hL : ∀ᵐ ω ∂μ, ∑' t, γ * (s + kap π * r) * (top t ω : ℝ≥0∞) +
      γ * kap π * w * b * ∑' p, {ω | ∃ t, ω ∈ held p t}.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ L) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤ L := by
  sorry

end Hold

section Top

variable {Ω : Type*} {ι : Type} [Fintype ι] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {γ s π r w b : ℝ≥0} {O : ℕ → MeasurableSpace Ω} {G : ℕ → ℕ → MeasurableSpace Ω} {blind : ℕ → Set Ω}
  {held : ι → ℕ → Set Ω} {e : ι → ℕ → Ω → ℝ≥0} {asks made effect refused harm : ι → ℕ → ℕ → Set Ω}
  {size : ι → ℕ → ℕ → Ω → ℝ≥0}

omit mΩ in
/-- (helper) Parties of which at most `m` hold exposure hold together at most `Top_m`. -/
theorem held_le_top (m : ℕ) (hm : m ≤ Fintype.card ι) (S : ι → Set Ω) (x : ι → Ω → ℝ≥0) (ω : Ω)
    (h : ∀ A : Finset ι, (∀ p ∈ A, ω ∈ S p ∧ 0 < x p ω) → #A ≤ m) :
    ∑' p, (S p).indicator (fun ω => (x p ω : ℝ≥0∞)) ω ≤ ((topSum m fun p => (x p ω : ℝ)).toNNReal : ℝ≥0∞) := by
  sorry

/-- (helper) `Top_m` of measurable exposures is measurable. -/
theorem topSum_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω} (m : ℕ) (hm : m ≤ Fintype.card ι) (x : ι → Ω → ℝ≥0)
    (hx : ∀ p, Measurable (x p)) : Measurable fun ω => (topSum m fun p => (x p ω : ℝ)).toNNReal := by
  sorry

/-- **A count of refusals answered by a hold, in the text's terms (after Proposition 7.20a).** The parties are finitely
many, the adversary's hold exposure at most `m` at a time, and the allotments `e p t` are part of what the bottleneck
knows when, given that, the round is blind with chance at most `s̄`. Then the ledger may charge
`γ (s̄ + κ r) Top_m(e_t)` a round, and `γ κ w b` once for each party that is the adversary's: the chance that a
deliberate attempt ever does severe harm is at most the sum of the charges. -/
theorem hold_top [IsProbabilityMeasure μ] (hπ : π < 1)
    (H : HoldRule μ γ s π r w b O G blind held e asks made effect refused harm size)
    (he : ∀ p t, Measurable[O t] (e p t)) (m : ℕ) (hm : m ≤ Fintype.card ι)
    (hfew : ∀ t ω (A : Finset ι), (∀ p ∈ A, ω ∈ held p t ∧ 0 < e p t ω) → #A ≤ m) :
    μ {ω | ∃ t p n, ω ∈ harm p t n} ≤
      ∑' t, γ * (s + kap π * r) * ∫⁻ ω, ((topSum m fun p => (e p t ω : ℝ)).toNNReal : ℝ≥0∞) ∂μ +
        γ * kap π * w * b * ∑ p, μ {ω | ∃ t, ω ∈ held p t} := by
  sorry

end Top

end Veil.PanelMoments
