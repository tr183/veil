/-
veil: release 57, the short bounds of Section S5.13 that the catalog uses: numbers (2), (3), (5), (6) and (7). STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ShortBoundsII.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Judgment
import Veil.Levers
import Veil.RemovalDebit
import Veil.Stock
import Veil.Substitution
import Veil.WearOut

/-!
# Veil.ShortBoundsII: margins, floors, shares and lives

Statements of Section S5.13, "Short bounds that the catalog uses", by their numbers there. Rounds count from `0`.

- (2) The margin of a stock. `Gated`: the gate of Proposition 11.4(a), with exposure `z t` that it does not count,
  holds its upper stock at most at `x − y`. `margin_chance`, `margin_failed_rounds`, `counted_at_the_ceiling`;
  `excess_over_lives` and `excess_over_lives_lag`, with Proposition 12.21(3).
- (3) The floor of the common cap. `cap_floor`, for any deliberate charge of at most `c'` a unit;
  `cap_floor_any_number`, for `c · Top_m` with any `m`, and a charge for input within reach; `least_hazard_no_floor`;
  `worked_floors`.
- (5) Shares of one level. `shares_of_one_level`; `worked_share_logs`.
- (6) A party's share of a stock. `share_of_stock`, `share_always_served`.
- (7) Lives. `first_lives_charged_once`; `identities_from_capital` and `identities_with_income`, for the accounts of
  `Purse`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.ShortBoundsII

/-! ### (2) The margin of a stock -/

section Margin
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The stock is at most the upper stock plus all that was added uncounted. -/
theorem uncounted_adds (X U r d e w : ℕ → ℝ) (ϱ ν : ℝ) (hX : ∀ t, X (t + 1) = (1 - r t) * X t + (d t + w t))
    (hU : ∀ t, U (t + 1) = (1 - ϱ) * U t + ν * e t) (hϱ : 0 ≤ ϱ) (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1)
    (hd : ∀ t, 0 ≤ d t ∧ d t ≤ ν * e t) (hw : ∀ t, 0 ≤ w t) (hX0 : 0 ≤ X 0) (hU0 : X 0 ≤ U 0) :
    ∀ t, 0 ≤ X t ∧ X t ≤ U t + ∑ s ∈ range t, w s := by
  sorry

/-- (definition) The setting of (2) in Section S5.13. `X` is the stock, `U` the gate's upper stock, `r` the recovery,
`ν` the potency, at most `νb`, `e` the exposure that the gate counts, and `z` what runs and the gate does not count.
The gate holds `U` at most at `x − y`. -/
structure Gated (X U r ν e z : ℕ → Ω → ℝ) (ϱ νb x y : ℝ) : Prop where
  stock : ∀ t ω, X (t + 1) ω = (1 - r t ω) * X t ω + ν t ω * (e t ω + z t ω)
  upper : ∀ t ω, U (t + 1) ω = (1 - ϱ) * U t ω + νb * e t ω
  recovers : ∀ t ω, ϱ ≤ r t ω ∧ r t ω ≤ 1
  potency : ∀ t ω, 0 ≤ ν t ω ∧ ν t ω ≤ νb
  counted : ∀ t ω, 0 ≤ e t ω
  uncounted : ∀ t ω, 0 ≤ z t ω
  start : ∀ ω, 0 ≤ X 0 ω ∧ X 0 ω ≤ U 0 ω
  held : ∀ t ω, U t ω ≤ x - y

/-- **The margin of a stock (Section S5.13(2)).** If the gate holds its upper stock at most at `x − y`, with `y > 0`,
the stock ever passes `x` with chance at most `νb E[∑ z t] / y`, whatever the gate does not count. -/
theorem margin_chance {X U r ν e z : ℕ → Ω → ℝ} {ϱ νb x y : ℝ} (h : Gated X U r ν e z ϱ νb x y) (hϱ : 0 ≤ ϱ)
    (hy : 0 < y) (hz : ∀ t, Measurable (z t)) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal νb * (∫⁻ ω, ∑' t, ENNReal.ofReal (z t ω) ∂μ) / ENNReal.ofReal y := by
  sorry

/-- **The margin of a stock, by failed rounds (Section S5.13(2)).** Round `t` fails, `bad t`, with chance at most
`f t` (a bound given every past gives this), and only a round that fails adds to the stock what the gate does not
count, `w t`, at most `b > 0`. Then the stock ever passes `x` with chance at most `∑ f t / (⌊y / b⌋ + 1)`. No
independence is asked. -/
theorem margin_failed_rounds (X U r d e w : ℕ → Ω → ℝ) (ϱ νb x y b : ℝ) (hϱ : 0 ≤ ϱ) (hy : 0 < y) (hb : 0 < b)
    (hX : ∀ t ω, X (t + 1) ω = (1 - r t ω) * X t ω + (d t ω + w t ω))
    (hU : ∀ t ω, U (t + 1) ω = (1 - ϱ) * U t ω + νb * e t ω) (hr : ∀ t ω, ϱ ≤ r t ω ∧ r t ω ≤ 1)
    (hd : ∀ t ω, 0 ≤ d t ω ∧ d t ω ≤ νb * e t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hstart : ∀ ω, 0 ≤ X 0 ω ∧ X 0 ω ≤ U 0 ω)
    (hheld : ∀ t ω, U t ω ≤ x - y) (bad : ℕ → Set Ω) (hbad : ∀ t, MeasurableSet (bad t))
    (honly : ∀ t ω, w t ω ≤ (bad t).indicator (fun _ => b) ω) (f : ℕ → ℝ≥0∞) (hf : ∀ t, μ (bad t) ≤ f t) :
    μ {ω | ∃ t, x < X t ω} ≤ (∑' t, f t) / (⌊y / b⌋₊ + 1 : ℕ) := by
  sorry

/-- **The margin of a stock, counted at the ceiling (Section S5.13(2)).** If on every path `z t ≤ (g − 1) e t`, a gate
that counts `g νb` a unit keeps the stock at most `x` on every path. `Stock.gateAdm` is what the gate of Proposition
11.4 admits. -/
theorem counted_at_the_ceiling (X r ν z req : ℕ → ℝ) (ϱ νb x U₀ g : ℝ)
    (hX : ∀ t, X (t + 1) = (1 - r t) * X t + ν t * (Stock.gateAdm ϱ (g * νb) x U₀ req t + z t)) (hϱ : 0 ≤ ϱ)
    (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1) (hν : ∀ t, 0 ≤ ν t ∧ ν t ≤ νb) (hreq : ∀ t, 0 ≤ req t) (hg : 1 ≤ g)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ (g - 1) * Stock.gateAdm ϱ (g * νb) x U₀ req t) (hX0 : 0 ≤ X 0) (hU0 : X 0 ≤ U₀)
    (hx : U₀ ≤ x) : ∀ t, 0 ≤ X t ∧ X t ≤ x := by
  sorry

/-- **The excess of audited operators (Section S5.13(2), with Proposition 12.21(3)).** Over `M` lives, let the exposure
`z j n` that life `j` runs uncounted in round `n` be at most `c`, in the text `(g − 1) E`, and let each round with an
excess be found with chance at least `rate` given every past. In each life at most `ℓ` of it runs after the first
finding. Then all of it is on average at most `M (c / rate + ℓ)`. If a finding ends the life at once, `ℓ = 0`
(`excess_over_lives`); if the life can go on for `d` more rounds, `ℓ = d c`. -/
theorem excess_over_lives_lag [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up excess found : Fin M → ℕ → Set Ω) (z : Fin M → ℕ → Ω → ℝ≥0∞) (hup : ∀ j n, MeasurableSet[F j n] (up j n))
    (hexc : ∀ j n, MeasurableSet[F j n] (excess j n)) (hfound : ∀ j n, MeasurableSet[F j (n + 1)] (found j n))
    (hzm : ∀ j n, Measurable (z j n)) (rate : ℝ) (hrate : 0 < rate) (c ℓ : ℝ≥0∞) (hz : ∀ j n ω, z j n ω ≤ c)
    (honly : ∀ j n ω, ω ∉ up j n ∩ excess j n → z j n ω = 0)
    (hcheck : ∀ j n, ∀ᵐ ω ∂μ, ω ∈ up j n ∩ excess j n → rate ≤ (μ⟦found j n|F j n⟧) ω)
    (hlag : ∀ j ω, ∑' n, (up j n ∩ excess j n ∩ (Substitution.clear (up j) (excess j) (found j) n)ᶜ).indicator
      (z j n) ω ≤ ℓ) :
    ∫⁻ ω, ∑ j, ∑' n, z j n ω ∂μ ≤ M * (c / ENNReal.ofReal rate + ℓ) := by
  sorry

/-- **The excess of audited operators, where a finding ends the life at once (Section S5.13(2)).** Then all of it is on
average at most `M c / rate`, in the text `M (g − 1) E / r`. -/
theorem excess_over_lives [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up excess found : Fin M → ℕ → Set Ω) (z : Fin M → ℕ → Ω → ℝ≥0∞) (hup : ∀ j n, MeasurableSet[F j n] (up j n))
    (hexc : ∀ j n, MeasurableSet[F j n] (excess j n)) (hfound : ∀ j n, MeasurableSet[F j (n + 1)] (found j n))
    (hzm : ∀ j n, Measurable (z j n)) (rate : ℝ) (hrate : 0 < rate) (c : ℝ≥0∞) (hz : ∀ j n ω, z j n ω ≤ c)
    (honly : ∀ j n ω, ω ∉ up j n ∩ excess j n → z j n ω = 0)
    (hcheck : ∀ j n, ∀ᵐ ω ∂μ, ω ∈ up j n ∩ excess j n → rate ≤ (μ⟦found j n|F j n⟧) ω)
    (hend : ∀ j n k, n < k → ∀ ω, ω ∈ up j n → ω ∈ excess j n → ω ∈ found j n → ω ∉ up j k) :
    ∫⁻ ω, ∑ j, ∑' n, z j n ω ∂μ ≤ M * c / ENNReal.ofReal rate := by
  sorry

end Margin

/-! ### (3) The floor of the common cap -/

section Floor

/-- **The floor of the common cap (Section S5.13(3)).** Let every record `u p` be at most `u₀`, let the round have the
positions `ι`, the places kept for newcomers included, and let the deliberate charge `K` be at most `c'` a unit of all
exposure. The largest common level `θ` that fits the allotment `a` gives every position at least the lesser of its
demand and `a / (n (c' + u₀))`. -/
theorem cap_floor {ι : Type*} [Fintype ι] [Nonempty ι] (K : (ι → ℝ) → ℝ) (u D : ι → ℝ) (c' u₀ a M θ : ℝ)
    (hK : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → K e ≤ c' * ∑ p, e p) (hu : ∀ p, u p ≤ u₀) (hpos : 0 < c' + u₀)
    (ha : 0 ≤ a) (hD : ∀ p, 0 ≤ D p ∧ D p ≤ M)
    (hθ : IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧
      K (fun p => min (D p) θ) + ∑ p, u p * min (D p) θ ≤ a} θ) (p : ι) :
    min (D p) (a / (Fintype.card ι * (c' + u₀))) ≤ min (D p) θ := by
  sorry

/-- **The floor, however many parties are the adversary's (Section S5.13(3)).** With the deliberate charge `c Top_m`,
for any `m`, and `cI` a unit for all input within reach, `c' = c + cI`. With `cI = 0` this is `c' = c`, and with the
potency for `c` it is the case in which the checks get no credit. -/
theorem cap_floor_any_number {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) (u D : ι → ℝ)
    (c cI u₀ a M θ : ℝ) (hc : 0 ≤ c) (hu : ∀ p, u p ≤ u₀) (hpos : 0 < c + cI + u₀) (ha : 0 ≤ a)
    (hD : ∀ p, 0 ≤ D p ∧ D p ≤ M)
    (hθ : IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧
      c * topSum m (fun p => min (D p) θ) + cI * ∑ p, min (D p) θ + ∑ p, u p * min (D p) θ ≤ a} θ) (p : ι) :
    min (D p) (a / (Fintype.card ι * (c + cI + u₀))) ≤ min (D p) θ := by
  sorry

/-- **Without an allotment there is no floor (Section S5.13(3), last sentence).** Where refusing costs nothing, the
plan that serves no one has the least hazard, strictly, whatever the demands. -/
theorem least_hazard_no_floor {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c : ℝ) (u : ι → ℝ) (hc : 0 ≤ c)
    (hu : ∀ p, 0 < u p) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hne : e ≠ 0) : hazard m c u 0 < hazard m c u e := by
  sorry

/-- **The numbers of (3) (Section S5.13), in Section 10's round.** The cap `a / (6c + U)` is `0.290`; with one more
record at `u₀` it is `0.281`; with every record there `0.075`; with every party the adversary's `0.026`; with no
credit for the checks `0.015`; with all input within reach `0.025` at `cI = c`, `0.020` with every record at `u₀` too,
and `0.0009` at `cI = γ`. Each is stated as the interval that rounds to it. -/
theorem worked_floors (i c g a U : ℝ) (hi : i = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (hg : g = 1 / 1000)
    (hc : c = g * i) (ha : a = 9 / 10 ^ 5) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    (0.2895 < a / (6 * c + U) ∧ a / (6 * c + U) < 0.2905) ∧
      (0.2805 < a / (6 * c + (U - 1 / 10 ^ 7 + 1 / 10 ^ 5)) ∧ a / (6 * c + (U - 1 / 10 ^ 7 + 1 / 10 ^ 5)) < 0.2815) ∧
      (0.0745 < a / (6 * c + 100 * (1 / 10 ^ 5)) ∧ a / (6 * c + 100 * (1 / 10 ^ 5)) < 0.0755) ∧
      (0.0255 < a / (100 * c + U) ∧ a / (100 * c + U) < 0.0265) ∧
      (0.0145 < a / (6 * g + U) ∧ a / (6 * g + U) < 0.0155) ∧
      (0.0245 < a / (6 * c + 100 * c + U) ∧ a / (6 * c + 100 * c + U) < 0.0255) ∧
      (0.0195 < a / (6 * c + 100 * c + 100 * (1 / 10 ^ 5)) ∧
        a / (6 * c + 100 * c + 100 * (1 / 10 ^ 5)) < 0.0205) ∧
      (0.00085 < a / (6 * c + 100 * g + U) ∧ a / (6 * c + 100 * g + U) < 0.00095) := by
  sorry
end Floor

/-! ### (5) Shares of one level -/

section OneLevel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The chance of a known event and a failure, by the bound on the failure given what is known. -/
theorem fails_and_known {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (B E : Set Ω) (hB : MeasurableSet[m] B) (hE : MeasurableSet E) (v : Ω → ℝ≥0∞)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → ENNReal.ofReal ((μ⟦E|m⟧) ω) ≤ v ω) : μ (B ∩ E) ≤ ∫⁻ ω in B, v ω ∂μ := by
  sorry

/-- **Shares of one level (Section S5.13(5)).** Round `t` takes `R t` new certificates, a number known before the
round's evidence; it may depend on the past. Given the past each is wrong with chance at most
`δ / (2 (t + 1) (t + 2) R t)`, in the text `δ / (2 t (t + 1) R)` with rounds from `1`. Then all of them hold together
but for chance `δ / 2`, however many claim. -/
theorem shares_of_one_level [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (R : ℕ → Ω → ℕ)
    (hR : ∀ t, Measurable[F t] (R t)) (wrong : ℕ → ℕ → Set Ω) (hw : ∀ t i, MeasurableSet (wrong t i)) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hlevel : ∀ t i, ∀ᵐ ω ∂μ, i < R t ω → (μ⟦wrong t i|F t⟧) ω ≤ δ / (2 * ((t + 1) * (t + 2)) * R t ω)) :
    μ {ω | ∃ t i, i < R t ω ∧ ω ∈ wrong t i} ≤ ENNReal.ofReal (δ / 2) := by
  sorry

/-- **The logarithms of (5) (Section S5.13).** `ln (2 · 100 · 101 · 10)` is `12.2` and `ln (2 · 10 ^ 6 (10 ^ 6 + 1))`
is `28.3`, to one decimal. -/
theorem worked_share_logs : 12.2 < Real.log (2 * 100 * 101 * 10) ∧ Real.log (2 * 100 * 101 * 10) < 12.25 ∧
    28.3 < Real.log (2 * 10 ^ 6 * (10 ^ 6 + 1)) ∧ Real.log (2 * 10 ^ 6 * (10 ^ 6 + 1)) < 28.35 := by
  sorry
end OneLevel

/-! ### (6) A party's share of a stock -/

section Shares

/-- **A party's share of a stock (Section S5.13(6)).** Each party `p` has a gate of its own, at the threshold `s p x`,
on its part of the upper stock, and the shares sum to at most `1`. The parts at the start sum to at least the stock
then, and each is at most `s p x`: without that the claim fails (`ShortBoundsIIControls.start_above_its_share`). Then
the stock is at most the sum of the parts, and at most `x`, in every round. -/
theorem share_of_stock {ι : Type*} [Fintype ι] (X r : ℕ → ℝ) (ν req : ι → ℕ → ℝ) (c₀ s : ι → ℝ) (ϱ νb x : ℝ)
    (hX : ∀ t, X (t + 1) = (1 - r t) * X t + ∑ p, ν p t * Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t)
    (hϱ : 0 ≤ ϱ) (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1) (hνb : 0 ≤ νb) (hν : ∀ p t, 0 ≤ ν p t ∧ ν p t ≤ νb)
    (hreq : ∀ p t, 0 ≤ req p t) (hx : 0 ≤ x) (hs : ∑ p, s p ≤ 1) (hc₀ : ∀ p, 0 ≤ c₀ p ∧ c₀ p ≤ s p * x)
    (hX0 : 0 ≤ X 0) (hstart : X 0 ≤ ∑ p, c₀ p) :
    ∀ t, 0 ≤ X t ∧ X t ≤ ∑ p, Stock.gateU ϱ νb (s p * x) (c₀ p) (req p) t ∧ X t ≤ x := by
  sorry

/-- **What a share is worth (Section S5.13(6)).** Party `p` can add `ϱ s x / νb` in every round, or any less: its gate
admits it, whatever came before and whatever the others do. -/
theorem share_always_served (s ϱ νb x c₀ : ℝ) (req : ℕ → ℝ) (hϱ : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hνb : 0 < νb)
    (hreq : ∀ t, 0 ≤ req t) (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ s * x) (t : ℕ) (hle : req (t + 1) ≤ ϱ * (s * x) / νb) :
    Stock.gateAdm ϱ νb (s * x) c₀ req t = req (t + 1) := by
  sorry
end Shares

/-! ### (7) Lives -/

section Lives
open RemovalDebit
open GuaranteeStopped (forfeited certHeld)

/-- **Lives: the first deposits charged once (Section S5.13(7), with Proposition 10.5).** Of `J` deposits the first
`Mstar`, a number fixed in advance, are charged once, and meet the premise of the race. The exposure of every later
one is charged round by round: the allotment `a h` covers all their chances of a harm. Then the chance of a harm is at
most the chance that a certificate fails plus `Mstar η / (η + κ) + L₀`, in which `J` does not enter. -/
theorem first_lives_charged_once {α : Type} [Fintype α] (P : Process α) (J Mstar : ℕ) (hJ : Mstar ≤ J)
    (harm caught : Fin J → List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℝ) (hη : 0 ≤ η)
    (hκ : 0 < κ) (ha : ∀ h, 0 ≤ a h)
    (hrace : ∀ i h, i.val < Mstar → Reach P h → certHeld G h → forfeited (caught i) h = false →
      κ * raceHarmNext P.law (harm i) h ≤ η * raceCatchNext P.law (harm i) (caught i) h)
    (hround : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if Mstar ≤ i.val ∧ forfeited (caught i) h = false then raceHarmNext P.law (harm i) h else 0) ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught fun _ _ => false) T [] ≤
      failWithin P G T [] + Mstar * (η / (η + κ)) + L₀ := by
  sorry

/-- (definition) The accounts of one holder (Section S5.13(7)). It starts with the capital `B`; in round `t` it takes
in `income t`, enters `enter t` identities, each with a deposit `b`, and ends `gone t` of those in force, by exit or
removal, for which it gets back `refund t`, at most the share `1 − s` of their deposits. It never owes. -/
structure Purse (B b s : ℝ) (free income refund : ℕ → ℝ) (enter gone : ℕ → ℕ) : Prop where
  start : free 0 = B
  step : ∀ t, free (t + 1) = free t + income t - b * enter t + refund t
  afford : ∀ t, 0 ≤ free t
  cost : ∀ t, refund t ≤ (1 - s) * b * gone t
  live : ∀ T, ∑ t ∈ range T, gone t ≤ ∑ t ∈ range T, enter t

/-- (helper) What was ever entered, by the capital and all income. -/
theorem identities_held {B b s : ℝ} {free income refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free income refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ (B + ∑ t ∈ range T, income t) / (s * b) := by
  sorry

/-- **Lives: what a capital holds (Section S5.13(7)).** If each identity costs its holder at least the share `s` of a
deposit `b`, at an exit as at a removal, the capital `B` holds at most `B / (s b)` identities over all time, those in
force included. -/
theorem identities_from_capital {B b s : ℝ} {free refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free (fun _ => 0) refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ B / (s * b) := by
  sorry

/-- **Lives: with an income (Section S5.13(7)).** With an income of at most `y` a round to each of `m` parties, at
most `(B + T m y) / (s b)` over `T` rounds. -/
theorem identities_with_income {B b s y : ℝ} {m : ℕ} {free income refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free income refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : ∀ t, income t ≤ m * y) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ (B + T * m * y) / (s * b) := by
  sorry
end Lives

end Veil.ShortBoundsII
