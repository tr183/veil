/-
veil: release 57, what the formulas of an installation left to paper (Propositions 7.24, 7.26, 8.9(b), 8.10(c), 8.11,
and 8.12). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/PanelRest.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Formulas
import Veil.Evidence

/-!
# Veil.PanelRest: seats, strata, the forecast, rates, elasticities, and draws

The escape chance is `ῑ(k) = s ⊕ ρ^k` (`Veil.Menu2.escape s ρ k`), with the floor `s` (`s̄`), the pass chance of a seat
`ρ` (`ρ_A = q ⊕ (1 − d)`), and `a ⊕ b = a + (1 − a) b` (`Veil.Advise.oplus`). The module completes `Veil.Formulas`.

1. Proposition 7.24: `crossover_iff` (`k_×`) and `crossover_removes` for (b); `bestSeats`, `bestSeats_cast`,
   `last_seat_worth_its_price`, `bestSeats_least`, and `doubling_adds_seats` for the closed form of (c).
2. Proposition 7.26 for any number of seats: `strata_general`, and `strata_pass` for the events themselves.
3. Proposition 8.9(b) in continuous time: `lasts_forever_continuous`.
4. Proposition 8.10(c): `each_term_falls`, `each_term_falls_fixed`, `draws_must_grow`, `seats_must_grow`,
   `seat_term_step`, `pass_chance_floor`.
5. Proposition 8.11: `HasElasticity`, `elasticities`, `elasticity_identity`, `elasticity_potency_exposure`,
   `margin_condition`, `cut_condition`, `cut_condition_limit`, `cut_condition_monotone`.
6. Proposition 8.12: `draws_attained`, `draws_none`, `draws_free` for (a); `targetFloor`, `target_optimum`,
   `target_least`, `target_share_limit`, and `target_cost_limit` for (b).

In (b) of Proposition 8.12 the seats `k` and the draws are real numbers, as the paper reads them.
-/

open Finset Filter MeasureTheory ProbabilityTheory
open Veil.Advise (oplus)
open Veil.Menu2 (escape)
open Veil.Formulas
open scoped Topology

namespace Veil.PanelRest

/-! ### 1. Proposition 7.24 -/

/-- **Where the seat term meets the floor (Proposition 7.24(b)).** For `0 < ρ < 1` and `0 < s̄ < 1`, the seat term is at
most the floor, `(1 − s̄) ρ^k ≤ s̄`, exactly from `k_× = ln(s̄/(1 − s̄))/ln ρ` on. -/
theorem crossover_iff {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (1 - s) * r ^ k ≤ s ↔ Real.log (s / (1 - s)) / Real.log r ≤ k := by
  sorry

/-- **From there on the seats remove at most the floor (Proposition 7.24(b)).** Once `(1 − s̄) ρ^k ≤ s̄`, `j` more seats
together lower the escape chance by at most `s̄`, and by less when `s̄` and `ρ` are positive. -/
theorem crossover_removes {s r : ℝ} {k : ℕ} (hs0 : 0 ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : (1 - s) * r ^ k ≤ s)
    (j : ℕ) : escape s r k - escape s r (k + j) ≤ s ∧ (0 < s → 0 < r → escape s r k - escape s r (k + j) < s) := by
  sorry

/-- (definition) The closed form of `k̂` in Proposition 7.24(c): `max(0, ⌊1 + ln(V (1 − s̄)(1 − ρ)/κ)/ln(1/ρ)⌋)`, for
`V` the worth of a unit of escape chance and `κ` the price of a seat. -/
noncomputable def bestSeats (V κ s r : ℝ) : ℕ :=
  ⌊1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r)⌋.toNat

/-- **The closed form, as printed (Proposition 7.24(c)):** the larger of `0` and the whole part. -/
theorem bestSeats_cast (V κ s r : ℝ) :
    (bestSeats V κ s r : ℤ) = max 0 ⌊1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r)⌋ := by
  sorry

/-- **`k̂` counts the seats whose gain is worth at least their price (Proposition 7.24(c)).** For `V, κ > 0`, `s̄ < 1`,
and `0 < ρ < 1`, the gain of seat `i + 1` is worth at least its price exactly when `i + 1 ≤ k̂`. -/
theorem last_seat_worth_its_price {V κ s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (i : ℕ) : κ ≤ V * (escape s r i - escape s r (i + 1)) ↔ i + 1 ≤ bestSeats V κ s r := by
  sorry

/-- **The best number of seats, in closed form (Proposition 7.24(c)).** For `V, κ > 0`, `s̄ < 1`, and `0 < ρ < 1`,
`V ῑ(k) + κ k` is least over all `k` at `k = k̂`, and every larger number costs strictly more. -/
theorem bestSeats_least {V κ s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ j : ℕ, V * escape s r (bestSeats V κ s r) + κ * (bestSeats V κ s r : ℝ) ≤ V * escape s r j + κ * (j : ℝ)) ∧
      ∀ j > bestSeats V κ s r,
        V * escape s r (bestSeats V κ s r) + κ * (bestSeats V κ s r : ℝ) < V * escape s r j + κ * (j : ℝ) := by
  sorry

/-- **Each doubling adds `ln 2/ln(1/ρ)` seats (Proposition 7.24(c)),** before the rounding down and the maximum with
`0`: if `V'/κ'` is twice `V/κ`, the number inside the whole part grows by exactly that. -/
theorem doubling_adds_seats {V κ V' κ' s r : ℝ} (hV : 0 < V) (hκ : 0 < κ) (hs : s < 1) (hr1 : r < 1)
    (h2 : V' / κ' = 2 * (V / κ)) :
    1 + Real.log (V' * (1 - s) * (1 - r) / κ') / Real.log (1 / r) =
      1 + Real.log (V * (1 - s) * (1 - r) / κ) / Real.log (1 / r) + Real.log 2 / Real.log (1 / r) := by
  sorry

/-! ### 2. Proposition 7.26 -/

/-- **Strata do not help the adversary, for any number of seats (Proposition 7.26).** Let seat `i` come from a stratum
in which the adversary holds the share `q i ∈ [0, 1]`, and let an honest seat miss with chance `x = 1 − d ∈ [0, 1]`. The
product of the seats' pass chances is at most `(q̄ ⊕ x)^k`, with `q̄` the mean of the shares and `k` the number of
seats; where every share is `q̄` the two are equal. -/
theorem strata_general {κ : Type*} [Fintype κ] (q : κ → ℝ) (x : ℝ) (hq0 : ∀ i, 0 ≤ q i) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ i, oplus (q i) x ≤ oplus ((∑ i, q i) / Fintype.card κ) x ^ Fintype.card κ ∧
      ((∀ i, q i = (∑ j, q j) / Fintype.card κ) →
        ∏ i, oplus (q i) x = oplus ((∑ i, q i) / Fintype.card κ) x ^ Fintype.card κ) := by
  sorry

/-- **All seats pass (Proposition 7.26), as an event.** On any probability space let the events `P i` that seat `i`
passes be independent, each with chance at most `q i ⊕ (1 − d)`: the seat is held with chance `q i`, and an honest one
misses with chance `1 − d`. Then all of them pass with chance at most `(q̄ ⊕ (1 − d))^k`. -/
theorem strata_pass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
    (P : κ → Set Ω) (hP : iIndepSet P μ) (q : κ → ℝ) (d : ℝ) (hq0 : ∀ i, 0 ≤ q i) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h : ∀ i, μ.real (P i) ≤ oplus (q i) (1 - d)) :
    μ.real (⋂ i, P i) ≤ oplus ((∑ i, q i) / Fintype.card κ) (1 - d) ^ Fintype.card κ := by
  sorry

/-! ### 3. Proposition 8.9(b) in continuous time -/

/-- (helper) The integral of a geometric charge with rate `l = ln ζ ≠ 0`. -/
theorem integral_charge (C z T : ℝ) (hz : 0 < z) (hz1 : Real.log z ≠ 0) :
    ∫ t in (0 : ℝ)..T, C * z ^ t = C * (z ^ T - 1) / Real.log z := by
  sorry

/-- **Forever, in continuous time (Proposition 8.9(b)).** Let the charge at time `t` be `C ζ^t`, with `C > 0` and
`ζ > 0`, against an allowance `L ≥ 0`, and `T₀ = L/C`. What is charged up to time `T` stays within `L` for every
`T ≥ 0` exactly when `T₀ ln(1/ζ) ≥ 1`. That `ζ < 1`, which part (b) supposes, follows from either side. -/
theorem lasts_forever_continuous {C L z : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hz : 0 < z) :
    (∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, C * z ^ t ≤ L) ↔ 1 ≤ L / C * Real.log (1 / z) := by
  sorry

/-! ### 4. Proposition 8.10(c) -/

/-- **Each term meets the rate alone (Proposition 8.10(c)).** Where the charge `γ_t ῑ_t E_t` stays below `C ζ^t`, so do
the floor's part `γ_t E_t s̄_t` and the seats' `γ_t E_t ρ_t^{k_t}`, each at most the charge. Every term may change from
round to round. -/
theorem each_term_falls (g E s r : ℕ → ℝ) (k : ℕ → ℕ) (C z : ℝ) (hg : ∀ t, 0 ≤ g t) (hE : ∀ t, 0 ≤ E t)
    (hs0 : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1) (hr0 : ∀ t, 0 ≤ r t) (hr1 : ∀ t, r t ≤ 1)
    (h : ∀ t, g t * escape (s t) (r t) (k t) * E t ≤ C * z ^ t) (t : ℕ) :
    (g t * E t * s t ≤ g t * escape (s t) (r t) (k t) * E t ∧ g t * E t * s t ≤ C * z ^ t) ∧
      g t * E t * r t ^ k t ≤ g t * escape (s t) (r t) (k t) * E t ∧ g t * E t * r t ^ k t ≤ C * z ^ t := by
  sorry

/-- **With potency and exposure fixed (Proposition 8.10(c)),** `γ E > 0`, the floor and the seat term must themselves
each stay below a multiple of `ζ^t`. -/
theorem each_term_falls_fixed (g E : ℝ) (s r : ℕ → ℝ) (k : ℕ → ℕ) (C z : ℝ) (hg : 0 < g) (hE : 0 < E)
    (hs0 : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1) (hr0 : ∀ t, 0 ≤ r t) (hr1 : ∀ t, r t ≤ 1)
    (h : ∀ t, g * escape (s t) (r t) (k t) * E ≤ C * z ^ t) (t : ℕ) :
    s t ≤ C / (g * E) * z ^ t ∧ r t ^ k t ≤ C / (g * E) * z ^ t := by
  sorry

/-- **The draws must grow by about `1/ζ` a round (Proposition 8.10(c)).** A clean record of `N` draws certifies the
common cause at `1 − δ_c^(1/N)`, at the level `δ_c ∈ (0, 1)`, which is at least `a/(N + a)` with `a = ln(1/δ_c)`. If
that certified floor stays below `K ζ^t`, `K, ζ > 0`, then the draws number at least `a ((1/K)(1/ζ)^t − 1)` in round
`t`. -/
theorem draws_must_grow (δ K z : ℝ) (N : ℕ → ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hz : 0 < z)
    (hN : ∀ t, 0 < N t) (h : ∀ t, 1 - Real.exp (Real.log δ / N t) ≤ K * z ^ t) (t : ℕ) :
    Real.log (1 / δ) * (1 / K * (1 / z) ^ t - 1) ≤ N t := by
  sorry

/-- **The seats must grow by `ln(1/ζ)/ln(1/ρ_A)` a round (Proposition 8.10(c)).** At a fixed pass chance
`0 < ρ_A < 1`, a seat term `ρ_A^{k_t}` is below `K ζ^t`, `K, ζ > 0`, exactly when
`k_t ≥ t ln(1/ζ)/ln(1/ρ_A) − ln K/ln(1/ρ_A)`. -/
theorem seats_must_grow (r K z : ℝ) (k t : ℕ) (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 < K) (hz : 0 < z) :
    r ^ k ≤ K * z ^ t ↔ t * (Real.log (1 / z) / Real.log (1 / r)) - Real.log K / Real.log (1 / r) ≤ k := by
  sorry

/-- **A seat term that falls by `ζ`, and what it costs honest service (Proposition 8.10(c)).** With the seats read as a
real number, `0 < ρ_A < 1`, and `0 < ζ`: the seat term falls by the factor `ζ` exactly when `ln(1/ζ)/ln(1/ρ_A)` seats
are added. If honest seats refuse an honest action with chance `f < 1`, the chance `(1 − f)^k` that it passes them all
is then multiplied by `ζ^{ε_h}`, with `ε_h = ln(1 − f)/ln ρ_A` of Proposition 7.25. -/
theorem seat_term_step (r z f k k' : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hz : 0 < z) (hf : f < 1) :
    (r ^ k' = z * r ^ k ↔ k' = k + Real.log (1 / z) / Real.log (1 / r)) ∧
      (r ^ k' = z * r ^ k → (1 - f) ^ k' = z ^ (Real.log (1 - f) / Real.log r) * (1 - f) ^ k) := by
  sorry

/-- **What a lower `ρ_A` can do is bounded (Proposition 8.10(c)).** `ρ_A = q̄ ⊕ (1 − d)` is at least each of `q̄` and
`1 − d`, for chances. -/
theorem pass_chance_floor (q d : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    max q (1 - d) ≤ oplus q (1 - d) := by
  sorry

/-! ### 5. Proposition 8.11 -/

/-- (definition) `f` has the elasticity `ε` at `x`: it is differentiable there, with `f'(x) = ε f(x)/x`. Where `x` and
`f x` are not zero, `ε` is `x f'(x)/f(x)`. -/
def HasElasticity (f : ℝ → ℝ) (ε x : ℝ) : Prop := HasDerivAt f (ε * f x / x) x

/-- **The definition is the usual one:** at `x ≠ 0` with `f x ≠ 0`, `f` has elasticity `ε` at `x` exactly when it is
differentiable there and `x f'(x)/f(x) = ε`. -/
theorem hasElasticity_iff (f : ℝ → ℝ) (ε x : ℝ) (hx : x ≠ 0) (hf : f x ≠ 0) :
    HasElasticity f ε x ↔ DifferentiableAt ℝ f x ∧ x * deriv f x / f x = ε := by
  sorry

/-- **The elasticities of the escape chance (Proposition 8.11).** For `s̄, q̄, d ∈ (0, 1)` and `k` seats, write
`ρ = q̄ ⊕ (1 − d)`, `x = ρ^k`, and `ῑ = s̄ ⊕ x`. The elasticity of `ῑ` in `s̄` is `s̄ (1 − x)/ῑ`; in `ρ_A` it is
`ε_ρ = k (1 − s̄) x/ῑ`; in `q̄` it is `ε_ρ q̄ d/ρ`; and in the honest miss `1 − d` it is `ε_ρ (1 − q̄)(1 − d)/ρ`. -/
theorem elasticities (s q d : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) (hq0 : 0 < q) (hq1 : q < 1) (_hd0 : 0 < d)
    (hd1 : d < 1) :
    let ρ : ℝ := oplus q (1 - d)
    let x : ℝ := ρ ^ k
    let i : ℝ := oplus s x
    let ερ : ℝ := k * (1 - s) * x / i
    HasElasticity (fun s => oplus s (ρ ^ k)) (s * (1 - x) / i) s ∧
      HasElasticity (fun r => oplus s (r ^ k)) ερ ρ ∧
      HasElasticity (fun q => oplus s (oplus q (1 - d) ^ k)) (ερ * (q * d / ρ)) q ∧
      HasElasticity (fun h => oplus s (oplus q h ^ k)) (ερ * ((1 - q) * (1 - d) / ρ)) (1 - d) := by
  sorry

/-- **The identity (Proposition 8.11):** for `k ≥ 1` seats, `ε_s + ε_ρ/k = 1 − s̄ x/ῑ`. -/
theorem elasticity_identity (s x : ℝ) (k : ℕ) (hk : k ≠ 0) (hi : oplus s x ≠ 0) :
    s * (1 - x) / oplus s x + k * (1 - s) * x / oplus s x / k = 1 - s * x / oplus s x := by
  sorry

/-- **Potency and exposure have elasticity `1` in `γ ῑ E` (Proposition 8.11).** -/
theorem elasticity_potency_exposure (g i E : ℝ) (hg : g ≠ 0) (hE : E ≠ 0) :
    HasElasticity (fun g => g * i * E) 1 g ∧ HasElasticity (fun E => g * i * E) 1 E := by
  sorry

/-- **Which term to lower, at the margin (Proposition 8.11).** For `s̄ ∈ (0, 1)`, a seat term `x`, and `ῑ = s̄ ⊕ x > 0`,
a small proportional cut in `ρ_A` lowers `ῑ` more than the same cut in `s̄`, that is `ε_ρ > ε_s`, exactly when
`x > s̄/(k (1 − s̄) + s̄)`. -/
theorem margin_condition (s x : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) (hi : 0 < oplus s x) :
    s * (1 - x) / oplus s x < k * (1 - s) * x / oplus s x ↔ s / (k * (1 - s) + s) < x := by
  sorry

/-- **Which term to lower, for a cut by the share `r` (Proposition 8.11).** Cutting `ρ_A` by the share `r` leaves a
smaller escape chance than cutting `s̄` by it exactly when `(1 − s̄) x (1 − (1 − r)^k) > r s̄ (1 − x)`, `x = ρ_A^k`. The
two falls are the two sides. -/
theorem cut_condition (s ρ r : ℝ) (k : ℕ) :
    (escape s ρ k - escape s ((1 - r) * ρ) k = (1 - s) * ρ ^ k * (1 - (1 - r) ^ k) ∧
        escape s ρ k - escape ((1 - r) * s) ρ k = r * s * (1 - ρ ^ k)) ∧
      (escape s ((1 - r) * ρ) k < escape ((1 - r) * s) ρ k ↔
        r * s * (1 - ρ ^ k) < (1 - s) * ρ ^ k * (1 - (1 - r) ^ k)) := by
  sorry

/-- (helper) `1 − (1 − r)^k` is `r` times a sum of `k` powers of `1 − r`. -/
theorem cut_sum (r : ℝ) (k : ℕ) : 1 - (1 - r) ^ k = r * ∑ i ∈ range k, (1 - r) ^ i := by
  sorry

/-- **The condition for a cut tends to the condition at the margin (Proposition 8.11):** `(1 − (1 − r)^k)/r` tends to
`k` as `r` falls to `0`. -/
theorem cut_condition_limit (k : ℕ) :
    Tendsto (fun r : ℝ => (1 - (1 - r) ^ k) / r) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
  sorry

/-- **A larger cut asks no less of `x` (Proposition 8.11).** For cuts `r ≤ r'` in `(0, 1]` and `s̄ ∈ (0, 1)`, the
condition for a cut by `r` reads `x > s̄/(φ(r)(1 − s̄) + s̄)` with `φ(r) = (1 − (1 − r)^k)/r`; `φ` does not rise with
`r` and is at most `k`; so the bound on `x` never falls with `r`, and is never below that at the margin. -/
theorem cut_condition_monotone (s : ℝ) (k : ℕ) (hs0 : 0 < s) (hs1 : s < 1) :
    let φ : ℝ → ℝ := fun r => (1 - (1 - r) ^ k) / r
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        r * s * (1 - x) < (1 - s) * x * (1 - (1 - r) ^ k) ↔ s / (φ r * (1 - s) + s) < x) ∧
      AntitoneOn φ (Set.Ioc 0 1) ∧ (∀ r ∈ Set.Ioc (0 : ℝ) 1, φ r ≤ k) ∧
      MonotoneOn (fun r => s / (φ r * (1 - s) + s)) (Set.Ioc 0 1) ∧
        ∀ r ∈ Set.Ioc (0 : ℝ) 1, s / (k * (1 - s) + s) ≤ s / (φ r * (1 - s) + s) := by
  sorry

/-! ### 6. Proposition 8.12 -/

/-- **Where the square-root law is attained (Proposition 8.12(a)).** With a price `π > 0` a draw, `V ≥ 0`, and `a > 0`,
if `√(V a/π) ≥ a` then `N = √(V a/π) − a ≥ 0` draws cost exactly the bound of `Veil.Formulas.draws_sqrt_law`, and so
no more than any other number `N' ≥ 0`. -/
theorem draws_attained {V a π : ℝ} (hV : 0 ≤ V) (ha : 0 < a) (hπ : 0 < π) (h : a ≤ Real.sqrt (V * a / π)) :
    let N : ℝ := Real.sqrt (V * a / π) - a
    0 ≤ N ∧ V * a / (N + a) + π * N = 2 * Real.sqrt (V * a * π) - π * a ∧
      ∀ N' : ℝ, 0 ≤ N' → V * a / (N + a) + π * N ≤ V * a / (N' + a) + π * N' := by
  sorry

/-- **Otherwise no draw is worth its price (Proposition 8.12(a)).** If `√(V a/π) < a`, the least cost over `N ≥ 0` is at
`N = 0`, and any draws cost strictly more. -/
theorem draws_none {V a π : ℝ} (hV : 0 ≤ V) (ha : 0 < a) (hπ : 0 < π) (h : Real.sqrt (V * a / π) < a) {N : ℝ}
    (hN : 0 ≤ N) :
    V * a / (0 + a) + π * 0 ≤ V * a / (N + a) + π * N ∧
      (0 < N → V * a / (0 + a) + π * 0 < V * a / (N + a) + π * N) := by
  sorry

/-- **Draws that cost nothing (Proposition 8.12(a)).** At `π = 0` the bound is `0`, and some number `N ≥ 0` of draws
attains it only if `V = 0`. -/
theorem draws_free {V a : ℝ} (_hV : 0 ≤ V) (ha : 0 < a) :
    2 * Real.sqrt (V * a * 0) - 0 * a = 0 ∧ ∀ N : ℝ, 0 ≤ N → (V * a / (N + a) + 0 * N = 0 ↔ V = 0) := by
  sorry

/-- (definition) The floor `s̄* = (√(Υ² + 4 Υ ῑ*) − Υ)/2` of Proposition 8.12(b), for the target `t` (`ῑ*`). -/
noncomputable def targetFloor (Y t : ℝ) : ℝ := (Real.sqrt (Y ^ 2 + 4 * Y * t) - Y) / 2

/-- **The optimum of Proposition 8.12(b).** For `Υ > 0` and a target `ῑ* > 0`, `0 < s̄* < ῑ*`, and with
`x* = ῑ* − s̄*`, `s̄*² = Υ x*`. -/
theorem target_optimum {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    0 < targetFloor Y t ∧ targetFloor Y t < t ∧ targetFloor Y t ^ 2 = Y * (t - targetFloor Y t) := by
  sorry

/-- (helper) The two convexity bounds behind Proposition 8.12(b): for positive numbers `1/s ≥ 1/s₀ − (s − s₀)/s₀²`, and
strictly unless `s = s₀`. -/
theorem inv_tangent {s s0 : ℝ} (hs : 0 < s) (hs0 : 0 < s0) :
    1 / s0 - (s - s0) / s0 ^ 2 ≤ 1 / s ∧ (s ≠ s0 → 1 / s0 - (s - s0) / s0 ^ 2 < 1 / s) := by
  sorry

/-- **The least cost of a target (Proposition 8.12(b)).** Seats cost `κ > 0` each and draws `π > 0` each, `0 < ρ < 1`,
`a > 0`, and `Υ = π a ln(1/ρ)/κ`. Among all real numbers `k` of seats and floors `s > 0` that meet the target,
`s + ρ^k ≤ ῑ*`, the cost `κ k + π a/s` is least at `s̄*` and `k* = ln(1/x*)/ln(1/ρ)`, `x* = ῑ* − s̄*`, where the target
is met exactly, and nowhere else. For `ῑ* ≤ 1` the optimal `k*` is positive. -/
theorem target_least {κ π a ρ t : ℝ} (hκ : 0 < κ) (hπ : 0 < π) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) :
    let Y : ℝ := π * a * Real.log (1 / ρ) / κ
    let s' : ℝ := targetFloor Y t
    let k' : ℝ := Real.log (1 / (t - s')) / Real.log (1 / ρ)
    (0 < s' ∧ s' + ρ ^ k' = t ∧ s' ^ 2 = Y * ρ ^ k' ∧ (t ≤ 1 → 0 < k')) ∧
      ∀ s k : ℝ, 0 < s → s + ρ ^ k ≤ t →
        κ * k' + π * (a / s') ≤ κ * k + π * (a / s) ∧
          ((s, k) ≠ (s', k') → κ * k' + π * (a / s') < κ * k + π * (a / s)) := by
  sorry

/-- (helper) `s̄*/ῑ*` tends to `1` as the target falls to `0`. -/
theorem targetFloor_ratio {Y : ℝ} (hY : 0 < Y) : Tendsto (fun t => targetFloor Y t / t) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **As the target falls, the seat term's share of it is about `ῑ*/Υ` (Proposition 8.12(b)):** the ratio of `x*/ῑ*` to
`ῑ*/Υ` tends to `1`. -/
theorem target_share_limit {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun t => (t - targetFloor Y t) / t / (t / Y)) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **As the target falls, the cost is about `π a/ῑ*` (Proposition 8.12(b)):** the ratio of the least cost to it tends
to `1`; the draws' part outgrows the seats'. -/
theorem target_cost_limit {κ π a ρ : ℝ} (hκ : 0 < κ) (hπ : 0 < π) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let Y : ℝ := π * a * Real.log (1 / ρ) / κ
    Tendsto (fun t => (κ * (Real.log (1 / (t - targetFloor Y t)) / Real.log (1 / ρ)) + π * (a / targetFloor Y t)) /
      (π * a / t)) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Veil.PanelRest
