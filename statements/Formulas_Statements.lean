/-
veil: release 52, the formulas an installation computes (Propositions 7.23 to 7.26, 8.8(e), 8.9 to 8.12, 10.16(c), and
10.17, part 6). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/Formulas.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise

/-!
# Veil.Formulas: the formulas an installation computes

The per-round charge `γ ῑ E`, with the escape chance `ῑ = s̄ ⊕ ρ_A^k` (`Veil.Menu2.escape`), the pass chance
`ρ_A = q̄ ⊕ (1 − d)`, and `a ⊕ b = a + (1 − a) b` (`Veil.Advise.oplus`); the ledger's forecast of rounds of service; the
rates the safeguards must meet (Proposition 8.8); the counts of Propositions 8.3 and 10.17; and the split of `δ`. Numbers
in the docstrings are Appendix D's and come from `examples/formulas.py`.

A. The algebra of `⊕`: a commutative monoid with identity `0` and absorbing `1`, in which survival multiplies
   (`1 − a ⊕ b = (1 − a)(1 − b)`), so the hazard `−log(1 − ·)` adds; `max ≤ ⊕ ≤ +`, with gap `a b` (Proposition 7.23).
B. The two `⊕` of the escape chance are conditionings (total probability), not independence (Proposition 7.23).
C. Seats: each removes the share `1 − ρ` of the excess over the floor; past the crossover the escape chance is within
   `1 + ρ^j` of the floor; the least of `V ῑ(k) + κ k` is at the seat count where the next seat's gain falls below `κ`
   (Proposition 7.24); strata do not help the adversary (Proposition 7.26).
D. Draws: `V a/(N + a) + π N ≥ 2 √(V a π) − π a`, the square-root law (Proposition 8.12).
E. The forecast: falling and growing charges; forever exactly when the charge falls by at least `1/R₀` of itself a
   round (Proposition 8.9).
F. Required rates: the rates add (Proposition 8.8(e)); a `⊕` charge is summable exactly when each term's is
   (Proposition 8.10).
G. The exchange rate: `(1 − f)^k = (ρ^k)^θ`, `θ = log(1 − f)/log ρ` (Proposition 7.25).
H. Sample sizes: `(1 − ε) a/ε ≤ a/(−log(1 − ε)) ≤ a/ε` (Proposition 10.17, part 6).
I. The `δ` split: the proportional split `δᵢ = D wᵢ/W` maximizes `∑ wᵢ log δᵢ` subject to `∑ δᵢ ≤ D`.
J. Composition: `∑ aᵢ − (∑ aᵢ)²/2 ≤ 1 − ∏(1 − aᵢ) ≤ ∑ aᵢ` (Proposition 8.9(d)).
K. Evidence from use under geometric use: `x_t ≥ (1 − 1/g) X_t`, and the certified charge a round stays above
   `(1 − 1/g) min(u₀ X_t, a/(2K))` (Proposition 10.16(c)).
-/

open scoped BigOperators
open Finset
open Veil.Advise (oplus)
open Veil.Menu2 (escape)

namespace Veil.Formulas

noncomputable section

/-! ## A. The algebra of `⊕` -/

/-- **`⊕` commutes** (Proposition 7.23(a)). -/
theorem oplus_comm (a b : ℝ) : oplus a b = oplus b a := by
  sorry

/-- **`⊕` is associative** (Proposition 7.23(a)). -/
theorem oplus_assoc (a b c : ℝ) : oplus (oplus a b) c = oplus a (oplus b c) := by
  sorry

/-- **`0` is the identity of `⊕`** (Proposition 7.23(a)). -/
theorem oplus_zero (a : ℝ) : oplus a 0 = a := by
  sorry

/-- **`0` is the identity of `⊕`, on the left** (Proposition 7.23(a)). -/
theorem zero_oplus (a : ℝ) : oplus 0 a = a := by
  sorry

/-- **`1` absorbs** (Proposition 7.23(a)). -/
theorem oplus_one (a : ℝ) : oplus a 1 = 1 := by
  sorry

/-- **Survival multiplies** (Proposition 7.23(a)). `1 − a ⊕ b = (1 − a)(1 − b)`. -/
theorem one_sub_oplus (a b : ℝ) : 1 - oplus a b = (1 - a) * (1 - b) := by
  sorry

/-- **The gap to the sum** is the product (Proposition 7.23(a)): `a + b − a ⊕ b = a b`. -/
theorem add_sub_oplus (a b : ℝ) : a + b - oplus a b = a * b := by
  sorry

/-- **`⊕` is at most the sum** of two chances that are not negative (Proposition 7.23(a)). -/
theorem oplus_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : oplus a b ≤ a + b := by
  sorry

/-- **`⊕` is at least its first term** when that term is at most `1` (Proposition 7.23(a)). -/
theorem le_oplus_left {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a ≤ oplus a b := by
  sorry

/-- **`⊕` is at least its second term** when that term is at most `1` (Proposition 7.23(a)). -/
theorem le_oplus_right {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : b ≤ oplus a b := by
  sorry

/-- **`⊕` of chances is not negative.** -/
theorem oplus_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) : 0 ≤ oplus a b := by
  sorry

/-- **`⊕` of chances is at most `1`.** -/
theorem oplus_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) : oplus a b ≤ 1 := by
  sorry

/-- **The hazard coordinate adds** (Proposition 7.23(a)). For chances below `1`, `−log(1 − a ⊕ b) = −log(1 − a) − log(1 − b)`. -/
theorem neglog_oplus {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    -Real.log (1 - oplus a b) = -Real.log (1 - a) + -Real.log (1 - b) := by
  sorry

/-- **The seat's pass chance in catch form:** `1 − q ⊕ (1 − d) = (1 − q) d`. -/
theorem catch_seat (q d : ℝ) : 1 - oplus q (1 - d) = (1 - q) * d := by
  sorry

/-- **The two terms are complements** (Proposition 7.23(c)). Lowering `a` to `a'` and `b` to `b'` together gains `(a − a')(b − b')` more
than the two gains apart: each term's marginal value is `1 −` the other. -/
theorem oplus_complements (a a' b b' : ℝ) :
    (oplus a b - oplus a' b') - ((oplus a b - oplus a' b) + (oplus a b - oplus a b')) = (a - a') * (b - b') := by
  sorry

/-- **Stratified seats do not help the adversary** (Proposition 7.26). Two seats drawn from strata in which the adversary holds the
shares `q₁, q₂` both pass with chance at most that of two seats drawn i.i.d. at the mean share:
`(q₁ ⊕ m)(q₂ ⊕ m) ≤ (q̄ ⊕ m)²`, `q̄ = (q₁ + q₂)/2` (AM–GM, the pass chance being affine in the share). -/
theorem strata_two (q₁ q₂ m : ℝ) :
    oplus q₁ m * oplus q₂ m ≤ oplus ((q₁ + q₂) / 2) m ^ 2 := by
  sorry

/-! ## B. Both `⊕` of the escape chance are conditionings -/

/-- **Total probability gives `⊕`** (Proposition 7.23(b)). An event of chance `p ≤ b`, inside which the pass chance is `y ≤ 1`, and a pass
chance `z ≤ x ≤ 1` outside it, give a pass chance `p y + (1 − p) z ≤ b ⊕ x`. No independence between the event and
the passes is used: the blind round in `ῑ = s̄ ⊕ ρ^k`, and the adversarial seat in `ρ = q̄ ⊕ (1 − d)`. -/
theorem total_le_oplus {p b y z x : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ b) (hp1 : p ≤ 1) (hy : y ≤ 1) (hz : z ≤ x)
    (hx : x ≤ 1) : p * y + (1 - p) * z ≤ oplus b x := by
  sorry

/-! ## C. Seats -/

/-- **The excess over the floor** is the seat term, `ῑ − s = (1 − s) ρ^k` (Proposition 7.24). -/
theorem escape_sub_floor (s r : ℝ) (k : ℕ) : escape s r k - s = (1 - s) * r ^ k := by
  sorry

/-- **The gain of the `(k+1)`-th seat** (Proposition 7.24(a)) is `(1 − s)(1 − ρ) ρ^k`. -/
theorem seat_gain (s r : ℝ) (k : ℕ) : escape s r k - escape s r (k + 1) = (1 - s) * (1 - r) * r ^ k := by
  sorry

/-- **Each seat's gain is `ρ` times the one before** (Proposition 7.24(a)). -/
theorem seat_gain_ratio (s r : ℝ) (k : ℕ) :
    escape s r (k + 1) - escape s r (k + 2) = r * (escape s r k - escape s r (k + 1)) := by
  sorry

/-- **The excess over the floor falls by `ρ` a seat** (Proposition 7.24(a)). -/
theorem excess_after_seats (s r : ℝ) (k j : ℕ) : escape s r (k + j) - s = r ^ j * (escape s r k - s) := by
  sorry

/-- **Past the crossover** (Proposition 7.24(b)). Once the seat term is at most the floor, `(1 − s) ρ^k ≤ s`, `j` more seats leave the
escape chance within `s (1 + ρ^j)`: they can remove at most the floor's own size, and less with each seat. -/
theorem past_crossover {s r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hx : (1 - s) * r ^ k ≤ s) (j : ℕ) :
    escape s r (k + j) ≤ s * (1 + r ^ j) := by
  sorry

/-- (helper) The priced cost of `k` seats, `V ῑ(s, ρ, k) + κ k`. -/
def seatCost (V κ s r : ℝ) (k : ℕ) : ℝ := V * escape s r k + κ * (k : ℝ)

/-- (helper) One more seat changes the cost by `κ − V (1 − s)(1 − ρ) ρ^k`. -/
theorem seatCost_succ (V κ s r : ℝ) (k : ℕ) :
    seatCost V κ s r (k + 1) = seatCost V κ s r k + (κ - V * ((1 - s) * (1 - r) * r ^ k)) := by
  sorry

/-- **The best number of seats, priced** (Proposition 7.24(c)). Let a unit of escape chance be worth `V ≥ 0` and a seat cost `κ`, with
`s ≤ 1` and `0 ≤ ρ ≤ 1`. If the `(k+1)`-th seat's gain is worth at most `κ` and (for `k > 0`) the `k`-th seat's is worth
at least `κ`, then `k` minimizes `V ῑ(s, ρ, j) + κ j` over all `j`. The closed form
`k* = max(0, ⌊1 + log(V(1 − s)(1 − ρ)/κ)/log(1/ρ)⌋)` meets these conditions (checked against the least over all `k` on
3,000 random cases, `examples/formulas.py`, part B). -/
theorem best_seats {V κ s r : ℝ} {k : ℕ} (hV : 0 ≤ V) (hs : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hup : V * ((1 - s) * (1 - r) * r ^ k) ≤ κ)
    (hdown : 0 < k → κ ≤ V * ((1 - s) * (1 - r) * r ^ (k - 1))) (j : ℕ) :
    V * escape s r k + κ * (k : ℝ) ≤ V * escape s r j + κ * (j : ℝ) := by
  sorry

/-- **The share identity behind the elasticities** (Proposition 8.11). With `x = ρ^k`, `s (1 − x) + (1 − s) x = s ⊕ x − s x`: the
elasticity of `ῑ` in `s̄` plus `1/k` times its elasticity in `ρ_A` is `1 − s̄ ρ_A^k/ῑ`. -/
theorem share_identity (s x : ℝ) : s * (1 - x) + (1 - s) * x = oplus s x - s * x := by
  sorry

/-! ## D. Draws: the square-root law -/

/-- **The square-root law.** For a value `V ≥ 0` a unit of the floor, `a = log(1/δ) > 0`, and a price `π ≥ 0` a draw,
the floor's clean-record lower bound `a/(N + a)` (Proposition 8.3(a)) and the draws together cost at least
`2 √(V a π) − π a`, whatever `N ≥ 0` (Proposition 8.12(a); `examples/formulas.py`, part C). For `π > 0`,
`N + a = √(V a/π)` attains it when that is at least `a`; for `π = 0` the bound is `0`, attained only when
`V = 0`. Attainment is not part of this statement. -/
theorem draws_sqrt_law {V a π N : ℝ} (hV : 0 ≤ V) (ha : 0 < a) (hπ : 0 ≤ π) (hN : 0 ≤ N) :
    2 * Real.sqrt (V * a * π) - π * a ≤ V * a / (N + a) + π * N := by
  sorry

/-! ## E. The forecast of rounds of service -/

/-- **Charges that fall** (Proposition 8.9(a)). For a first charge `C > 0` falling by `0 ≤ ζ < 1` a round, `T` rounds fit `L` exactly
when `ζ^T ≥ 1 − (1 − ζ) L/C`. -/
theorem decay_sum_le_iff {C L ζ : ℝ} (hC : 0 < C) (hζ1 : ζ < 1) (T : ℕ) :
    ∑ t ∈ range T, C * ζ ^ t ≤ L ↔ 1 - (1 - ζ) * L / C ≤ ζ ^ T := by
  sorry

/-- **Forever** (Proposition 8.9(b)). Charges falling by `0 ≤ ζ < 1` from `C > 0` fit `L` for every horizon exactly when
`C ≤ (1 − ζ) L`: the charge must fall by at least `1/R₀` of itself a round, `R₀ = L/C`. -/
theorem decay_forever_iff {C L ζ : ℝ} (hC : 0 < C) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    (∀ T : ℕ, ∑ t ∈ range T, C * ζ ^ t ≤ L) ↔ C ≤ (1 - ζ) * L := by
  sorry

/-- **Charges that grow** (Proposition 8.9(c)). For a first charge `C > 0` growing by `r > 1` a round, `T` rounds fit `L` exactly when
`r^T ≤ 1 + (r − 1) L/C`: growth turns the static horizon `L/C` into a logarithmic one. -/
theorem growth_sum_le_iff {C L r : ℝ} (hC : 0 < C) (hr : 1 < r) (T : ℕ) :
    ∑ t ∈ range T, C * r ^ t ≤ L ↔ r ^ T ≤ 1 + (r - 1) * L / C := by
  sorry

/-! ## F. Required rates -/

/-- **How fast the other factors must fall** (Proposition 8.8(e)). With potency growing by `ρ` and use by `g` a round (`ρ g > 0`), a first
floor `χ > 0`, and `L > 0`, the level `W` lasts forever under Proposition 8.8(d) exactly when the other factors fall
by `ζ ≤ (1 − χ W/L)/(ρ g)`. In logs: `log(1/ζ) ≥ log ρ + log g + log(1/(1 − 1/R₀))`, `R₀ = L/(χ W)`: the rates add. -/
theorem required_fall_iff {χ L W ζ ρ g : ℝ} (hχ : 0 < χ) (hL : 0 < L) (hρg : 0 < ρ * g) :
    W ≤ L * (1 - ζ * ρ * g) / χ ↔ ζ ≤ (1 - χ * W / L) / (ρ * g) := by
  sorry

/-- **Proposition 8.8(e), the rates add.** With potency growing by `ρ > 0` and use by `g > 0` a round, a first floor
`χ > 0` per unit of work, an allowance `L`, and a work `W` that the allowance would carry for `R₀ = L/(χ W) > 1`
rounds at round `0`'s floor, the work `W gᵗ` lasts forever under Proposition 8.8(d) exactly when the other factors fall
by `ζ > 0` a round with `log(1/ζ) ≥ log ρ + log g + log(R₀/(R₀ − 1))`, `R₀/(R₀ − 1) = L/(L − χ W)`: the rate at which the
safeguards must lower the floor is the sum of the rate at which potency grows, the rate at which use grows, and a rate
for the horizon. Over a year of `Y` rounds the three yearly factors multiply. -/
theorem rates_add {χ L W ζ ρ g : ℝ} (hχ : 0 < χ) (hL : 0 < L) (hζ : 0 < ζ) (hρ : 0 < ρ) (hg : 0 < g)
    (hR : χ * W < L) :
    W ≤ L * (1 - ζ * ρ * g) / χ ↔
      Real.log ρ + Real.log g + Real.log (L / (L - χ * W)) ≤ Real.log (1 / ζ) := by
  sorry

/-- **A `⊕` charge is summable exactly when each term's is** (Proposition 8.10(a)). For chances `aₜ, bₜ ∈ [0, 1]` and weights `cₜ ≥ 0`
(potency times work), `∑ cₜ (aₜ ⊕ bₜ)` is finite iff `∑ cₜ aₜ` and `∑ cₜ bₜ` are: the floor and the seat term, each
weighted by potency times work, must each be summable on its own. -/
theorem summable_oplus_iff {a b c : ℕ → ℝ} (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (hb0 : ∀ t, 0 ≤ b t)
    (hb1 : ∀ t, b t ≤ 1) (hc : ∀ t, 0 ≤ c t) :
    Summable (fun t => c t * oplus (a t) (b t)) ↔
      Summable (fun t => c t * a t) ∧ Summable (fun t => c t * b t) := by
  sorry

/-- **`⊕` falls at the rate of its slower term** (Proposition 8.10(b)). If `aₜ ≤ A αᵗ` and `bₜ ≤ B βᵗ` with `0 ≤ α ≤ β`, `A ≥ 0`, then
`aₜ ⊕ bₜ ≤ (A + B) βᵗ`; with `a ⊕ b ≥ max(a, b)`, no faster rate holds when one term falls only at `β`. -/
theorem oplus_rate_le {a b A B α β : ℝ} (t : ℕ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hA : 0 ≤ A) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (ha : a ≤ A * α ^ t) (hb : b ≤ B * β ^ t) : oplus a b ≤ (A + B) * β ^ t := by
  sorry

/-! ## G. The exchange rate between the seat term and honest service -/

/-- **Honest service is a power of the seat term** (Proposition 7.25). For `0 < ρ ≠ 1` and `f < 1`, `(1 − f)^k = (ρ^k)^θ` with
`θ = log(1 − f)/log ρ`, for every `k`: with `f = f_A`, the chance an honest action passes all `k` seats is the seat term
`ρ_A^k` raised to `θ` (`θ = 0.03845` in Appendix D). -/
theorem honest_pass_eq_rpow {r f : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (hf : f < 1) (k : ℕ) :
    (1 - f) ^ k = (r ^ k) ^ (Real.log (1 - f) / Real.log r) := by
  sorry

/-! ## H. Sample sizes -/

/-- **The zero-failure count, bracketed** (Proposition 10.17, part 6). For `0 < ε < 1` and `a ≥ 0`, the real count `a/(−log(1 − ε))` lies in
`[(1 − ε) a/ε, a/ε]`; the least whole count is its ceiling (Proposition 10.17, part 1). -/
theorem zero_fail_bracket {ε a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 0 ≤ a) :
    (1 - ε) * a / ε ≤ a / (-Real.log (1 - ε)) ∧ a / (-Real.log (1 - ε)) ≤ a / ε := by
  sorry

/-! ## I. The δ split -/

/-- **The proportional split is best** (Proposition 10.17, part 6). For weights `wᵢ > 0` (draws per e-fold of confidence, `1/(−log(1 − εᵢ))`)
and shares `δᵢ > 0` with `∑ δᵢ ≤ D`, `D > 0`, the total `∑ wᵢ log δᵢ` is at most its value at `δᵢ = D wᵢ/W`,
`W = ∑ wᵢ`: so the total zero-failure count `∑ wᵢ log(1/δᵢ)` is least when each certificate's share is proportional
to its weight, the hardest target taking the largest share. -/
theorem split_least {ι : Type*} (S : Finset ι) (w δ : ι → ℝ) (D : ℝ) (hw : ∀ i ∈ S, 0 < w i)
    (hδ : ∀ i ∈ S, 0 < δ i) (hD : 0 < D) (hsum : ∑ i ∈ S, δ i ≤ D) :
    ∑ i ∈ S, w i * Real.log (δ i) ≤ ∑ i ∈ S, w i * Real.log (D * w i / ∑ j ∈ S, w j) := by
  sorry

/-! ## J. Composition -/

/-- **The additive ledger against independent harms** (Proposition 8.9(d)). For chances `aᵢ ∈ [0, 1]`,
`∑ aᵢ − (∑ aᵢ)²/2 ≤ 1 − ∏(1 − aᵢ)`: where the harms are independent, the sum overcharges by at most `(∑ aᵢ)²/2`,
`0.45%` of an allowance of `9/1000`. -/
theorem sum_sub_sq_le_union {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ a i)
    (h1 : ∀ i ∈ S, a i ≤ 1) : ∑ i ∈ S, a i - (∑ i ∈ S, a i) ^ 2 / 2 ≤ 1 - ∏ i ∈ S, (1 - a i) := by
  sorry

/-- **Boole, in `⊕` form** (Proposition 8.9(d)). For chances `aᵢ ∈ [0, 1]`, `1 − ∏(1 − aᵢ) ≤ ∑ aᵢ`. -/
theorem union_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ a i)
    (h1 : ∀ i ∈ S, a i ≤ 1) : 1 - ∏ i ∈ S, (1 - a i) ≤ ∑ i ∈ S, a i := by
  sorry

/-! ## K. Evidence from use under geometric use (Proposition 10.16(c)) -/

/-- **This round's use is a fixed share of all use so far** (Proposition 10.16(c)). With `xₜ = x₀ gᵗ`, `x₀ ≥ 0`, `g > 1`, and
`Xₜ = x₀ + ⋯ + xₜ`, `xₜ ≥ (1 − 1/g) Xₜ`. -/
theorem use_share_ge {x₀ g : ℝ} (hx : 0 ≤ x₀) (hg : 1 < g) (t : ℕ) :
    (1 - 1 / g) * ∑ s ∈ range (t + 1), x₀ * g ^ s ≤ x₀ * g ^ t := by
  sorry

/-- **The certified charge of evidence drawn from use stays up** (Proposition 10.16(c)). Under the premise of Proposition 10.16(a) with
evidence `E₀ + K Xₜ`, once `K Xₜ ≥ E₀ + a`, a round whose use `xₜ` is at least `(1 − 1/g) Xₜ` is charged at least
`(1 − 1/g) a/(2K)`: under geometric use the certified charge a round does not fall toward zero (`examples/formulas.py`, part M:
it tends to `(1 − 1/g) a/K`). -/
theorem use_charge_ge {x X E₀ K a g : ℝ} (hK : 0 < K) (ha : 0 < a) (hE : 0 ≤ E₀) (hg : 1 < g)
    (hx : (1 - 1 / g) * X ≤ x) (hX : E₀ + a ≤ K * X) :
    (1 - 1 / g) * a / (2 * K) ≤ x * a / (E₀ + K * X + a) := by
  sorry

/-- **The certified charge with the no-record cap** (Proposition 10.16(c)). Under the premise of Proposition 10.16(a), the certified value is
at least `min(u₀, a/(E₀ + K Xₜ + a))`; once `K Xₜ ≥ E₀ + a`, a round whose use is at least `(1 − 1/g) Xₜ` is charged
at least `(1 − 1/g) min(u₀ Xₜ, a/(2K))`, which is `(1 − 1/g) a/(2K)` once `Xₜ ≥ a/(2K u₀)`. -/
theorem use_charge_min_ge {x X E₀ K a g u₀ : ℝ} (hK : 0 < K) (ha : 0 < a) (hE : 0 ≤ E₀) (hg : 1 < g)
    (hu : 0 ≤ u₀) (hx : (1 - 1 / g) * X ≤ x) (hX : E₀ + a ≤ K * X) :
    (1 - 1 / g) * min (u₀ * X) (a / (2 * K)) ≤ x * min u₀ (a / (E₀ + K * X + a)) := by
  sorry

/-! ## Worked: Appendix D -/

/-- **Appendix D's seat gains** with `s̄ = 1/100`, `ρ_A = 77/500`: the third seat removes `0.0198629…`, the fourth
`ρ_A` times that, and past `k = 3` the seat term is below the floor. -/
theorem worked_seats :
    escape (1/100) (77/500) 2 - escape (1/100) (77/500) 3 = (99/100) * (423/500) * (77/500) ^ 2 ∧
    (1 - 1/100) * (77/500 : ℝ) ^ 3 ≤ 1/100 ∧
    escape (1/100) (77/500) 2 = 836971 / 25000000 := by
  sorry

/-- **Appendix D's escape chance factorizes:** `1 − ῑ = (1 − s̄)(1 − ρ_A²)`, and `ρ_A = q̄ ⊕ (1 − d)` with `q̄ = 6/100`,
`1 − d = 1/10`. -/
theorem worked_survival :
    1 - escape (1/100) (77/500) 2 = (99/100) * (1 - (77/500) ^ 2) ∧
    (77/500 : ℝ) = oplus (6/100) (1/10) := by
  sorry

/-- **The additive ledger's overcharge at Appendix D's allowance:** `(9/1000)²/2 = 81/2,000,000`, `0.45%` of
`9/1000`. -/
theorem worked_overcharge : ((9 : ℝ) / 1000) ^ 2 / 2 = 81 / 2000000 ∧
    ((9 : ℝ) / 1000) ^ 2 / 2 / (9 / 1000) = 9 / 2000 := by
  sorry

end

end Veil.Formulas
