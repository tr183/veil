import Veil.LevelsII
import Veil.Gate

/-!
veil: release 47, Sections 8 ("Generations"), 4 ("What a gate can enforce") and 9 ("Entry, restriction, and
incentives") in Lean. STATEMENTS, 9 December 2026.
Helper lemmas carry docstrings beginning `(helper)`. Claims of these sections that are mathematics and that no earlier
release states. Section 8, which factor to buy (after Proposition 8.4): the least cost with stocks held at their
starting levels (`held_margin_least`) and its linear form, the rule `v_i·y_i = max(v_i·y_{i,0}, μ)`
(`linear_held_least`); the level `μ` that meets a target exists (`rule_level_exists`); the bound of Proposition 8.4 is
reached exactly when no starting spending is above `μ` (`rule_bound_iff`); with continuous increasing costs a least-cost
choice exists (`least_cost_exists`), meets the target exactly when costs rise strictly (`least_cost_meets`), and
satisfies the conditions of the rule (`least_cost_conditions`); the worked stocks (`worked_spread_rule`). Section 8,
what evidence allows: Section 10's work lasts fewer than `32,680` rounds (`worked_evidence_fewer`,
`evidence_rounds_fewer`); a bound with a chance device of its own lies outside Proposition 8.3(a) (`coin_bound_valid`);
`8,000` clean attempts certify at best `1.09·10⁻³` (`worked_attempts_bound`). Section 8, other claims: a level at its
limit at both ends of a round can peak above it, and a bound on its rate of rise holds it (`peak_within_round`); potency
capped at `1` (`capped_potency_sum`); four small worked examples (`worked_small_examples`). Section 4: a class whose
harmful and useful requests share their observed law passes the same share of each (`shared_law_same_share`). Section
9: the one-time cap of lifetime funds grows with the deposit (`one_time_cap_grows`); parties who leave raise the cap of
those who stay (`leavers_raise_cap`). `Veil.GenerationsIIB` holds the worked numbers of efficiency, the trend at
constant use and Table 8.1.
-/

open scoped BigOperators
open Filter Topology

namespace Veil.GenerationsII

open Veil

/-! ## Which factor to buy (Section 8, after Proposition 8.4) -/

/-- (helper) A cost linear in the stock, `x ↦ v·x`, is convex on `(0, ∞)`. -/
theorem linear_convexOn (v : ℝ) : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => v * x) := by
  sorry

/-- (helper) The tangent step in proportional form: `d·(y − x) = (x·d)·(y/x − 1)` for `x ≠ 0`. -/
theorem tangent_form (d x y : ℝ) (hx : x ≠ 0) : d * (y - x) = (x * d) * (y / x - 1) := by
  sorry

/-- **The least cost with stocks held at their starting levels (Section 8, after Proposition 8.4, "Which factor to
buy").** Let factor `i`'s stock `y i ≥ y0 i > 0` cost `C i (y i)`, with `C i` convex on `(0, ∞)` and differentiable at
`y* i ≥ y0 i`. If every factor raised above its starting stock has the same `y* i·C i'(y* i) = μ ≥ 0`, and every factor
held at its starting stock has `y* i·C i'(y* i) ≥ μ`, then `y*` costs no more than any stocks `y ≥ y0` whose product is
at least that of `y*`. -/
theorem held_margin_least {F : ℕ} (C : Fin F → ℝ → ℝ) (hC : ∀ i, ConvexOn ℝ (Set.Ioi 0) (C i))
    (y0 ystar y : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (hys : ∀ i, y0 i ≤ ystar i) (hy : ∀ i, y0 i ≤ y i)
    (μ : ℝ) (hμ : 0 ≤ μ) (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i))
    (hup : ∀ i, y0 i < ystar i → ystar i * deriv (C i) (ystar i) = μ)
    (hheld : ∀ i, ystar i = y0 i → μ ≤ ystar i * deriv (C i) (ystar i))
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  sorry

/-- (helper) The derivative of a linear cost `x ↦ v·x` is `v`. -/
theorem linear_hasDerivAt (v x : ℝ) : HasDerivAt (fun y : ℝ => v * y) v x := by
  sorry

/-- **The rule for choosing what to fund, at linear prices (Section 8, after Proposition 8.4, "Which factor to
buy").** Let stock `i` cost `v i > 0` a unit and start at `y0 i > 0`, and let `μ ≥ 0`. The stocks `y*` with
`v i·y* i = max(v i·y0 i, μ)` (equal spending `μ` on every stock raised above its start, and a stock whose starting
spending is above `μ` left where it is) cost no more than any stocks `y ≥ y0` whose product is at least that of `y*`. -/
theorem linear_held_least {F : ℕ} (v y0 ystar y : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i)
    (μ : ℝ) (hμ : 0 ≤ μ) (hrule : ∀ i, v i * ystar i = max (v i * y0 i) μ) (hy : ∀ i, y0 i ≤ y i)
    (hprod : ∏ i, ystar i ≤ ∏ i, y i) :
    ∑ i, v i * ystar i ≤ ∑ i, v i * y i := by
  sorry

/-- **The bound of Proposition 8.4 is reached only when no starting spending is above `μ` (Section 8, after
Proposition 8.4, "Which factor to buy").** Let a floor `φ₀·Π_i y_{i,0}/y_i` with `φ₀ > 0` and `F ≥ 1` factors miss a
target `0 < φ* < φ₀` at the starting stocks, and let stocks `y*` follow the rule `v i·y* i = max(v i·y0 i, μ)` and meet
the target exactly. Their cost equals the bound `F·((φ₀/φ*)·Π_i v_i·y_{i,0})^(1/F)` of Proposition 8.4 exactly when
every starting spending `v i·y0 i` is at most `μ`. -/
theorem rule_bound_iff {F : ℕ} (hF : 0 < F) (φ₀ φs : ℝ) (hφ₀ : 0 < φ₀) (hφs : 0 < φs) (hshort : φs < φ₀)
    (v y0 ystar : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i) (μ : ℝ)
    (hrule : ∀ i, v i * ystar i = max (v i * y0 i) μ) (hmeet : φ₀ * ∏ i, (y0 i / ystar i) = φs) :
    ((F : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / F) = ∑ i, v i * ystar i ↔ ∀ i, v i * y0 i ≤ μ) := by
  sorry

/-- **The level `μ` of the rule exists (Section 8, after Proposition 8.4, "Which factor to buy").** With `F ≥ 1`
stocks at prices `v > 0` starting at `y0 > 0` whose product falls short of a target `K`, there is a level `μ ≥ 0` at
which the stocks of the rule, `max(v i·y0 i, μ)/v i`, have product exactly `K`. -/
theorem rule_level_exists {F : ℕ} (hF : 0 < F) (v y0 : Fin F → ℝ) (hv : ∀ i, 0 < v i) (hy0 : ∀ i, 0 < y0 i)
    (K : ℝ) (hK : ∏ i, y0 i < K) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∏ i, max (v i * y0 i) μ / v i = K := by
  sorry

/-- **A least-cost choice exists (Section 8, after Proposition 8.4, "Which factor to buy").** Let `F ≥ 1` stocks start
at `y0 > 0` with product below a target `K`, and let stock `i` cost `C i`, continuous and nondecreasing on
`[y0 i, ∞)`. Among the stocks `y ≥ y0` with product at least `K` there is one of least cost. -/
theorem least_cost_exists {F : ℕ} (hF : 0 < F) (C : Fin F → ℝ → ℝ) (y0 : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i)
    (K : ℝ) (hK : ∏ i, y0 i < K) (hcont : ∀ i, ContinuousOn (C i) (Set.Ici (y0 i)))
    (hmono : ∀ i, MonotoneOn (C i) (Set.Ici (y0 i))) :
    ∃ ystar : Fin F → ℝ, (∀ i, y0 i ≤ ystar i) ∧ K ≤ ∏ i, ystar i ∧
      ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  sorry

/-- **A least-cost choice meets the target exactly when costs rise strictly (Section 8, after Proposition 8.4,
"Which factor to buy").** Let stocks start at `y0 > 0` with product below a target `K`, and let stock `i` cost `C i`,
strictly increasing on `[y0 i, ∞)`. Stocks `y* ≥ y0` with product at least `K` that cost no more than any other such
stocks have product exactly `K`. -/
theorem least_cost_meets {F : ℕ} (C : Fin F → ℝ → ℝ) (y0 : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (K : ℝ)
    (hK : ∏ i, y0 i < K) (hstrict : ∀ i, StrictMonoOn (C i) (Set.Ici (y0 i))) (ystar : Fin F → ℝ)
    (hys : ∀ i, y0 i ≤ ystar i) (hfeas : K ≤ ∏ i, ystar i)
    (hmin : ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i)) :
    ∏ i, ystar i = K := by
  sorry

/-- (helper) A function whose derivative at `0` is negative takes, at some `t ∈ (0, δ)`, a value below its value at
`0`. -/
theorem descent_right (g : ℝ → ℝ) (g' δ : ℝ) (hg : HasDerivAt g g' 0) (hneg : g' < 0) (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ g t < g 0 := by
  sorry

/-- (helper) The derivative at `0` of `ε ↦ C(x·(1 + ε)⁻¹)` is `−x·C'(x)`, and of `ε ↦ C(x·(1 + ε))` is `x·C'(x)`. -/
theorem scale_hasDerivAt (C : ℝ → ℝ) (x : ℝ) (hd : DifferentiableAt ℝ C x) :
    HasDerivAt (fun ε : ℝ => C (x * (1 + ε)⁻¹)) (-(x * deriv C x)) 0 ∧
      HasDerivAt (fun ε : ℝ => C (x * (1 + ε))) (x * deriv C x) 0 := by
  sorry

/-- **The conditions for a least cost (Section 8, after Proposition 8.4, "Which factor to buy").** Let stocks start
at `y0 > 0` with product below a target `K`, and let `y* ≥ y0`, with product at least `K`, cost no more than any other
such stocks, with every cost `C i` differentiable at `y* i`. Then for some `μ ≥ 0` every factor raised above its
starting stock has `y* i·C i'(y* i) = μ` and every factor held at its starting stock has `y* i·C i'(y* i) ≥ μ`: equal
cost at the margin for the same proportional cut. -/
theorem least_cost_conditions {F : ℕ} (C : Fin F → ℝ → ℝ) (y0 ystar : Fin F → ℝ) (hy0 : ∀ i, 0 < y0 i) (K : ℝ)
    (hK : ∏ i, y0 i < K) (hys : ∀ i, y0 i ≤ ystar i) (hfeas : K ≤ ∏ i, ystar i)
    (hmin : ∀ y : Fin F → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i))
    (hdiff : ∀ i, DifferentiableAt ℝ (C i) (ystar i)) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (∀ i, y0 i < ystar i → ystar i * deriv (C i) (ystar i) = μ) ∧
      (∀ i, ystar i = y0 i → μ ≤ ystar i * deriv (C i) (ystar i)) := by
  sorry

/-- **Proposition 8.4's worked stocks (Section 8, Proposition 8.4 and after).** Two stocks at unit price: both
starting at `1`, with a target a quarter of the starting floor (product at least `4`), every choice costs at least
`4`, the bound `2·((1/(1/4))·1·1)^(1/2)`, which stocks of `2` each meet, while stocks of `3` each cost `6`; starting at
`4` and `1`, with a target half the starting floor (product at least `8`), every choice costs at least `6`, which the
stocks `4` and `2` of the rule at `μ = 2` meet, equal spending on both costs at least `8`, and the least cost `6` is
above the bound `2·((1/(1/2))·4·1)^(1/2)`. -/
theorem worked_spread_rule :
    (∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 4 ≤ a * b → 4 ≤ a + b) ∧ (2 : ℝ) * ((1 / (1 / 4)) * (1 * 1)) ^ ((1 : ℝ) / 2) = 4 ∧
      (4 : ℝ) ≤ 2 * 2 ∧ (2 : ℝ) + 2 = 4 ∧ (4 : ℝ) ≤ 3 * 3 ∧ (3 : ℝ) + 3 = 6 ∧
      (∀ a b : ℝ, 4 ≤ a → 1 ≤ b → 8 ≤ a * b → 6 ≤ a + b) ∧
      (1 : ℝ) * 4 = max (1 * 4) 2 ∧ (1 : ℝ) * 2 = max (1 * 1) 2 ∧ (8 : ℝ) ≤ 4 * 2 ∧ (4 : ℝ) + 2 = 6 ∧
      (∀ x : ℝ, 4 ≤ x → 1 ≤ x → 8 ≤ x * x → 8 ≤ x + x) ∧
      (2 : ℝ) * ((1 / (1 / 2)) * (4 * 1)) ^ ((1 : ℝ) / 2) < 6 := by
  sorry

/-! ## What evidence allows (Section 8, after Proposition 8.3) -/

/-- (helper) The series of `log(1 + 1/x)` past its first term: for `x > 0`,
`log(1 + 1/x) ≤ (1/x + 1/(x + 1))/2 − (1/(x + 1/2)² − 1/(x + 3/2)²)/12`. -/
theorem log_one_add_inv_le (x : ℝ) (hx : 0 < x) :
    Real.log (1 + 1 / x) ≤ (1 / x + 1 / (x + 1)) / 2 - (1 / (x + 1 / 2) ^ 2 - 1 / (x + 3 / 2) ^ 2) / 12 := by
  sorry

/-- (helper) The trapezoid bound on `Σ_{t<T} 1/(c + t)` with its next correction:
`log((c + T)/c) + (1/c − 1/(c + T))/2 + (1/(c + 1/2)² − 1/(c + T + 1/2)²)/12 ≤ Σ_{t<T} 1/(c + t)` for `c > 0`. -/
theorem harm_lower_em (c : ℝ) (hc : 0 < c) (T : ℕ) :
    Real.log ((c + T) / c) + (1 / c - 1 / (c + T)) / 2 + (1 / (c + 1 / 2) ^ 2 - 1 / (c + T + 1 / 2) ^ 2) / 12 ≤
      ∑ t ∈ Finset.range T, 1 / (c + t) := by
  sorry

/-- (helper) A telescoping lower bound on `Σ_{t<T} 1/(N₀ + B·t)³`. -/
theorem cube_sum_lower (N₀ B : ℝ) (hN : 0 < N₀) (hB : 0 < B) (T : ℕ) :
    (1 / N₀ ^ 2 - 1 / (N₀ + B * T) ^ 2) / (2 * B) ≤ ∑ t ∈ Finset.range T, 1 / (N₀ + B * t) ^ 3 := by
  sorry

/-- (helper) A fourth-order lower bound: `y − y²/2 + y³/6 − y⁴/12 ≤ 1 − e^(−y)` for `0 ≤ y ≤ 1`. -/
theorem one_sub_exp_neg_ge (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y - y ^ 2 / 2 + y ^ 3 / 6 - y ^ 4 / 12 ≤ 1 - Real.exp (-y) := by
  sorry

/-- (helper) A lower bound on `betaSum`, the sum of the least valid bounds `β(N₀ + B·t)` at `δ_s = 1/6000`, to the
third order, for `a = log 6000 ∈ [A₁, A₂]`, `B ≥ 1` and `N₀ ≥ max(B, A₂)`. -/
theorem beta_lower (N₀ B : ℕ) (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA1 : A₁ ≤ Real.log 6000) (hA2 : Real.log 6000 ≤ A₂)
    (hB : 1 ≤ B) (hNB : B ≤ N₀) (hN9 : A₂ ≤ N₀) (T : ℕ) :
    A₁ * ((Real.log (((N₀ : ℝ) / B + T) / ((N₀ : ℝ) / B)) + (1 / ((N₀ : ℝ) / B) - 1 / ((N₀ : ℝ) / B + T)) / 2 +
        (1 / ((N₀ : ℝ) / B + 1 / 2) ^ 2 - 1 / ((N₀ : ℝ) / B + T + 1 / 2) ^ 2) / 12) / B) -
      A₂ ^ 2 / 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) +
      A₁ ^ 3 / 6 * ((1 / (N₀ : ℝ) ^ 2 - 1 / ((N₀ : ℝ) + B * T) ^ 2) / (2 * B)) -
      A₂ ^ 4 / 12 / (N₀ : ℝ) ^ 2 * ((1 / ((N₀ : ℝ) - B / 2) - 1 / ((N₀ : ℝ) + B * T - B / 2)) / B) ≤
      LevelsII.betaSum N₀ B T := by
  sorry

set_option maxRecDepth 1000000 in

/-- **Section 10's work lasts fewer than `32,680` rounds on evidence alone (Section 8, after Proposition 8.3).** With
the round's work `W = 100·1125000/3873413` (`29.04`), `γ·(m/n) = 6/100000` and `L = 9/1000`, the floors on the least
valid bounds `β(N_t)` after `N_t = 866 + 10·t` draws, none blind, exceed `L` already over `32,680` rounds. -/
theorem worked_evidence_fewer :
    (9 / 1000 : ℝ) < 1 / 1000 * (6 / 100) * (100 * (1125000 / 3873413)) * LevelsII.betaSum 866 10 32680 := by
  sorry

/-- **No policy lasts `32,680` rounds of Section 10's work on evidence alone (Section 8, after Proposition 8.3).** If
every round's floor per unit of work is at least `γ·(m/n)·β(866 + 10·t)` (`γ·(m/n) = 6/100000`, `δ_s = 1/6000`),
every round's certified hazard is at least its floor times its work, and every round's work is at least
`W = 100·1125000/3873413` (`29.04`), then the certified hazards of any `T ≥ 32,680` rounds exceed `L = 9/1000`: such
work lasts fewer than `32,680` rounds. -/
theorem evidence_rounds_fewer (φ w h : ℕ → ℝ)
    (hφ : ∀ t, 1 / 1000 * (6 / 100) * Levels.zeroBound (1 / 6000) (866 + 10 * t) ≤ φ t)
    (hh : ∀ t, φ t * w t ≤ h t) (hW : ∀ t, (100 * (1125000 / 3873413) : ℝ) ≤ w t) (T : ℕ) (hT : 32680 ≤ T) :
    (9 / 1000 : ℝ) < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- (helper) Under independent draws, each blind with chance `x`, the records' chances sum to `1`. -/
theorem record_law_sum (N : ℕ) (x : ℝ) : ∑ r : Fin N → Bool, ∏ i, (if r i then x else 1 - x) = 1 := by
  sorry

/-- **A bound with a chance device of its own lies outside Proposition 8.3(a) (Section 8, after Proposition 8.3).**
Let `N ≥ 1` draws be blind independently with chance `x`, and let a coin, independent of them, show heads with chance
`δ ∈ (0, 1)`. The bound that reports `0` on heads and `1` on tails, whatever the record, falls below the true chance
`x ∈ (0, 1)` with chance at most `δ`, so it is valid at level `δ`, yet on the clean record with heads it reports `0`,
below the least value `1 − δ^(1/N) = 1 − exp(log δ/N)` that Proposition 8.3(a) allows a function of the record. -/
theorem coin_bound_valid (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool, ∑ c : Bool,
        (if (if c then (0 : ℝ) else 1) < x then (∏ i, (if r i then x else 1 - x)) * (if c then δ else 1 - δ)
          else 0) ≤ δ) ∧
      (if true then (0 : ℝ) else 1) < 1 - Real.exp (Real.log δ / N) := by
  sorry

/-- **What `8,000` clean attempts would certify (Section 8, "What published evaluations show").** Read as independent
draws, none passed, `8,000` attempts certify at `δ_s = 1/6000` no less than `1 − (1/6000)^(1/8000)`, which is
`1.09·10⁻³` to the digits shown (within `5·10⁻⁶`). -/
theorem worked_attempts_bound : |1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 8000) - 109 / 100000| ≤ 1 / 200000 := by
  sorry

/-! ## A threshold at every moment, potency capped at one, and small examples (Section 8) -/

/-- **A level held at its threshold only at the ends of a round (Section 8, "A threshold at every moment").** For every
round length `h > 0` a level can be at the limit `1` at both ends of the round and above it in between; a bound `v ≥ 0`
on how fast it rises, `X t ≤ X 0 + v·t`, with `X 0 + v·h ≤ x*`, holds it at or below `x*` over the whole round; and the
script's tent peaks at `21/20` for `h = 1/10`. -/
theorem peak_within_round :
    (∀ h : ℝ, 0 < h → ∃ X : ℝ → ℝ, X 0 = 1 ∧ X h = 1 ∧ ∃ t ∈ Set.Ioo 0 h, 1 < X t) ∧
      (∀ (X : ℝ → ℝ) (h v xs : ℝ), (∀ t ∈ Set.Icc 0 h, X t ≤ X 0 + v * t) → 0 ≤ v → X 0 + v * h ≤ xs →
        ∀ t ∈ Set.Icc 0 h, X t ≤ xs) ∧
      (1 : ℝ) + min (1 / 20) (1 / 10 - 1 / 20) = 21 / 20 := by
  sorry

/-- **Potency capped at one can have a finite sum where the uncapped product does not (Section 8, "Potency that grows
with efficiency").** With potency `2^t/4` and the rest of the charge `2^(−t)/1000`, the product is `1/4000` in every
round and has no finite sum, while with potency capped at `1`, `min(1, 2^t/4)`, the charge sums to `1/1000`. -/
theorem capped_potency_sum :
    (∀ t : ℕ, (2 : ℝ) ^ t / 4 * ((1 / 2) ^ t / 1000) = 1 / 4000) ∧
      ¬ Summable (fun t : ℕ => (2 : ℝ) ^ t / 4 * ((1 / 2) ^ t / 1000)) ∧
      HasSum (fun t : ℕ => min 1 ((2 : ℝ) ^ t / 4) * ((1 / 2) ^ t / 1000)) (1 / 1000) := by
  sorry

/-- **Four small worked examples of Section 8.** Two independent risks of `5%` give `9.75%`, not `10%` ("Behind the
veil"); two independent rounds at `0.6` have the sum `1.2` and pass without a harm with chance `0.16` ("The rule under
the regime's reading"); potency `1/100`, a common miss bound of `1/10` and one adversarial party among `2^t` of equal
exposure give the floor `10⁻³·2⁻ᵗ` ("A threshold at every moment"); and a raise of `1/1000` buys `11.1` rounds at
Appendix D's allotment `9/100000` ("When the allowance runs out"). -/
theorem worked_small_examples :
    (1 - (1 - 1 / 20 : ℝ) ^ 2 = 39 / 400 ∧ (39 / 400 : ℝ) < 1 / 10) ∧
      ((3 / 5 : ℝ) + 3 / 5 = 6 / 5 ∧ (1 - 3 / 5 : ℝ) ^ 2 = 4 / 25) ∧
      (∀ t : ℕ, (1 / 100 : ℝ) * (1 / 10) * (1 / 2 ^ t) = 1 / 1000 * (1 / 2) ^ t) ∧
      |(1 / 1000 : ℝ) / (9 / 100000) - 111 / 10| ≤ 1 / 20 := by
  sorry

/-! ## What a gate can enforce (Section 4, after Proposition 4.2) -/

/-- **A class whose harmful and useful requests share their observed law (Section 4, after Proposition 4.2).** If
every route of the class carries harmful mass `c` times its useful mass, every randomized public gate lets through
harmful mass exactly `c` times the useful mass it serves; when both totals are positive, it passes the same share of
the class's harmful mass as of its useful mass. -/
theorem shared_law_same_share {O ι : Type} [Fintype ι] (routes : Finset (List (Visit O)))
    (wU wH : List (Visit O) → ℝ) (c : ℝ) (μ : ι → ℝ) (gs : ι → O → Bool)
    (hratio : ∀ r ∈ routes, wH r = c * wU r) :
    massPassed routes wH μ gs = c * massPassed routes wU μ gs ∧
      (0 < ∑ r ∈ routes, wU r → 0 < ∑ r ∈ routes, wH r →
        massPassed routes wH μ gs / ∑ r ∈ routes, wH r = massPassed routes wU μ gs / ∑ r ∈ routes, wU r) := by
  sorry

/-! ## Entry, restriction, and incentives (Section 9) -/

/-- **The one-time cap of lifetime funds grows with the deposit (Section 9.1, the deposit with removal).** With
lifetime funds `B`, a deposit `b > 0` allows at most `M = ⌊B/b⌋` removals, and a one-time debit `L_R` buys the cap
`θ_R = L_R·κ/(c·M)` (Proposition 10.5, part 2). For `b ≤ b'`, `c > 0`, `κ ≥ 0`, `L_R ≥ 0` and `⌊B/b'⌋ ≥ 1`, the cap at
`b'` is at least the cap at `b`. -/
theorem one_time_cap_grows (B b b' L κ c : ℝ) (hb : 0 < b) (hbb : b ≤ b') (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hM : 0 < ⌊B / b'⌋₊) :
    L * κ / (c * ((⌊B / b⌋₊ : ℕ) : ℝ)) ≤ L * κ / (c * ((⌊B / b'⌋₊ : ℕ) : ℝ)) := by
  sorry

/-- **Parties who leave raise the cap of those who stay (Section 9.2, after Proposition 9.3).** The common cap of an
allotment `a ≥ 0` is `a/(G + U)`, with `G = c·m > 0` the deliberate term and `U` the sum of the parties' own hazards
`u_p ≥ 0`. When the parties outside `S ⊆ P` leave, taking their own hazard with them, the cap of those who stay is at
least the cap before; it is strictly larger when `a > 0` and some party that leaves has `u_p > 0`. -/
theorem leavers_raise_cap {ι : Type} [DecidableEq ι] (P S : Finset ι) (hSP : S ⊆ P) (u : ι → ℝ) (hu : ∀ p ∈ P, 0 ≤ u p)
    (a G : ℝ) (ha : 0 ≤ a) (hG : 0 < G) :
    a / (G + ∑ p ∈ P, u p) ≤ a / (G + ∑ p ∈ S, u p) ∧
      (0 < a → (∃ p ∈ P \ S, 0 < u p) → a / (G + ∑ p ∈ P, u p) < a / (G + ∑ p ∈ S, u p)) := by
  sorry

end Veil.GenerationsII
