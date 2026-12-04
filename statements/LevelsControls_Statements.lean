/-
veil: negative controls for `Veil.Levels`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/LevelsControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Levels

open scoped BigOperators

namespace Veil.LevelsControls

open Veil Veil.Levels

/-- **Control for `floor_per_work`: exposures must be nonnegative.** One party, `m = 1`, `γ = ῑ = 1`, `s = 0`,
`e = −1` and `h = −1`: the deliberate term is `−1 ≤ h`, while `γ·s·(m/n)·Σe = 0 > h`. -/
theorem floor_needs_nonneg_exposure :
    ¬ ∀ (m : ℕ) (γ s iota h : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ γ → 0 ≤ s → s ≤ iota →
      γ * iota * topSum m e ≤ h → γ * s * ((m : ℝ) / Fintype.card (Fin 1)) * ∑ p, e p ≤ h := by
  sorry

/-- **Control for `floor_per_work`: the share `m/n` is needed.** Two parties at `1`, `m = 1`, `γ = s = ῑ = 1`,
`h = Top_1(e) = 1`: the whole work `γ·s·Σe = 2` exceeds `h`. -/
theorem floor_not_without_share :
    ¬ ∀ (e : Fin 2 → ℝ) (h : ℝ), (∀ p, 0 ≤ e p) → 1 * 1 * topSum 1 e ≤ h → 1 * 1 * ∑ p, e p ≤ h := by
  sorry

/-- **Control for `share_rule_spends`: the allowance must be nonnegative.** With `L₀ = −1` and projections
`κ t s = (1/2)^s` (positive, with finite sums), the first allotment is `−1/2 < 0`. -/
theorem allot_needs_nonneg_allowance : allot (-1) (fun _ s => (1 / 2 : ℝ) ^ s) 0 < 0 := by
  sorry

/-- **Control for `share_rule_equal`: the projections must not be revised.** With `L₀ = 1`, `κ 0 s = (1/2)^s` and the
projections doubled from round `1` on, `κ t s = 2·(1/2)^s`, round `1`'s work `a 1/κ 1 1 = 1/4` is not
`L₀/Σ_s κ 0 s = 1/2`. -/
theorem equal_needs_unrevised :
    allot 1 (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 1 /
        (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 1 1 ≠
      1 / ∑' s, (fun t s => if t = 0 then (1 / 2 : ℝ) ^ s else 2 * (1 / 2 : ℝ) ^ s) 0 s := by
  sorry

/-- **Control for `share_rule_best`: the hazard per unit of work must be positive.** With `k = 0`, `h = 0`, `L₀ = 0` and
`w = W = 1` every other premise holds, while `L₀/Σ k = 0 < W`. -/
theorem best_needs_positive_projection :
    ¬ ∀ (L₀ W : ℝ) (k w h : ℕ → ℝ), (∀ s, 0 ≤ k s) → (∀ t, k t * w t ≤ h t) →
      (∀ T, ∑ t ∈ Finset.range T, h t ≤ L₀) → (∀ t, W ≤ w t) → W ≤ L₀ / ∑' s, k s := by
  sorry

/-- **Control for `constant_floor_work_tendsto_zero`: the floor must be positive.** With `φ = 0`, `w = 1`, `h = 0` and
`L = 0` every other premise holds and the work does not tend to `0`. -/
theorem tendsto_needs_positive_floor :
    ¬ ∀ (φ L : ℝ) (w h : ℕ → ℝ), 0 ≤ φ → (∀ t, 0 ≤ w t) → (∀ t, φ * w t ≤ h t) →
      (∀ T, ∑ t ∈ Finset.range T, h t ≤ L) → Filter.Tendsto w Filter.atTop (nhds 0) := by
  sorry

/-- **Control for `constant_rate_lineages`: the other factors must not fall.** With `c t = 1/(t + 1)` (potency times
blind rounds falling), `μ = 0`, `m_L = 1` and `n_L t = t + 1 ≤ 1 + 1·t`, the floor is `1/(t + 1)²`, which has a
finite sum. -/
theorem lineages_summable_if_others_fall :
    Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) * (0 + 1 / ((t : ℝ) + 1) * (1 - 0))) := by
  sorry

/-- **Control for `sum_log_bounds`: the upper bound needs its first term.** At `a = b = c₀ = 1` and `T = 1` the sum is
`1`, above `log 2`. -/
theorem log_bound_needs_first_term :
    ¬ (∑ t ∈ Finset.range 1, (1 : ℝ) / (1 + 1 * t) ≤ 1 / 1 * Real.log ((1 + 1 * ((1 : ℕ) : ℝ)) / 1)) := by
  sorry

/-- **Control for `seats_floor_and_growth`: the target must be below one.** With `c = 0` and `τ = 1`, `k = 0` seats
meet the target for every `d`, so no `d₀` forces `k ≥ 1`. -/
theorem seats_growth_needs_tau_lt_one :
    ¬ ∀ K : ℕ, ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ d : ℝ, 0 < d → d ≤ d₀ → ∀ k : ℕ, (0 : ℝ) + (1 - 0) * (1 - d) ^ k ≤ 1 → K ≤ k := by
  sorry

/-- **Control for `newlevel_pass_ge_mono`: `d ≥ 0` is needed for the rise with the share.** At `c = 0`, `d = −1` and
`k = 1` the closed form is `2` at `σ = 0` and `1` at `σ = 1`. -/
theorem pass_mono_needs_d_nonneg : panelPass 0 1 (-1) 1 < panelPass 0 0 (-1) 1 := by
  sorry

/-- **Control for `zero_record_ge`: the level must be below one.** At `δ = 1` every certificate is valid; with `P = 0`
the certificate `0` is, and `β(0) = 1 > 0`. -/
theorem zero_record_needs_delta_lt_one :
    ¬ ∀ (δ : ℝ) (P : ℕ) (bnd : (Fin P → Bool) → ℝ), 0 < δ → δ ≤ 1 →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ∑ ω ∈ Finset.univ.filter (fun ω => bnd ω < x), roundsLaw (fun _ => x) ω ≤ δ) →
      zeroBound δ P ≤ bnd (fun _ => false) := by
  sorry

/-- **Control for `levels_without_end`: evidence growing in proportion to the levels does not meet its condition.**
With `P_i = i` and `δ = 1/6000`, `Σ_i 1/(P_i + log(1/δ))` has no finite sum. -/
theorem linear_levels_not_summable :
    ¬ Summable (fun i : ℕ => 1 / ((i : ℝ) + Real.log (1 / (1 / 6000)))) := by
  sorry

/-- **Control for `best_of_n_ratio`: `P₀` must be a law.** With one output of weight `2` and `n = 3` draws, the output
is kept with "chance" `2³ = 8 > 3·2`. -/
theorem best_of_n_needs_law :
    ¬ ∀ (P₀ : Unit → ℝ), (∀ y, 0 ≤ P₀ y) → ∀ (n : ℕ) (pick : (Fin n → Unit) → Fin n) (y : Unit),
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Unit => ω (pick ω) = y), ∏ i, P₀ (ω i) ≤ n * P₀ y := by
  sorry

/-- **Control for `best_of_n_ratio`: the factor `n` is needed.** Two fair draws of `true`/`false`, keeping a `true` if
either is one, keep `true` with chance `3/4`, above `1·(1/2)`. -/
theorem best_of_two_exceeds_one :
    (1 : ℝ) * (1 / 2) <
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin 2 → Bool => ω ((fun ω : Fin 2 → Bool => if ω 0 = true then (0 : Fin 2) else 1) ω) = true),
        ∏ _i : Fin 2, (1 / 2 : ℝ) := by
  sorry

/-- **Control for `worked_lineage_floor`: "130 rounds" among a hundred lineages is a rounding.** At the floor with one
adversarial lineage among a hundred, `130` rounds of full service cost more than `L = 9/1000`; `129` fit. -/
theorem lineage_floor_not_130_full :
    ¬ ((130 : ℝ) * (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) ≤ 9 / 1000) ∧
      (129 : ℝ) * (100 * (1 / 1000 * (1 / 100) * (6 / 100 + 1 / 100 * (1 - 6 / 100)))) ≤ 9 / 1000 := by
  sorry

/-- **Control for `prod_superlevel_convex`: the stocks must be positive.** `y = (−1, −1)` and `y' = (1, 1)` both have
product `1`, and their midpoint `(0, 0)` has product `0`. -/
theorem superlevel_needs_positive :
    ¬ ∀ (y y' : Fin 2 → ℝ) (k lam : ℝ), k ≤ ∏ i, y i → k ≤ ∏ i, y' i → 0 ≤ lam → lam ≤ 1 →
      k ≤ ∏ i, ((1 - lam) * y i + lam * y' i) := by
  sorry

/-- **Control for `equal_margin_least`: the common margin must be nonnegative.** One factor with cost `C(y) = −y`
(convex), `y* = 1` and `μ = −1`: the stock `y = 2` has a larger product and costs `−2 < −1`. -/
theorem margin_needs_nonneg :
    ¬ ∀ (C : Fin 1 → ℝ → ℝ) (ystar y : Fin 1 → ℝ) (μ : ℝ), (∀ i, ConvexOn ℝ (Set.Ioi 0) (C i)) →
      (∀ i, 0 < ystar i) → (∀ i, 0 < y i) → (∀ i, DifferentiableAt ℝ (C i) (ystar i)) →
      (∀ i, ystar i * deriv (C i) (ystar i) = μ) → ∏ i, ystar i ≤ ∏ i, y i →
      ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  sorry

end Veil.LevelsControls
