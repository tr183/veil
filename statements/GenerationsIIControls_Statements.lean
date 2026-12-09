import Veil.GenerationsIIB

/-!
veil: negative controls for `Veil.GenerationsII` and `Veil.GenerationsIIB`, Sections 8 ("Generations"), 4 ("What a
gate can enforce") and 9 ("Entry, restriction, and incentives"). STATEMENTS, 9 December 2026.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/

open scoped BigOperators

namespace Veil.GenerationsIIControls

open Veil

/-! ## Which factor to buy (Section 8) -/

/-- **Control for `held_margin_least`: a held factor's margin must be at least `μ`.** Two stocks at prices `1` and
`3`, starting at `4` and `1`: the stocks `4` and `2` give the raised factor the margin `3·2 = 6 = μ` but the held one
only `1·4 = 4 < 6`, and the stocks `5` and `8/5`, of the same product `8`, cost `9.8`, less than their `10`. -/
theorem held_needs_margin :
    ¬ ∀ (v y0 ystar y : Fin 2 → ℝ) (μ : ℝ), (∀ i, 0 < v i) → (∀ i, 0 < y0 i) → 0 ≤ μ →
      (∀ i, y0 i ≤ ystar i) → (∀ i, y0 i ≤ y i) → (∀ i, y0 i < ystar i → v i * ystar i = μ) →
      ∏ i, ystar i ≤ ∏ i, y i → ∑ i, v i * ystar i ≤ ∑ i, v i * y i := by
  sorry

/-- **Control for `linear_held_least`: equal spending on every stock is not the rule.** Two stocks at unit price
starting at `4` and `1`: the stocks `4` and `4` give both the same spending, keep every stock at or above its start and
meet the target `8`, yet cost `8`, more than the `6` of the stocks `4` and `2`. -/
theorem equal_spending_not_least :
    ¬ ∀ (ystar y : Fin 2 → ℝ), (∀ i, ![(4 : ℝ), 1] i ≤ ystar i) → (∀ i j, ystar i = ystar j) →
      8 ≤ ∏ i, ystar i → (∀ i, ![(4 : ℝ), 1] i ≤ y i) → 8 ≤ ∏ i, y i → ∑ i, ystar i ≤ ∑ i, y i := by
  sorry

/-- **Control for `rule_bound_iff`: the starting stocks must miss the target.** Two stocks at unit price, both
starting at `1`, with the target already met (`φ* = φ₀ = 1`) and `μ = 0`: the rule leaves both where they are, their
cost `2` equals the bound `2·(1·1·1)^(1/2)`, yet both starting spendings, `1`, are above `μ`. -/
theorem bound_iff_needs_short :
    ¬ ∀ (φ₀ φs : ℝ) (v y0 ystar : Fin 2 → ℝ) (μ : ℝ), 0 < φ₀ → 0 < φs → φs ≤ φ₀ → (∀ i, 0 < v i) →
      (∀ i, 0 < y0 i) → (∀ i, v i * ystar i = max (v i * y0 i) μ) → φ₀ * ∏ i, (y0 i / ystar i) = φs →
      (((2 : ℕ) : ℝ) * (φ₀ / φs * ∏ i, (v i * y0 i)) ^ ((1 : ℝ) / (2 : ℕ)) = ∑ i, v i * ystar i ↔
        ∀ i, v i * y0 i ≤ μ) := by
  sorry

/-- **Control for `rule_level_exists`: the starting stocks must fall short of the target.** One stock at unit price
starting at `2`, with the target `1` below it: no level `μ ≥ 0` gives the rule's stock `max(2, μ)` the product `1`. -/
theorem level_needs_short :
    ¬ ∀ (v y0 : Fin 1 → ℝ) (K : ℝ), (∀ i, 0 < v i) → (∀ i, 0 < y0 i) → 0 < K →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∏ i, max (v i * y0 i) μ / v i = K := by
  sorry

/-- **Control for `least_cost_exists`: costs must be nondecreasing.** One stock starting at `1` with target `2` and the
continuous cost `C(x) = −x`, which falls: no feasible stock costs least, since one unit more always costs less. -/
theorem least_needs_monotone :
    ¬ ∀ (C : Fin 1 → ℝ → ℝ) (y0 : Fin 1 → ℝ) (K : ℝ), (∀ i, 0 < y0 i) → ∏ i, y0 i < K →
      (∀ i, ContinuousOn (C i) (Set.Ici (y0 i))) →
      ∃ ystar : Fin 1 → ℝ, (∀ i, y0 i ≤ ystar i) ∧ K ≤ ∏ i, ystar i ∧
        ∀ y : Fin 1 → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i) := by
  sorry

/-- **Control for `least_cost_meets`: costs must rise strictly.** One stock starting at `1` with target `2` and the
flat cost `C(x) = 0`: the stock `3` costs no more than any feasible stock, yet its product overshoots the target. -/
theorem meets_needs_strict :
    ¬ ∀ (C : Fin 1 → ℝ → ℝ) (y0 : Fin 1 → ℝ) (K : ℝ) (ystar : Fin 1 → ℝ), (∀ i, 0 < y0 i) → ∏ i, y0 i < K →
      (∀ i, MonotoneOn (C i) (Set.Ici (y0 i))) → (∀ i, y0 i ≤ ystar i) → K ≤ ∏ i, ystar i →
      (∀ y : Fin 1 → ℝ, (∀ i, y0 i ≤ y i) → K ≤ ∏ i, y i → ∑ i, C i (ystar i) ≤ ∑ i, C i (y i)) →
      ∏ i, ystar i = K := by
  sorry

/-- **Control for `least_cost_conditions`: the conditions need a least cost, not merely a feasible choice.** Two stocks
at prices `1` and `3`, both starting at `1`, with target `4`: the feasible stocks `2` and `2` raise both factors, whose
margins `2·1 = 2` and `2·3 = 6` differ, so no single `μ` serves. -/
theorem conditions_need_least :
    ¬ ∀ (v y0 ystar : Fin 2 → ℝ) (K : ℝ), (∀ i, 0 < v i) → (∀ i, 0 < y0 i) → ∏ i, y0 i < K →
      (∀ i, y0 i ≤ ystar i) → K ≤ ∏ i, ystar i →
      ∃ μ : ℝ, 0 ≤ μ ∧ (∀ i, y0 i < ystar i → ystar i * v i = μ) ∧ (∀ i, ystar i = y0 i → μ ≤ ystar i * v i) := by
  sorry

/-! ## What evidence allows (Section 8) -/

/-- **Control for `evidence_rounds_fewer`: the floor must rest on the least valid bound `β(N_t)` itself.** With floors
only at the closed-form bound `a/(N_t + a)`, `a = log 6000`, below `β(N_t)`, and work exactly `29.04` a round, the
certified hazards of `32,680` rounds stay within `L = 9/1000` (they do so through `32,843` rounds,
`Veil.LevelsII.worked_evidence_rounds`). -/
theorem fewer_needs_least_bound :
    ¬ ∀ φ w h : ℕ → ℝ,
      (∀ t, 1 / 1000 * (6 / 100) * (Real.log 6000 / (866 + 10 * t + Real.log 6000)) ≤ φ t) →
      (∀ t, φ t * w t ≤ h t) → (∀ t, (100 * (1125000 / 3873413) : ℝ) ≤ w t) →
      (9 / 1000 : ℝ) < ∑ t ∈ Finset.range 32680, h t := by
  sorry

/-! ## A threshold at every moment (Section 8) -/

/-- **Control for `peak_within_round`: the bound on the rate of rise must be nonnegative.** With the rate `v = −1` over
a round of length `1`, the level `X t = 1 − t` meets `X t ≤ X 0 + v·t` and `X 0 + v·1 = 0 ≤ 0`, yet starts at `1`,
above `0`. -/
theorem peak_needs_rate_nonneg :
    ¬ ∀ (X : ℝ → ℝ) (h v xs : ℝ), (∀ t ∈ Set.Icc 0 h, X t ≤ X 0 + v * t) → X 0 + v * h ≤ xs →
      ∀ t ∈ Set.Icc 0 h, X t ≤ xs := by
  sorry

/-! ## What a gate can enforce (Section 4) -/

/-- **Control for `shared_law_same_share`: the harmful mass must be exactly `c` times the useful mass.** Two routes,
each with one veto-capable visit, observed as `0` and `1`, each with useful mass `1`, and harmful masses `1` and `2`
(at least `1` times the useful mass, as in Proposition 4.2): the gate that permits only `0` passes a third of the
harmful mass and half of the useful mass. -/
theorem same_share_needs_equality :
    ¬ ∀ (routes : Finset (List (Visit ℕ))) (wU wH : List (Visit ℕ) → ℝ) (c : ℝ) (μ : Unit → ℝ)
      (gs : Unit → ℕ → Bool), (∀ r ∈ routes, c * wU r ≤ wH r) → 0 < ∑ r ∈ routes, wU r →
      0 < ∑ r ∈ routes, wH r →
      massPassed routes wH μ gs / ∑ r ∈ routes, wH r = massPassed routes wU μ gs / ∑ r ∈ routes, wU r := by
  sorry

/-! ## Entry, restriction, and incentives (Section 9) -/

/-- **Control for `one_time_cap_grows`: the deposit must not fall.** With lifetime funds `10` and `L_R = κ = c = 1`,
the deposit `2` prices `5` lives and the cap `1/5`, while the smaller deposit `1` prices `10` and the cap `1/10`. -/
theorem cap_needs_larger_deposit :
    ¬ ∀ (B b b' L κ c : ℝ), 0 < b → b' ≤ b → 0 ≤ L → 0 ≤ κ → 0 < c → 0 < ⌊B / b'⌋₊ →
      L * κ / (c * ((⌊B / b⌋₊ : ℕ) : ℝ)) ≤ L * κ / (c * ((⌊B / b'⌋₊ : ℕ) : ℝ)) := by
  sorry

/-- **Control for `leavers_raise_cap`: the cap rises strictly only if a party that leaves had hazard of its own.**
With the deliberate term `1`, an allotment `1`, and two parties with no own hazard, one of which leaves, the cap
`1/(1 + 0)` is unchanged. -/
theorem leavers_need_own_hazard :
    ¬ ∀ (P S : Finset ℕ) (u : ℕ → ℝ) (a G : ℝ), S ⊆ P → (∀ p ∈ P, 0 ≤ u p) → 0 < a → 0 < G → S ≠ P →
      a / (G + ∑ p ∈ P, u p) < a / (G + ∑ p ∈ S, u p) := by
  sorry

/-! ## A certificate on a lineage (Section 8) -/

/-- **Control for `Veil.GenerationsIIB.cleared_share_ge`: the adversary's parties must be at most all of them.** With
one party, one lineage, one unit of work and `m = 2 > n = 1`, nothing cleared counted (`U` empty), the averaged share
gives `2`, but the adversary never controls more than the round's `1` unit. -/
theorem cleared_needs_m_le_n :
    ¬ ∀ (x : Unit → Unit → ℝ), (∀ p l, 0 ≤ x p l) → ∀ (m mL : ℕ) (U : Finset Unit),
      (m : ℝ) / Fintype.card Unit * ∑ p, ∑ l, x p l +
          (1 - (m : ℝ) / Fintype.card Unit) * (((min mL U.card : ℕ) : ℝ) / U.card) * ∑ p, ∑ l ∈ U, x p l ≤
        Review12.clearedWorst x m mL U := by
  sorry

end Veil.GenerationsIIControls
