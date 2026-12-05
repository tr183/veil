/-
veil: negative controls for `Veil.LevelsII`. STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/LevelsIIControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.LevelsII

open scoped BigOperators

namespace Veil.LevelsIIControls

open Veil Veil.LevelsII

/-- **Control for `prop_share_all`: the capacity must not exceed the total demand.** One party, `D′ = 0`, `K = 2`:
the party demanding `1` is served `1`, not `K/(1 + (n − 1)·D′) = 2`. -/
theorem prop_share_all_needs_room :
    ¬ ∀ (K D' : ℝ) (p : Fin 1), 0 ≤ D' →
      Shares.propRule (Fintype.card (Fin 1)) K (Function.update (fun _ => D') p 1) p =
        K / (1 + ((Fintype.card (Fin 1) : ℝ) - 1) * D') := by
  sorry

/-- **Control for `completions_floor`: the rates must be positive.** One group with rate `q = 0` and `K = 1`: the
allocation `(K/Σ 1/q_j)/q_i` sums to `0`, not `K`. -/
theorem completions_floor_needs_positive_rates :
    ¬ ∀ (K : ℝ) (q : Fin 1 → ℝ), ∑ i, (K / ∑ j, 1 / q j) / q i = K := by
  sorry

/-- **Control for `common_cap_uniform`: the demands must exceed the capacity.** One party with `D = 0`, `K = 0` and
`θ = 0`: the cap's allocation `min(D, θ)` sums to `K`, yet no larger cap pushes `Top_n` above `K`. -/
theorem common_cap_needs_excess :
    ¬ ∀ (K θ : ℝ) (D : Fin 1 → ℝ),
      ((topSum (Fintype.card (Fin 1)) (fun p => min (D p) θ) ≤ K ∧
          ∀ θ' : ℝ, θ < θ' → K < topSum (Fintype.card (Fin 1)) (fun p => min (D p) θ')) ↔
        ∑ p, min (D p) θ = K) := by
  sorry

/-- **Control for `sustained_level_le_cap`: the factor must be below one.** With `φ₀ = 1`, `χ₀ = 2`, `L = 1`, `C = 0`
and `ζ = 2`, the level `(L − C)(1 − ζ)/χ₀ = −1/2` exceeds `W* = L(1 − ζ)/φ₀ = −1`. -/
theorem sustained_needs_factor_below_one :
    ¬ ∀ (φ₀ χ₀ ζ L C : ℝ), 0 < φ₀ → 0 ≤ C → C ≤ L → φ₀ ≤ χ₀ → (L - C) * (1 - ζ) / χ₀ ≤ L * (1 - ζ) / φ₀ := by
  sorry

/-- **Control for `charge_eq_floor`: the parties' own hazards must be nonnegative.** One party, `m = 1`, `γ = 1`,
`s = 0`, `ῑ = 1`, `e = 1` and `u = −1`: the charge `γ·ῑ·Top_1(e) + u·e = 0` equals the floor `0`, yet `ῑ ≠ s`. -/
theorem charge_eq_floor_needs_nonneg_hazard :
    ¬ ∀ (γ s iota : ℝ) (u e : Fin 1 → ℝ), 0 < γ → s ≤ iota → 0 ≤ s → (∀ p, 0 ≤ e p) → 0 < ∑ p, e p →
      γ * iota * topSum 1 e + ∑ p, u p * e p = γ * s * ((1 : ℝ) / Fintype.card (Fin 1)) * ∑ p, e p →
      iota = s := by
  sorry

/-- **Control for `total_needs_summable`: the work must have a positive floor.** With `W = 0`, work `w = 0`, hazards
`h = 0` and `L = 0`, the charges `χ = φ = 1` satisfy every other premise and are not summable. -/
theorem total_needs_positive_work :
    ¬ ∀ (χ φ w h : ℕ → ℝ) (W L : ℝ), (∀ t, W ≤ w t) → (∀ t, 0 ≤ φ t) → (∀ t, φ t ≤ χ t) →
      (∀ t, χ t * w t ≤ h t) → (∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) → Summable χ := by
  sorry

/-- **Control for `world_part_not_summable`: the evidence must grow at most linearly.** With `g = a = 1` and evidence
`N_t = 2^t`, the world part `φ_t = 1/(2^t + 1)` meets its premise and is summable. -/
theorem world_part_needs_linear_evidence :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 0 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) →
      ¬ Summable φ := by
  sorry

/-- **Control for `worked_generations`: no number of authorizers reaches the floor's caps.** The charge `κ_k` exceeds
`φ + U/n` at every `k`, so a charge falling by `0.99` a round never sustains the floor's `150` a round. -/
theorem generations_never_floor_cap :
    ¬ ∃ k : ℕ, (9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen k = 150 := by
  sorry

end Veil.LevelsIIControls
