/-
veil: negative controls for `Veil.LevelsII`. PROOFS, 5 December 2026.
The statements are those of statements/LevelsIIControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro H
  have h := H 2 0 0 le_rfl
  have hu : Function.update (fun _ : Fin 1 => (0 : ℝ)) 0 1 = fun _ => 1 := by
    funext i
    fin_cases i
    simp
  rw [hu] at h
  unfold Shares.propRule at h
  rw [topSum_const _ 1 le_rfl] at h
  norm_num at h

/-- **Control for `completions_floor`: the rates must be positive.** One group with rate `q = 0` and `K = 1`: the
allocation `(K/Σ 1/q_j)/q_i` sums to `0`, not `K`. -/
theorem completions_floor_needs_positive_rates :
    ¬ ∀ (K : ℝ) (q : Fin 1 → ℝ), ∑ i, (K / ∑ j, 1 / q j) / q i = K := by
  intro H
  have := H 1 (fun _ => 0)
  norm_num at this

/-- **Control for `common_cap_uniform`: the demands must exceed the capacity.** One party with `D = 0`, `K = 0` and
`θ = 0`: the cap's allocation `min(D, θ)` sums to `K`, yet no larger cap pushes `Top_n` above `K`. -/
theorem common_cap_needs_excess :
    ¬ ∀ (K θ : ℝ) (D : Fin 1 → ℝ),
      ((topSum (Fintype.card (Fin 1)) (fun p => min (D p) θ) ≤ K ∧
          ∀ θ' : ℝ, θ < θ' → K < topSum (Fintype.card (Fin 1)) (fun p => min (D p) θ')) ↔
        ∑ p, min (D p) θ = K) := by
  intro H
  have h := ((H 0 0 (fun _ => 0)).2 (by simp)).2 1 one_pos
  have e : (fun _ : Fin 1 => min ((fun _ : Fin 1 => (0 : ℝ)) 0) 1) = fun _ => 0 := by
    funext i
    norm_num
  rw [e, topSum_const _ 0 le_rfl] at h
  norm_num at h

/-- **Control for `sustained_level_le_cap`: the factor must be below one.** With `φ₀ = 1`, `χ₀ = 2`, `L = 1`, `C = 0`
and `ζ = 2`, the level `(L − C)(1 − ζ)/χ₀ = −1/2` exceeds `W* = L(1 − ζ)/φ₀ = −1`. -/
theorem sustained_needs_factor_below_one :
    ¬ ∀ (φ₀ χ₀ ζ L C : ℝ), 0 < φ₀ → 0 ≤ C → C ≤ L → φ₀ ≤ χ₀ → (L - C) * (1 - ζ) / χ₀ ≤ L * (1 - ζ) / φ₀ := by
  intro H
  have := H 1 2 2 1 0 one_pos le_rfl zero_le_one one_le_two
  norm_num at this

/-- **Control for `charge_eq_floor`: the parties' own hazards must be nonnegative.** One party, `m = 1`, `γ = 1`,
`s = 0`, `ῑ = 1`, `e = 1` and `u = −1`: the charge `γ·ῑ·Top_1(e) + u·e = 0` equals the floor `0`, yet `ῑ ≠ s`. -/
theorem charge_eq_floor_needs_nonneg_hazard :
    ¬ ∀ (γ s iota : ℝ) (u e : Fin 1 → ℝ), 0 < γ → s ≤ iota → 0 ≤ s → (∀ p, 0 ≤ e p) → 0 < ∑ p, e p →
      γ * iota * topSum 1 e + ∑ p, u p * e p = γ * s * ((1 : ℝ) / Fintype.card (Fin 1)) * ∑ p, e p →
      iota = s := by
  intro H
  have := H 1 0 1 (fun _ => -1) (fun _ => 1) one_pos zero_le_one le_rfl (fun _ => zero_le_one) (by simp)
    (by rw [topSum_const 1 1 (by simp)]; simp)
  norm_num at this

/-- **Control for `total_needs_summable`: the work must have a positive floor.** With `W = 0`, work `w = 0`, hazards
`h = 0` and `L = 0`, the charges `χ = φ = 1` satisfy every other premise and are not summable. -/
theorem total_needs_positive_work :
    ¬ ∀ (χ φ w h : ℕ → ℝ) (W L : ℝ), (∀ t, W ≤ w t) → (∀ t, 0 ≤ φ t) → (∀ t, φ t ≤ χ t) →
      (∀ t, χ t * w t ≤ h t) → (∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) → Summable χ := by
  intro H
  have := H (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) 0 0 (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => by simp) (fun _ => by simp)
  rw [summable_const_iff] at this
  norm_num at this

/-- **Control for `world_part_not_summable`: the evidence must grow at most linearly.** With `g = a = 1` and evidence
`N_t = 2^t`, the world part `φ_t = 1/(2^t + 1)` meets its premise and is summable. -/
theorem world_part_needs_linear_evidence :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 0 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro H
  refine H (fun t => 1 / (2 ^ t + 1)) (fun t => 2 ^ t) 1 1 one_pos one_pos (fun t => by positivity)
    (fun t => by simp) ?_
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Control for `worked_generations`: no number of authorizers reaches the floor's caps.** The charge `κ_k` exceeds
`φ + U/n` at every `k`, so a charge falling by `0.99` a round never sustains the floor's `150` a round. -/
theorem generations_never_floor_cap :
    ¬ ∃ k : ℕ, (9 / 1000 : ℝ) * (1 - 99 / 100) / kappaGen k = 150 := by
  rintro ⟨k, hk⟩
  have h := worked_generations.2.2.2.2.2.2.2.2.1 k
  rw [hk] at h
  norm_num at h

end Veil.LevelsIIControls
