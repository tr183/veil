/-
veil: negative controls for `Veil.Sustain`. PROOFS, 4 December 2026.
The statements are those of statements/SustainControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Sustain

open scoped BigOperators

namespace Veil.SustainControls

open Veil Veil.Sustain

/-- **Control for `floor_total_le_iff`: the allowance is nonnegative.** With `L = −1`, `W = −10`, `φ₀ = 1`, `ρ = 0`
the right side holds and the empty sum `0` is above `L`. -/
theorem floor_iff_needs_allowance_nonneg :
    ¬ ∀ (φ₀ ρ L W : ℝ), 0 < φ₀ → 0 ≤ ρ → ρ < 1 →
      ((∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀) := by
  intro h
  have h1 := h 1 0 (-1) (-10) one_pos le_rfl one_pos
  have h2 := h1.mpr (by norm_num) 0
  norm_num at h2

/-- **Control for `floor_total_le_iff`: the floor is positive.** With `φ₀ = 0` every sum is `0 ≤ L = 1`, and
`W = 1` is above `L(1 − ρ)/0 = 0`. -/
theorem floor_iff_needs_floor_pos :
    ¬ ∀ (φ₀ ρ L W : ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ L →
      ((∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀) := by
  intro h
  have h1 := h 0 (1 / 2) 1 1 (by norm_num) (by norm_num) zero_le_one
  have h2 := h1.mp (fun T => by simp)
  norm_num at h2

/-- **Control for `floor_total_le_iff`: the factor is nonnegative.** With `ρ = −1/2`, `φ₀ = 1`, `L = 1`, `W = 6/5`:
`W ≤ 3/2`, and the first round's floor `6/5` is above `L`. -/
theorem floor_iff_needs_factor_nonneg :
    ¬ ∀ (φ₀ ρ L W : ℝ), 0 < φ₀ → ρ < 1 → 0 ≤ L →
      ((∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀) := by
  intro h
  have h1 := h 1 (-1 / 2) 1 (6 / 5) one_pos (by norm_num) zero_le_one
  have h2 := h1.mpr (by norm_num) 1
  norm_num [Finset.sum_range_one] at h2

/-- **Control for `floor_total_le_iff`: the factor is at most one.** With `ρ = 2`, `φ₀ = 1`, `L = 1`, `W = −1/2`
every sum is at most `0`, and `W` is above `L(1 − ρ)/φ₀ = −1`. -/
theorem floor_iff_needs_factor_le_one :
    ¬ ∀ (φ₀ ρ L W : ℝ), 0 < φ₀ → 0 ≤ ρ → 0 ≤ L →
      ((∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀) := by
  intro h
  have h1 := h 1 2 1 (-1 / 2) one_pos (by norm_num) zero_le_one
  have h2 := h1.mp (fun T => le_trans (Finset.sum_nonpos fun t _ => by
    have h3 : (0 : ℝ) ≤ 2 ^ t := by positivity
    nlinarith) zero_le_one)
  norm_num at h2

/-- **Control for `geometric_work_cap`: the floor is positive.** With `φ₀ = 0`, no hazards and `L = 0`, work `1` in
every round meets the premises, and `1` is above `L(1 − ρ)/0 = 0`. -/
theorem work_cap_needs_floor_pos :
    ¬ ∀ (φ₀ ρ L W : ℝ) (w h : ℕ → ℝ), 0 ≤ ρ → ρ < 1 → (∀ t, φ₀ * ρ ^ t * w t ≤ h t) →
      (∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) → (∀ t, W ≤ w t) → W ≤ L * (1 - ρ) / φ₀ := by
  intro h
  have h1 := h 0 0 0 1 (fun _ => 1) (fun _ => 0) le_rfl one_pos (fun t => by simp) (fun T => by simp)
    (fun t => le_rfl)
  norm_num at h1

/-- **Control for `geometric_work_cap`: the hazards are at least their floors.** With no hazard charged, work `1`
in every round stays within `L = 0`. -/
theorem work_cap_needs_floor_premise :
    ¬ ∀ (φ₀ ρ L W : ℝ) (w h : ℕ → ℝ), 0 < φ₀ → 0 ≤ ρ → ρ < 1 →
      (∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) → (∀ t, W ≤ w t) → W ≤ L * (1 - ρ) / φ₀ := by
  intro h
  have h1 := h 1 0 0 1 (fun _ => 1) (fun _ => 0) one_pos le_rfl one_pos (fun T => by simp) (fun t => le_rfl)
  norm_num at h1

/-- **Control for `geometric_work_cap`: the work is done.** With no work and no hazard, the level `W = 1` is not
capped by `L = 0`. -/
theorem work_cap_needs_work :
    ¬ ∀ (φ₀ ρ L W : ℝ) (w h : ℕ → ℝ), 0 < φ₀ → 0 ≤ ρ → ρ < 1 → (∀ t, φ₀ * ρ ^ t * w t ≤ h t) →
      (∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L) → W ≤ L * (1 - ρ) / φ₀ := by
  intro h
  have h1 := h 1 0 0 1 (fun _ => 0) (fun _ => 0) one_pos le_rfl one_pos (fun t => by simp) (fun T => by simp)
  norm_num at h1

/-- **Control for `upper_charge_sustained`: the factor is nonnegative.** With `ρ = −1/2`, `κ₀ = 1`, `L = 1`, `C = 0`
and `W = 3/2` (the level), the first round's charge `3/2` is above `L`. -/
theorem upper_charge_needs_factor_nonneg :
    ¬ ∀ (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ), 0 < κ₀ → ρ < 1 → C ≤ L → W ≤ (L - C) * (1 - ρ) / κ₀ →
      (∀ t, h t ≤ κ₀ * ρ ^ t * W) → (∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) →
      ∀ T : ℕ, ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  intro h
  have h1 := h 1 (-1 / 2) 1 0 (3 / 2) (fun t => 1 * (-1 / 2) ^ t * (3 / 2)) (fun _ => 0) one_pos (by norm_num)
    zero_le_one (by norm_num) (fun t => le_rfl) (fun T => by simp) 1
  norm_num [Finset.sum_range_one] at h1

/-- **Control for `upper_charge_sustained`: the rate is nonnegative.** With `κ₀ = −1`, `ρ = 0`, `L = 1`, `C = 0` and
`W = −5 ≤ −1`, the first round's charge `5` is above `L`. -/
theorem upper_charge_needs_rate_nonneg :
    ¬ ∀ (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ), 0 ≤ ρ → ρ < 1 → C ≤ L → W ≤ (L - C) * (1 - ρ) / κ₀ →
      (∀ t, h t ≤ κ₀ * ρ ^ t * W) → (∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) →
      ∀ T : ℕ, ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  intro h
  have h1 := h (-1) 0 1 0 (-5) (fun t => -1 * 0 ^ t * -5) (fun _ => 0) le_rfl one_pos zero_le_one (by norm_num)
    (fun t => le_rfl) (fun T => by simp) 1
  norm_num [Finset.sum_range_one] at h1

/-- **Control for `upper_charge_sustained`: the other charges fit the allowance.** With `L = −1`, `C = 0`, `κ₀ = 1`,
`ρ = 1/2` and `W = −1/2` (the level), the first round's charge `−1/2` is above `L`. -/
theorem upper_charge_needs_other_charges_within :
    ¬ ∀ (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ), 0 < κ₀ → 0 ≤ ρ → ρ < 1 → W ≤ (L - C) * (1 - ρ) / κ₀ →
      (∀ t, h t ≤ κ₀ * ρ ^ t * W) → (∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) →
      ∀ T : ℕ, ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  intro h
  have h1 := h 1 (1 / 2) (-1) 0 (-1 / 2) (fun t => 1 * (1 / 2) ^ t * (-1 / 2)) (fun _ => 0) one_pos (by norm_num)
    (by norm_num) (by norm_num) (fun t => le_rfl) (fun T => by simp) 1
  norm_num [Finset.sum_range_one] at h1

/-- **Control for `upper_charge_sustained`: the work is at most the level.** With `κ₀ = 1`, `ρ = 0`, `L = C = 0`,
work `1` is charged `1` in the first round. -/
theorem upper_charge_needs_level :
    ¬ ∀ (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ), 0 < κ₀ → 0 ≤ ρ → ρ < 1 → C ≤ L →
      (∀ t, h t ≤ κ₀ * ρ ^ t * W) → (∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) →
      ∀ T : ℕ, ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  intro h
  have h1 := h 1 0 0 0 1 (fun t => 1 * 0 ^ t * 1) (fun _ => 0) one_pos le_rfl one_pos le_rfl (fun t => le_rfl)
    (fun T => by simp) 1
  norm_num [Finset.sum_range_one] at h1

/-- **Control for `common_cap_charge`: at most `n` parties are counted.** With one party and `m = 2`, `topSum` is
`0` by convention and the right side is `2`. -/
theorem common_cap_needs_m_le_n :
    ¬ ∀ (m : ℕ) (γ iota θ : ℝ) (u : Fin 1 → ℝ),
      γ * iota * topSum m (fun _ : Fin 1 => θ) + ∑ p, u p * θ =
        (γ * iota * ((m : ℝ) / Fintype.card (Fin 1)) + (∑ p, u p) / Fintype.card (Fin 1)) * ∑ _p : Fin 1, θ := by
  intro h
  have h1 := h 2 1 1 1 (fun _ => 0)
  rw [topSum_of_lt _ (by simp)] at h1
  norm_num at h1

/-- **Control for `charge_ge_floor`: the potency is positive.** With `γ = 0` the charge equals the floor while
`ῑ = 1 ≠ s = 0`. -/
theorem charge_floor_needs_potency_pos :
    ¬ ∀ (γ s iota ubar r : ℝ), 0 < r → s ≤ iota → 0 ≤ ubar →
      (γ * iota * r + ubar = γ * s * r ↔ iota = s ∧ ubar = 0) := by
  intro h
  have h1 := (h 0 0 1 0 1 one_pos zero_le_one le_rfl).mp (by norm_num)
  norm_num at h1

/-- **Control for `charge_ge_floor`: the adversary's share is positive.** With `r = 0` the charge equals the floor
while `ῑ = 1 ≠ s = 0`. -/
theorem charge_floor_needs_share_pos :
    ¬ ∀ (γ s iota ubar r : ℝ), 0 < γ → s ≤ iota → 0 ≤ ubar →
      (γ * iota * r + ubar = γ * s * r ↔ iota = s ∧ ubar = 0) := by
  intro h
  have h1 := (h 1 0 1 0 0 one_pos zero_le_one le_rfl).mp (by norm_num)
  norm_num at h1

/-- **Control for `charge_ge_floor`: the escape chance is at least `s`.** With `γ = r = 1`, `s = 1`, `ῑ = 0`,
`ū = 0` the floor `1` is above the charge `0`. -/
theorem charge_floor_needs_escape_ge :
    ¬ ∀ (γ s iota ubar r : ℝ), 0 < γ → 0 < r → 0 ≤ ubar → γ * s * r ≤ γ * iota * r + ubar := by
  intro h
  have h1 := h 1 1 0 0 1 one_pos one_pos le_rfl
  norm_num at h1

/-- **Control for `charge_ge_floor`: the own hazard is nonnegative.** With `γ = r = 1`, `s = ῑ = 0`, `ū = −1` the
floor `0` is above the charge `−1`. -/
theorem charge_floor_needs_own_hazard_nonneg :
    ¬ ∀ (γ s iota ubar r : ℝ), 0 < γ → 0 < r → s ≤ iota → γ * s * r ≤ γ * iota * r + ubar := by
  intro h
  have h1 := h 1 0 0 (-1) 1 one_pos one_pos le_rfl
  norm_num at h1

/-- **Control for `finite_checks_above_floor`: `s < 1`.** At `s = 1` the escape chance is `s` for every `k`. -/
theorem finite_checks_needs_s_lt_one :
    ¬ ∀ (s ρA : ℝ) (k : ℕ), 0 < ρA → s < s + (1 - s) * ρA ^ k := by
  intro h
  have h1 := h 1 1 0 one_pos
  norm_num at h1

/-- **Control for `finite_checks_above_floor`: `ρ_A > 0`.** With `ρ_A = 0` one authorizer reaches `s`. -/
theorem finite_checks_needs_miss_pos :
    ¬ ∀ (s ρA : ℝ) (k : ℕ), s < 1 → s < s + (1 - s) * ρA ^ k := by
  intro h
  have h1 := h 0 0 1 one_pos
  norm_num at h1

end Veil.SustainControls
