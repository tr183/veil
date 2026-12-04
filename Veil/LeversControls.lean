/-
veil: negative controls for `Veil.Levers`. PROOFS, 4 December 2026.
The statements are those of statements/LeversControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The controls of each part of `Veil.Levers` are in a section of their own, in the same order.
-/
import Veil.Levers

/-! ## Propositions 7.14, 13.7, 14.7 and 14.8: the race premise and the delay before closure, offers, screening -/

section

namespace Veil.LeversControls

/-- **Control for `bypass_race_premise`: `0 ≤ H` is needed.** `H = -2`, `η = -1`, `ω = 1`, `C = 10`: the left side is
`-4`, the right `-10`. -/
theorem race_premise_needs_hH0 :
    ¬ ∀ (H C η ω : ℝ), H ≤ η → η ≤ 1 → 0 ≤ ω → (1 - H) * ω ≤ C →
      (1 - η) * ω * H ≤ η * C := by
  intro h
  have := h (-2) 10 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_race_premise`: `H ≤ η` is needed.** `H = 1`, `η = 1/2`, `ω = 1`, `C = 0`: `1/2 > 0`. -/
theorem race_premise_needs_hHη :
    ¬ ∀ (H C η ω : ℝ), 0 ≤ H → η ≤ 1 → 0 ≤ ω → (1 - H) * ω ≤ C →
      (1 - η) * ω * H ≤ η * C := by
  intro h
  have := h 1 0 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_race_premise`: `0 ≤ ω` is needed.** `H = 0`, `η = 1/2`, `ω = -1`, `C = -1`: `0 > -1/2`. -/
theorem race_premise_needs_hω :
    ¬ ∀ (H C η ω : ℝ), 0 ≤ H → H ≤ η → η ≤ 1 → (1 - H) * ω ≤ C →
      (1 - η) * ω * H ≤ η * C := by
  intro h
  have := h 0 (-1) (1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_race_premise`: `(1 - H) ω ≤ C` is needed.** `H = η = 1/2`, `ω = 1`, `C = 0`: `1/4 > 0`. -/
theorem race_premise_needs_hC :
    ¬ ∀ (H C η ω : ℝ), 0 ≤ H → H ≤ η → η ≤ 1 → 0 ≤ ω →
      (1 - η) * ω * H ≤ η * C := by
  intro h
  have := h (1 / 2) 0 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_delay_le`: `0 ≤ x` is needed.** `x = ρ = -1`, `η = 1/2`, every `h t = 1/2`, `ℓ = 1`: the left
side is `0`, the right `-1/2`. -/
theorem delay_needs_hx0 :
    ¬ ∀ (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ), x ≤ ρ → (∀ t, 0 ≤ h t) → (∀ t, h t ≤ η) → η ≤ 1 →
      x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  intro hall
  have := hall (-1) (-1) (1 / 2) (fun _ => 1 / 2) 1 (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num)
  norm_num [Finset.prod_const, Finset.card_range] at this

/-- **Control for `bypass_delay_le`: `x ≤ ρ` is needed.** `x = 1`, `ρ = η = 0`, no rounds: `1 > 0`. -/
theorem delay_needs_hxρ :
    ¬ ∀ (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ), 0 ≤ x → (∀ t, 0 ≤ h t) → (∀ t, h t ≤ η) → η ≤ 1 →
      x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  intro hall
  have := hall 1 0 0 (fun _ => 0) 0 (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_delay_le`: `0 ≤ h t` is needed.** `x = ρ = 1/2`, `η = -1`, every `h t = -1`, `ℓ = 1`: the left
side is `0`, the right `-1/2`. -/
theorem delay_needs_hh0 :
    ¬ ∀ (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ), 0 ≤ x → x ≤ ρ → (∀ t, h t ≤ η) → η ≤ 1 →
      x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  intro hall
  have := hall (1 / 2) (1 / 2) (-1) (fun _ => -1) 1 (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num)
  norm_num [Finset.prod_const, Finset.card_range] at this

/-- **Control for `bypass_delay_le`: `h t ≤ η` is needed.** `x = ρ = η = 0`, every `h t = 1`, `ℓ = 1`: `1 > 0`. -/
theorem delay_needs_hhη :
    ¬ ∀ (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ), 0 ≤ x → x ≤ ρ → (∀ t, 0 ≤ h t) → η ≤ 1 →
      x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  intro hall
  have := hall 0 0 0 (fun _ => 1) 1 (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)
  norm_num [Finset.prod_const, Finset.card_range] at this

/-- **Control for `bypass_delay_le`: `η ≤ 1` is needed.** `x = ρ = 0`, `η = 3`, every `h t = 3`, `ℓ = 5`: the left side
is `1 - (-2)^5 = 33`, the right `15`. -/
theorem delay_needs_hη1 :
    ¬ ∀ (x ρ η : ℝ) (h : ℕ → ℝ) (ℓ : ℕ), 0 ≤ x → x ≤ ρ → (∀ t, 0 ≤ h t) → (∀ t, h t ≤ η) →
      x + (1 - x) * (1 - ∏ t ∈ Finset.range ℓ, (1 - h t)) ≤ ρ + ℓ * η := by
  intro hall
  have := hall 0 0 3 (fun _ => 3) 5 (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [Finset.prod_const, Finset.card_range] at this

/-- **Control for `bypass_fixed_point`: `0 < η` is needed.** `η = ω = 0`, `x = 1`: every `x` solves `x = x`, while the
closed form is `0 / 0 = 0`. -/
theorem fixed_point_needs_hη0 :
    ¬ ∀ (η ω x : ℝ), η ≤ 1 → 0 ≤ ω → ω ≤ 1 →
      (x = η + (1 - η) * (1 - ω) * x ↔ x = η / (η + (1 - η) * ω)) := by
  intro h
  have := h 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_fixed_point`: `0 ≤ ω` is needed.** `η = 1/2`, `ω = -1`, `x = 0`: the equation reads
`x = 1/2 + x`, which `0` fails, while the closed form is `(1/2) / 0 = 0`. -/
theorem fixed_point_needs_hω0 :
    ¬ ∀ (η ω x : ℝ), 0 < η → η ≤ 1 → ω ≤ 1 →
      (x = η + (1 - η) * (1 - ω) * x ↔ x = η / (η + (1 - η) * ω)) := by
  intro h
  have := h (1 / 2) (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `bypass_fixed_point`: `η ≤ 1` and `ω ≤ 1` are each redundant, but not both.** `η = ω = 2`, `x = 0`:
the equation reads `x = 2 + x`, which `0` fails, while the closed form is `2 / 0 = 0`. -/
theorem fixed_point_needs_hη1_or_hω1 :
    ¬ ∀ (η ω x : ℝ), 0 < η → 0 ≤ ω →
      (x = η + (1 - η) * (1 - ω) * x ↔ x = η / (η + (1 - η) * ω)) := by
  intro h
  have := h 2 2 0 (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `offers_turn_le`: `a ≤ 1` is needed.** `a = q = 2`, `b' = 0`, `b = 1`: `2 > 1`. -/
theorem turn_needs_ha1 :
    ¬ ∀ (a q b b' : ℝ), 0 ≤ a → a ≤ q → 0 ≤ b' → b' ≤ b → b ≤ 1 →
      a + (1 - a) * b' ≤ q + (1 - q) * b := by
  intro h
  have := h 2 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `offers_turn_le`: `a ≤ q` is needed.** `a = 1`, `q = b = b' = 0`: `1 > 0`. -/
theorem turn_needs_haq :
    ¬ ∀ (a q b b' : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b' → b' ≤ b → b ≤ 1 →
      a + (1 - a) * b' ≤ q + (1 - q) * b := by
  intro h
  have := h 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `offers_turn_le`: `b' ≤ b` is needed.** `a = q = b = 0`, `b' = 1`: `1 > 0`. -/
theorem turn_needs_hb'b :
    ¬ ∀ (a q b b' : ℝ), 0 ≤ a → a ≤ 1 → a ≤ q → 0 ≤ b' → b ≤ 1 →
      a + (1 - a) * b' ≤ q + (1 - q) * b := by
  intro h
  have := h 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `offers_turn_le`: `b ≤ 1` is needed.** `a = 0`, `q = 1`, `b = b' = 2`: `2 > 1`. -/
theorem turn_needs_hb1 :
    ¬ ∀ (a q b b' : ℝ), 0 ≤ a → a ≤ 1 → a ≤ q → 0 ≤ b' → b' ≤ b →
      a + (1 - a) * b' ≤ q + (1 - q) * b := by
  intro h
  have := h 0 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `offers_capital`: `0 < P` is needed.** `n = 1`, `P = β = 0`: `β / P = 0 < 1`. -/
theorem capital_needs_hP :
    ¬ ∀ (n : ℕ) (P β : ℝ), (n : ℝ) * P ≤ β → (n : ℝ) ≤ β / P := by
  intro h
  have := h 1 0 0 (by norm_num)
  norm_num at this

/-- **Control for `offers_capital`: `n P ≤ β` is needed.** `n = 2`, `P = β = 1`: `2 > 1`. -/
theorem capital_needs_h :
    ¬ ∀ (n : ℕ) (P β : ℝ), 0 < P → (n : ℝ) ≤ β / P := by
  intro h
  have := h 2 1 1 (by norm_num)
  norm_num at this

/-- **Control for `screening_le`: `0 ≤ x` is needed.** `x = ε = -1`, `y = 0`, `B = 1`: `0 > -1`. -/
theorem screening_needs_hx0 :
    ¬ ∀ (x y ε B : ℝ), x ≤ ε → 0 ≤ y → y ≤ B → x * y ≤ ε * B := by
  intro h
  have := h (-1) 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_le`: `x ≤ ε` is needed.** `x = 2`, `ε = y = B = 1`: `2 > 1`. -/
theorem screening_needs_hxε :
    ¬ ∀ (x y ε B : ℝ), 0 ≤ x → 0 ≤ y → y ≤ B → x * y ≤ ε * B := by
  intro h
  have := h 2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_le`: `0 ≤ y` is needed.** `x = 0`, `ε = 1`, `y = B = -1`: `0 > -1`. -/
theorem screening_needs_hy0 :
    ¬ ∀ (x y ε B : ℝ), 0 ≤ x → x ≤ ε → y ≤ B → x * y ≤ ε * B := by
  intro h
  have := h 0 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_le`: `y ≤ B` is needed.** `x = ε = B = 1`, `y = 2`: `2 > 1`. -/
theorem screening_needs_hyB :
    ¬ ∀ (x y ε B : ℝ), 0 ≤ x → x ≤ ε → 0 ≤ y → x * y ≤ ε * B := by
  intro h
  have := h 1 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_share`: `0 ≤ ε` is needed.** `ε = -1`, `ε₂ = 0`, `B = 1/2`: `-1/2 > -1`. -/
theorem share_needs_hε :
    ¬ ∀ (ε ε₂ B : ℝ), 0 < B → B ≤ 1 → (ε + ε₂ / B) * B ≤ ε + ε₂ := by
  intro h
  have := h (-1) 0 (1 / 2) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_share`: `0 < B` is needed.** `ε = 0`, `ε₂ = -1`, `B = 0`: `0 > -1`. -/
theorem share_needs_hB0 :
    ¬ ∀ (ε ε₂ B : ℝ), 0 ≤ ε → B ≤ 1 → (ε + ε₂ / B) * B ≤ ε + ε₂ := by
  intro h
  have := h 0 (-1) 0 (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `screening_share`: `B ≤ 1` is needed.** `ε = 1`, `ε₂ = 0`, `B = 2`: `2 > 1`. -/
theorem share_needs_hB1 :
    ¬ ∀ (ε ε₂ B : ℝ), 0 ≤ ε → 0 < B → (ε + ε₂ / B) * B ≤ ε + ε₂ := by
  intro h
  have := h 1 0 2 (by norm_num) (by norm_num)
  norm_num at this

end Veil.LeversControls

end

/-! ## Propositions 6.5, 7.4, 7.5 and 9.6, and Section 10: passes and freezes, unit factors, held draws, silent blocks, lineage shares -/

section

namespace Veil.LeversControls
open Finset

/-- **Control for `pass_iff`: `0 < 1 + x` is needed.** `x = -1`, `y = P = φ = 0`: passing is preferred (`0 < 1`), but
`(1 + y) / (1 + x) = 1 / 0 = 0` and `P < 0` fails. -/
theorem pass_needs_hx :
    ¬ ∀ (P x y φ : ℝ), (-y + φ < (1 - P) - x * P + φ) ↔ P < (1 + y) / (1 + x) := by
  intro h
  have := h 0 (-1) 0 0
  norm_num at this

/-- **Control for `freeze_iff`: `p0 ≤ p1` is needed.** `p0 = 1`, `p1 = 0`, `x = 1`, `y = 0`: at `θ = 1` the chance `0` is
below the threshold `1/2`, while `p0 = 1` is not. -/
theorem freeze_needs_h01 :
    ¬ ∀ (p0 p1 x y : ℝ), 0 < 1 + x →
      ((∃ θ ∈ Set.Icc (0 : ℝ) 1, p0 + θ * (p1 - p0) < (1 + y) / (1 + x)) ↔ p0 < (1 + y) / (1 + x)) := by
  intro h
  have h1 := (h 1 0 1 0 (by norm_num)).mp ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩, by norm_num⟩
  norm_num at h1

/-- **Control for `unit_factor_le`: `1 ≤ c` is needed.** `m = 2`, `U = 4`, `c = 1/2`, `i = 1`: `1/3 > 0`. -/
theorem unit_factor_needs_hc :
    ¬ ∀ (m U c i : ℝ), 0 ≤ i → i < m → m ≤ U → (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  intro h
  have := h 2 4 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `unit_factor_le`: `0 ≤ i` is needed.** `m = 1`, `U = 2`, `c = 2`, `i = -1`: `2/3 > 3/5`. -/
theorem unit_factor_needs_hi :
    ¬ ∀ (m U c i : ℝ), 1 ≤ c → i < m → m ≤ U → (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  intro h
  have := h 1 2 2 (-1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `unit_factor_le`: `i < m` is needed.** `m = 1`, `U = 2`, `c = 2`, `i = 3`: `2 > -1`. -/
theorem unit_factor_needs_him :
    ¬ ∀ (m U c i : ℝ), 1 ≤ c → 0 ≤ i → m ≤ U → (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  intro h
  have := h 1 2 2 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `unit_factor_le`: `m ≤ U` is needed.** `m = 3`, `U = 2`, `c = 2`, `i = 1`: `2 > 5/3`. -/
theorem unit_factor_needs_hmU :
    ¬ ∀ (m U c i : ℝ), 1 ≤ c → 0 ≤ i → i < m → (m - i) / (U - i) ≤ (m * c - i) / (U * c - i) := by
  intro h
  have := h 3 2 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **Control for `held_draw_le`: `i + 1 ≤ k` is needed.** `A = 1`, `N = 3`, `h = 0`, `i = k = 1`: `1/2 > 1/3`. -/
theorem held_draw_needs_hik :
    ¬ ∀ (A N h i k : ℕ), h + k ≤ N →
      (A : ℝ) / ((N - h - i : ℕ) : ℝ) ≤ (A : ℝ) / ((N - h - k + 1 : ℕ) : ℝ) := by
  intro hall
  have := hall 1 3 0 1 1 (by norm_num)
  norm_num at this

/-- **Control for `silent_conflict_le`: `a + b ≤ N - h - C` is needed.** `N = h = C = 0`, `Q = a = b = 1`: `2 > 0`. -/
theorem conflict_needs_hab :
    ¬ ∀ (N Q h C a b : ℤ), Q ≤ C + a → Q ≤ C + b → 2 * Q - N + h ≤ C := by
  intro h
  have := h 0 1 0 0 1 1 (by norm_num) (by norm_num)
  omega

/-- **Control for `silent_conflict_le`: `Q ≤ C + a` is needed.** `N = Q = b = 10`, `h = C = a = 0`: `10 > 0`. -/
theorem conflict_needs_ha :
    ¬ ∀ (N Q h C a b : ℤ), a + b ≤ N - h - C → Q ≤ C + b → 2 * Q - N + h ≤ C := by
  intro h
  have := h 10 10 0 0 0 10 (by norm_num) (by norm_num)
  omega

/-- **Control for `silent_conflict_le`: `Q ≤ C + b` is needed.** `N = Q = a = 10`, `h = C = b = 0`: `10 > 0`. -/
theorem conflict_needs_hb :
    ¬ ∀ (N Q h C a b : ℤ), a + b ≤ N - h - C → Q ≤ C + a → 2 * Q - N + h ≤ C := by
  intro h
  have := h 10 10 0 0 10 0 (by norm_num) (by norm_num)
  omega

/-- **Control for `subset_sum_le_total`: nonnegative exposures are needed.** One party with exposure `-1`, and the
empty set: `0 > -1`. -/
theorem subset_sum_needs_he :
    ¬ ∀ (e : Fin 1 → ℝ) (s : Finset (Fin 1)), ∑ p ∈ s, e p ≤ ∑ p, e p := by
  intro h
  have := h (fun _ => -1) ∅
  norm_num at this

/-- **Control for `lineage_shares_le`: `0 ≤ δ` is needed.** `δ = -1`, `L = I = 1`: the one share is `-1/4 > -1`. -/
theorem lineage_shares_needs_hδ :
    ¬ ∀ (δ : ℝ) (L I : ℕ), ∑ l ∈ range L, ∑ i ∈ range I,
      δ / (((l : ℝ) + 1) * ((l : ℝ) + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2))) ≤ δ := by
  intro h
  have := h (-1) 1 1
  norm_num at this

end Veil.LeversControls

end

/-! ## Propositions 7.10 and 8.4: holds, mixtures of states, the top moment, the cost of spreading, chosen seats, waits by priority -/

section

open Finset BigOperators

namespace Veil.LeversControls

open Veil.Levers

/-- **Control for `hold_state_le`: `0 ≤ q'` is needed.** `q' = -10`, `q̄ = 0`, `θ = 0`, `k = 2`, `k_P = P = 1`: the
left side is `100`, the right `0`. -/
theorem hold_state_needs_q0 :
    ¬ ∀ (q' qb θ : ℝ) (k kP P : ℕ), q' ≤ qb → qb ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
        ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h (-10) 0 0 2 1 1 (by norm_num) (by norm_num) le_rfl (by norm_num)
  norm_num at h1

/-- **Control for `hold_state_le`: `q' ≤ q̄` is needed.** `q' = 1`, `q̄ = 0`, `θ = 0`, `k = 1`, `k_P = 1`, `P = 0`:
`1 > 0`. -/
theorem hold_state_needs_le :
    ¬ ∀ (q' qb θ : ℝ) (k kP P : ℕ), 0 ≤ q' → qb ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
        ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 1 0 0 1 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  norm_num at h1

/-- **Control for `hold_state_le`: `q̄ ≤ 1` is needed.** `q' = 0`, `q̄ = 3`, `θ = 1`, `k = 1`, `k_P = 2`, `P = 1`:
the left side is `0`, the right `-3`. -/
theorem hold_state_needs_qb1 :
    ¬ ∀ (q' qb θ : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qb → 0 ≤ θ → θ ≤ 1 →
      (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
        ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 3 1 1 2 1 le_rfl (by norm_num) (by norm_num) le_rfl
  norm_num at h1

/-- **Control for `hold_state_le`: `0 ≤ θ` is needed.** `q' = 0`, `q̄ = 1`, `θ = -1`, `k = 2`, `k_P = P = 1`:
`2 > 1`. -/
theorem hold_state_needs_θ0 :
    ¬ ∀ (q' qb θ : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qb → qb ≤ 1 → θ ≤ 1 →
      (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
        ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 1 (-1) 2 1 1 le_rfl (by norm_num) le_rfl (by norm_num)
  norm_num at h1

/-- **Control for `hold_state_le`: `θ ≤ 1` is needed.** `q' = 0`, `q̄ = 1`, `θ = 2`, `k = 1`, `k_P = 1`, `P = 0`:
`2 > 1`. -/
theorem hold_state_needs_θ1 :
    ¬ ∀ (q' qb θ : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qb → qb ≤ 1 → 0 ≤ θ →
      (q' + (1 - q') * θ) ^ k * (1 - ((1 - q') * θ) ^ kP) ^ P
        ≤ (qb + (1 - qb) * θ) ^ k * (1 - ((1 - qb) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 1 2 1 1 0 le_rfl (by norm_num) le_rfl (by norm_num)
  norm_num at h1

/-- **Control for `hold_mixture_le`: `0 ≤ s'` is needed.** `s' = -1`, `s = 0`, `r = 1`, `G = 0`: `2 > 1`. -/
theorem hold_mixture_needs_s0 :
    ¬ ∀ (s' s r G : ℝ), s' ≤ s → s' ≤ 1 → s' * G + (1 - s') * r ≤ r + s * max (G - r) 0 := by
  intro h
  have h1 := h (-1) 0 1 0 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `hold_mixture_le`: `s' ≤ s` is needed.** `s' = 1`, `s = 0`, `r = 0`, `G = 1`: `1 > 0`. -/
theorem hold_mixture_needs_le :
    ¬ ∀ (s' s r G : ℝ), 0 ≤ s' → s' ≤ 1 → s' * G + (1 - s') * r ≤ r + s * max (G - r) 0 := by
  intro h
  have h1 := h 1 0 0 1 (by norm_num) le_rfl
  norm_num at h1

/-- **Control for `hold_top_moment`: equal chances are needed.** One outcome, two plants, and only plant `0` passes:
"plant `0` passes and no other passes" has weight `1`, and so has "exactly one passes", not `2`. -/
theorem hold_top_moment_needs_same :
    ¬ ∀ (w : Unit → ℝ) (pass : Fin 2 → Unit → Bool),
      ∑ o ∈ univ.filter (fun o => pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false), w o =
        (∑ o ∈ univ.filter (fun o => (univ.filter (fun i => pass i o = true)).card = 1), w o) / 2 := by
  intro h
  have h1 := h (fun _ => 1) (fun i _ => decide (i = 0))
  have e1 : Finset.univ.filter (fun _ : Unit => decide ((0 : Fin 2) = 0) = true ∧
      ∀ j : Fin 2, j ≠ 0 → decide (j = 0) = false) = Finset.univ := by decide
  have e2 : Finset.univ.filter (fun _ : Unit =>
      (Finset.univ.filter (fun i : Fin 2 => decide (i = 0) = true)).card = 1) = Finset.univ := by decide
  rw [e1, e2] at h1
  norm_num at h1

/-- **Control for `spread_cost_ge`: positive spendings are needed.** `F = 2`, `x = (-1, -1)`, `T = 1`: the product is
`1 ≥ T`, and the sum `-2` is below `2 · 1^(1/2) = 2`. -/
theorem spread_needs_pos :
    ¬ ∀ (F : ℕ) (x : Fin F → ℝ) (T : ℝ), 0 < F → 0 < T → T ≤ ∏ i, x i →
      (F : ℝ) * T ^ ((1 : ℝ) / F) ≤ ∑ i, x i := by
  intro h
  have h1 := h 2 (fun _ => -1) 1 (by norm_num) (by norm_num) (by simp)
  norm_num [Real.one_rpow] at h1

/-- (helper) Lean's real power of a negative base: `(-8) ^ (1/3) = exp (log 8 / 3) · cos (π/3) = 2 · 1/2 = 1`. -/
theorem neg_eight_rpow : (-8 : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
  rw [Real.rpow_def_of_neg (by norm_num), Real.log_neg_eq_log, ← Real.rpow_def_of_pos (by norm_num)]
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    have h := Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    rw [show ((2 : ℝ) ^ 3) = 8 by norm_num, Nat.cast_ofNat] at h
    rw [one_div]
    exact h
  rw [h8, show (1 : ℝ) / 3 * Real.pi = Real.pi / 3 by ring, Real.cos_pi_div_three]
  norm_num

/-- **Control for `spread_cost_ge`: `0 < T` is needed** (through Lean's real power of a negative base,
`x ^ y = exp (log x * y) * cos (y * π)`). `F = 3`, `T = -8`, every `x i = 1/10`: `(-8)^(1/3) = 2 cos(π/3) = 1`, so
the left side is `3` and the sum `3/10`. -/
theorem spread_needs_T :
    ¬ ∀ (F : ℕ) (x : Fin F → ℝ) (T : ℝ), 0 < F → (∀ i, 0 < x i) → T ≤ ∏ i, x i →
      (F : ℝ) * T ^ ((1 : ℝ) / F) ≤ ∑ i, x i := by
  intro h
  have h1 := h 3 (fun _ => 1 / 10) (-8) (by norm_num) (fun _ => by norm_num) (by norm_num [Finset.prod_const])
  simp only [Nat.cast_ofNat] at h1
  rw [neg_eight_rpow] at h1
  norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1

/-- **Control for `spread_cost_ge`: the product target is needed.** `F = 1`, `x = (1/2)`, `T = 1`: `1 > 1/2`. -/
theorem spread_needs_prod :
    ¬ ∀ (F : ℕ) (x : Fin F → ℝ) (T : ℝ), 0 < F → (∀ i, 0 < x i) → 0 < T →
      (F : ℝ) * T ^ ((1 : ℝ) / F) ≤ ∑ i, x i := by
  intro h
  have h1 := h 1 (fun _ => 1 / 2) 1 (by norm_num) (fun _ => by norm_num) (by norm_num)
  norm_num [Real.one_rpow] at h1

/-- **Control for `spread_cost_eq`: `0 < F` is needed.** `F = 0`, `T = 2`: the empty product is `1`, not `2`. -/
theorem spread_eq_needs_F :
    ¬ ∀ (F : ℕ) (T : ℝ), 0 < T →
      ∑ _i : Fin F, T ^ ((1 : ℝ) / F) = (F : ℝ) * T ^ ((1 : ℝ) / F) ∧ ∏ _i : Fin F, T ^ ((1 : ℝ) / F) = T := by
  intro h
  have h1 := (h 0 2 (by norm_num)).2
  simp at h1

/-- (helper) Lean's real power of a negative base: `(-1) ^ (1/2) = exp 0 · cos (π/2) = 0`. -/
theorem neg_one_rpow_half : (-1 : ℝ) ^ ((1 : ℝ) / 2) = 0 := by
  rw [Real.rpow_def_of_neg (by norm_num), show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two,
    mul_zero]

/-- **Control for `spread_cost_eq`: `0 < T` is needed** (Lean's real power of a negative base). `F = 2`, `T = -1`:
`(-1)^(1/2) = cos(π/2) = 0`, so the product is `0`, not `-1`. -/
theorem spread_eq_needs_T :
    ¬ ∀ (F : ℕ) (T : ℝ), 0 < F →
      ∑ _i : Fin F, T ^ ((1 : ℝ) / F) = (F : ℝ) * T ^ ((1 : ℝ) / F) ∧ ∏ _i : Fin F, T ^ ((1 : ℝ) / F) = T := by
  intro h
  have h1 := (h 2 (-1) (by norm_num)).2
  simp only [Nat.cast_ofNat] at h1
  rw [neg_one_rpow_half] at h1
  norm_num at h1

/-- **Control for `chosen_seat_ge`: `s ≤ 1` is needed.** `s = 2`, `ρ = 1/2`, `k = 0`: `3/2 > 1`. -/
theorem chosen_needs_s1 :
    ¬ ∀ (s ρ : ℝ) (k : ℕ), 0 ≤ s → 0 ≤ ρ → ρ ≤ 1 → s + (1 - s) * ρ ^ (k + 1) ≤ s + (1 - s) * ρ ^ k := by
  intro h
  have h1 := h 2 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `chosen_seat_ge`: `0 ≤ ρ` is needed.** `s = 0`, `ρ = -1`, `k = 1`: `1 > -1`. -/
theorem chosen_needs_ρ0 :
    ¬ ∀ (s ρ : ℝ) (k : ℕ), 0 ≤ s → s ≤ 1 → ρ ≤ 1 → s + (1 - s) * ρ ^ (k + 1) ≤ s + (1 - s) * ρ ^ k := by
  intro h
  have h1 := h 0 (-1) 1 le_rfl (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `chosen_seat_ge`: `ρ ≤ 1` is needed.** `s = 0`, `ρ = 2`, `k = 0`: `2 > 1`. -/
theorem chosen_needs_ρ1 :
    ¬ ∀ (s ρ : ℝ) (k : ℕ), 0 ≤ s → s ≤ 1 → 0 ≤ ρ → s + (1 - s) * ρ ^ (k + 1) ≤ s + (1 - s) * ρ ^ k := by
  intro h
  have h1 := h 0 2 0 le_rfl (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `priority_wait_le`: `0 ≤ Y^u_0` is needed.** `T = 0`, `Y = -1`, `Ω = 2`, `Ω_r = 1`:
`-1/2 > -1`. -/
theorem priority_needs_Y :
    ¬ ∀ (T Y0u Ω Ωr : ℝ), 0 < Ωr → Ωr ≤ Ω → T + Y0u / Ω ≤ T + Y0u / Ωr := by
  intro h
  have h1 := h 0 (-1) 2 1 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `priority_wait_le`: `0 < Ω_r` is needed.** `T = 0`, `Y = 1`, `Ω = 1`, `Ω_r = -1`: `1 > -1`. -/
theorem priority_needs_r :
    ¬ ∀ (T Y0u Ω Ωr : ℝ), 0 ≤ Y0u → Ωr ≤ Ω → T + Y0u / Ω ≤ T + Y0u / Ωr := by
  intro h
  have h1 := h 0 1 1 (-1) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `priority_wait_le`: `Ω_r ≤ Ω` is needed.** `T = 0`, `Y = 1`, `Ω = 1`, `Ω_r = 2`: `1 > 1/2`. -/
theorem priority_needs_le :
    ¬ ∀ (T Y0u Ω Ωr : ℝ), 0 ≤ Y0u → 0 < Ωr → T + Y0u / Ω ≤ T + Y0u / Ωr := by
  intro h
  have h1 := h 0 1 1 2 (by norm_num) (by norm_num)
  norm_num at h1

end Veil.LeversControls

end

/-! ## Propositions 13.1, 5.4, 13.3 and 8.7: a duty on the clock, recoverable states, grants made at once, the amplification bound -/

section

open scoped BigOperators NNReal

namespace Veil.LeversControls

open Veil.Levers
open Veil.Viability (LedgerGame Sustains Viable)

/-- **Control for `request_only_fails`: the premise that the trigger waits for a request is needed.** The trigger that
calls at round `0` whatever arrives discharges the duty with `R = D = T = 0`. -/
theorem request_only_needs_hreq : ¬ ∀ (tr : Trigger) (R D T : ℕ), ¬ Discharges tr R D T := by
  intro h
  obtain ⟨tr, htr⟩ := (clock_trigger_iff 0 0 0).2 le_rfl
  exact h tr 0 0 0 htr

/-- **Control for `run_stays`: a start in `S` is needed.** One state, one action, `S` empty: the run of no rounds
visits its start, which is not in `S`. -/
theorem run_stays_needs_start :
    ¬ ∀ (G : LedgerGame Unit Unit) (S : Unit → ℝ≥0 → Prop) (pol : Unit → ℝ≥0 → Unit) (w : Unit) (ℓ : ℝ≥0)
      (ws : List (Unit × ℝ≥0)),
      (∀ w ℓ, S w ℓ → pol w ℓ ∈ G.acts w ∧ G.hazard w (pol w ℓ) ≤ ℓ ∧
        ∀ w' ∈ G.next w (pol w ℓ), S w' (ℓ - G.hazard w (pol w ℓ))) →
      RunOf G pol w ℓ ws → ∀ p ∈ (w, ℓ) :: ws, S p.1 p.2 ∧ G.hazard p.1 (pol p.1 p.2) ≤ p.2 := by
  intro h
  have h1 := h ⟨fun _ => ∅, fun _ _ => ∅, fun _ _ => 0⟩ (fun _ _ => False) (fun _ _ => ()) () 0 []
    (fun _ _ hS => hS.elim) (RunOf.nil () 0) ((), 0) (List.mem_singleton_self _)
  exact h1.1

/-- **Control for `run_stays`: the policy's next states must lie in `S`.** Two states, one action that leads to state
`1`, every hazard `0`, `S` = state `0`: the run of one round from `(0, 0)` visits `1`. -/
theorem run_stays_needs_next :
    ¬ ∀ (G : LedgerGame (Fin 2) Unit) (S : Fin 2 → ℝ≥0 → Prop) (pol : Fin 2 → ℝ≥0 → Unit) (w : Fin 2)
      (ℓ : ℝ≥0) (ws : List (Fin 2 × ℝ≥0)),
      (∀ w ℓ, S w ℓ → pol w ℓ ∈ G.acts w ∧ G.hazard w (pol w ℓ) ≤ ℓ) →
      RunOf G pol w ℓ ws → S w ℓ → ∀ p ∈ (w, ℓ) :: ws, S p.1 p.2 ∧ G.hazard p.1 (pol p.1 p.2) ≤ p.2 := by
  intro h
  have h1 := h ⟨fun _ => {()}, fun _ _ => {1}, fun _ _ => 0⟩ (fun v _ => v = 0) (fun _ _ => ()) 0 0 _
    (fun _ _ _ => ⟨Finset.mem_singleton_self _, zero_le⟩)
    (RunOf.cons (Finset.mem_singleton_self 1) (RunOf.nil _ _)) rfl
    _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact absurd (show (1 : Fin 2) = 0 from h1.1) (by decide)

/-- **Control for `run_stays`: the policy's hazard must be within what remains.** One state, one action of hazard `1`
with no admitted next state, `S` everything, allowance `0`: at the start the hazard `1` exceeds what remains. -/
theorem run_stays_needs_spend :
    ¬ ∀ (G : LedgerGame Unit Unit) (S : Unit → ℝ≥0 → Prop) (pol : Unit → ℝ≥0 → Unit) (w : Unit) (ℓ : ℝ≥0)
      (ws : List (Unit × ℝ≥0)),
      (∀ w ℓ, S w ℓ → pol w ℓ ∈ G.acts w ∧ ∀ w' ∈ G.next w (pol w ℓ), S w' (ℓ - G.hazard w (pol w ℓ))) →
      RunOf G pol w ℓ ws → S w ℓ → ∀ p ∈ (w, ℓ) :: ws, S p.1 p.2 ∧ G.hazard p.1 (pol p.1 p.2) ≤ p.2 := by
  intro h
  have h1 := h ⟨fun _ => {()}, fun _ _ => ∅, fun _ _ => 1⟩ (fun _ _ => True) (fun _ _ => ()) () 0 []
    (fun _ _ _ => by simp) (RunOf.nil () 0) trivial ((), 0) (List.mem_singleton_self _)
  have h2 : (1 : ℝ≥0) ≤ 0 := h1.2
  norm_num at h2

/-- **Control for `viable_restrict_iff`: the start must meet `C`.** Two states, one action that leads to state `1`
from both, hazard `0`, `C` = state `1`: state `0` is viable in the restricted game, and no set inside `C` holds it. -/
theorem viable_restrict_needs_hw :
    ¬ ∀ (G : LedgerGame (Fin 2) Unit) (C : Fin 2 → Prop) (mid : Fin 2 → Unit → Fin 2 → Finset (Fin 2)) (w : Fin 2)
      (ℓ : ℝ≥0),
      (Viable (restrict G C mid) w ℓ ↔
        ∃ S : Fin 2 → ℝ≥0 → Prop, Sustains (restrict G C mid) S ∧ (∀ v m, S v m → C v) ∧ S w ℓ) := by
  intro h
  have hsus : Sustains (restrict (⟨fun _ => {()}, fun _ _ => {1}, fun _ _ => 0⟩ : LedgerGame (Fin 2) Unit)
      (fun v => v = 1) (fun _ _ _ => ∅)) (fun _ _ => True) := by
    intro v m _
    refine ⟨(), ?_, ?_, ?_, fun _ _ => trivial⟩
    · simp [restrict]
    · simp [restrict]
    · simp [restrict]
  obtain ⟨S, -, hC, hS0⟩ :=
    (h ⟨fun _ => {()}, fun _ _ => {1}, fun _ _ => 0⟩ (fun v => v = 1) (fun _ _ _ => ∅) 0 0).1
      ⟨fun _ _ => True, hsus, trivial⟩
  exact absurd (show (0 : Fin 2) = 1 from hC 0 0 hS0) (by decide)

/-- **Control for `divided_merges_safe`: the shares must fit in the free amount.** One grantor with share `1` and free
amount `0`: the separate result that consumed `1` is reachable. -/
theorem divided_needs_hb :
    ¬ ∀ (b : Fin 1 → ℝ≥0) (B : ℝ≥0) (s : Fin 1 → ℝ≥0), Generated (leafDivided b) (· ⊔ ·) s → ∑ i, s i ≤ B := by
  intro h
  have h1 := h (fun _ => 1) 0 (fun _ => 1)
    (Generated.leaf ⟨0, fun j hj => absurd (Subsingleton.elim j 0) hj, le_rfl⟩)
  simp at h1

/-- **Control for `copied_merge_unsafe`: a positive free amount is needed.** With `B = 0` every separate result has
consumed nothing, so no merge consumes more than `B`. -/
theorem copied_needs_hB :
    ¬ ∀ (B : ℝ≥0) (i j : Fin 2), i ≠ j →
      ∃ s t : Fin 2 → ℝ≥0, leafCopied B s ∧ leafCopied B t ∧ ∑ k, (s ⊔ t) k = 2 * B ∧ ¬ (∑ k, (s ⊔ t) k ≤ B) := by
  intro h
  obtain ⟨s, t, -, -, h2, h3⟩ := h 0 0 1 (by decide)
  rw [h2, mul_zero] at h3
  exact h3 le_rfl

/-- **Control for `amplification`: nonnegative weights are needed.** Two traces, `P = (2, -1)`, `P0 = (1, 0)`, `K = 2`,
`H` = trace `0`: `P(H) = 2`, above `min 1 2 = 1`. -/
theorem amplification_needs_hP :
    ¬ ∀ (P P0 : Fin 2 → ℝ), ∑ t, P t = 1 → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, (∀ t, P t ≤ K * P0 t) →
      ∀ H : Fin 2 → Prop, prob P H ≤ min 1 (K * prob P0 H) := by
  intro h
  have h1 := h ![2, -1] ![1, 0] (by simp [Fin.sum_univ_two]; norm_num) (by intro t; fin_cases t <;> simp)
    2 (by intro t; fin_cases t <;> simp) (fun t => t = 0)
  norm_num [prob, Finset.sum_filter, Fin.sum_univ_two, le_min_iff] at h1

/-- **Control for `amplification`: a law, of total `1`, is needed.** One trace, `P = 2`, `P0 = 1`, `K = 2`, `H` every
trace: `2 > min 1 2`. -/
theorem amplification_needs_hP1 :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, (∀ t, P t ≤ K * P0 t) →
      ∀ H : Unit → Prop, prob P H ≤ min 1 (K * prob P0 H) := by
  intro h
  have h1 := h (fun _ => 2) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num) 2 (fun _ => by norm_num)
    (fun _ => True)
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `amplification`: the ratio on every trace is needed.** One trace, `P = 1`, `P0 = 0`, `K = 1`:
`1 > min 1 0`. -/
theorem amplification_needs_hK :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → ∑ t, P t = 1 → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ,
      ∀ H : Unit → Prop, prob P H ≤ min 1 (K * prob P0 H) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => by norm_num) (by simp) (fun _ => le_rfl) 1 (fun _ => True)
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `record_carry`: `0 ≤ K` is needed.** One trace, `P = P0 = 0`, `K = -1`, `up = 1`, `u0 = 0`:
`0 > min 0 (-1)`. -/
theorem record_needs_hK0 :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, (∀ t, P t ≤ K * P0 t) →
      ∀ (H : Unit → Prop) (up u0 : ℝ), prob P0 H ≤ up → prob P H ≤ u0 → prob P H ≤ min u0 (K * up) := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (-1) (fun _ => by norm_num)
    (fun _ => True) 1 0 (by simp [prob]) (by simp [prob])
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `record_carry`: the ratio on every trace is needed.** One trace, `P = 1`, `P0 = 0`, `K = 0`,
`up = 0`, `u0 = 1`: `1 > min 1 0`. -/
theorem record_needs_hK :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, 0 ≤ K →
      ∀ (H : Unit → Prop) (up u0 : ℝ), prob P0 H ≤ up → prob P H ≤ u0 → prob P H ≤ min u0 (K * up) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => le_rfl) 0 le_rfl (fun _ => True) 0 1
    (by simp [prob]) (by simp [prob])
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `record_carry`: the record is needed.** One trace, `P = P0 = 1`, `K = 1`, `up = 0`, `u0 = 1`:
`1 > min 1 0`. -/
theorem record_needs_hrec :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, 0 ≤ K → (∀ t, P t ≤ K * P0 t) →
      ∀ (H : Unit → Prop) (up u0 : ℝ), prob P H ≤ u0 → prob P H ≤ min u0 (K * up) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one) 1 zero_le_one
    (fun _ => by norm_num) (fun _ => True) 0 1 (by simp [prob])
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `record_carry`: the no-record bound is needed.** One trace, `P = P0 = 1`, `K = 1`, `up = 1`,
`u0 = 0`: `1 > min 0 1`. -/
theorem record_needs_hnone :
    ¬ ∀ (P P0 : Unit → ℝ), (∀ t, 0 ≤ P t) → (∀ t, 0 ≤ P0 t) → ∀ K : ℝ, 0 ≤ K → (∀ t, P t ≤ K * P0 t) →
      ∀ (H : Unit → Prop) (up u0 : ℝ), prob P0 H ≤ up → prob P H ≤ min u0 (K * up) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one) 1 zero_le_one
    (fun _ => by norm_num) (fun _ => True) 1 0 (by simp [prob])
  norm_num [prob, Finset.sum_filter, le_min_iff] at h1

/-- **Control for `path_cap`: nonnegative step weights are needed.** Every step weight `-1`, every base weight `0`,
`k = 0`: a path of two steps has mass `1`, above `0 ^ 2 * 0`. -/
theorem path_cap_needs_hs :
    ¬ ∀ (step step0 : List Unit → Unit → ℝ) (k : ℝ), 0 ≤ k → (∀ h a, 0 ≤ step0 h a) →
      (∀ h a, step h a ≤ k * step0 h a) → ∀ h p : List Unit,
      pathMass step h p ≤ k ^ p.length * pathMass step0 h p := by
  intro h
  have h1 := h (fun _ _ => -1) (fun _ _ => 0) 0 le_rfl (fun _ _ => le_rfl) (fun _ _ => by norm_num) [] [(), ()]
  norm_num [pathMass] at h1

/-- **Control for `path_cap`: the cap on every step is needed.** Every step weight `1`, every base weight `0`, `k = 0`:
a path of one step has mass `1`, above `0`. -/
theorem path_cap_needs_hcap :
    ¬ ∀ (step step0 : List Unit → Unit → ℝ) (k : ℝ), 0 ≤ k → (∀ h a, 0 ≤ step h a) → (∀ h a, 0 ≤ step0 h a) →
      ∀ h p : List Unit, pathMass step h p ≤ k ^ p.length * pathMass step0 h p := by
  intro h
  have h1 := h (fun _ _ => 1) (fun _ _ => 0) 0 le_rfl (fun _ _ => zero_le_one) (fun _ _ => le_rfl) [] [()]
  norm_num [pathMass] at h1

/-- **Control for `routed_bound`: `0 ≤ r` is needed.** `r = -1`, `up = u0 = 0`, `hold = 0`, `hnew = -1`: `1 > 0`. -/
theorem routed_needs_hr0 :
    ¬ ∀ (r up u0 hold hnew : ℝ), r ≤ 1 → hold ≤ up → hnew ≤ u0 →
      (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  intro h
  have h1 := h (-1) 0 0 0 (-1) (by norm_num) le_rfl (by norm_num)
  norm_num at h1

/-- **Control for `routed_bound`: `r ≤ 1` is needed.** `r = 2`, `up = u0 = 0`, `hold = -1`, `hnew = 0`: `1 > 0`. -/
theorem routed_needs_hr1 :
    ¬ ∀ (r up u0 hold hnew : ℝ), 0 ≤ r → hold ≤ up → hnew ≤ u0 →
      (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  intro h
  have h1 := h 2 0 0 (-1) 0 (by norm_num) (by norm_num) le_rfl
  norm_num at h1

/-- **Control for `routed_bound`: the record must bound the certified part.** `r = 0`, `up = u0 = 0`, `hold = 1`,
`hnew = 0`: `1 > 0`. -/
theorem routed_needs_hold :
    ¬ ∀ (r up u0 hold hnew : ℝ), 0 ≤ r → r ≤ 1 → hnew ≤ u0 →
      (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  intro h
  have h1 := h 0 0 0 1 0 le_rfl (by norm_num) le_rfl
  norm_num at h1

/-- **Control for `routed_bound`: the no-record bound must bound the changed part.** `r = 1`, `up = u0 = 0`,
`hold = 0`, `hnew = 1`: `1 > 0`. -/
theorem routed_needs_hnew :
    ¬ ∀ (r up u0 hold hnew : ℝ), 0 ≤ r → r ≤ 1 → hold ≤ up →
      (1 - r) * hold + r * hnew ≤ (1 - r) * up + r * u0 := by
  intro h
  have h1 := h 1 0 0 0 1 (by norm_num) le_rfl le_rfl
  norm_num at h1

end Veil.LeversControls

end

/-! ## Propositions 6.5, 7.4, 7.10 and 8.7 (part 2, in the round): the claims the statements above leave unstated -/

section

open scoped BigOperators

namespace Veil.LeversControls

open Veil Veil.Levers

/-! ## Proposition 6.5 -/

/-- **Control for `class_total_ge_top`: exposures must be nonnegative.** One party with exposure `−1`, `c = 1`,
`m' = 0`: `Top_0(e) = 0` exceeds the total `−1`. -/
theorem class_top_needs_nonneg :
    ¬ ∀ (e : Fin 1 → ℝ) (c : ℝ) (m' : ℕ), 0 ≤ c → m' ≤ Fintype.card (Fin 1) →
      c * Veil.topSum m' e ≤ c * ∑ p, e p := by
  intro h
  have h1 := h (fun _ => -1) 1 0 zero_le_one (Nat.zero_le _)
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (-1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 (-1) (Nat.zero_le _)]
    simp
  rw [h2] at h1
  norm_num at h1

/-- **Control for `class_total_ge_top`: `c` must be nonnegative.** Two parties at `1`, `c = −1`, `m' = 1`:
`−Top_1(e) = −1` exceeds `−Σ e = −2`. -/
theorem class_top_needs_c_nonneg :
    ¬ ∀ (e : Fin 2 → ℝ) (c : ℝ) (m' : ℕ), (∀ p, 0 ≤ e p) → m' ≤ Fintype.card (Fin 2) →
      c * Veil.topSum m' e ≤ c * ∑ p, e p := by
  intro h
  have h1 := h (fun _ => 1) (-1) 1 (fun _ => zero_le_one) (by simp)
  have h2 : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  rw [h2] at h1
  norm_num at h1

/-- **Control for `class_total_ge_lineage_term`: `m_L ≤ n_L` is needed.** Two parties at `1`, `c = 1`, `m = 1`,
`m_L = 2`, `n_L = 1`: the term is `(1 − 2)·1 + 2·2 = 3`, above the total `2`. -/
theorem lineage_term_needs_mL_le :
    ¬ ∀ (e : Fin 2 → ℝ) (m mL nL : ℕ), (∀ p, 0 ≤ e p) →
      1 * (1 - (mL : ℝ) / nL) * Veil.topSum m e + 1 * ((mL : ℝ) / nL) * ∑ p, e p ≤ 1 * ∑ p, e p := by
  intro h
  have h1 := h (fun _ => 1) 1 2 1 (fun _ => zero_le_one)
  have h2 : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  rw [h2] at h1
  norm_num at h1

/-- **Control for `class_total_any_coalition`: the routed work must be nonnegative.** One party, two lineages,
`r = (1, −1)`, no party in the coalition and lineage `0` held, `c = 1`: the coalition controls `1`, above the total
`0`. -/
theorem coalition_needs_nonneg_routing :
    ¬ ∀ (r : Fin 1 → Fin 2 → ℝ) (A : Finset (Fin 1)) (B : Finset (Fin 2)),
      1 * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ B then r p ℓ else 0) ≤ 1 * ∑ p, ∑ ℓ, r p ℓ := by
  intro h
  have h1 := h (fun _ ℓ => if ℓ = 0 then 1 else -1) ∅ {0}
  norm_num [Fin.sum_univ_two] at h1

/-- **Control for `class_common_cap_iff`: `c n + U > 0` is needed.** One party, `c = 0`, `u = 0`, `a = 1`, `θ = 1`: the
hazard `0` is within the allotment, but `θ = 1` exceeds `a/(c n + U) = 1/0 = 0` (Lean's `x/0 = 0`). -/
theorem common_cap_needs_pos :
    ¬ ∀ (c a θ : ℝ) (u : Fin 1 → ℝ),
      (Veil.hazard (Fintype.card (Fin 1)) c u (fun _ => θ) ≤ a ↔
        θ ≤ a / (c * Fintype.card (Fin 1) + ∑ p, u p)) := by
  intro h
  have h1 := h 0 1 1 (fun _ => 0)
  have h2 : Veil.hazard (Fintype.card (Fin 1)) 0 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => (1 : ℝ)) = 0 := by
    simp [Veil.hazard]
  rw [h2] at h1
  norm_num at h1

/-! ## Proposition 7.4, last claim -/

/-- **Control for `unit_panel_clean_le`: `c ≥ 1` is needed.** `m = U = k = 1`, `c = 0`: the unit factor is `1/1 = 1`,
the seat factor `0/0 = 0` in Lean. -/
theorem unit_panel_needs_c_pos :
    ¬ ∀ (m U c k : ℕ), m ≤ U → k ≤ U →
      ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) ≤
        ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  intro h
  have h1 := h 1 1 0 1 le_rfl le_rfl
  norm_num at h1

/-- **Control for `unit_panel_clean_le`: `m ≤ U` is needed.** `m = 3`, `U = 2`, `c = 2`, `k = 2`: the unit product is
`(3/2)(2/1) = 3`, the seat product `(6/4)(5/3) = 5/2`. -/
theorem unit_panel_needs_m_le :
    ¬ ∀ (m U c k : ℕ), 1 ≤ c → k ≤ U →
      ∏ i ∈ Finset.range k, (((m : ℝ) - i) / ((U : ℝ) - i)) ≤
        ∏ i ∈ Finset.range k, (((m : ℝ) * c - i) / ((U : ℝ) * c - i)) := by
  intro h
  have h1 := h 3 2 2 2 (by norm_num) le_rfl
  norm_num [Finset.prod_range_succ] at h1

/-! ## Proposition 7.10 (a) and (b) -/

/-- **Control for `held_attempt_le`: the seat's chance on the attempt must be within `qbar` of its chance on a plant.**
One state of weight `1`, `θr = 1`, `θp = 0`, `qbar = 0`, `Nn = 1`, `k = 1`: the attempt takes effect with chance `1`,
and the bound is `0`. -/
theorem held_attempt_needs_pass_le :
    ¬ ∀ (θr θp Nn : Unit → ℝ) (qbar : ℝ) (k : ℕ), 0 ≤ qbar → (∀ ω, 0 ≤ θp ω) → (∀ ω, 0 ≤ θr ω) →
      (∀ ω, 0 ≤ Nn ω) →
      ∑ ω, (fun _ => (1 : ℝ)) ω * (θr ω ^ k * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) *
          ∑ ω, (fun _ => (1 : ℝ)) ω * (θp ω ^ j * Nn ω) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 1 le_rfl (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  norm_num [Finset.sum_range_succ] at h1

/-- **Control for `held_bound_le_unheld`: `Nn ≤ 1` is needed.** One state of weight `1`, `θp = 1`, `Nn = 2`, `j = 0`:
`π^(P)_0 = 2 > π_0 = 1`. -/
theorem held_bound_needs_N_le_one :
    ¬ ∀ (w θp Nn : Unit → ℝ), (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ θp ω) →
      ∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => zero_le_one) (fun _ => zero_le_one) 0
  norm_num at h1

/-- **Control for `held_escape_le`: the weights must sum to `1`.** One state of weight `2` with `q' = qbar = 1/2`,
`θ = 0 = θ0`, `θr = 1/2`, `Nn = 1`, `k = kP = 1`, `P = 0`, `G = 1`, `s = 0`: every other premise holds, the weighted
escape is `1`, and the bound is `ρ0 = 1/2`. -/
theorem held_escape_needs_law :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 2) (fun _ => 1 / 2) (fun _ => 0) (fun _ => 1 / 2) (fun _ => 1) (1 / 2) 0 0 1 1 1 0
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num)
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: the floor stays (a nearby stronger claim is false).** The bound `ρ0^k` alone,
without `s (G − ρ0^k)^+`, fails: one state of weight `1` that is blind (`θ = 1`), with `q' = qbar = 0`, `θ0 = 0`,
`θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0` (no plants), `G = 1`, `s = 1`: the escape chance is `1` and `ρ0 = 0`. -/
theorem held_escape_floor_stays :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤ (qbar + (1 - qbar) * θ0) ^ k := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 0 1 1 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num at h1

/-! ## Proposition 8.7, part 2, in the round -/

/-- **Control for `record_carry_round`: `K ≥ 0` is needed.** One party, outside the adversary (`A = ∅`, `m = 0`), one
trace, `H` every trace, `P = P0 = 0`, `K = −1`, `u = u0 = c = e = 1`: every other premise holds, the harm is `0`, and
the carried charge `min 1 (−1) = −1` makes the bound `−1`. -/
theorem record_carry_needs_K_nonneg :
    ¬ ∀ (K : ℝ) (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → ∀ t, P p t ≤ K * P0 p t) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P0 p) (fun _ => True) ≤ 1) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P p) (fun _ => True) ≤ 1) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (1 : ℝ)) p * 1 +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * 1 ≤
        Veil.hazard 0 1 (fun _ : Fin 1 => min 1 (K * 1)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (-1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => by norm_num)
    (fun _ _ => by simp [prob]) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 1 (Nat.zero_le _)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: `m ≤ n` is needed.** One party, held by the adversary (`A` = every party),
`m = 2`, `c = d = e = 1`, `u = 0`, `K = u0 = 1`: `Top_2(e) = 0` on one party, so the bound is `0`, while the deliberate
harm is `1`. -/
theorem record_carry_needs_m_le :
    ¬ ∀ (m : ℕ) (d : Fin 1 → ℝ), (Finset.univ : Finset (Fin 1)).card ≤ m →
      (∀ p ∈ (Finset.univ : Finset (Fin 1)), d p ≤ 1) →
      ∑ p ∈ (Finset.univ : Finset (Fin 1)), d p * 1 ≤
        Veil.hazard m 1 (fun _ : Fin 1 => min 1 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h 2 (fun _ => 1) (by simp) (fun _ _ => le_rfl)
  have h2 : Veil.topSum 2 (fun _ : Fin 1 => (1 : ℝ)) = 0 := Veil.topSum_of_lt _ (by simp)
  norm_num [Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the carried record does not cover the deliberate term (a nearby stronger claim
is false).** The carried charge alone, `Σ_p min(u0, K u_p) e_p` with the deliberate term `c Top_m(e)` dropped, does not
bound the round's harm: one party, held by the adversary, with record `u = 0`, `K = u0 = 1` and exposure `1`; its
deliberate harm `d = c = 1` exceeds its carried charge `min 1 0 = 0`. An adversarial party is not drawn from the old
law, so the ratio says nothing of it. -/
theorem record_carry_not_deliberate :
    ¬ ∀ (c : ℝ) (d : Fin 1 → ℝ), 0 ≤ c → (∀ p ∈ (Finset.univ : Finset (Fin 1)), d p ≤ c) →
      ∑ p ∈ (Finset.univ : Finset (Fin 1)), d p * 1 ≤ ∑ p : Fin 1, min (1 : ℝ) (1 * 0) * 1 := by
  intro h
  have h1 := h 1 (fun _ => 1) zero_le_one (fun _ _ => le_rfl)
  norm_num [min_def] at h1

end Veil.LeversControls

end

section

open scoped BigOperators

namespace Veil.LeversControls

open Veil Veil.Levers

/-! ## Proposition 6.5 -/

/-- **Control for `class_total_ge_lineage_term`: exposures must be nonnegative.** One party with exposure `−1`,
`c = 1`, `m = 0`, `m_L = 0`, `n_L = 1`: the term is `Top_0(e) = 0`, above the total `−1`. -/
theorem lineage_term_needs_nonneg :
    ¬ ∀ (e : Fin 1 → ℝ) (c : ℝ) (m mL nL : ℕ), 0 ≤ c → mL ≤ nL →
      c * (1 - (mL : ℝ) / nL) * Veil.topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  intro h
  have h1 := h (fun _ => -1) 1 0 0 1 zero_le_one (Nat.zero_le _)
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (-1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 (-1) (Nat.zero_le _)]
    simp
  rw [h2] at h1
  norm_num at h1

/-- **Control for `class_total_ge_lineage_term`: `c` must be nonnegative.** Two parties at `1`, `c = −1`, `m = 1`,
`m_L = 0`, `n_L = 1`: the term is `−Top_1(e) = −1`, above `−Σ e = −2`. -/
theorem lineage_term_needs_c_nonneg :
    ¬ ∀ (e : Fin 2 → ℝ) (c : ℝ) (m mL nL : ℕ), (∀ p, 0 ≤ e p) → mL ≤ nL →
      c * (1 - (mL : ℝ) / nL) * Veil.topSum m e + c * ((mL : ℝ) / nL) * ∑ p, e p ≤ c * ∑ p, e p := by
  intro h
  have h1 := h (fun _ => 1) (-1) 1 0 1 (fun _ => zero_le_one) (Nat.zero_le _)
  have h2 : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  rw [h2] at h1
  norm_num at h1

/-- **Control for `class_total_any_coalition`: `c` must be nonnegative.** One party routing `1` to each of two
lineages, no party in the coalition and lineage `0` held, `c = −1`: `−1` exceeds `−2`. -/
theorem coalition_needs_c_nonneg :
    ¬ ∀ (r : Fin 1 → Fin 2 → ℝ) (c : ℝ) (A : Finset (Fin 1)) (B : Finset (Fin 2)), (∀ p ℓ, 0 ≤ r p ℓ) →
      c * ∑ p, ∑ ℓ, (if p ∈ A ∨ ℓ ∈ B then r p ℓ else 0) ≤ c * ∑ p, ∑ ℓ, r p ℓ := by
  intro h
  have h1 := h (fun _ _ => 1) (-1) ∅ {0} (fun _ _ => zero_le_one)
  norm_num [Fin.sum_univ_two] at h1

/-! ## Proposition 7.4, last claim -/

/-- **Control for `unit_panel_clean_share_le`: `c ≥ 1` is needed.** One unit, honest, `c = 0`, `k = 1`: the one panel
of units is clean (share `1`), and there is no seat, so the seat share is `0/0 = 0` in Lean. -/
theorem unit_share_needs_c_pos :
    ¬ ∀ (c : ℕ) (H : Finset (Fin 1)) (k : ℕ), k ≤ Fintype.card (Fin 1) →
      ((((Finset.univ : Finset (Fin 1)).powersetCard k).filter (fun S => S ⊆ H)).card : ℝ) /
          ((Finset.univ : Finset (Fin 1)).powersetCard k).card ≤
        ((((Finset.univ : Finset (Fin 1 × Fin c)).powersetCard k).filter
            (fun S => S ⊆ H ×ˢ Finset.univ)).card : ℝ) /
          ((Finset.univ : Finset (Fin 1 × Fin c)).powersetCard k).card := by
  intro h
  have h1 := h 0 Finset.univ 1 (by simp)
  rw [more_filter_subset_powersetCard, more_filter_subset_powersetCard] at h1
  norm_num [Finset.card_powersetCard] at h1

/-! ## Proposition 7.10 (a) -/

/-- **Control for `held_attempt_le`: a seat's chance on the attempt must be nonnegative.** One state of weight `1`,
`θr = −1`, `θp = 0`, `qbar = 0`, `Nn = 1`, `k = 2`: the left side is `1`, the bound `0`. -/
theorem held_attempt_needs_r_nonneg :
    ¬ ∀ (w θr θp Nn : Unit → ℝ) (qbar : ℝ) (k : ℕ), (∀ ω, 0 ≤ w ω) → 0 ≤ qbar → (∀ ω, 0 ≤ θp ω) →
      (∀ ω, θr ω ≤ qbar + θp ω) → (∀ ω, 0 ≤ Nn ω) →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => -1) (fun _ => 0) (fun _ => 1) 0 2 (fun _ => zero_le_one) le_rfl
    (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => zero_le_one)
  norm_num [Finset.sum_range_succ] at h1

/-- **Control for `held_attempt_le`: `Nn ≥ 0` is needed.** One state of weight `1`, `θr = 0`, `θp = 1`, `qbar = 0`,
`Nn = −1`, `k = 1`: the left side is `0`, the bound `−1`. -/
theorem held_attempt_needs_N_nonneg :
    ¬ ∀ (w θr θp Nn : Unit → ℝ) (qbar : ℝ) (k : ℕ), (∀ ω, 0 ≤ w ω) → 0 ≤ qbar → (∀ ω, 0 ≤ θp ω) →
      (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ qbar + θp ω) →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => -1) 0 1 (fun _ => zero_le_one) le_rfl
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => by norm_num)
  norm_num [Finset.sum_range_succ] at h1

/-- **Control for `held_attempt_le`: the weights must be nonnegative.** One state of weight `−1`, `θr = 0`, `θp = 1`,
`qbar = 0`, `Nn = 1`, `k = 1`: the left side is `0`, the bound `−1`. -/
theorem held_attempt_needs_w_nonneg :
    ¬ ∀ (w θr θp Nn : Unit → ℝ) (qbar : ℝ) (k : ℕ), 0 ≤ qbar → (∀ ω, 0 ≤ θp ω) →
      (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ qbar + θp ω) → (∀ ω, 0 ≤ Nn ω) →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) := by
  intro h
  have h1 := h (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 1 le_rfl
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => zero_le_one)
  norm_num [Finset.sum_range_succ] at h1

/-- **Control for `held_bound_le_unheld`: the weights must be nonnegative.** One state of weight `−1`, `θp = 1`,
`Nn = 0`, `j = 0`: `π^(P)_0 = 0 > π_0 = −1`. -/
theorem held_bound_needs_w_nonneg :
    ¬ ∀ (w θp Nn : Unit → ℝ), (∀ ω, 0 ≤ θp ω) → (∀ ω, Nn ω ≤ 1) →
      ∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j := by
  intro h
  have h1 := h (fun _ => -1) (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => zero_le_one) 0
  norm_num at h1

/-- **Control for `held_bound_le_unheld`: `θp ≥ 0` is needed.** One state of weight `1`, `θp = −1`, `Nn = 0`, `j = 1`:
`π^(P)_1 = 0 > π_1 = −1`. -/
theorem held_bound_needs_p_nonneg :
    ¬ ∀ (w θp Nn : Unit → ℝ), (∀ ω, 0 ≤ w ω) → (∀ ω, Nn ω ≤ 1) →
      ∀ j : ℕ, ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤ ∑ ω, w ω * θp ω ^ j := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => -1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => zero_le_one) 1
  norm_num at h1

/-- **Control for `held_bound_le_unheld`: `qbar ≥ 0` is needed for the comparison of the two bounds.** One state of
weight `1`, `θp = 0`, `Nn = 0`, `qbar = −1`, `k = 1`: the held bound is `0`, the bound of Proposition 7.2 is `−1`. -/
theorem held_bound_needs_q_nonneg :
    ¬ ∀ (w θp Nn : Unit → ℝ) (qbar : ℝ) (k : ℕ), (∀ ω, 0 ≤ w ω) → (∀ ω, 0 ≤ θp ω) → (∀ ω, Nn ω ≤ 1) →
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * (θp ω ^ j * Nn ω) ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qbar ^ (k - j) * ∑ ω, w ω * θp ω ^ j := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 0) (-1) 1 (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => zero_le_one)
  norm_num [Finset.sum_range_succ] at h1

/-! ## Proposition 7.10 (b), one state -/

/-- **Control for `held_state_le_g`: `q' ≥ 0` is needed.** `q' = −3`, `qbar = 0`, `θ = 1`, `θr = 1`, `Nn = 9`,
`k = kP = 1`, `P = 2`: every other premise holds (`Nn ≤ (1 − 4)^2 = 9`), the left side is `9`, and `g_P(1) = 0`. -/
theorem held_state_needs_q_nonneg :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), q' ≤ qbar → qbar ≤ 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h (-3) 0 1 1 9 1 1 2 (by norm_num) zero_le_one zero_le_one le_rfl zero_le_one (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: `q' ≤ qbar` is needed.** `q' = 1`, `qbar = 0`, `θ = 0`, `θr = 1`, `Nn = 1`,
`k = kP = 1`, `P = 0`: the left side is `1`, and `g_P(0) = 0`. -/
theorem held_state_needs_q_le :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → qbar ≤ 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 1 0 0 1 1 1 1 0 zero_le_one zero_le_one le_rfl zero_le_one zero_le_one (by norm_num)
    zero_le_one (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: `qbar ≤ 1` is needed.** `q' = 0`, `qbar = 3`, `θ = 1`, `θr = 0`, `Nn = 0`,
`k = 0`, `kP = 2`, `P = 1`: the left side is `0`, and the right side is `1 − (−2)^2 = −3`. -/
theorem held_state_needs_qbar_le_one :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → 0 ≤ θ → θ ≤ 1 → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 3 1 0 0 0 2 1 le_rfl (by norm_num) zero_le_one le_rfl le_rfl (by norm_num) le_rfl
    (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: `θ ≥ 0` is needed.** `q' = 1/2`, `qbar = 3/4`, `θ = −1`, `θr = 0`, `Nn = 3/2`,
`k = 0`, `kP = P = 1`: the left side is `3/2`, the right side `5/4`. -/
theorem held_state_needs_theta_nonneg :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → qbar ≤ 1 → θ ≤ 1 → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h (1 / 2) (3 / 4) (-1) 0 (3 / 2) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: `θ ≤ 1` is needed.** `q' = 0`, `qbar = 1/2`, `θ = 2`, `θr = 2`, `Nn = 1`,
`k = kP = 1`, `P = 0`: the left side is `2`, the right side `3/2`. -/
theorem held_state_needs_theta_le_one :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → qbar ≤ 1 → 0 ≤ θ → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 (1 / 2) 2 2 1 1 1 0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_le_one (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: `θr ≥ 0` is needed.** `q' = qbar = 0`, `θ = 0`, `θr = −1`, `Nn = 1`, `k = 2`,
`kP = 1`, `P = 0`: the left side is `1`, the right side `0`. -/
theorem held_state_needs_r_nonneg :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → qbar ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 0 0 (-1) 1 2 1 0 le_rfl le_rfl zero_le_one le_rfl zero_le_one (by norm_num) zero_le_one
    (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: the bound on the seat's chance on the attempt is needed.** `q' = qbar = 0`,
`θ = 0`, `θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0`: the left side is `1`, the right side `0`. -/
theorem held_state_needs_pass_le :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → qbar ≤ 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ θr →
      0 ≤ Nn → Nn ≤ (1 - ((1 - q') * θ) ^ kP) ^ P →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 0 0 1 1 1 1 0 le_rfl le_rfl zero_le_one le_rfl zero_le_one zero_le_one zero_le_one
    (by norm_num)
  norm_num at h1

/-- **Control for `held_state_le_g`: the bound on the chance that no plant passes is needed.** `q' = qbar = 0`,
`θ = 1`, `θr = 1`, `Nn = 1`, `k = kP = P = 1`: the left side is `1`, and `g_P(1) = 0`. -/
theorem held_state_needs_N_le :
    ¬ ∀ (q' qbar θ θr Nn : ℝ) (k kP P : ℕ), 0 ≤ q' → q' ≤ qbar → qbar ≤ 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ θr →
      θr ≤ q' + (1 - q') * θ → 0 ≤ Nn →
      θr ^ k * Nn ≤ (qbar + (1 - qbar) * θ) ^ k * (1 - ((1 - qbar) * θ) ^ kP) ^ P := by
  intro h
  have h1 := h 0 0 1 1 1 1 1 1 le_rfl le_rfl zero_le_one zero_le_one le_rfl zero_le_one (by norm_num)
    zero_le_one
  norm_num at h1

/-! ## Proposition 7.10 (b), over the states -/

/-- **Control for `held_escape_le`: the weights must be nonnegative.** Two states of weights `2` and `−1`, both with
`q' = qbar = 1/2`, `θ = 0 = θ0`, `Nn = 1`, and `θr = 1/2` in the first and `0` in the second; `k = kP = 1`, `P = 0`,
`G = 1`, `s = 0`: every other premise holds, the weighted escape is `1`, and the bound is `ρ0 = 1/2`. -/
theorem held_escape_needs_w_nonneg :
    ¬ ∀ (w q' θ θr Nn : Fin 2 → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun i => if i = 0 then 2 else -1) (fun _ => 1 / 2) (fun _ => 0)
    (fun i => if i = 0 then 1 / 2 else 0) (fun _ => 1) (1 / 2) 0 0 1 1 1 0
    (by norm_num [Fin.sum_univ_two])
    (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num)
    (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num [Fin.sum_univ_two] at h1

/-- **Control for `held_escape_le`: the bound `s` on the chance of the states above `θ0` is needed.** One state of
weight `1` that is blind (`θ = 1`), with `q' = qbar = 0`, `θ0 = 0`, `θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0`, `G = 1`
and `s = 0`: every other premise holds, the escape chance is `1`, and the bound is `0`. -/
theorem held_escape_needs_s :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 0 0 1 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
  norm_num at h1

/-- **Control for `held_escape_le`: `G` must bound `g_P` on `[θ0, 1]`.** The same blind state (`θ = 1`,
`q' = qbar = 0`, `θ0 = 0`, `θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0`) with `s = 1` and `G = 0`, below `g_P(1) = 1`:
every other premise holds, the escape chance is `1`, and the bound is `0`. -/
theorem held_escape_needs_G :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 0 1 0 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (by norm_num)
  norm_num [max_def] at h1

/-- **Control for `held_escape_le`: `q' ≥ 0` is needed.** One state of weight `1` with `q' = −3`, `qbar = 0`, `θ = 1`,
`θr = 1`, `Nn = 9`, `k = kP = 1`, `P = 2`, `θ0 = 0`, `s = 1`, `G = 1` (a bound of `x (1 − x)^2` on `[0, 1]`): every
other premise holds, the escape is `9`, and the bound is `1`. -/
theorem held_escape_needs_q_nonneg :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => -3) (fun _ => 1) (fun _ => 1) (fun _ => 9) 0 0 1 1 1 1 2
    (fun _ => zero_le_one) (by norm_num) (fun _ => by norm_num) zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun x hx0 hx1 => by
      have h2 : (1 - (1 - 0) * x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h3 : (0 + (1 - 0) * x) * (1 - (1 - 0) * x) ^ 2 ≤ (0 + (1 - 0) * x) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      simp only [pow_one]
      linarith)
    (by norm_num)
  norm_num [max_def] at h1

/-- **Control for `held_escape_le`: `q' ≤ qbar` is needed.** One state of weight `1` with `q' = 1`, `qbar = 0`,
`θ = 0 = θ0`, `θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0`, `s = 0`, `G = 1`: every other premise holds, the escape is
`1`, and the bound is `0`. -/
theorem held_escape_needs_q_le :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 0 0 1 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => zero_le_one) zero_le_one
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: `qbar ≤ 1` is needed.** One state of weight `1` with `q' = 0`, `qbar = 3`, `θ = 1`,
`θr = 0`, `Nn = 0`, `k = kP = 1`, `P = 0`, `θ0 = 2`, `s = 0`, `G = 0` (no `x` lies in `[2, 1]`): every other premise
holds, the escape is `0`, and the bound is `ρ0 = 3 − 4 = −1`. -/
theorem held_escape_needs_qbar_le_one :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) 3 2 0 0 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => le_rfl) (fun _ => by norm_num)
    (fun x hx0 hx1 => by exfalso; linarith)
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: `θ ≥ 0` is needed.** One state of weight `1` with `q' = 1/2`, `qbar = 3/4`,
`θ = −1`, `θr = 0`, `Nn = 3/2`, `k = 0`, `kP = P = 1`, `θ0 = 0`, `s = 0`, `G = 1`: every other premise holds, the
escape is `3/2`, and the bound is `ρ0^0 = 1`. -/
theorem held_escape_needs_theta_nonneg :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1 / 2) (fun _ => -1) (fun _ => 0) (fun _ => 3 / 2) (3 / 4) 0 0 1 0 1 1
    (fun _ => zero_le_one) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun x hx0 _ => by simp only [pow_one, pow_zero, one_mul]; linarith)
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: `θ ≤ 1` is needed.** One state of weight `1` with `q' = 0`, `qbar = 1/2`, `θ = 2`,
`θr = 2`, `Nn = 1`, `k = kP = 1`, `P = 0`, `θ0 = 0`, `s = 1`, `G = 1`: every other premise holds, the escape is `2`,
and the bound is `1/2 + 1/2 = 1`. -/
theorem held_escape_needs_theta_le_one :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun _ => 1) (1 / 2) 0 1 1 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num [max_def] at h1

/-- **Control for `held_escape_le`: `θr ≥ 0` is needed.** One state of weight `1` with `q' = qbar = 0`, `θ = 0 = θ0`,
`θr = −1`, `Nn = 1`, `k = 2`, `kP = 1`, `P = 0`, `s = 0`, `G = 1`: every other premise holds, the escape is `1`, and
the bound is `0`. -/
theorem held_escape_needs_r_nonneg :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => -1) (fun _ => 1) 0 0 0 1 2 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x hx0 hx1 => by
      simp only [pow_zero, mul_one]
      exact pow_le_one₀ (by linarith) (by linarith))
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: the bound on the seat's chance on the attempt is needed.** One state of weight
`1` with `q' = qbar = 0`, `θ = 0 = θ0`, `θr = 1`, `Nn = 1`, `k = kP = 1`, `P = 0`, `s = 0`, `G = 1`: every other
premise holds, the escape is `1`, and the bound is `0`. -/
theorem held_escape_needs_pass_le :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) →
      (∀ ω, 0 ≤ Nn ω) → (∀ ω, Nn ω ≤ (1 - ((1 - q' ω) * θ ω) ^ kP) ^ P) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 0 0 1 1 1 0
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun x _ hx1 => by simp only [pow_one, pow_zero, mul_one]; linarith)
    (by norm_num)
  norm_num at h1

/-- **Control for `held_escape_le`: the bound on the chance that no plant passes is needed.** One state of weight `1`
that is blind (`θ = 1`), with `q' = qbar = 0`, `θ0 = 0`, `θr = 1`, `Nn = 1`, `k = kP = P = 1`, `s = 1` and `G = 1/4`
(the largest value of `x (1 − x)` on `[0, 1]`): every other premise holds, the escape is `1`, and the bound is
`1/4`. -/
theorem held_escape_needs_N_le :
    ¬ ∀ (w q' θ θr Nn : Unit → ℝ) (qbar θ0 s G : ℝ) (k kP P : ℕ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, 0 ≤ q' ω) → (∀ ω, q' ω ≤ qbar) → qbar ≤ 1 →
      (∀ ω, 0 ≤ θ ω) → (∀ ω, θ ω ≤ 1) → (∀ ω, 0 ≤ θr ω) → (∀ ω, θr ω ≤ q' ω + (1 - q' ω) * θ ω) →
      (∀ ω, 0 ≤ Nn ω) →
      (∀ x, θ0 ≤ x → x ≤ 1 → (qbar + (1 - qbar) * x) ^ k * (1 - ((1 - qbar) * x) ^ kP) ^ P ≤ G) →
      ∑ ω ∈ Finset.univ.filter (fun ω => θ0 < θ ω), w ω ≤ s →
      ∑ ω, w ω * (θr ω ^ k * Nn ω) ≤
        (qbar + (1 - qbar) * θ0) ^ k + s * max (G - (qbar + (1 - qbar) * θ0) ^ k) 0 := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 0 1 (1 / 4) 1 1 1
    (fun _ => zero_le_one) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => zero_le_one)
    (fun x _ _ => by
      simp only [pow_one]
      nlinarith [sq_nonneg (x - 1 / 2)])
    (by norm_num)
  norm_num [max_def] at h1

/-- **Control for `held_floor_form`: `G ≥ r` is needed.** `r = 1`, `s = 1`, `G = 0`: the left side is `1`, the right
side `0`. -/
theorem held_floor_needs_G_ge :
    ¬ ∀ (r s G : ℝ), r + s * max (G - r) 0 = s * G + (1 - s) * r := by
  intro h
  have h1 := h 1 1 0
  norm_num [max_def] at h1

/-! ## Proposition 8.7, part 2, in the round -/

/-- **Control for `record_carry_round`: `c ≥ 0` is needed.** One party, outside the adversary (`A = ∅`), `m = 1`, one
trace, `H` every trace, `P = P0 = 0`, `K = 1`, `u = u0 = 0`, `e = 1`, `c = −1`: every other premise holds, the harm is
`0`, and the bound is `c·Top_1(e) = −1`. -/
theorem record_carry_needs_c_nonneg :
    ¬ ∀ (c : ℝ) (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → ∀ t, P p t ≤ 1 * P0 p t) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P0 p) (fun _ => True) ≤ 0) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P p) (fun _ => True) ≤ 0) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (0 : ℝ)) p * 1 +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * 1 ≤
        Veil.hazard 1 c (fun _ : Fin 1 => min 0 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (-1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => by norm_num)
    (fun _ _ => by simp [prob]) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: `u0 ≥ 0` is needed.** One party, held by the adversary (`A` = every party),
`m = 1`, `c = e = 1`, `d ≤ c`, `u = 0`, `K = 1`, `u0 = −1`: the deliberate harm `d = 1` exceeds the bound
`1 + min(−1, 0) = 0`. -/
theorem record_carry_needs_u0_nonneg :
    ¬ ∀ (u0 : ℝ) (d : Fin 1 → ℝ), (Finset.univ : Finset (Fin 1)).card ≤ 1 →
      (∀ p ∈ (Finset.univ : Finset (Fin 1)), d p ≤ 1) →
      ∑ p ∈ (Finset.univ : Finset (Fin 1)), d p * 1 ≤
        Veil.hazard 1 1 (fun _ : Fin 1 => min u0 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (-1) (fun _ => 1) (by simp) (fun _ _ => le_rfl)
  have h2 : Veil.topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  norm_num [Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the records must be nonnegative.** One party, held by the adversary, `m = 1`,
`c = e = 1`, `d ≤ c`, `K = 1`, `u0 = 0`, `u = −1`: the deliberate harm `d = 1` exceeds the bound
`1 + min(0, −1) = 0`. -/
theorem record_carry_needs_u_nonneg :
    ¬ ∀ (u d : Fin 1 → ℝ), (Finset.univ : Finset (Fin 1)).card ≤ 1 →
      (∀ p ∈ (Finset.univ : Finset (Fin 1)), d p ≤ 1) →
      ∑ p ∈ (Finset.univ : Finset (Fin 1)), d p * 1 ≤
        Veil.hazard 1 1 (fun p : Fin 1 => min 0 (1 * u p)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (fun _ => -1) (fun _ => 1) (by simp) (fun _ _ => le_rfl)
  have h2 : Veil.topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  norm_num [Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: exposures must be nonnegative.** One party, outside the adversary (`A = ∅`,
`m = 0`), one trace, `H` every trace, `P = P0 = 0`, `c = K = u = u0 = 1`, `e = −1`: every other premise holds, the
harm is `0`, and the bound is `min(1, 1)·(−1) = −1`. -/
theorem record_carry_needs_e_nonneg :
    ¬ ∀ (e : Fin 1 → ℝ) (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → ∀ t, P p t ≤ 1 * P0 p t) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P0 p) (fun _ => True) ≤ 1) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P p) (fun _ => True) ≤ 1) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (1 : ℝ)) p * e p +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * e p ≤
        Veil.hazard 0 1 (fun _ : Fin 1 => min 1 (1 * 1)) e := by
  intro h
  have h1 := h (fun _ => -1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => by norm_num)
    (fun _ _ => by simp [prob]) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (-1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 (-1) (Nat.zero_le _)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the adversary holds at most `m` parties.** Two parties, both held by the
adversary, `m = 1`, `c = 1`, `d ≤ c`, `e = (1, 1)`, `u = 0`, `K = u0 = 1`: the deliberate harm `2` exceeds the bound
`Top_1(e) = 1`. -/
theorem record_carry_needs_card_le :
    ¬ ∀ (d : Fin 2 → ℝ), (∀ p ∈ (Finset.univ : Finset (Fin 2)), d p ≤ 1) →
      ∑ p ∈ (Finset.univ : Finset (Fin 2)), d p * 1 ≤
        Veil.hazard 1 1 (fun _ : Fin 2 => min 1 (1 * 0)) (fun _ : Fin 2 => 1) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ _ => le_rfl)
  have h2 : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  norm_num [Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the deliberate charge must bound an adversarial party's harm.** One party,
held by the adversary, `m = 1`, `c = e = 1`, `u = 0`, `K = u0 = 1`, `d = 2`: the harm `2` exceeds the bound `1`. -/
theorem record_carry_needs_d_le :
    ¬ ∀ (d : Fin 1 → ℝ), (Finset.univ : Finset (Fin 1)).card ≤ 1 →
      ∑ p ∈ (Finset.univ : Finset (Fin 1)), d p * 1 ≤
        Veil.hazard 1 1 (fun _ : Fin 1 => min 1 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (fun _ => 2) (by simp)
  have h2 : Veil.topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    rw [Veil.topSum_const 1 1 (by simp)]
    simp
  norm_num [Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the ratio is needed.** One party, outside the adversary (`A = ∅`, `m = 0`),
one trace, `H` every trace, `P = 1` and `P0 = 0` on it, `u = 0`, `c = K = u0 = e = 1`: the record and the no-record
bound hold, the harm is `1`, and the bound is `min(1, 0) = 0`. -/
theorem record_carry_needs_ratio :
    ¬ ∀ (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P0 p) (fun _ => True) ≤ 0) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P p) (fun _ => True) ≤ 1) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (1 : ℝ)) p * 1 +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * 1 ≤
        Veil.hazard 0 1 (fun _ : Fin 1 => min 1 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => by simp [prob]) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 1 (Nat.zero_le _)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the certified configuration's record is needed.** One party, outside the
adversary (`A = ∅`, `m = 0`), one trace, `H` every trace, `P = P0 = 1` on it, `u = 0`, `c = K = u0 = e = 1`: the
ratio and the no-record bound hold, the harm is `1`, and the bound is `min(1, 0) = 0`. -/
theorem record_carry_needs_record :
    ¬ ∀ (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → ∀ t, P p t ≤ 1 * P0 p t) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P p) (fun _ => True) ≤ 1) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (1 : ℝ)) p * 1 +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * 1 ≤
        Veil.hazard 0 1 (fun _ : Fin 1 => min 1 (1 * 0)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => by norm_num) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 1 (Nat.zero_le _)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

/-- **Control for `record_carry_round`: the no-record bound must hold for the changed configuration.** One party,
outside the adversary (`A = ∅`, `m = 0`), one trace, `H` every trace, `P = P0 = 1` on it, `c = K = u = e = 1`,
`u0 = 0`: the ratio and the record hold, the harm is `1`, and the bound is `min(0, 1) = 0`. -/
theorem record_carry_needs_no_record_bound :
    ¬ ∀ (P P0 : Fin 1 → Unit → ℝ),
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → ∀ t, P p t ≤ 1 * P0 p t) →
      (∀ p, p ∉ (∅ : Finset (Fin 1)) → prob (P0 p) (fun _ => True) ≤ 1) →
      ∑ p ∈ (∅ : Finset (Fin 1)), (fun _ => (1 : ℝ)) p * 1 +
          ∑ p ∈ Finset.univ \ (∅ : Finset (Fin 1)), prob (P p) (fun _ => True) * 1 ≤
        Veil.hazard 0 1 (fun _ : Fin 1 => min 0 (1 * 1)) (fun _ : Fin 1 => 1) := by
  intro h
  have h1 := h (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => by norm_num) (fun _ _ => by simp [prob])
  have h2 : Veil.topSum 0 (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    rw [Veil.topSum_const 0 1 (Nat.zero_le _)]
    simp
  norm_num [prob, Veil.hazard, h2, min_def] at h1

end Veil.LeversControls

end
