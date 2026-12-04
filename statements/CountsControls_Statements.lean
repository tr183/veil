/-
veil: negative controls for `Veil.Counts`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/CountsControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Counts

open scoped BigOperators

namespace Veil.CountsControls

open Veil.Counts

/-- `prefix_union_card` needs distinct grants: with a constant sequence, records of `2` and `1` hold one grant. -/
theorem prefix_union_card_needs_hseq :
    ¬ ∀ (seq : ℕ → ℕ) (a b : ℕ),
      ((Finset.range a).image seq ∪ (Finset.range b).image seq).card = max a b := by
  sorry

/-- `copied_writer_undercounts` needs two distinct grants: with `x = y` one grant was made. -/
theorem copied_writer_undercounts_needs_hxy :
    ¬ ∀ x y : ℕ, (({x} : Finset ℕ) ∪ {y}).card = 2 := by
  sorry

/-- `effects_le_shares` needs each writer within its share: one writer with grants `{1, 2}`, share `1`, `B = 1`. -/
theorem effects_le_shares_needs_hS :
    ¬ ∀ (S : Fin 1 → Finset ℕ) (b : Fin 1 → ℕ) (B : ℕ), ∑ i, b i ≤ B → (Finset.univ.biUnion S).card ≤ B := by
  sorry

/-- `effects_le_shares` needs the shares to sum to at most `B`: one writer with grant `{1}`, share `1`, `B = 0`. -/
theorem effects_le_shares_needs_hb :
    ¬ ∀ (S : Fin 1 → Finset ℕ) (b : Fin 1 → ℕ) (B : ℕ), (∀ i, (S i).card ≤ b i) →
      (Finset.univ.biUnion S).card ≤ B := by
  sorry

/-- `capture_needs_units` needs the seat cap: one unit with `6` seats over a cap of `5` reaches `z = 6`. -/
theorem capture_needs_units_needs_hc :
    ¬ ∀ (k c R z : ℕ) (h : Fin k → ℕ), z ≤ ∑ i, h i + R → z ≤ k * c + R := by
  sorry

/-- `capture_needs_units` needs the capture: no unit and `z = 1`. -/
theorem capture_needs_units_needs_hz :
    ¬ ∀ (k c R z : ℕ) (h : Fin k → ℕ), (∀ i, h i ≤ c) → z ≤ k * c + R := by
  sorry

/-- `six_units_short` needs the cap of `5`: at a cap of `6`, six units hold `38` with the room (Section 13). -/
theorem six_units_short_needs_hc :
    ¬ ∀ h : Fin 6 → ℕ, ∑ i, h i + 2 < 34 := by
  sorry

end Veil.CountsControls
