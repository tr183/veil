/-
veil: negative controls for `Veil.Counts`. PROOFS, 4 December 2026.
The statements are those of statements/CountsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro H
  have := H (fun _ => 0) 2 1
  exact absurd this (by decide)

/-- `copied_writer_undercounts` needs two distinct grants: with `x = y` one grant was made. -/
theorem copied_writer_undercounts_needs_hxy :
    ¬ ∀ x y : ℕ, (({x} : Finset ℕ) ∪ {y}).card = 2 := by
  intro H
  have := H 0 0
  exact absurd this (by decide)

/-- `effects_le_shares` needs each writer within its share: one writer with grants `{1, 2}`, share `1`, `B = 1`. -/
theorem effects_le_shares_needs_hS :
    ¬ ∀ (S : Fin 1 → Finset ℕ) (b : Fin 1 → ℕ) (B : ℕ), ∑ i, b i ≤ B → (Finset.univ.biUnion S).card ≤ B := by
  intro H
  have := H (fun _ => {1, 2}) (fun _ => 1) 1 (by simp)
  exact absurd this (by decide)

/-- `effects_le_shares` needs the shares to sum to at most `B`: one writer with grant `{1}`, share `1`, `B = 0`. -/
theorem effects_le_shares_needs_hb :
    ¬ ∀ (S : Fin 1 → Finset ℕ) (b : Fin 1 → ℕ) (B : ℕ), (∀ i, (S i).card ≤ b i) →
      (Finset.univ.biUnion S).card ≤ B := by
  intro H
  have := H (fun _ => {1}) (fun _ => 1) 0 (by simp)
  exact absurd this (by decide)

/-- `capture_needs_units` needs the seat cap: one unit with `6` seats over a cap of `5` reaches `z = 6`. -/
theorem capture_needs_units_needs_hc :
    ¬ ∀ (k c R z : ℕ) (h : Fin k → ℕ), z ≤ ∑ i, h i + R → z ≤ k * c + R := by
  intro H
  have := H 1 5 0 6 (fun _ => 6) (by decide)
  exact absurd this (by decide)

/-- `capture_needs_units` needs the capture: no unit and `z = 1`. -/
theorem capture_needs_units_needs_hz :
    ¬ ∀ (k c R z : ℕ) (h : Fin k → ℕ), (∀ i, h i ≤ c) → z ≤ k * c + R := by
  intro H
  have := H 0 0 0 1 (fun _ => 0) (fun i => i.elim0)
  exact absurd this (by decide)

/-- `six_units_short` needs the cap of `5`: at a cap of `6`, six units hold `38` with the room (Section 13). -/
theorem six_units_short_needs_hc :
    ¬ ∀ h : Fin 6 → ℕ, ∑ i, h i + 2 < 34 := by
  intro H
  have := H (fun _ => 6)
  exact absurd this (by decide)

end Veil.CountsControls
