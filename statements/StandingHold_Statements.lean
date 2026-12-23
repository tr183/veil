/-
veil: release 56, a hold that stands until it is decided (Proposition 12.12(1) and (3), as version 5 states them).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/StandingHold.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.StandingHold: what releases a party whose hold stands until it is decided

`N` seats, a quorum of `Q`, and a held party. `H` is the set of seats that approved the hold, `R` of those that approve
the release, `C` the coalition when the release is put to the vote, and `X` the lost seats, which approve nothing from
then on. A seat is a place on the panel: who takes the place of a seat that approved the hold is bound by its approval.
The rule of part 1(b) is `H ∩ R ⊆ C`: no seat outside the coalition approves both the hold and the release.

1. `release_without_honest` (part 1(a)); `release_needs` and `release_needs_lost_before` (part 1(b): `2Q − N`, and
   `2Q − N + x` for `x` seats lost before the hold was made); `count_attained` and `count_attained_lost_before`.
2. `misled_seats_enough` (part 1(c)): with no such rule `Q − |C|` misled seats are enough, whatever `C` is.
3. `lapse_below_standing` (part 3), for seats lost after the hold and before it; part 2 and the harmful level are in
   `Veil.Panels3` (`lapse_release_iff_sets`, `lapse_harmful_sub`, `lapse_design`). `worked_standing_hold`.
-/

open Finset

namespace Veil.StandingHold

/-- (helper) Of at least `Q` approvals, at least `Q − |C|` are from outside the coalition. -/
theorem outside_coalition (A C : Finset ℕ) (Q : ℕ) (hA : Q ≤ A.card) : Q ≤ (A \ C).card + C.card := by
  sorry

/-- **No honest approval (Proposition 12.12(1)(a)).** If no seat outside the coalition approves the release, it passes
only with `Q` captured seats. -/
theorem release_without_honest (Q : ℕ) (C R : Finset ℕ) (hR : R ⊆ C) (hpass : Q ≤ R.card) : Q ≤ C.card := by
  sorry

/-- **A hold that stands (Proposition 12.12(1)(b)).** `Q` seats approved the hold, and no seat outside the coalition
approves both the hold and the release. Then, whatever the other honest seats are shown, a release passes only with at
least `2Q − N` captured seats, however many seats were lost after the hold was made. -/
theorem release_needs (N Q : ℕ) (C H R : Finset ℕ) (hC : C ⊆ range N) (hH : H ⊆ range N) (hR : R ⊆ range N)
    (hhold : Q ≤ H.card) (hpass : Q ≤ R.card) (hrule : H ∩ R ⊆ C) : (2 * Q - N : ℤ) ≤ C.card := by
  sorry

/-- **Seats lost before the hold was made (Proposition 12.12(1)(b)).** If the `x` lost seats approved neither the hold
nor the release, a release passes only with at least `2Q − N + x` captured seats. -/
theorem release_needs_lost_before (N Q : ℕ) (X C H R : Finset ℕ) (hX : X ⊆ range N) (hC : C ⊆ range N)
    (hH : H ⊆ range N) (hR : R ⊆ range N) (hXC : Disjoint X C) (hXH : Disjoint X H) (hXR : Disjoint X R)
    (hhold : Q ≤ H.card) (hpass : Q ≤ R.card) (hrule : H ∩ R ⊆ C) : (2 * Q - N + X.card : ℤ) ≤ C.card := by
  sorry

/-- **The count is attained (Proposition 12.12(1)(b)).** For `2Q ≥ N` and `Q + x ≤ N`, a coalition of `2Q − N` seats
has a release pass within the rule, with `x` seats lost, all of which had approved the hold. -/
theorem count_attained (N Q x : ℕ) (hQx : Q + x ≤ N) (hQ : N ≤ 2 * Q) : ∃ X C H R : Finset ℕ,
    X ⊆ range N ∧ C ⊆ range N ∧ H ⊆ range N ∧ R ⊆ range N ∧ Disjoint X C ∧ Disjoint X R ∧ H ∩ R ⊆ C ∧
      X.card = x ∧ H.card = Q ∧ R.card = Q ∧ C.card = 2 * Q - N ∧ X ⊆ H := by
  sorry

/-- **The count is attained for seats lost before the hold was made (Proposition 12.12(1)(b)).** For `2Q ≥ N` and `Q +
x ≤ N`, a coalition of `2Q − N + x` seats has a release pass within the rule. -/
theorem count_attained_lost_before (N Q x : ℕ) (hQx : Q + x ≤ N) (hQ : N ≤ 2 * Q) : ∃ X C H R : Finset ℕ,
    X ⊆ range N ∧ C ⊆ range N ∧ H ⊆ range N ∧ R ⊆ range N ∧ Disjoint X C ∧ Disjoint X H ∧ Disjoint X R ∧
      H ∩ R ⊆ C ∧ X.card = x ∧ H.card = Q ∧ R.card = Q ∧ C.card = 2 * Q - N + x := by
  sorry

/-- **With no such rule (Proposition 12.12(1)(c)).** Whatever coalition of at most `Q` seats there is, an empty one
included, `Q − |C|` honest seats are there to mislead, and with them the release has its `Q` approvals. So no count of
captured seats bounds a release. -/
theorem misled_seats_enough (N Q : ℕ) (X C : Finset ℕ) (hX : X ⊆ range N) (hC : C ⊆ range N) (hXC : Disjoint X C)
    (hQx : Q + X.card ≤ N) (hCQ : C.card ≤ Q) : ∃ M ⊆ range N \ (C ∪ X), M.card = Q - C.card ∧
      Disjoint X (C ∪ M) ∧ (C ∪ M).card = Q := by
  sorry

/-- **Lapse against a hold that stands (Proposition 12.12(3)).** With `Q + x ≤ N`, the count of part 1(b) is the
smaller of part 1's two. The count under lapse, `N − Q + 1 − x`, is below both exactly when `2N + 1 < 3Q + x`, or,
where the seats were lost before the hold was made, exactly when `2N + 1 < 3Q + 2x`. -/
theorem lapse_below_standing (N Q x : ℤ) (hQx : Q + x ≤ N) (hx : 0 ≤ x) :
    min Q (2 * Q - N) = 2 * Q - N ∧ (N - Q + 1 - x < min Q (2 * Q - N) ↔ 2 * N + 1 < 3 * Q + x) ∧
      (N - Q + 1 - x < min Q (2 * Q - N + x) ↔ 2 * N + 1 < 3 * Q + 2 * x) := by
  sorry

/-- **The figures after Proposition 12.12.** With `N = 100` and `Q = 67`, a release needs `34` captured seats, `36`
where two seats were lost before the hold was made, against `32` under lapse with two seats lost and `3` with `31`
lost; without the rule a coalition of `10` that misleads `57` honest seats releases a held party; and with two seats
lost the condition of part 3 holds. -/
theorem worked_standing_hold : (2 : ℤ) * 67 - 100 = 34 ∧ (2 : ℤ) * 67 - 100 + 2 = 36 ∧ (100 : ℤ) - 67 + 1 - 2 = 32 ∧
    (10 + 57 = 67 ∧ 67 + 2 ≤ 100) ∧ (100 : ℤ) - 67 + 1 - 31 = 3 ∧ 2 * 100 + 1 < 3 * 67 + 2 := by
  sorry

end Veil.StandingHold
