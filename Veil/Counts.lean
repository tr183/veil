/-
veil: what a recorded count counts (Proposition 13.3's merge; the quorum margin in units, Section 13 and Proposition 10.15). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Counts_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
A. The merge of Proposition 13.3 takes, for each grantor, the larger of two recorded counts. The larger count is the
number of distinct grants only when the grantor's grants form one ordered sequence and each record is a beginning of it.
Two copies of one grantor that each make one grant record `1` and `1`; the larger is `1` and two grants were made.
Counted by their identifiers, grants are counted once each under any merge, and shares that divide bound their number.
The statements of `Veil.Levers` for Proposition 13.3 (`merges_safe_iff`, `divided_merges_safe`, `copied_merge_unsafe`)
are about the records and stay as they are.
B. The quorum margin in units. With a threshold of `z` seats, at most `c` seats a unit and `R` seats of room, reaching
the threshold needs at least `(z − R) / c` harmful units; that many units reach it only if they hold enough seats. In
the worked example (`z = 34`, `c = 5`, `R = 2`) six units cannot, and seven can and need not.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Counts

/-! ## A. Counts and the grants they stand for -/

/-- **One ordered writer: the larger count is the count of grants.** Let one grantor's grants be the distinct items
`seq 0, seq 1, …` in order, and let two records hold its first `a` and its first `b` grants. The grants on either
record number `max a b`: for a single ordered writer the merge of Proposition 13.3 counts every grant once. -/
theorem prefix_union_card {α : Type} [DecidableEq α] (seq : ℕ → α) (hseq : Function.Injective seq) (a b : ℕ) :
    ((Finset.range a).image seq ∪ (Finset.range b).image seq).card = max a b := by
  rw [← Finset.image_union]
  have hr : Finset.range a ∪ Finset.range b = Finset.range (max a b) := by
    ext i
    simp [lt_max_iff]
  rw [hr, Finset.card_image_of_injective _ hseq, Finset.card_range]

/-- **Control: a copied writer.** Two copies of one grantor make one grant each, `x` and `y`, distinct. Each record
counts `1`, the larger count is `1`, and two grants were made. -/
theorem copied_writer_undercounts {α : Type} [DecidableEq α] (x y : α) (hxy : x ≠ y) :
    max ({x} : Finset α).card ({y} : Finset α).card = 1 ∧ (({x} : Finset α) ∪ {y}).card = 2 := by
  refine ⟨by simp, ?_⟩
  rw [← Finset.insert_eq, Finset.card_pair hxy]

/-- **The larger count never over-counts.** Whatever two records hold, the larger of their counts is at most the
number of distinct grants on either: the merge by the larger count can miss grants and cannot invent them. -/
theorem max_card_le_union {α : Type} [DecidableEq α] (S T : Finset α) :
    max S.card T.card ≤ (S ∪ T).card := by
  exact max_le (Finset.card_le_card Finset.subset_union_left) (Finset.card_le_card Finset.subset_union_right)

/-- **Shares that divide bound the grants, counted by identifier.** Let writer `i` (a grantor, or one copy of a
grantor) have made the grants `S i`, at most its share `b i` of them. The distinct grants made by all the writers
number at most `Σ_i b_i`; with shares that sum to at most the free amount `B`, at most `B`. The count by identifier
does not depend on the order of merges, and it is the division of the shares, before anyone grants, that keeps the
bound. -/
theorem effects_le_shares {ι α : Type} [Fintype ι] [DecidableEq α] (S : ι → Finset α) (b : ι → ℕ) (B : ℕ)
    (hS : ∀ i, (S i).card ≤ b i) (hb : ∑ i, b i ≤ B) :
    (Finset.univ.biUnion S).card ≤ B := by
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hS i).trans hb)

/-! ## B. The quorum margin in units -/

/-- **Capture needs units (necessary).** If `k` harmful units hold `h i ≤ c` seats each and, with `R` seats of room,
reach the threshold `z`, then `z ≤ k c + R`: fewer than `(z − R)/c` units cannot capture. -/
theorem capture_needs_units (k c R z : ℕ) (h : Fin k → ℕ) (hc : ∀ i, h i ≤ c) (hz : z ≤ ∑ i, h i + R) :
    z ≤ k * c + R := by
  have hs : ∑ i, h i ≤ k * c := by
    calc ∑ i, h i ≤ ∑ _i : Fin k, c := Finset.sum_le_sum fun i _ => hc i
      _ = k * c := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **The worked margin (Proposition 13.6): six units cannot reach the threshold.** With a threshold of `34` seats, at
most `5` seats a unit and `2` seats of room, six harmful units hold at most `32` with the room. -/
theorem six_units_short (h : Fin 6 → ℕ) (hc : ∀ i, h i ≤ 5) :
    ∑ i, h i + 2 < 34 := by
  have hs : ∑ i, h i ≤ 6 * 5 := by
    calc ∑ i, h i ≤ ∑ _i : Fin 6, 5 := Finset.sum_le_sum fun i _ => hc i
      _ = 6 * 5 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **The worked margin: seven units can reach the threshold, and need not.** Seven units at the cap of `5` seats
hold `37` with the room; seven units of which six hold `5` seats and the seventh holds `1` hold `33`, short of `34`.
With six at the cap, the seventh reaches the threshold exactly when it holds at least `2` seats. So the chance that a
seventh harmful unit enters is an upper bound on the chance of capture by that route, with equality when the entering
unit holds two seats while the six hold theirs. -/
theorem seventh_unit_seats :
    (∃ h : Fin 7 → ℕ, (∀ i, h i ≤ 5) ∧ 34 ≤ ∑ i, h i + 2) ∧
      (∃ h : Fin 7 → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ 5) ∧ ∑ i, h i + 2 < 34) ∧
      ∀ x : ℕ, (34 ≤ 6 * 5 + x + 2 ↔ 2 ≤ x) := by
  refine ⟨⟨fun _ => 5, fun _ => le_rfl, by decide⟩, ⟨![5, 5, 5, 5, 5, 5, 1], fun i => by fin_cases i <;> decide,
    by decide⟩, fun x => by omega⟩

end Veil.Counts
