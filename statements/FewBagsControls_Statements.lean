/-
veil: release 57, negative controls for Veil.FewBags (Proposition 10.26(a)).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/FewBagsControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.FewBags

/-!
# Veil.FewBagsControls: the count of bags is attained, and what its premises are for

- `bags_attained`: `n` blocks no two of which are joined have treewidth 0 and need `n` bags of one block, so the
  `n − tw` of `graph_few_bags` cannot be lowered. `treewidth_complete`: `n + 1` blocks all joined have treewidth `n`,
  and one bag does.
- `validity_needed`: without validity, the premise that makes the program exact, bags can be small and
  must then be many: six bags of two blocks hold every two of four blocks, and no fewer than six do.
- `empty_root_costs`: a root bag that is empty and kept costs one bag more, so the second count of `few_bags` needs a
  root bag that is not empty; `one_bag_at_least`: with no block at all there is still one bag.
-/

open Finset

namespace Veil.FewBagsControls

open Veil.AdviceTree (Decomp)

variable {β : Type*}

/-- (helper) Bags of at most `w` blocks hold at most `w` blocks each, whether the decomposition is valid or not. -/
theorem blocks_le [DecidableEq β] (T : Decomp β) {w : ℕ} (hw : T.Within w) : #T.down ≤ T.size * w := by
  sorry

/-- **The count of bags is attained (Proposition 10.26(a)).** Let no two of `n ≥ 1` blocks be joined. The treewidth is
0; some valid rooted decomposition with bags of one block has exactly `n` bags; and none that has every block, valid
or not, has fewer. -/
theorem bags_attained [Fintype β] [DecidableEq β] [Nonempty β] :
    FewBags.treewidth (⊥ : SimpleGraph β) = 0 ∧
      (∃ T : Decomp β, T.Valid ∧ T.down = univ ∧ T.Within 1 ∧ T.size = Fintype.card β) ∧
      ∀ T : Decomp β, T.down = univ → T.Within 1 → Fintype.card β ≤ T.size := by
  sorry

/-- (helper) What bags of at most `w` blocks hold has at most `w` blocks. -/
theorem held_le {T : Decomp β} {w : ℕ} (hw : T.Within w) {C : Finset β} (h : T.Holds C) : #C ≤ w := by
  sorry

/-- **All joined.** Where every two of `n + 1` blocks are joined, the treewidth is `n`: a bag must hold them all. So
`treewidth` is the usual one at both ends. -/
theorem treewidth_complete (n : ℕ) : FewBags.treewidth (⊤ : SimpleGraph (Fin (n + 1))) = n := by
  sorry

open Classical in
/-- (definition) The pairs of blocks that some bag holds. -/
noncomputable def held [Fintype β] (T : Decomp β) : Finset (Finset β) :=
  (powersetCard 2 univ).filter fun p : Finset β => T.Holds (p : Set β)

/-- (helper) Bags of at most two blocks hold at most one pair of blocks each. -/
theorem pairs_le [Fintype β] (T : Decomp β) (hw : T.Within 2) :
    #(held T) ≤ T.size := by
  sorry

/-- (definition) The six pairs of four blocks, each in a bag of its own: a star, and not valid. -/
def star : Decomp (Fin 4) :=
  .node {0, 1} 5 fun i => .node (![{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] i) 0 Fin.elim0

/-- **Validity is needed (Proposition 10.26(a)).** Let every two of four blocks be joined. Six bags of two blocks hold
every pair, but are not valid; every decomposition that holds the pairs in bags of two, valid or not, has at least six
bags, more than the blocks. So `few_bags` and `graph_few_bags` fail for decompositions that need not be valid. -/
theorem validity_needed :
    ¬ star.Valid ∧ star.Within 2 ∧ (∀ b c, star.Holds {b, c}) ∧ star.size = 6 ∧
      ∀ T : Decomp (Fin 4), T.Within 2 → (∀ b c, T.Holds {b, c}) → 6 ≤ T.size := by
  sorry

/-- **An empty root bag costs a bag.** If the root's bag is empty and there is a block, there are two bags at least:
with one block that is more bags than blocks, and `1 + #(T.down \ T.bag)`, the first count of `few_bags`. -/
theorem empty_root_costs [DecidableEq β] (T : Decomp β) (h : T.bag = ∅) (hne : T.down.Nonempty) : 2 ≤ T.size := by
  sorry

/-- **One bag at least**, even with no block: so the counts by blocks ask for one. -/
theorem one_bag_at_least (T : Decomp β) : 1 ≤ T.size := by
  sorry

end Veil.FewBagsControls
