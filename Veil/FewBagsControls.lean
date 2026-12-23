/-
veil: release 57, negative controls for Veil.FewBags (Proposition 10.26(a)).
PROOFS, 23 December 2026.
The statements are those of statements/FewBagsControls_Statements.lean, word for word. Helper lemmas carry docstrings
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
  induction T with
  | node V n ch ih =>
    calc #(V ∪ univ.biUnion fun i => (ch i).down) ≤ #V + ∑ i, #(ch i).down :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ w + ∑ i, (ch i).size * w := Nat.add_le_add hw.1 (sum_le_sum fun i _ => ih i (hw.2 i))
      _ = (1 + ∑ i, (ch i).size) * w := by rw [add_mul, one_mul, sum_mul]

/-- **The count of bags is attained (Proposition 10.26(a)).** Let no two of `n ≥ 1` blocks be joined. The treewidth is
0; some valid rooted decomposition with bags of one block has exactly `n` bags; and none that has every block, valid
or not, has fewer. -/
theorem bags_attained [Fintype β] [DecidableEq β] [Nonempty β] :
    FewBags.treewidth (⊥ : SimpleGraph β) = 0 ∧
      (∃ T : Decomp β, T.Valid ∧ T.down = univ ∧ T.Within 1 ∧ T.size = Fintype.card β) ∧
      ∀ T : Decomp β, T.down = univ → T.Within 1 → Fintype.card β ≤ T.size := by
  have hlow : ∀ T : Decomp β, T.down = univ → T.Within 1 → Fintype.card β ≤ T.size := fun T h hw => by
    have := blocks_le T hw
    rwa [h, card_univ, mul_one] at this
  -- a star: one block at the root, the others below it
  let b₀ : β := Classical.arbitrary β
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := FewBags.gather {b₀} (fun b : {b : β // b ≠ b₀} => Decomp.node {b.1} 0 Fin.elim0)
    (fun b => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩)
    (fun b c hc hcb => by simpa [Decomp.down, Decomp.bag] using hcb)
    (fun b c hbc d hd hd' => by
      simp only [Decomp.down, univ_eq_empty, biUnion_empty, union_empty, mem_singleton] at hd hd'
      exact absurd (Subtype.ext (hd.symm.trans hd')) hbc)
  have hall : T.down = univ := eq_univ_of_forall fun b => (t3 b).2 <| by
    by_cases h : b = b₀
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨⟨b, h⟩, by simp [Decomp.down]⟩
  have hw : T.Within 1 := (t5 1).2 ⟨by simp, fun b => ⟨by simp, fun i => i.elim0⟩⟩
  refine ⟨?_, ⟨T, t1, hall, hw, ?_⟩, hlow⟩
  · have := FewBags.width_needed ⊥ T t1 hall (fun b c h => h.elim) hw
    omega
  · rw [t6]
    simp only [Decomp.size, univ_eq_empty, sum_empty, add_zero, sum_const, card_univ, smul_eq_mul, mul_one,
      Fintype.card_subtype_compl, Fintype.card_unique]
    have := Fintype.card_pos (α := β)
    omega

/-- (helper) What bags of at most `w` blocks hold has at most `w` blocks. -/
theorem held_le {T : Decomp β} {w : ℕ} (hw : T.Within w) {C : Finset β} (h : T.Holds C) : #C ≤ w := by
  induction T with
  | node V n ch ih =>
    rcases h with h | ⟨i, h⟩
    · exact (card_le_card (by exact_mod_cast h)).trans hw.1
    · exact ih i (hw.2 i) h

/-- **All joined.** Where every two of `n + 1` blocks are joined, the treewidth is `n`: a bag must hold them all. So
`treewidth` is the usual one at both ends. -/
theorem treewidth_complete (n : ℕ) : FewBags.treewidth (⊤ : SimpleGraph (Fin (n + 1))) = n := by
  refine le_antisymm (FewBags.treewidth_le (FewBags.one_bag _) fun _ => by simp) ?_
  obtain ⟨T, h1, h2, h3, h4, h5, -⟩ := FewBags.graph_few_bags (⊤ : SimpleGraph (Fin (n + 1)))
  have h6 : T.Holds ((univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := Decomp.clique_in_bag h1 fun b _ c _ => by
    by_cases h : b = c
    · subst h
      simpa using h3 b
    · exact h4 b c h
  have h7 := held_le h5 h6
  rw [card_univ, Fintype.card_fin] at h7
  omega

open Classical in
/-- (definition) The pairs of blocks that some bag holds. -/
noncomputable def held [Fintype β] (T : Decomp β) : Finset (Finset β) :=
  (powersetCard 2 univ).filter fun p : Finset β => T.Holds (p : Set β)

/-- (helper) Bags of at most two blocks hold at most one pair of blocks each. -/
theorem pairs_le [Fintype β] (T : Decomp β) (hw : T.Within 2) :
    #(held T) ≤ T.size := by
  classical
  induction T with
  | node V n ch ih =>
    have h1 : held (.node V n ch) ⊆ powersetCard 2 V ∪
        univ.biUnion fun i => held (ch i) := fun p hp => by
      obtain ⟨hp, h⟩ := mem_filter.1 hp
      rcases h with h | ⟨i, h⟩
      · exact mem_union_left _ (mem_powersetCard.2 ⟨by exact_mod_cast h, (mem_powersetCard.1 hp).2⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hp, h⟩⟩)
    have h2 : #(powersetCard 2 V) ≤ 1 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 hw.1).trans (by simp)
    calc _ ≤ _ := card_le_card h1
      _ ≤ #(powersetCard 2 V) + ∑ i, #(held (ch i)) :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ 1 + ∑ i, (ch i).size := Nat.add_le_add h2 (sum_le_sum fun i _ => ih i (hw.2 i))

/-- (definition) The six pairs of four blocks, each in a bag of its own: a star, and not valid. -/
def star : Decomp (Fin 4) :=
  .node {0, 1} 5 fun i => .node (![{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] i) 0 Fin.elim0

/-- **Validity is needed (Proposition 10.26(a)).** Let every two of four blocks be joined. Six bags of two blocks hold
every pair, but are not valid; every decomposition that holds the pairs in bags of two, valid or not, has at least six
bags, more than the blocks. So `few_bags` and `graph_few_bags` fail for decompositions that need not be valid. -/
theorem validity_needed :
    ¬ star.Valid ∧ star.Within 2 ∧ (∀ b c, star.Holds {b, c}) ∧ star.size = 6 ∧
      ∀ T : Decomp (Fin 4), T.Within 2 → (∀ b c, T.Holds {b, c}) → 6 ≤ T.size := by
  have hpairs : ∀ b c, star.Holds {b, c} := by
    intro b c
    simp only [star, Decomp.Holds, Set.insert_subset_iff, Set.singleton_subset_iff, mem_coe]
    revert b c
    simp only [IsEmpty.exists_iff, or_false]
    decide
  refine ⟨fun h => ?_, ⟨by decide, fun i => ⟨by revert i; decide, fun j => j.elim0⟩⟩, hpairs,
    by simp [star, Decomp.size], fun T hw h => ?_⟩
  · have h1 := held_le (C := univ) (T := star) (w := 2)
      ⟨by decide, fun i => ⟨by revert i; decide, fun j => j.elim0⟩⟩
      (Decomp.clique_in_bag h fun b _ c _ => hpairs b c)
    exact absurd h1 (by decide)
  · classical
    have h1 := pairs_le T hw
    rw [held, filter_true_of_mem fun p hp => ?_] at h1
    · simpa [Nat.choose] using h1
    · obtain ⟨b, c, -, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hp).2
      simpa using h b c

/-- **An empty root bag costs a bag.** If the root's bag is empty and there is a block, there are two bags at least:
with one block that is more bags than blocks, and `1 + #(T.down \ T.bag)`, the first count of `few_bags`. -/
theorem empty_root_costs [DecidableEq β] (T : Decomp β) (h : T.bag = ∅) (hne : T.down.Nonempty) : 2 ≤ T.size := by
  obtain ⟨V, n, ch⟩ := T
  have hV : V = ∅ := h
  subst hV
  obtain ⟨b, hb⟩ := hne
  rcases mem_union.1 hb with hb | hb
  · exact absurd hb (notMem_empty b)
  · obtain ⟨i, -, -⟩ := mem_biUnion.1 hb
    have h1 : (ch i).size ≤ ∑ i, (ch i).size :=
      single_le_sum (f := fun i => (ch i).size) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : 1 ≤ (ch i).size := by
      cases ch i
      exact Nat.le_add_right _ _
    simp only [Decomp.size]
    omega

/-- **One bag at least**, even with no block: so the counts by blocks ask for one. -/
theorem one_bag_at_least (T : Decomp β) : 1 ≤ T.size := by
  cases T
  exact Nat.le_add_right _ _

end Veil.FewBagsControls
