/-
veil: release 57, the bags of a tree decomposition (Proposition 10.26(a)).
PROOFS, 23 December 2026.
The statements are those of statements/FewBags_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviceTree
import Veil.StepCounts

/-!
# Veil.FewBags: a tree decomposition needs no more bags than blocks

The proof of Proposition 10.26(a) begins: "Take a tree decomposition of width `tw` with `O(n)` bags, rooted." This
module proves that there is one, and with it counts the merges of the program.

- `few_bags`: every valid rooted decomposition has another with the same root bag and the same blocks that holds what
  it held, in bags no larger, with at most one bag more than the blocks outside the root's bag. `bags_le_blocks`: with
  the root's bag free, at most one bag a block.
- `rooted`: a tree decomposition in the usual form, a tree without a root whose bags meet the usual three conditions
  (`TreeDecomposition`), can be rooted at any node. `few_bags_of_tree`: so rooted, it needs at most `n + 1` bags less
  the blocks of the root's bag.
- `treewidth`, with `treewidth_le` and `treewidth_attained`: the text's `tw`. `graph_few_bags`: a graph on `n ≥ 1`
  blocks has a rooted tree decomposition of width `tw` with at most `n − tw` bags.
- `unrooted`: a valid rooted decomposition is one in the usual form. So `width_needed`: none has only bags of `tw`
  blocks or fewer; and `program_needs_width`, the same for every decomposition the program may use.
- `program_in_few_merges`: on the graph that joins two blocks when a route or a threshold reads terms both move
  (`blockGraph`), the program of `Veil.AdviceTree` gives the advice exactly, in at most `(n − tw − 1) ℓ^(tw + 1)`
  merges, fewer than `n ℓ^(tw + 1)`.
- `program_in_steps`: the same in steps, those inside a merge included (`Veil.StepCounts.decomp_steps`): at most
  `ℓ^(tw + 1) (n + E + 9 n P²)`, with `E` the steps to evaluate every route and threshold once.

Letters: `β` the blocks, `n` of them; `I` the nodes of a tree; `B i` the bag at the node `i`; `T` a rooted
decomposition (`AdviceTree.Decomp`); `S` a circumstance (`AdviceTree.Circumstance`); `ℓ` the most levels of a block.
Finding a tree decomposition of least width is not counted: the text counts the program, given one. The controls are in
`Veil.FewBagsControls`.
-/

open Finset

namespace Veil.FewBags

open Veil.AdviceTree (Decomp Circumstance)

variable {β : Type*} [DecidableEq β]

/-! ### Rooted decompositions -/

/-- (helper) A bag with any finite family of trees below it: valid when each tree is, when each tree has in its root's
bag the blocks it shares with the bag, and when any two trees share only blocks of the bag. -/
theorem gather {κ : Type*} [Fintype κ] (V : Finset β) (d : κ → Decomp β) (hd : ∀ k, (d k).Valid)
    (hV : ∀ k, ∀ b ∈ V, b ∈ (d k).down → b ∈ (d k).bag)
    (hsep : ∀ k l, k ≠ l → ∀ b ∈ (d k).down, b ∈ (d l).down → b ∈ V) :
    ∃ T : Decomp β, T.Valid ∧ T.bag = V ∧ (∀ b, b ∈ T.down ↔ b ∈ V ∨ ∃ k, b ∈ (d k).down) ∧
      (∀ C, T.Holds C ↔ C ⊆ V ∨ ∃ k, (d k).Holds C) ∧ (∀ w, T.Within w ↔ #V ≤ w ∧ ∀ k, (d k).Within w) ∧
      T.size = 1 + ∑ k, (d k).size := by
  let e := (Fintype.equivFin κ).symm
  refine ⟨.node V (Fintype.card κ) fun i => d (e i), ⟨fun i => hd _, fun i => hV _, fun i j hij =>
    hsep _ _ (e.injective.ne hij)⟩, rfl, fun b => ?_, fun C => ?_, fun w => ?_, ?_⟩
  · simp only [Decomp.down, mem_union, mem_biUnion, mem_univ, true_and]
    exact or_congr_right ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨k, h⟩ => ⟨e.symm k, by rwa [e.apply_symm_apply]⟩⟩
  · simp only [Decomp.Holds]
    exact or_congr_right ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨k, h⟩ => ⟨e.symm k, by rwa [e.apply_symm_apply]⟩⟩
  · simp only [Decomp.Within]
    exact and_congr_right fun _ =>
      ⟨fun h k => by have := h (e.symm k); rwa [e.apply_symm_apply] at this, fun h i => h _⟩
  · simp only [Decomp.size]
    rw [e.sum_comp fun k => (d k).size]

/-- **Few bags (Proposition 10.26(a), "with `O(n)` bags").** Every valid rooted decomposition `T` has another, valid,
with the same root bag and the same blocks, that holds every set of blocks `T` held, in bags of at most `w` blocks
whenever those of `T` were, with at most one bag more than the blocks outside the root's bag; so at most as many bags
as blocks when the root's bag is not empty. A bag that lies in the one above it adds nothing, and its children take
its place; every other bag brings a block that no bag above it has. -/
theorem few_bags (T : Decomp β) (hT : T.Valid) :
    ∃ T' : Decomp β, T'.Valid ∧ T'.bag = T.bag ∧ T'.down = T.down ∧ (∀ C, T.Holds C → T'.Holds C) ∧
      (∀ w, T.Within w → T'.Within w) ∧ T'.size ≤ 1 + #(T.down \ T.bag) ∧
      (T.bag.Nonempty → T'.size ≤ #T.down) := by
  suffices h : ∃ T' : Decomp β, T'.Valid ∧ T'.bag = T.bag ∧ T'.down = T.down ∧ (∀ C, T.Holds C → T'.Holds C) ∧
      (∀ w, T.Within w → T'.Within w) ∧ T'.size ≤ 1 + #(T.down \ T.bag) by
    obtain ⟨T', h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨T', h1, h2, h3, h4, h5, h6, fun hne => ?_⟩
    have h7 := card_sdiff_add_card_eq_card T.bag_subset
    have h8 := hne.card_pos
    omega
  induction T with
  | node V n ch ih =>
    obtain ⟨h1, h2, h3⟩ := hT
    -- what takes the place of the child `i`
    have key : ∀ i, ∃ (m : ℕ) (d : Fin m → Decomp β), (∀ k, (d k).Valid) ∧
        (∀ k, ∀ b ∈ V, b ∈ (d k).down → b ∈ (d k).bag) ∧
        (∀ k l, k ≠ l → ∀ b ∈ (d k).down, b ∈ (d l).down → b ∈ V) ∧ (∀ k, (d k).down ⊆ (ch i).down) ∧
        (∀ b ∈ (ch i).down, b ∈ V ∨ ∃ k, b ∈ (d k).down) ∧ (∀ C, (ch i).Holds C → C ⊆ V ∨ ∃ k, (d k).Holds C) ∧
        (∀ w, (ch i).Within w → ∀ k, (d k).Within w) ∧ ∑ k, (d k).size ≤ #((ch i).down \ V) := by
      intro i
      obtain ⟨T', g1, g2, g3, g4, g5, g6⟩ := ih i (h1 i)
      have hsub : (ch i).down \ (ch i).bag ⊆ (ch i).down \ V := fun b hb => by
        rw [mem_sdiff] at hb ⊢
        exact ⟨hb.1, fun hbV => hb.2 (h2 i b hbV hb.1)⟩
      by_cases hin : (ch i).bag ⊆ V
      · -- the child's bag adds nothing: its children take its place
        obtain ⟨V', m, d⟩ := T'
        obtain ⟨k1, k2, k3⟩ := g1
        have g2' : V' = (ch i).bag := g2
        refine ⟨m, d, k1, fun k b hb hk => ?_, fun k l hkl b hk hl => ?_, fun k b hb => ?_, fun b hb => ?_,
          fun C hC => ?_, fun w hw => (g5 w hw).2, ?_⟩
        · have hbi : b ∈ (ch i).down := by
            rw [← g3]; exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ k, hk⟩)
          exact k2 k b (g2' ▸ h2 i b hb hbi) hk
        · exact hin (g2' ▸ k3 k l hkl b hk hl)
        · rw [← g3]; exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ k, hb⟩)
        · rw [← g3] at hb
          rcases mem_union.1 hb with h | h
          · exact Or.inl (hin (g2' ▸ h))
          · obtain ⟨k, -, hk⟩ := mem_biUnion.1 h
            exact Or.inr ⟨k, hk⟩
        · rcases g4 C hC with h | h
          · exact Or.inl (h.trans (by rw [g2']; exact_mod_cast hin))
          · exact Or.inr h
        · have h4 := card_le_card hsub
          simp only [Decomp.size] at g6
          omega
      · -- the child's bag has a block of its own: the child stays
        obtain ⟨b, hb, hbV⟩ := not_subset.1 hin
        refine ⟨1, fun _ => T', fun _ => g1, fun _ b hb hk => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl,
          fun _ => g3.le, fun b hb => Or.inr ⟨0, g3 ▸ hb⟩, fun C hC => Or.inr ⟨0, g4 C hC⟩, fun w hw _ => g5 w hw, ?_⟩
        · rw [g2]; rw [g3] at hk; exact h2 i b hb hk
        · have h4 : #((ch i).down \ (ch i).bag) < #((ch i).down \ V) := card_lt_card <| by
            refine (ssubset_iff_of_subset hsub).2 ⟨b, mem_sdiff.2 ⟨(ch i).bag_subset hb, hbV⟩, fun h => ?_⟩
            exact (mem_sdiff.1 h).2 hb
          rw [univ_unique, sum_singleton]
          dsimp only
          omega
    choose m d k1 k2 k3 k4 k5 k6 k7 k8 using key
    obtain ⟨T', t1, t2, t3, t4, t5, t6⟩ := gather V (fun q : Σ i, Fin (m i) => d q.1 q.2) (fun q => k1 _ _)
      (fun q => k2 _ _) fun q q' hne b hb hb' => by
        obtain ⟨i, k⟩ := q
        obtain ⟨j, l⟩ := q'
        by_cases hij : i = j
        · subst hij
          exact k3 i k l (fun h => hne (by rw [h])) b hb hb'
        · exact h3 i j hij b (k4 i k hb) (k4 j l hb')
    refine ⟨T', t1, t2, ?_, fun C hC => (t4 C).2 ?_, fun w hw => (t5 w).2 ⟨hw.1, fun q => k7 _ w (hw.2 q.1) q.2⟩, ?_⟩
    · ext b
      rw [t3]
      simp only [Decomp.down, mem_union, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro (h | ⟨q, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨q.1, k4 _ _ h⟩
      · rintro (h | ⟨i, h⟩)
        · exact Or.inl h
        · exact (k5 i b h).imp_right fun ⟨k, hk⟩ => ⟨⟨i, k⟩, hk⟩
    · rcases hC with h | ⟨i, h⟩
      · exact Or.inl h
      · exact (k6 i C h).imp_right fun ⟨k, hk⟩ => ⟨⟨i, k⟩, hk⟩
    · have h4 : (Decomp.node V n ch).down \ (Decomp.node V n ch).bag = univ.biUnion fun i => (ch i).down \ V := by
        ext b
        simp only [Decomp.down, Decomp.bag, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨h | ⟨i, h⟩, hb⟩
          · exact absurd h hb
          · exact ⟨i, h, hb⟩
        · rintro ⟨i, h, hb⟩
          exact ⟨Or.inr ⟨i, h⟩, hb⟩
      rw [t6, h4, card_biUnion fun i _ j _ hij => disjoint_left.2 fun b hb hb' =>
        (mem_sdiff.1 hb).2 (h3 i j hij b (mem_sdiff.1 hb).1 (mem_sdiff.1 hb').1), Fintype.sum_sigma]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => k8 i) 1

/-- **At most as many bags as blocks (Proposition 10.26(a)).** With the root's bag free as well, every valid rooted
decomposition has another, valid, on the same blocks, that holds what it held in bags no larger, with at most one bag
a block (and one bag when there is no block at all). -/
theorem bags_le_blocks (T : Decomp β) (hT : T.Valid) :
    ∃ T' : Decomp β, T'.Valid ∧ T'.down = T.down ∧ (∀ C, T.Holds C → T'.Holds C) ∧
      (∀ w, T.Within w → T'.Within w) ∧ T'.size ≤ max 1 #T.down := by
  obtain ⟨T', h1, h2, h3, h4, h5, h6, h7⟩ := few_bags T hT
  by_cases hne : T.bag.Nonempty
  · exact ⟨T', h1, h3, h4, h5, le_max_of_le_right (h7 hne)⟩
  · -- the root's bag is empty: its first child takes its place, with the others below it
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sdiff_empty] at h6
    obtain ⟨V, k, ch⟩ := T'
    have hV : V = ∅ := h2.trans hne
    subst hV
    obtain ⟨g1, g2, g3⟩ := h1
    cases k with
    | zero => exact ⟨.node ∅ 0 ch, ⟨g1, g2, g3⟩, h3, h4, h5, by simp [Decomp.size]⟩
    | succ k =>
      have hsep : ∀ j : Fin k, ∀ b ∈ (ch 0).down, b ∉ (ch j.succ).down := fun j b hb hb' =>
        notMem_empty b (g3 0 j.succ (Fin.succ_ne_zero j).symm b hb hb')
      have hdown : ∀ b, b ∈ T.down ↔ ∃ i, b ∈ (ch i).down := fun b => by
        rw [← h3]; simp [Decomp.down]
      have hsize : (ch 0).size + ∑ j : Fin k, (ch j.succ).size ≤ #T.down := by
        simp only [Decomp.size, Fin.sum_univ_succ] at h6; omega
      have h0 := g1 0
      have h4' : ∀ C, T.Holds C → (ch 0).Holds C ∨ ∃ j : Fin k, (ch j.succ).Holds C := fun C hC => by
        rcases h4 C hC with h | ⟨i, h⟩
        · refine Or.inl ?_
          cases ch 0
          exact Or.inl (h.trans (by simp))
        · have h' : ∃ i, (ch i).Holds C := ⟨i, h⟩
          exact Fin.exists_fin_succ.1 h'
      have h5' : ∀ w, T.Within w → (ch 0).Within w ∧ ∀ j : Fin k, (ch j.succ).Within w := fun w hw =>
        ⟨(h5 w hw).2 0, fun j => (h5 w hw).2 _⟩
      simp only [Fin.exists_fin_succ] at hdown
      generalize ch 0 = T₀ at *
      obtain ⟨V₀, m, d⟩ := T₀
      obtain ⟨k1, k2, k3⟩ := h0
      have hd : ∀ i b, b ∈ (d i).down → b ∈ (Decomp.node V₀ m d).down := fun i b hb =>
        mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, hb⟩)
      obtain ⟨T'', t1, -, t3, t4, t5, t6⟩ := gather V₀ (Sum.elim d fun j : Fin k => ch j.succ)
        (by rintro (i | j); exacts [k1 i, g1 _])
        (by
          rintro (i | j) b hb hb'
          · exact k2 i b hb hb'
          · exact absurd hb' (hsep j b (mem_union_left _ hb)))
        (by
          rintro (i | j) (i' | j') hne b hb hb'
          · exact k3 i i' (fun h => hne (by rw [h])) b hb hb'
          · exact absurd hb' (hsep j' b (hd i b hb))
          · exact absurd hb (hsep j b (hd i' b hb'))
          · exact absurd (g3 j.succ j'.succ (fun h => hne (by rw [Fin.succ_injective _ h])) b hb hb') (notMem_empty b))
      refine ⟨T'', t1, ?_, fun C hC => (t4 C).2 ?_, fun w hw => (t5 w).2 ?_, ?_⟩
      · ext b
        rw [t3, hdown]
        simp only [Decomp.down, mem_union, mem_biUnion, mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr,
          or_assoc]
      · simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, ← or_assoc]
        exact h4' C hC
      · obtain ⟨h7, h8⟩ := h5' w hw
        exact ⟨h7.1, by rintro (i | j); exacts [h7.2 i, h8 j]⟩
      · rw [t6, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        simp only [Decomp.size] at hsize
        exact le_max_of_le_right (by omega)

/-! ### From a tree to a rooted decomposition -/

section Trees

variable {I : Type*}

/-- (definition) Two nodes joined in `H` whose bags both hold the block `b`. -/
def holding (H : SimpleGraph I) (B : I → Finset β) (b : β) : SimpleGraph I where
  Adj i k := H.Adj i k ∧ b ∈ B i ∧ b ∈ B k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- (definition) **A tree decomposition of a graph `G` on the blocks**, in the usual form: a tree `H` whose nodes `i`
have bags `B i`; every block is in a bag, every two joined blocks are in a bag together, and the nodes whose bags hold
a block are connected in the tree. -/
structure TreeDecomposition (G : SimpleGraph β) (H : SimpleGraph I) (B : I → Finset β) : Prop where
  /-- the nodes form a tree -/
  tree : H.IsTree
  /-- every block is in a bag -/
  blocks : ∀ b, ∃ i, b ∈ B i
  /-- two joined blocks are in a bag together -/
  joined : ∀ b c, G.Adj b c → ∃ i, b ∈ B i ∧ c ∈ B i
  /-- the nodes whose bags hold a block are connected in the tree -/
  together : ∀ b, (H.induce {i | b ∈ B i}).Preconnected

/-- (helper) A way that may use one edge more: it does not need it, or it crosses it one way or the other. -/
theorem split_way {H H' : SimpleGraph I} {r u : I}
    (h : ∀ x y, H.Adj x y → H'.Adj x y ∨ (x = r ∧ y = u) ∨ (x = u ∧ y = r))
    {i k : I} (hik : H.Reachable i k) :
    H'.Reachable i k ∨ (H'.Reachable i r ∧ H'.Reachable u k) ∨ (H'.Reachable i u ∧ H'.Reachable r k) := by
  obtain ⟨p⟩ := hik
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | cons hadj _ ih =>
    rcases h _ _ hadj with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := h1.reachable
      exact ih.imp h2.trans (Or.imp (fun h3 => ⟨h2.trans h3.1, h3.2⟩) fun h3 => ⟨h2.trans h3.1, h3.2⟩)
    · rcases ih with h3 | h3 | h3
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h3⟩)
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h3.2⟩)
      · exact Or.inl h3.2
    · rcases ih with h3 | h3 | h3
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h3⟩)
      · exact Or.inl h3.2
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h3.2⟩)

omit [DecidableEq β] in
/-- (helper) Along nodes that hold a block, the block is kept. -/
theorem holding_back {H : SimpleGraph I} {B : I → Finset β} {b : β} {i k : I} (h : (holding H B b).Reachable i k)
    (hk : b ∈ B k) : b ∈ B i := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact hk
  | cons hadj _ => exact hadj.2.1

/-- **A tree of bags can be rooted at any node (Proposition 10.26(a), "rooted").** Let bags `B i` stand at the nodes of
a finite graph `H` without cycles, and let any two nodes that hold a block and are linked at all be linked through
nodes that hold it. From any node `r` there is a valid rooted decomposition with the bag of `r` at the root, whose
blocks are those of the nodes linked to `r`, which holds each of their bags, in bags no larger. -/
theorem rooted [Finite I] (H : SimpleGraph I) (hH : H.IsAcyclic) (B : I → Finset β)
    (hB : ∀ b i k, b ∈ B i → b ∈ B k → H.Reachable i k → (holding H B b).Reachable i k) (r : I) :
    ∃ T : Decomp β, T.Valid ∧ T.bag = B r ∧ (∀ b, b ∈ T.down ↔ ∃ i, H.Reachable r i ∧ b ∈ B i) ∧
      (∀ i, H.Reachable r i → T.Holds (B i)) ∧ ∀ w, (∀ i, #(B i) ≤ w) → T.Within w := by
  classical
  induction H using WellFoundedLT.induction generalizing r with
  | _ H ih =>
    by_cases hu : ∃ u, H.Adj r u
    · obtain ⟨u, hu⟩ := hu
      set H' := H.deleteEdges {s(r, u)} with hH'
      have hle : H' ≤ H := H.deleteEdges_le _
      have hlt : H' < H := lt_of_le_of_ne hle fun h => by
        have h1 : H'.Adj r u := h ▸ hu
        rw [hH', SimpleGraph.deleteEdges_adj] at h1
        exact h1.2 rfl
      have hbr : ¬ H'.Reachable r u :=
        SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hH hu)
      have hsp : ∀ x y, H.Adj x y → H'.Adj x y ∨ (x = r ∧ y = u) ∨ (x = u ∧ y = r) := fun x y hxy => by
        by_cases h : s(x, y) = s(r, u)
        · exact Or.inr (by simpa using h)
        · exact Or.inl (SimpleGraph.deleteEdges_adj.2 ⟨hxy, h⟩)
      have hsp' : ∀ b x y, (holding H B b).Adj x y →
          (holding H' B b).Adj x y ∨ (x = r ∧ y = u) ∨ (x = u ∧ y = r) := fun b x y hxy =>
        (hsp x y hxy.1).imp_left fun h => ⟨h, hxy.2⟩
      have hle' : ∀ b, holding H' B b ≤ H' := fun b x y h => h.1
      have hB' : ∀ b i k, b ∈ B i → b ∈ B k → H'.Reachable i k → (holding H' B b).Reachable i k := by
        intro b i k hi hk hik
        rcases split_way (hsp' b) (hB b i k hi hk (hik.mono hle)) with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h
        · exact absurd (((h.mono (hle' b)).symm.trans hik).trans (h'.mono (hle' b)).symm) hbr
        · exact absurd (((h'.mono (hle' b)).trans hik.symm).trans (h.mono (hle' b))) hbr
      obtain ⟨T₁, a1, a2, a3, a4, a5⟩ := ih H' hlt (hH.anti hle) hB' r
      obtain ⟨T₂, b1, b2, b3, b4, b5⟩ := ih H' hlt (hH.anti hle) hB' u
      obtain ⟨V, n, ch⟩ := T₁
      obtain ⟨c1, c2, c3⟩ := a1
      have a2' : V = B r := a2
      subst a2'
      have hch : ∀ j b, b ∈ (ch j).down → b ∈ (Decomp.node (B r) n ch).down := fun j b hb =>
        mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ j, hb⟩)
      obtain ⟨T, t1, t2, t3, t4, t5, -⟩ := gather (B r) (fun q : Option (Fin n) => q.elim T₂ ch)
        (by rintro (_ | j); exacts [b1, c1 j])
        (by
          rintro (_ | j) b hb hb'
          · obtain ⟨i, hi, hbi⟩ := (b3 b).1 hb'
            change b ∈ T₂.bag
            rw [b2]
            rcases split_way (hsp' b) (hB b r i hb hbi (hu.reachable.trans (hi.mono hle))) with h | ⟨-, h⟩ | ⟨h, -⟩
            · exact absurd ((h.mono (hle' b)).trans hi.symm) hbr
            · exact holding_back h hbi
            · exact absurd (h.mono (hle' b)) hbr
          · exact c2 j b hb hb')
        (by
          have hx : ∀ j, ∀ b ∈ T₂.down, b ∈ (ch j).down → b ∈ B r := fun j b hb hb' => by
            obtain ⟨k, hk, hbk⟩ := (b3 b).1 hb
            obtain ⟨i, hi, hbi⟩ := (a3 b).1 (hch j b hb')
            have hik : H.Reachable i k := ((hi.mono hle).symm.trans hu.reachable).trans (hk.mono hle)
            rcases split_way (hsp' b) (hB b i k hbi hbk hik) with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact absurd ((hi.trans (h.mono (hle' b))).trans hk.symm) hbr
            · exact holding_back h.symm hbi
            · exact absurd (hi.trans (h.mono (hle' b))) hbr
          rintro (_ | j) (_ | l) hne b hb hb'
          · exact absurd rfl hne
          · exact hx l b hb hb'
          · exact hx j b hb' hb
          · exact c3 j l (fun h => hne (by rw [h])) b hb hb')
      have hreach : ∀ i, H.Reachable r i → H'.Reachable r i ∨ H'.Reachable u i := fun i hi => by
        rcases split_way hsp hi with h | ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hbr
      refine ⟨T, t1, t2, fun b => ?_, fun i hi => (t4 _).2 ?_, fun w hw => (t5 w).2 ⟨hw r, ?_⟩⟩
      · rw [t3]
        constructor
        · rintro (h | ⟨_ | j, h⟩)
          · exact ⟨r, SimpleGraph.Reachable.refl _, h⟩
          · obtain ⟨i, hi, hbi⟩ := (b3 b).1 h
            exact ⟨i, hu.reachable.trans (hi.mono hle), hbi⟩
          · obtain ⟨i, hi, hbi⟩ := (a3 b).1 (hch j b h)
            exact ⟨i, hi.mono hle, hbi⟩
        · rintro ⟨i, hi, hbi⟩
          rcases hreach i hi with h | h
          · rcases mem_union.1 ((a3 b).2 ⟨i, h, hbi⟩) with h1 | h1
            · exact Or.inl h1
            · obtain ⟨j, -, hj⟩ := mem_biUnion.1 h1
              exact Or.inr ⟨some j, hj⟩
          · exact Or.inr ⟨none, (b3 b).2 ⟨i, h, hbi⟩⟩
      · rcases hreach i hi with h | h
        · rcases a4 i h with h1 | ⟨j, h1⟩
          · exact Or.inl h1
          · exact Or.inr ⟨some j, h1⟩
        · exact Or.inr ⟨none, b4 i h⟩
      · rintro (_ | j)
        · exact b5 w hw
        · exact (a5 w hw).2 j
    · have h1 : ∀ i, H.Reachable r i → i = r := by
        rintro i ⟨p⟩
        cases p with
        | nil => rfl
        | cons h _ => exact absurd ⟨_, h⟩ hu
      refine ⟨.node (B r) 0 Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, rfl, fun b => ?_,
        fun i hi => ?_, fun w hw => ⟨hw r, fun i => i.elim0⟩⟩
      · simp only [Decomp.down, univ_eq_empty, biUnion_empty, union_empty]
        exact ⟨fun h => ⟨r, SimpleGraph.Reachable.refl _, h⟩, fun ⟨i, hi, h⟩ => h1 i hi ▸ h⟩
      · rw [h1 i hi]; exact Or.inl subset_rfl

omit [DecidableEq β] in
/-- (helper) In a tree decomposition two nodes whose bags hold a block are linked through nodes that hold it. -/
theorem TreeDecomposition.holding {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) (b : β) (i k : I) (hi : b ∈ B i) (hk : b ∈ B k) : (holding H B b).Reachable i k := by
  let φ : H.induce {i | b ∈ B i} →g FewBags.holding H B b := ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, x.2, y.2⟩⟩
  exact (h.together b ⟨i, hi⟩ ⟨k, hk⟩).map φ

/-- **Few bags, from the usual form (Proposition 10.26(a)).** A tree decomposition of a graph on `n` blocks, over any
finite tree and with bags of at most `w` blocks, gives from any node `r` a valid rooted one with the bag of `r` at the
root: it has every block, holds every block and every two joined blocks, has bags of at most `w` blocks, and has at
most `n + 1` bags less the blocks in the bag of `r`. -/
theorem few_bags_of_tree [Fintype β] [Finite I] {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) {w : ℕ} (hw : ∀ i, #(B i) ≤ w) (r : I) :
    ∃ T : Decomp β, T.Valid ∧ T.bag = B r ∧ T.down = univ ∧ (∀ b, T.Holds {b}) ∧ (∀ b c, G.Adj b c → T.Holds {b, c}) ∧
      T.Within w ∧ T.size + #(B r) ≤ Fintype.card β + 1 := by
  obtain ⟨T, a1, a2, a3, a4, a5⟩ := rooted H h.tree.isAcyclic B (fun b i k hi hk _ => h.holding b i k hi hk) r
  obtain ⟨T', b1, b2, b3, b4, b5, b6, -⟩ := few_bags T a1
  have hall : T.down = univ := eq_univ_of_forall fun b => by
    obtain ⟨i, hi⟩ := h.blocks b
    exact (a3 b).2 ⟨i, h.tree.connected.preconnected r i, hi⟩
  have hmono : ∀ {C C' : Set β}, C ⊆ C' → T'.Holds C' → T'.Holds C := fun {C C'} hC hh => by
    clear b1 b2 b3 b4 b5 b6
    induction T' with
    | node V n ch ih => exact hh.imp hC.trans fun ⟨i, hi⟩ => ⟨i, ih i hi⟩
  refine ⟨T', b1, b2.trans a2, b3.trans hall, fun b => ?_, fun b c hbc => ?_, b5 w (a5 w hw), ?_⟩
  · obtain ⟨i, hi⟩ := h.blocks b
    exact hmono (by simpa using hi) (b4 _ (a4 i (h.tree.connected.preconnected r i)))
  · obtain ⟨i, hi, hi'⟩ := h.joined b c hbc
    exact hmono (by simp [Set.insert_subset_iff, hi, hi']) (b4 _ (a4 i (h.tree.connected.preconnected r i)))
  · rw [hall, a2, ← compl_eq_univ_sdiff, card_compl] at b6
    have := card_le_univ (B r)
    omega

/-- (definition) The graph that joins every node but `r` to its parent. -/
def parents {I : Type*} (r : I) (par : I → I) : SimpleGraph I :=
  SimpleGraph.fromRel fun x y => x ≠ r ∧ par x = y

/-- (helper) A node other than `r` is joined to its parent. -/
theorem joined_up {I : Type*} {r : I} {par : I → I} {rk : I → ℕ} (hrk : ∀ x, x ≠ r → rk (par x) < rk x) (x : I)
    (hx : x ≠ r) : (parents r par).Adj x (par x) := by
  exact (SimpleGraph.fromRel_adj ..).2 ⟨fun h => (hrk x hx).ne (congrArg rk h.symm), Or.inl ⟨hx, rfl⟩⟩

/-- (helper) A graph in which every node but one has one parent, of lower rank, is a tree. -/
theorem tree_of_parents {I : Type*} (r : I) (par : I → I) (rk : I → ℕ) (hrk : ∀ x, x ≠ r → rk (par x) < rk x) :
    (parents r par).IsTree := by
  classical
  have hreach : ∀ n x, rk x = n → (parents r par).Reachable x r := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact hxr ▸ SimpleGraph.Reachable.refl _
      · exact (joined_up hrk x hxr).reachable.trans (ih _ (hx ▸ hrk x hxr) _ rfl)
  have : Nonempty I := ⟨r⟩
  refine ⟨⟨fun x y => (hreach _ x rfl).trans (hreach _ y rfl).symm⟩, fun v p hp => ?_⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image p.support.toFinset rk ⟨v, by simp⟩
  have hu' : u ∈ p.support := List.mem_toFinset.1 hu
  have hq := hp.rotate (u := u) hu'
  have hpar : ∀ y ∈ p.support, (parents r par).Adj u y → y = par u := fun y hy hadj => by
    rcases ((SimpleGraph.fromRel_adj ..).1 hadj).2 with h | ⟨h1, h2⟩
    · exact h.2.symm
    · have h3 := hrk y h1
      have h4 := hmax y (List.mem_toFinset.2 hy)
      rw [h2] at h3
      omega
  have hmem : ∀ y ∈ (p.rotate u hu').support, y ∈ p.support := fun y hy => by
    exact (p.mem_support_rotate_iff u hu').1 hy
  refine hq.snd_ne_penultimate ?_
  exact (hpar _ (hmem _ (SimpleGraph.Walk.getVert_mem_support _ _)) ((p.rotate u hu').adj_snd hq.not_nil)).trans
    (hpar _ (hmem _ (SimpleGraph.Walk.getVert_mem_support _ _)) ((p.rotate u hu').adj_penultimate hq.not_nil).symm).symm

/-- (helper) The nodes of a rooted decomposition, each with its parent, its depth, and its bag. For each block there
is a node `t`, the highest that holds it: every other node that holds it has a parent that holds it. -/
theorem nodes_of (T : Decomp β) (hT : T.Valid) :
    ∃ (I : Type) (_ : Finite I) (r : I) (par : I → I) (rk : I → ℕ) (B : I → Finset β),
      (∀ x, x ≠ r → rk (par x) < rk x) ∧ B r = T.bag ∧ (∀ i, B i ⊆ T.down) ∧
      (∀ C, T.Holds C → ∃ i, C ⊆ B i) ∧ (∀ w, T.Within w → ∀ i, #(B i) ≤ w) ∧
      ∀ b, ∃ t, ∀ x, b ∈ B x → x ≠ t → x ≠ r ∧ b ∈ B (par x) := by
  classical
  induction T with
  | node V n ch ih =>
    obtain ⟨h1, h2, h3⟩ := hT
    choose I hI r par rk B k1 k2 k3 k4 k5 k6 using fun i => ih i (h1 i)
    refine ⟨Option (Σ i, I i), inferInstance, none,
      fun q => q.elim none fun q => if q.2 = r q.1 then none else some ⟨q.1, par q.1 q.2⟩,
      fun q => q.elim 0 fun q => rk q.1 q.2 + 1, fun q => q.elim V fun q => B q.1 q.2, ?_, rfl, ?_, ?_, ?_, fun b => ?_⟩
    · rintro (_ | ⟨i, x⟩) hx
      · exact absurd rfl hx
      · by_cases h : x = r i
        · simp [h]
        · simpa [h] using k1 i x h
    · rintro (_ | ⟨i, x⟩) b hb
      · exact mem_union_left _ hb
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, k3 i x hb⟩)
    · rintro C (h | ⟨i, h⟩)
      · exact ⟨none, h⟩
      · obtain ⟨x, hx⟩ := k4 i C h
        exact ⟨some ⟨i, x⟩, hx⟩
    · rintro w ⟨hw, hw'⟩ (_ | ⟨i, x⟩)
      · exact hw
      · exact k5 i w (hw' i) x
    · by_cases hbV : b ∈ V
      · refine ⟨none, ?_⟩
        rintro (_ | ⟨i, x⟩) hb hx
        · exact absurd rfl hx
        · refine ⟨hx, ?_⟩
          by_cases h : x = r i
          · simpa [h] using hbV
          · have hbr : b ∈ B i (r i) := by rw [k2 i]; exact h2 i b hbV (k3 i x hb)
            obtain ⟨t, ht⟩ := k6 i b
            have htr : r i = t := by
              by_contra hne
              exact (ht (r i) hbr hne).1 rfl
            simpa [h] using (ht x hb (htr ▸ h)).2
      · by_cases hex : ∃ i, b ∈ (ch i).down
        · obtain ⟨i, hi⟩ := hex
          obtain ⟨t, ht⟩ := k6 i b
          refine ⟨some ⟨i, t⟩, ?_⟩
          rintro (_ | ⟨j, x⟩) hb hx
          · exact absurd hb hbV
          · by_cases hij : i = j
            · subst hij
              obtain ⟨g1, g2⟩ := ht x hb fun h => hx (by rw [h])
              exact ⟨Option.some_ne_none _, by simpa [g1] using g2⟩
            · exact absurd (h3 i j hij b hi (k3 j x hb)) hbV
        · refine ⟨none, ?_⟩
          rintro (_ | ⟨j, x⟩) hb hx
          · exact absurd hb hbV
          · exact absurd ⟨j, k3 j x hb⟩ hex

/-- **A rooted decomposition is a tree decomposition in the usual form.** If a valid `T` holds every block and every
two joined blocks, its bags stand at the nodes of a tree as `TreeDecomposition` asks. So the rooted form of
`Veil.AdviceTree` is neither narrower (`rooted`) nor wider than the usual one. -/
theorem unrooted (G : SimpleGraph β) (T : Decomp β) (hT : T.Valid) (h1 : ∀ b, T.Holds {b})
    (h2 : ∀ b c, G.Adj b c → T.Holds {b, c}) :
    ∃ (I : Type) (_ : Finite I) (H : SimpleGraph I) (B : I → Finset β), TreeDecomposition G H B ∧
      ∀ w, T.Within w → ∀ i, #(B i) ≤ w := by
  obtain ⟨I, hI, r, par, rk, B, k1, -, -, k4, k5, k6⟩ := nodes_of T hT
  refine ⟨I, hI, parents r par, B, ⟨tree_of_parents r par rk k1, fun b => ?_, fun b c hbc => ?_, fun b => ?_⟩, k5⟩
  · obtain ⟨i, hi⟩ := k4 _ (h1 b)
    exact ⟨i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := k4 _ (h2 b c hbc)
    exact ⟨i, by simpa [Set.insert_subset_iff] using hi⟩
  · obtain ⟨t, ht⟩ := k6 b
    have key : ∀ n (x : {i | b ∈ B i}), rk x.1 = n → ∃ h : b ∈ B t,
        ((parents r par).induce {i | b ∈ B i}).Reachable x ⟨t, h⟩ := fun n => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro ⟨x, hx⟩ hn
        by_cases hxt : x = t
        · subst hxt
          exact ⟨hx, SimpleGraph.Reachable.refl _⟩
        · obtain ⟨g1, g2⟩ := ht x hx hxt
          obtain ⟨h, hr⟩ := ih _ (hn ▸ k1 x g1) ⟨par x, g2⟩ rfl
          refine ⟨h, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
          exact joined_up k1 x g1
    intro x y
    obtain ⟨_, hx⟩ := key _ x rfl
    obtain ⟨_, hy⟩ := key _ y rfl
    exact hx.trans hy.symm

end Trees

/-! ### The treewidth -/

section Width

variable [Fintype β]

/-- (definition) **The treewidth of a graph on the blocks:** the least `w` for which it has a tree decomposition with
bags of at most `w + 1` blocks. -/
noncomputable def treewidth (G : SimpleGraph β) : ℕ :=
  sInf {w | ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (B : Fin m → Finset β), TreeDecomposition G H B ∧ ∀ i, #(B i) ≤ w + 1}

omit [DecidableEq β] in
/-- (helper) One bag with every block is a tree decomposition. -/
theorem one_bag (G : SimpleGraph β) : TreeDecomposition G (⊥ : SimpleGraph (Fin 1)) fun _ => univ := by
  refine ⟨⟨⟨fun i k => Subsingleton.elim i k ▸ SimpleGraph.Reachable.refl _⟩, fun i p hp => ?_⟩,
    fun b => ⟨0, mem_univ b⟩, fun b c _ => ⟨0, mem_univ b, mem_univ c⟩,
    fun b i k => Subsingleton.elim i k ▸ SimpleGraph.Reachable.refl _⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h _ => exact h.elim

omit [Fintype β] [DecidableEq β] in
/-- **The treewidth is at most the width of any tree decomposition** over any finite tree, whatever its nodes are. -/
theorem treewidth_le {I : Type*} [Finite I] {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) {w : ℕ} (hw : ∀ i, #(B i) ≤ w + 1) : treewidth G ≤ w := by
  have e := Finite.equivFin I
  let f : H.comap e.symm ≃g H := SimpleGraph.Iso.comap e.symm H
  refine Nat.sInf_le ⟨_, H.comap e.symm, fun i => B (e.symm i), ⟨f.isTree_iff.2 h.tree, fun b => ?_, fun b c hbc => ?_,
    fun b => ?_⟩, fun i => hw _⟩
  · obtain ⟨i, hi⟩ := h.blocks b
    exact ⟨e i, by rwa [e.symm_apply_apply]⟩
  · obtain ⟨i, hi⟩ := h.joined b c hbc
    exact ⟨e i, by rwa [e.symm_apply_apply]⟩
  · let g : H.induce {i | b ∈ B i} →g (H.comap e.symm).induce {i | b ∈ B (e.symm i)} :=
      ⟨fun x => ⟨e x.1, by rw [Set.mem_ofPred_eq, e.symm_apply_apply]; exact x.2⟩, fun {x y} hxy => by simpa using hxy⟩
    exact (h.together b).map g fun x => ⟨⟨e.symm x.1, x.2⟩, Subtype.ext (e.apply_symm_apply _)⟩

omit [DecidableEq β] in
/-- **The treewidth is the width of a tree decomposition**, one of whose bags has `tw + 1` blocks when there is a block
(Proposition 10.26(a), "Take a tree decomposition of width `tw`"). -/
theorem treewidth_attained [Nonempty β] (G : SimpleGraph β) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (B : Fin m → Finset β), TreeDecomposition G H B ∧
      (∀ i, #(B i) ≤ treewidth G + 1) ∧ ∃ i, #(B i) = treewidth G + 1 := by
  have hne : {w | ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (B : Fin m → Finset β),
      TreeDecomposition G H B ∧ ∀ i, #(B i) ≤ w + 1}.Nonempty :=
    ⟨Fintype.card β, 1, ⊥, fun _ => univ, one_bag G, fun _ => Nat.le_succ _⟩
  obtain ⟨m, H, B, h, hw⟩ := Nat.sInf_mem hne
  refine ⟨m, H, B, h, hw, ?_⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ i, #(B i) ≤ treewidth G := fun i => Nat.lt_succ_iff.1 (lt_of_le_of_ne (hw i) (hno i))
  obtain ⟨i, hi⟩ := h.blocks (Classical.arbitrary β)
  have hpos : 1 ≤ treewidth G := (card_pos.2 ⟨_, hi⟩).trans_le (hlt i)
  have hle : treewidth G ≤ treewidth G - 1 :=
    treewidth_le h fun i => (hlt i).trans (by omega)
  omega

/-- **A rooted tree decomposition of width `tw` with at most `n − tw` bags (Proposition 10.26(a)).** So a graph on
`n ≥ 1` blocks has one with at most `n` bags, which is the text's `O(n)`. It has every block, and it holds every block
and every two joined blocks in bags of at most `tw + 1`. -/
theorem graph_few_bags [Nonempty β] (G : SimpleGraph β) :
    ∃ T : Decomp β, T.Valid ∧ T.down = univ ∧ (∀ b, T.Holds {b}) ∧ (∀ b c, G.Adj b c → T.Holds {b, c}) ∧
      T.Within (treewidth G + 1) ∧ T.size + treewidth G ≤ Fintype.card β := by
  obtain ⟨m, H, B, h, hw, r, hr⟩ := treewidth_attained G
  obtain ⟨T, h1, -, h3, h4, h5, h6, h7⟩ := few_bags_of_tree h hw r
  exact ⟨T, h1, h3, h4, h5, h6, by omega⟩

omit [Fintype β] in
/-- (helper) A block of the tree is held by some bag. -/
theorem holds_of_down (T : Decomp β) {b : β} (h : b ∈ T.down) : T.Holds {b} := by
  induction T with
  | node V n ch ih =>
    rcases mem_union.1 h with h | h
    · exact Or.inl (by simpa using h)
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      exact Or.inr ⟨i, ih i hi⟩

/-- **No rooted decomposition is narrower than the treewidth.** A valid `T` on every block that holds every two joined
blocks has a bag of at least `tw + 1` blocks: if its bags have at most `w` blocks, then `tw + 1 ≤ w`. -/
theorem width_needed [Nonempty β] (G : SimpleGraph β) (T : Decomp β) (hT : T.Valid) (hall : T.down = univ)
    (h2 : ∀ b c, G.Adj b c → T.Holds {b, c}) {w : ℕ} (hw : T.Within w) : treewidth G + 1 ≤ w := by
  obtain ⟨I, hI, H, B, h, h3⟩ := unrooted G T hT (fun b => holds_of_down T (hall ▸ mem_univ b)) h2
  obtain ⟨i, hi⟩ := h.blocks (Classical.arbitrary β)
  have h4 : 1 ≤ w := (card_pos.2 ⟨_, hi⟩).trans_le (h3 w hw i)
  have h5 : treewidth G ≤ w - 1 := treewidth_le h fun i => (h3 w hw i).trans (by omega)
  omega

end Width

/-! ### The merges of the program -/

section Program

variable {τ R K X : Type*} {W : τ → Type*} {M : Type*} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M]

omit [DecidableEq β] in
/-- (definition) **The graph of blocks of Proposition 10.26(a):** it joins two blocks when a route, or a threshold,
reads terms both move. A class counted by its worst route is one route. -/
def blockGraph (S : Circumstance β τ R K X W M) : SimpleGraph β where
  Adj b c := b ≠ c ∧ ((∃ r, b ∈ S.movers (S.reads r) ∧ c ∈ S.movers (S.reads r)) ∨
    ∃ k, b ∈ S.movers (S.treads k) ∧ c ∈ S.movers (S.treads k))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun ⟨r, h⟩ => ⟨r, h.symm⟩) fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype R] [Fintype β] (S : Circumstance β τ R K X W M) [IsOrderedAddMonoid M]

/-- **The program in few merges (Proposition 10.26(a)).** Let the graph of the `n ≥ 1` blocks have treewidth `tw`, and
let each block have at most `ℓ ≥ 1` levels. There is a tree decomposition of width `tw` on which the program is exact:
for every budget closed downward its table at the root, with the bound of the routes no block moves added once, is the
set of least pairs of cost and bound over every admissible configuration, as in `AdviceTree.Circumstance.program_exact`,
whose premise on the thresholds no block moves is kept. Its merges, one for each child at each choice of a bag's
levels, with `tw + 1` times `ℓ^(tw + 1)` added, are at most `n ℓ^(tw + 1)`: so at most `(n − tw − 1) ℓ^(tw + 1)`. -/
theorem program_in_few_merges [Finite X] [Nonempty X] [Nonempty β] (hU : S.UnmovedMet) {l : ℕ} (hl : 1 ≤ l)
    (hopts : ∀ b, (S.opts b).ncard ≤ l) :
    ∃ T : Decomp β, T.Valid ∧ T.down = univ ∧ T.Within (treewidth (blockGraph S) + 1) ∧
      T.size + treewidth (blockGraph S) ≤ Fintype.card β ∧
      T.merges (fun V => Nat.card ((b : V) → S.opts b)) + (treewidth (blockGraph S) + 1) *
        l ^ (treewidth (blockGraph S) + 1) ≤ Fintype.card β * l ^ (treewidth (blockGraph S) + 1) ∧
      ∀ Bud : Set M, IsLowerSet Bud → ∀ σ : β → X, (fun p => (p.1, p.2 + S.unmoved)) '' S.table Bud T ∅ σ =
        Decompose.front ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := graph_few_bags (blockGraph S)
  have hpair : ∀ b c, ((∃ r, b ∈ S.movers (S.reads r) ∧ c ∈ S.movers (S.reads r)) ∨
      ∃ k, b ∈ S.movers (S.treads k) ∧ c ∈ S.movers (S.treads k)) → T.Holds {b, c} := fun b c h => by
    by_cases hbc : b = c
    · subst hbc
      simpa using h3 b
    · exact h4 b c ⟨hbc, h⟩
  refine ⟨T, h1, h2, h5, h6, ?_, fun Bud hBud σ => S.program_exact hU hBud T h1 h2
    (fun r b hb c hc => hpair b c (Or.inl ⟨r, hb, hc⟩)) (fun k b hb c hc => hpair b c (Or.inr ⟨k, hb, hc⟩)) σ⟩
  have h7 := (S.program_merges hl hopts T h5).2
  generalize l ^ (treewidth (blockGraph S) + 1) = L at *
  have h8 := Nat.mul_le_mul_right L h6
  rw [add_mul] at h8 ⊢
  omega

omit [Fintype R] [IsOrderedAddMonoid M] in
/-- **The table the program cannot avoid (after Proposition 10.26, on the catalog: "the dynamic program of (a) needs a
table over at least `191` of the `233` blocks at once").** Whatever rooted decomposition meets the premises of
`AdviceTree.Circumstance.program_exact`, some bag of it has at least `tw + 1` blocks, for the treewidth `tw` of the
graph of blocks: if its bags have at most `w` blocks, then `tw + 1 ≤ w`. -/
theorem program_needs_width [Nonempty β] (T : Decomp β) (hT : T.Valid) (hall : T.down = univ)
    (hr : ∀ r, ∀ b ∈ S.movers (S.reads r), ∀ c ∈ S.movers (S.reads r), T.Holds {b, c})
    (hk : ∀ k, ∀ b ∈ S.movers (S.treads k), ∀ c ∈ S.movers (S.treads k), T.Holds {b, c}) {w : ℕ} (hw : T.Within w) :
    treewidth (blockGraph S) + 1 ≤ w := by
  refine width_needed (blockGraph S) T hT hall (fun b c h => ?_) hw
  exact h.2.elim (fun ⟨r, hb, hc⟩ => hr r b hb c hc) fun ⟨k, hb, hc⟩ => hk k b hb c hc

end Program

/-! ### The program in steps -/

section Steps
open AdviceTree
open scoped Pointwise
variable {β τ R K X M : Type} {W : τ → Type} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M] [DecidableEq M] [DecidableLE M] [Fintype R] [Fintype β] [DecidableEq β]
  [IsOrderedAddMonoid M] (S : Circumstance β τ R K X W M) (Bud : Set M)

/-- **The advice in `O(n ℓ^(tw + 1) P²)` steps, besides the evaluation of the routes (Proposition 10.26(a)).** Let the
graph of the `n ≥ 1` blocks have treewidth `tw`, let each block have at most `ℓ ≥ 1` levels, and let the budget allow
`P` costs of one resource, on the list `Q`. Let the route `r` take `e r` steps to evaluate at given levels, and the
threshold `k` take `e' k`. There is a tree decomposition of width `tw` with at most `n` bags on which the program of
`Veil.StepCounts` gives the set of least pairs of cost and bound over every admissible configuration, in at most
`ℓ^(tw + 1) (n + ∑ e r + ∑ e' k + 9 n P²)` steps. -/
theorem program_in_steps [Fintype K] [DecidableEq X] [Finite X] [Nonempty β] (e : R → ℕ) (e' : K → ℕ) {Q : List M}
    (x₀ : X) (lev : β → Finset X) (hlev : ∀ b, (lev b : Set X) = S.opts b) (hBud : IsLowerSet Bud)
    (hQ0 : ∀ c ∈ Q, 0 ≤ c) (hQz : 0 ∈ Q) (hQ1 : ∀ b, ∀ x ∈ S.opts b, S.cost b x ∈ Bud → S.cost b x ∈ Q)
    (hQ2 : ∀ c ∈ Q, ∀ c' ∈ Q, c + c' ∈ Bud → c + c' ∈ Q) {l : ℕ} (hl : 1 ≤ l) (hcard : ∀ b, (lev b).card ≤ l)
    (hU : S.UnmovedMet) :
    ∃ T : Decomp β, T.Valid ∧ T.Within (treewidth (blockGraph S) + 1) ∧ T.size ≤ Fintype.card β ∧
      (StepCounts.decompRun S Bud 3 1 2 (StepCounts.bagSteps S e e') Q x₀ lev T ∅).steps ≤
        l ^ (treewidth (blockGraph S) + 1) *
          (Fintype.card β + ∑ r, e r + ∑ k, e' k + 9 * Fintype.card β * Q.length ^ 2) ∧
      ∀ σ : β → X, (fun p => (p.1, p.2 + S.unmoved)) ''
          StepCounts.pts ((StepCounts.decompRun S Bud 3 1 2 (StepCounts.bagSteps S e e') Q x₀ lev T ∅).val σ) =
        Decompose.front ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := graph_few_bags (blockGraph S)
  have hpair : ∀ b c, ((∃ r, b ∈ S.movers (S.reads r) ∧ c ∈ S.movers (S.reads r)) ∨
      ∃ k, b ∈ S.movers (S.treads k) ∧ c ∈ S.movers (S.treads k)) → T.Holds {b, c} := fun b c h => by
    by_cases hbc : b = c
    · subst hbc
      simpa using h3 b
    · exact h4 b c ⟨hbc, h⟩
  have h7 := fun σ => StepCounts.decomp_steps S Bud e e' x₀ lev hlev hBud hQ0 hQz hQ1 hQ2 hl hcard T h1 h5 h2 hU
    (fun r b hb c hc => hpair b c (Or.inl ⟨r, hb, hc⟩)) (fun k b hb c hc => hpair b c (Or.inr ⟨k, hb, hc⟩)) σ
  refine ⟨T, h1, h5, by omega, (h7 fun _ => x₀).2.trans (Nat.mul_le_mul_left _ ?_), fun σ => (h7 σ).1⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (by omega))) _

end Steps

end Veil.FewBags
