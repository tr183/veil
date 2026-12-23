/-
veil: release 57, the bags of a tree decomposition (Proposition 10.26(a)).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/FewBags.lean` repeats every statement word for word.
Helper lemmas carry docstrings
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
  sorry

/-- **Few bags (Proposition 10.26(a), "with `O(n)` bags").** Every valid rooted decomposition `T` has another, valid,
with the same root bag and the same blocks, that holds every set of blocks `T` held, in bags of at most `w` blocks
whenever those of `T` were, with at most one bag more than the blocks outside the root's bag; so at most as many bags
as blocks when the root's bag is not empty. A bag that lies in the one above it adds nothing, and its children take
its place; every other bag brings a block that no bag above it has. -/
theorem few_bags (T : Decomp β) (hT : T.Valid) :
    ∃ T' : Decomp β, T'.Valid ∧ T'.bag = T.bag ∧ T'.down = T.down ∧ (∀ C, T.Holds C → T'.Holds C) ∧
      (∀ w, T.Within w → T'.Within w) ∧ T'.size ≤ 1 + #(T.down \ T.bag) ∧
      (T.bag.Nonempty → T'.size ≤ #T.down) := by
  sorry

/-- **At most as many bags as blocks (Proposition 10.26(a)).** With the root's bag free as well, every valid rooted
decomposition has another, valid, on the same blocks, that holds what it held in bags no larger, with at most one bag
a block (and one bag when there is no block at all). -/
theorem bags_le_blocks (T : Decomp β) (hT : T.Valid) :
    ∃ T' : Decomp β, T'.Valid ∧ T'.down = T.down ∧ (∀ C, T.Holds C → T'.Holds C) ∧
      (∀ w, T.Within w → T'.Within w) ∧ T'.size ≤ max 1 #T.down := by
  sorry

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
  sorry

omit [DecidableEq β] in
/-- (helper) Along nodes that hold a block, the block is kept. -/
theorem holding_back {H : SimpleGraph I} {B : I → Finset β} {b : β} {i k : I} (h : (holding H B b).Reachable i k)
    (hk : b ∈ B k) : b ∈ B i := by
  sorry

/-- **A tree of bags can be rooted at any node (Proposition 10.26(a), "rooted").** Let bags `B i` stand at the nodes of
a finite graph `H` without cycles, and let any two nodes that hold a block and are linked at all be linked through
nodes that hold it. From any node `r` there is a valid rooted decomposition with the bag of `r` at the root, whose
blocks are those of the nodes linked to `r`, which holds each of their bags, in bags no larger. -/
theorem rooted [Finite I] (H : SimpleGraph I) (hH : H.IsAcyclic) (B : I → Finset β)
    (hB : ∀ b i k, b ∈ B i → b ∈ B k → H.Reachable i k → (holding H B b).Reachable i k) (r : I) :
    ∃ T : Decomp β, T.Valid ∧ T.bag = B r ∧ (∀ b, b ∈ T.down ↔ ∃ i, H.Reachable r i ∧ b ∈ B i) ∧
      (∀ i, H.Reachable r i → T.Holds (B i)) ∧ ∀ w, (∀ i, #(B i) ≤ w) → T.Within w := by
  sorry

omit [DecidableEq β] in
/-- (helper) In a tree decomposition two nodes whose bags hold a block are linked through nodes that hold it. -/
theorem TreeDecomposition.holding {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) (b : β) (i k : I) (hi : b ∈ B i) (hk : b ∈ B k) : (holding H B b).Reachable i k := by
  sorry

/-- **Few bags, from the usual form (Proposition 10.26(a)).** A tree decomposition of a graph on `n` blocks, over any
finite tree and with bags of at most `w` blocks, gives from any node `r` a valid rooted one with the bag of `r` at the
root: it has every block, holds every block and every two joined blocks, has bags of at most `w` blocks, and has at
most `n + 1` bags less the blocks in the bag of `r`. -/
theorem few_bags_of_tree [Fintype β] [Finite I] {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) {w : ℕ} (hw : ∀ i, #(B i) ≤ w) (r : I) :
    ∃ T : Decomp β, T.Valid ∧ T.bag = B r ∧ T.down = univ ∧ (∀ b, T.Holds {b}) ∧ (∀ b c, G.Adj b c → T.Holds {b, c}) ∧
      T.Within w ∧ T.size + #(B r) ≤ Fintype.card β + 1 := by
  sorry

/-- (definition) The graph that joins every node but `r` to its parent. -/
def parents {I : Type*} (r : I) (par : I → I) : SimpleGraph I :=
  SimpleGraph.fromRel fun x y => x ≠ r ∧ par x = y

/-- (helper) A node other than `r` is joined to its parent. -/
theorem joined_up {I : Type*} {r : I} {par : I → I} {rk : I → ℕ} (hrk : ∀ x, x ≠ r → rk (par x) < rk x) (x : I)
    (hx : x ≠ r) : (parents r par).Adj x (par x) := by
  sorry

/-- (helper) A graph in which every node but one has one parent, of lower rank, is a tree. -/
theorem tree_of_parents {I : Type*} (r : I) (par : I → I) (rk : I → ℕ) (hrk : ∀ x, x ≠ r → rk (par x) < rk x) :
    (parents r par).IsTree := by
  sorry

/-- (helper) The nodes of a rooted decomposition, each with its parent, its depth, and its bag. For each block there
is a node `t`, the highest that holds it: every other node that holds it has a parent that holds it. -/
theorem nodes_of (T : Decomp β) (hT : T.Valid) :
    ∃ (I : Type) (_ : Finite I) (r : I) (par : I → I) (rk : I → ℕ) (B : I → Finset β),
      (∀ x, x ≠ r → rk (par x) < rk x) ∧ B r = T.bag ∧ (∀ i, B i ⊆ T.down) ∧
      (∀ C, T.Holds C → ∃ i, C ⊆ B i) ∧ (∀ w, T.Within w → ∀ i, #(B i) ≤ w) ∧
      ∀ b, ∃ t, ∀ x, b ∈ B x → x ≠ t → x ≠ r ∧ b ∈ B (par x) := by
  sorry

/-- **A rooted decomposition is a tree decomposition in the usual form.** If a valid `T` holds every block and every
two joined blocks, its bags stand at the nodes of a tree as `TreeDecomposition` asks. So the rooted form of
`Veil.AdviceTree` is neither narrower (`rooted`) nor wider than the usual one. -/
theorem unrooted (G : SimpleGraph β) (T : Decomp β) (hT : T.Valid) (h1 : ∀ b, T.Holds {b})
    (h2 : ∀ b c, G.Adj b c → T.Holds {b, c}) :
    ∃ (I : Type) (_ : Finite I) (H : SimpleGraph I) (B : I → Finset β), TreeDecomposition G H B ∧
      ∀ w, T.Within w → ∀ i, #(B i) ≤ w := by
  sorry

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
  sorry

omit [Fintype β] [DecidableEq β] in
/-- **The treewidth is at most the width of any tree decomposition** over any finite tree, whatever its nodes are. -/
theorem treewidth_le {I : Type*} [Finite I] {G : SimpleGraph β} {H : SimpleGraph I} {B : I → Finset β}
    (h : TreeDecomposition G H B) {w : ℕ} (hw : ∀ i, #(B i) ≤ w + 1) : treewidth G ≤ w := by
  sorry

omit [DecidableEq β] in
/-- **The treewidth is the width of a tree decomposition**, one of whose bags has `tw + 1` blocks when there is a block
(Proposition 10.26(a), "Take a tree decomposition of width `tw`"). -/
theorem treewidth_attained [Nonempty β] (G : SimpleGraph β) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (B : Fin m → Finset β), TreeDecomposition G H B ∧
      (∀ i, #(B i) ≤ treewidth G + 1) ∧ ∃ i, #(B i) = treewidth G + 1 := by
  sorry

/-- **A rooted tree decomposition of width `tw` with at most `n − tw` bags (Proposition 10.26(a)).** So a graph on
`n ≥ 1` blocks has one with at most `n` bags, which is the text's `O(n)`. It has every block, and it holds every block
and every two joined blocks in bags of at most `tw + 1`. -/
theorem graph_few_bags [Nonempty β] (G : SimpleGraph β) :
    ∃ T : Decomp β, T.Valid ∧ T.down = univ ∧ (∀ b, T.Holds {b}) ∧ (∀ b c, G.Adj b c → T.Holds {b, c}) ∧
      T.Within (treewidth G + 1) ∧ T.size + treewidth G ≤ Fintype.card β := by
  sorry

omit [Fintype β] in
/-- (helper) A block of the tree is held by some bag. -/
theorem holds_of_down (T : Decomp β) {b : β} (h : b ∈ T.down) : T.Holds {b} := by
  sorry

/-- **No rooted decomposition is narrower than the treewidth.** A valid `T` on every block that holds every two joined
blocks has a bag of at least `tw + 1` blocks: if its bags have at most `w` blocks, then `tw + 1 ≤ w`. -/
theorem width_needed [Nonempty β] (G : SimpleGraph β) (T : Decomp β) (hT : T.Valid) (hall : T.down = univ)
    (h2 : ∀ b c, G.Adj b c → T.Holds {b, c}) {w : ℕ} (hw : T.Within w) : treewidth G + 1 ≤ w := by
  sorry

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
  sorry

omit [Fintype R] [IsOrderedAddMonoid M] in
/-- **The table the program cannot avoid (after Proposition 10.26, on the catalog: "the dynamic program of (a) needs a
table over at least `191` of the `233` blocks at once").** Whatever rooted decomposition meets the premises of
`AdviceTree.Circumstance.program_exact`, some bag of it has at least `tw + 1` blocks, for the treewidth `tw` of the
graph of blocks: if its bags have at most `w` blocks, then `tw + 1 ≤ w`. -/
theorem program_needs_width [Nonempty β] (T : Decomp β) (hT : T.Valid) (hall : T.down = univ)
    (hr : ∀ r, ∀ b ∈ S.movers (S.reads r), ∀ c ∈ S.movers (S.reads r), T.Holds {b, c})
    (hk : ∀ k, ∀ b ∈ S.movers (S.treads k), ∀ c ∈ S.movers (S.treads k), T.Holds {b, c}) {w : ℕ} (hw : T.Within w) :
    treewidth (blockGraph S) + 1 ≤ w := by
  sorry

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
  sorry

end Steps

end Veil.FewBags
