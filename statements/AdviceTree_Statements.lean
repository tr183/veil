/-
veil: release 57, the advice by subsystems: what Propositions 10.25 and 10.26 still held on paper. STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdviceTree.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.Decompose

/-!
# Veil.AdviceTree: the advice by subsystems, up a tree, and over a tree decomposition

Two propositions of the monograph whose released proofs (`Veil.Decompose`) left the subsystems themselves to the paper.

1. *The advice by subsystems (Proposition 10.25, with Lemma S6.1).* `Circumstance` holds the blocks, the terms they
   move, the routes, the thresholds, and the costs; `Circumstance.Internal`, `boundary`, `summary`, and `frontier` are
   the paper's words. (a): the summary of a subsystem is a function of its parts' summaries (`summary_of_parts`),
   monotone in each (`combine_mono`); a configuration is feasible exactly when its parts are and their summaries lie
   in a set closed downward (`feasible_iff_parts`); so the frontier is the frontier of what the parts' frontiers
   combine to (`frontier_of_parts`, by `front_pi`, which is Lemma S6.1 for any number of parts). (b): the induction up
   any tree (`climb_eq`), and what the top reports (`tree_gives_advice`, `first_stage`). (c): `boundaries_empty_iff`,
   `separate_merge`, and `threshold_as_resource`. (d): `every_budget` and `change_moves_path`. (e): a threshold that
   crosses, required of one subsystem (`threshold_of_one_part`).
2. *What it costs (Proposition 10.26).* (a): the size of a frontier (`frontier_size`), the combinations of a binary
   tree (`binary_combinations`, `tree_combinations`), and the program over a tree decomposition: blocks pairwise in a
   bag are all in one (`Decomp.clique_in_bag`), each table entry is the frontier it should be (`table_eq`), indexed by
   the levels shared with the parent (`table_index`), its children merged one at a time (`entry_merged`), and the root
   gives the advice (`program_exact`); `program_merges` counts the merges. (b): the approximations of the best size,
   `size_approx`, `size_approx_limit`, and `doubling_overhead`.

Letters: `β` the blocks, `τ` the terms, `R` the routes, `K` the thresholds, `X` the levels; `W t` the values of the
term `t`, ordered so that lower is better for the routes; `M` the costs (a vector of resources is allowed); `σ`, `ρ`,
`η` configurations; `Bud` the costs within the budget, closed downward, and every cost when no budget is set.

What is a premise, as in the paper: costs never below zero, routes and thresholds monotone, finitely many blocks,
levels, and routes. A class of routes counted by its worst is one route, whose bound is any monotone function of its
terms. The thresholds that no block moves are checked once, at the whole. The steps inside one combination or one
merge are not counted: Mathlib has no model of computation for them. The controls are in `Veil.AdviceTreeControls`. -/

open Finset

namespace Veil.AdviceTree

/-! ## 1. Frontiers through a monotone map of several arguments (Lemma S6.1) -/

/-- **Lemma S6.1 for any number of parts.** Let `P i` be a finite set in a preorder for each of finitely many `i`, let
`F` be monotone on their product, and let `D` be a set of the product closed downward. The minimal elements of the
images of the points of the product that lie in `D` are those of the images of the points built from each part's
minimal elements. (Lemma S6.1 states it for `D` a set of the images closed downward. The preimage of such a set under
`F` is closed downward in the product, so this form contains that one.) -/
theorem front_pi {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, Preorder (α i)] {γ : Type*} [PartialOrder γ]
    {F : (∀ i, α i) → γ} (hF : Monotone F) {D : Set (∀ i, α i)} (hD : IsLowerSet D) {P : ∀ i, Set (α i)}
    (hP : ∀ i, (P i).Finite) :
    Decompose.front (F '' {x | (∀ i, x i ∈ P i) ∧ x ∈ D}) =
      Decompose.front (F '' {x | (∀ i, x i ∈ Decompose.front (P i)) ∧ x ∈ D}) := by
  sorry

/-! ## 2. Subsystems, boundaries, and summaries (Proposition 10.25) -/

/-- (definition) **A circumstance, as Proposition 10.25 reads it.** Blocks `b : β` each choose a level in `opts b`. A
level has a cost and contributes to each term `t` a value in `W t`, an ordered sum in which lower is better for the
routes: the least of several certificates, or a count in reverse. A block that does not move a term contributes `0`,
which is nothing. A term's value is its value without new safeguards, `base t`, plus the contributions. A route `r` (a
class counted by its worst route is one route) reads the terms `reads r` and has a bound that rises with them; a
threshold `k` reads `treads k`, and a lower value of its terms does not break it. Costs are at least `0`. -/
structure Circumstance (β τ R K X : Type*) (W : τ → Type*) (M : Type*) [∀ t, AddCommMonoid (W t)]
    [∀ t, PartialOrder (W t)] [AddCommMonoid M] [PartialOrder M] where
  /-- the terms that a block moves -/
  moves : β → τ → Prop
  /-- the levels that a block may take -/
  opts : β → Set X
  /-- the cost of a block's level -/
  cost : β → X → M
  /-- what a block's level contributes to a term -/
  contrib : β → X → (t : τ) → W t
  /-- a term's value without new safeguards -/
  base : (t : τ) → W t
  /-- the terms that a route reads -/
  reads : R → Set τ
  /-- a route's bound at the terms' values -/
  bound : R → ((t : τ) → W t) → ℝ
  /-- the terms that a threshold reads -/
  treads : K → Set τ
  /-- the threshold is met at the terms' values -/
  ok : K → ((t : τ) → W t) → Prop
  contrib_zero : ∀ b x t, ¬moves b t → contrib b x t = 0
  cost_nonneg : ∀ b x, 0 ≤ cost b x
  bound_reads : ∀ r w w', (∀ t ∈ reads r, w t = w' t) → bound r w = bound r w'
  bound_mono : ∀ r, Monotone (bound r)
  ok_reads : ∀ k w w', (∀ t ∈ treads k, w t = w' t) → ok k w → ok k w'
  ok_anti : ∀ k w w', w ≤ w' → ok k w' → ok k w

/-- (definition) **A tree of subsystems** over the blocks `β`: a block, or a subsystem made of finitely many parts,
each a tree of its own. -/
inductive Nest (β : Type*) : Type _
  | leaf (b : β) : Nest β
  | node (n : ℕ) (ch : Fin n → Nest β) : Nest β

/-- (definition) The blocks of a subsystem. -/
def Nest.blocks {β : Type*} [DecidableEq β] : Nest β → Finset β
  | .leaf b => {b}
  | .node _ ch => univ.biUnion fun i => (ch i).blocks

/-- (definition) The parts of every subsystem in the tree are disjoint. -/
def Nest.Valid {β : Type*} [DecidableEq β] : Nest β → Prop
  | .leaf _ => True
  | .node _ ch => (∀ i, (ch i).Valid) ∧ Pairwise (Function.onFun Disjoint fun i => (ch i).blocks)

/-- (definition) A property holds of every subsystem in the tree. -/
def Nest.All {β : Type*} (p : Nest β → Prop) : Nest β → Prop
  | .leaf b => p (.leaf b)
  | .node n ch => p (.node n ch) ∧ ∀ i, (ch i).All p

/-- (helper) The top is one of the subsystems. -/
theorem Nest.All.top {β : Type*} {p : Nest β → Prop} {T : Nest β} (h : T.All p) : p T := by
  sorry

/-- (definition) **A rooted tree of bags**: each node has a bag of blocks and finitely many nodes below it. -/
inductive Decomp (β : Type*) : Type _
  | node (bag : Finset β) (n : ℕ) (ch : Fin n → Decomp β) : Decomp β

/-- (definition) The bag at the root. -/
def Decomp.bag {β : Type*} : Decomp β → Finset β
  | .node V _ _ => V

/-- (definition) The blocks in the root's bag and in the bags below it. -/
def Decomp.down {β : Type*} [DecidableEq β] : Decomp β → Finset β
  | .node V _ ch => V ∪ univ.biUnion fun i => (ch i).down

/-- (definition) Some bag of the tree holds all of `C`. -/
def Decomp.Holds {β : Type*} : Decomp β → Set β → Prop
  | .node V _ ch, C => C ⊆ V ∨ ∃ i, (ch i).Holds C

/-- (definition) **The bags that hold a block hang together**, the condition of a tree decomposition, read from the
root down: at each node, a block of its bag that is anywhere below one of its children is in that child's bag, and a
block below two of its children is in its bag. -/
def Decomp.Valid {β : Type*} [DecidableEq β] : Decomp β → Prop
  | .node V _ ch => (∀ i, (ch i).Valid) ∧ (∀ i, ∀ b ∈ V, b ∈ (ch i).down → b ∈ (ch i).bag) ∧
      ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V

/-- (definition) The number of bags. -/
def Decomp.size {β : Type*} : Decomp β → ℕ
  | .node _ _ ch => 1 + ∑ i, (ch i).size

/-- (definition) Every bag has at most `w` blocks. -/
def Decomp.Within {β : Type*} (w : ℕ) : Decomp β → Prop
  | .node V _ ch => V.card ≤ w ∧ ∀ i, (ch i).Within w

/-- (definition) The merges of the program: at each bag, one for each child at each of the bag's `e V` entries. -/
def Decomp.merges {β : Type*} (e : Finset β → ℕ) : Decomp β → ℕ
  | .node V n ch => n * e V + ∑ i, (ch i).merges e

/-- (helper) What a bag holds lies in the tree. -/
theorem Decomp.Holds.subset_down {β : Type*} [DecidableEq β] {T : Decomp β} {C : Set β} (h : T.Holds C) :
    C ⊆ T.down := by
  sorry

/-- (helper) The root's bag lies in the tree. -/
theorem Decomp.bag_subset {β : Type*} [DecidableEq β] (T : Decomp β) : T.bag ⊆ T.down := by
  sorry

/-- **Blocks that are pairwise in a bag are all in one bag (Proposition 10.26(a)).** The blocks that a route or a
threshold reads are pairwise joined in the graph, and a tree decomposition has each joined pair in some bag; so some
bag holds them all. -/
theorem Decomp.clique_in_bag {β : Type*} [DecidableEq β] {T : Decomp β} (hT : T.Valid) {C : Set β}
    (h : ∀ b ∈ C, ∀ c ∈ C, T.Holds {b, c}) : T.Holds C := by
  sorry

section Circumstance

variable {β τ R K X : Type*} {W : τ → Type*} {M : Type*} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M]

/-- (definition) The blocks that move one of the terms `rd`. -/
def Circumstance.movers (S : Circumstance β τ R K X W M) (rd : Set τ) : Set β := {b | ∃ t ∈ rd, S.moves b t}

/-- (definition) What reads the terms `rd` is **internal** to the subsystem `A`: some block moves one of its terms, and
every block that does is in `A`. -/
def Circumstance.Internal (S : Circumstance β τ R K X W M) (A : Finset β) (rd : Set τ) : Prop :=
  (S.movers rd).Nonempty ∧ S.movers rd ⊆ A

/-- (definition) **The boundary** of the subsystem `A`: the terms it moves that a block outside it also moves, or that a
route or a threshold not internal to it reads. -/
def Circumstance.boundary (S : Circumstance β τ R K X W M) (A : Finset β) : Set τ :=
  {t | (∃ b ∈ A, S.moves b t) ∧ ((∃ b, b ∉ A ∧ S.moves b t) ∨ (∃ r, t ∈ S.reads r ∧ ¬S.Internal A (S.reads r)) ∨
    ∃ k, t ∈ S.treads k ∧ ¬S.Internal A (S.treads k))}

/-- (definition) The terms' values when only the blocks in `A` add to them. -/
def Circumstance.value (S : Circumstance β τ R K X W M) (A : Finset β) (σ : β → X) (t : τ) : W t :=
  S.base t + ∑ b ∈ A, S.contrib b (σ b) t

open Classical in
/-- (definition) **The summary** of a configuration of the subsystem `A`: its cost, the bound of its internal routes,
and what its blocks contribute to each boundary term (`0` stands at the other terms). -/
noncomputable def Circumstance.summary [Fintype R] (S : Circumstance β τ R K X W M) (A : Finset β) (σ : β → X) :
    M × ℝ × ((t : τ) → W t) :=
  (∑ b ∈ A, S.cost b (σ b), ∑ r with S.Internal A (S.reads r), S.bound r (S.value A σ),
    fun t => if t ∈ S.boundary A then ∑ b ∈ A, S.contrib b (σ b) t else 0)

/-- (definition) A configuration of `A` is feasible: its levels are allowed, its cost is in `Bud`, the costs within the
budget (every cost, when no budget is set), and it meets the thresholds internal to `A`. -/
def Circumstance.Feasible (S : Circumstance β τ R K X W M) (Bud : Set M) (A : Finset β) (σ : β → X) : Prop :=
  (∀ b ∈ A, σ b ∈ S.opts b) ∧ ∑ b ∈ A, S.cost b (σ b) ∈ Bud ∧
    ∀ k, S.Internal A (S.treads k) → S.ok k (S.value A σ)

/-- (definition) **What the parts' frontiers must reproduce**: the frontier of the summaries of `A`'s feasible
configurations. -/
noncomputable def Circumstance.frontier [Fintype R] (S : Circumstance β τ R K X W M) (Bud : Set M) (A : Finset β) :
    Set (M × ℝ × ((t : τ) → W t)) :=
  Decompose.front (S.summary A '' {σ | S.Feasible Bud A σ})

section Parts
variable {ι : Type*} [Fintype ι]

/-- (definition) What reads `rd` is newly internal to `A`: internal to `A` and to none of its parts. -/
def Circumstance.New (S : Circumstance β τ R K X W M) (parts : ι → Finset β) (A : Finset β) (rd : Set τ) : Prop :=
  S.Internal A rd ∧ ∀ i, ¬S.Internal (parts i) rd

/-- (definition) The terms' values as the parts' summaries give them. -/
def Circumstance.joined (S : Circumstance β τ R K X W M) (x : ι → M × ℝ × ((t : τ) → W t)) (t : τ) : W t :=
  S.base t + ∑ i, (x i).2.2 t

open Classical in
/-- (definition) **The map from the parts' summaries to the subsystem's (Proposition 10.25(a))**: costs and internal
bounds add, the newly internal routes are added at the joined contributions, and the boundary contributions are
carried. -/
noncomputable def Circumstance.combine [Fintype R] (S : Circumstance β τ R K X W M) (parts : ι → Finset β)
    (A : Finset β)
    (x : ι → M × ℝ × ((t : τ) → W t)) : M × ℝ × ((t : τ) → W t) :=
  (∑ i, (x i).1, ∑ i, (x i).2.1 + ∑ r with S.New parts A (S.reads r), S.bound r (S.joined x),
    fun t => if t ∈ S.boundary A then ∑ i, (x i).2.2 t else 0)

/-- (definition) **The parts' summaries that are within the budget and meet the newly internal thresholds.** It is a
set of the parts' summaries, one for each part, and not of the subsystem's own summary, which no longer shows a term
that has just become internal. -/
def Circumstance.within (S : Circumstance β τ R K X W M) (Bud : Set M) (parts : ι → Finset β) (A : Finset β) :
    Set (ι → M × ℝ × ((t : τ) → W t)) :=
  {x | ∑ i, (x i).1 ∈ Bud ∧ ∀ k, S.New parts A (S.treads k) → S.ok k (S.joined x)}

variable (S : Circumstance β τ R K X W M)

/-- (helper) What is internal to a part is internal to the whole. -/
theorem Circumstance.Internal.mono {S : Circumstance β τ R K X W M} {A A' : Finset β} (hA : A ⊆ A') {rd : Set τ}
    (h : S.Internal A rd) : S.Internal A' rd := by
  sorry

/-- (helper) A block that moves a term which `rd` reads is a mover. -/
theorem Circumstance.mem_movers {S : Circumstance β τ R K X W M} {rd : Set τ} {b : β} {t : τ} (ht : t ∈ rd)
    (h : S.moves b t) :
    b ∈ S.movers rd := by
  sorry

/-- (helper) Blocks that move none of the terms in question may be left out of a sum of contributions. -/
theorem Circumstance.sum_contrib_eq {A A' : Finset β} (hA : A ⊆ A') (σ : β → X) {t : τ} (h : ∀ b, S.moves b t → b ∈ A) :
    ∑ b ∈ A', S.contrib b (σ b) t = ∑ b ∈ A, S.contrib b (σ b) t := by
  sorry

/-- (helper) At the terms of what is internal to `A`, a larger subsystem gives the same values. -/
theorem Circumstance.value_internal {A A' : Finset β} (hA : A ⊆ A') (σ : β → X) {rd : Set τ} (h : S.Internal A rd) :
    ∀ t ∈ rd, S.value A' σ t = S.value A σ t := by
  sorry

variable [DecidableEq β] {parts : ι → Finset β}

/-- (helper) A sum over a subsystem is the sum over its parts. -/
theorem Circumstance.sum_parts {N : Type*} [AddCommMonoid N] (hdis : Pairwise (Function.onFun Disjoint parts))
    (f : β → N) :
    ∑ b ∈ univ.biUnion parts, f b = ∑ i, ∑ b ∈ parts i, f b := by
  sorry

/-- (helper) A part lies in the subsystem. -/
theorem Circumstance.part_subset (i : ι) : parts i ⊆ univ.biUnion parts := by
  sorry

/-- (helper) A term of a boundary, or one read by what is not internal to any part, shows all its contributions in the
parts' summaries. -/
theorem Circumstance.sum_boundary [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) {t : τ}
    (h : ∀ i, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i)) :
    ∑ i, (S.summary (parts i) σ).2.2 t = ∑ b ∈ univ.biUnion parts, S.contrib b (σ b) t := by
  sorry

/-- (helper) The newly internal read the joined values as the whole subsystem gives them. -/
theorem Circumstance.joined_new [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) {rd : Set τ}
    (hrd : ∀ i, ¬S.Internal (parts i) rd → ∀ t ∈ rd, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i))
    (h : S.New parts (univ.biUnion parts) rd) :
    ∀ t ∈ rd, S.joined (fun i => S.summary (parts i) σ) t = S.value (univ.biUnion parts) σ t := by
  sorry

omit [Fintype ι] [DecidableEq β] in
/-- (helper) A term that a route not internal to a part reads is on the part's boundary, if the part moves it. -/
theorem Circumstance.route_boundary (r : R) (i : ι) (h : ¬S.Internal (parts i) (S.reads r)) :
    ∀ t ∈ S.reads r, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i) := by
  sorry

omit [Fintype ι] [DecidableEq β] in
/-- (helper) The same for a threshold. -/
theorem Circumstance.threshold_boundary (k : K) (i : ι) (h : ¬S.Internal (parts i) (S.treads k)) :
    ∀ t ∈ S.treads k, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i) := by
  sorry

/-- (helper) A term on the subsystem's boundary is on the boundary of each part that moves it. -/
theorem Circumstance.boundary_parts {t : τ} (ht : t ∈ S.boundary (univ.biUnion parts)) (i : ι)
    (hi : ∃ b ∈ parts i, S.moves b t) :
    t ∈ S.boundary (parts i) := by
  sorry

omit [Fintype ι] [DecidableEq β] in
/-- (helper) What is internal to two parts is internal to one: the parts are disjoint. -/
theorem Circumstance.internal_unique (hdis : Pairwise (Function.onFun Disjoint parts)) {rd : Set τ} {i j : ι}
    (hi : S.Internal (parts i) rd) (hj : S.Internal (parts j) rd) : i = j := by
  sorry

/-- **A summary is a function of the parts' summaries (Proposition 10.25(a)).** Let a subsystem be the union of
finitely many disjoint parts. The summary of each of its configurations is `combine` of the summaries that the
configuration has in the parts. -/
theorem Circumstance.summary_of_parts [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) :
    S.summary (univ.biUnion parts) σ =
      S.combine parts (univ.biUnion parts) fun i => S.summary (parts i) σ := by
  sorry

variable [IsOrderedAddMonoid M]

/-- **The feasible configurations of a subsystem, from its parts' (Proposition 10.25(a)).** With costs at least `0`
and a budget closed downward, a configuration is feasible for the subsystem exactly when it is feasible for each part
and the parts' summaries lie in `within`: together within the budget, and meeting the thresholds that have just become
internal. -/
theorem Circumstance.feasible_iff_parts [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) {Bud : Set M}
    (hBud : IsLowerSet Bud) (σ : β → X) :
    S.Feasible Bud (univ.biUnion parts) σ ↔
      (∀ i, S.Feasible Bud (parts i) σ) ∧
        (fun i => S.summary (parts i) σ) ∈ S.within Bud parts (univ.biUnion parts) := by
  sorry

variable [∀ t, IsOrderedAddMonoid (W t)]

omit [DecidableEq β] [IsOrderedAddMonoid M] in
/-- (helper) Lower summaries of the parts give lower values. -/
theorem Circumstance.joined_mono : Monotone (S.joined (ι := ι)) := by
  sorry

omit [DecidableEq β] in
/-- **The map is monotone in each part's summary, and the set is closed downward (Proposition 10.25(a)).** -/
theorem Circumstance.combine_mono [Fintype R] (parts : ι → Finset β) (A : Finset β) {Bud : Set M}
    (hBud : IsLowerSet Bud) :
    Monotone (S.combine parts A) ∧ IsLowerSet (S.within Bud parts A) := by
  sorry

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] in
/-- (helper) Summaries and feasibility read only the subsystem's own levels. -/
theorem Circumstance.summary_congr [Fintype R] {A : Finset β} {σ σ' : β → X} (h : ∀ b ∈ A, σ b = σ' b) (Bud : Set M) :
    S.summary A σ = S.summary A σ' ∧ (S.Feasible Bud A σ ↔ S.Feasible Bud A σ') := by
  sorry

/-- **A subsystem is a block (Proposition 10.25(a)).** A subsystem's frontier is the frontier of what its parts'
frontiers combine to, among the combinations within the budget that meet the newly internal thresholds. -/
theorem Circumstance.frontier_of_parts [Fintype R] [Finite β] [Finite X] [Nonempty X]
    (hdis : Pairwise (Function.onFun Disjoint parts)) {Bud : Set M} (hBud : IsLowerSet Bud) :
    S.frontier Bud (univ.biUnion parts) = Decompose.front (S.combine parts (univ.biUnion parts) ''
      {x | (∀ i, x i ∈ S.frontier Bud (parts i)) ∧ x ∈ S.within Bud parts (univ.biUnion parts)}) := by
  sorry

end Parts

/-! ## 3. Up the tree (Proposition 10.25(b), (d)) -/

section Up
variable [Fintype R] [DecidableEq β] (S : Circumstance β τ R K X W M)

/-- (definition) **The frontier computed up a tree**: at a block, the frontier of the block's own levels; at a
subsystem, the frontier of what its parts' computed frontiers combine to, within the budget and the newly internal
thresholds. -/
noncomputable def Circumstance.climb (Bud : Set M) : Nest β → Set (M × ℝ × ((t : τ) → W t))
  | .leaf b => S.frontier Bud {b}
  | .node _ ch => Decompose.front (S.combine (fun i => (ch i).blocks) (univ.biUnion fun i => (ch i).blocks) ''
      {x | (∀ i, x i ∈ climb Bud (ch i)) ∧
        x ∈ S.within Bud (fun i => (ch i).blocks) (univ.biUnion fun i => (ch i).blocks)})

variable [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X]

/-- **The induction up the tree (Proposition 10.25(b)).** In any tree of disjoint subsystems, to any depth and with any
number of parts at each, the frontier computed up the tree is the frontier of the summaries of all the feasible
configurations of the subsystem at its top. -/
theorem Circumstance.climb_eq [Finite β] {Bud : Set M} (hBud : IsLowerSet Bud) (T : Nest β) (hT : T.Valid) :
    S.climb Bud T = S.frontier Bud T.blocks := by
  sorry

/-- (definition) A configuration's whole cost. -/
def Circumstance.totalCost [Fintype β] (S : Circumstance β τ R K X W M) (σ : β → X) : M := ∑ b, S.cost b (σ b)

/-- (definition) A configuration's whole bound: every route's, at the terms' values. -/
def Circumstance.totalBound [Fintype β] (S : Circumstance β τ R K X W M) (σ : β → X) : ℝ :=
  ∑ r, S.bound r (S.value univ σ)

/-- (definition) A configuration of the whole is admissible: its levels are allowed, its cost is within the budget, and
every threshold is met. -/
def Circumstance.Admissible [Fintype β] (S : Circumstance β τ R K X W M) (Bud : Set M) (σ : β → X) : Prop :=
  (∀ b, σ b ∈ S.opts b) ∧ S.totalCost σ ∈ Bud ∧ ∀ k, S.ok k (S.value univ σ)

open Classical in
/-- (definition) The bound of the routes that no block moves, the same for every configuration. -/
noncomputable def Circumstance.unmoved (S : Circumstance β τ R K X W M) : ℝ :=
  ∑ r with ¬(S.movers (S.reads r)).Nonempty, S.bound r S.base

/-- (definition) The thresholds that no block moves are met. -/
def Circumstance.UnmovedMet (S : Circumstance β τ R K X W M) : Prop :=
    ∀ k, ¬(S.movers (S.treads k)).Nonempty → S.ok k S.base

omit [Fintype R] [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) To the whole, whatever some block moves is internal; so its boundary is empty. -/
theorem Circumstance.boundary_whole [Fintype β] : S.boundary univ = ∅ := by
  sorry

omit [Fintype R] [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) Terms that no block moves keep their values. -/
theorem Circumstance.value_unmoved [Fintype β] (σ : β → X) {rd : Set τ} (h : ¬(S.movers rd).Nonempty) :
    ∀ t ∈ rd, S.value univ σ t = S.base t := by
  sorry

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) At the top the summary is the pair of cost and bound, but for the unmoved routes. -/
theorem Circumstance.summary_whole [Fintype β] (σ : β → X) :
    S.summary univ σ = (S.totalCost σ, S.totalBound σ - S.unmoved, 0) := by
  sorry

omit [Fintype R] [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) Admissible is feasible for the whole, once the thresholds that no block moves are checked. -/
theorem Circumstance.admissible_iff [Fintype β] (hU : S.UnmovedMet) (Bud : Set M) (σ : β → X) :
    S.Admissible Bud σ ↔ S.Feasible Bud univ σ := by
  sorry

/-- (helper) A map that keeps the order both ways on a set carries the set's frontier to the frontier of its image. -/
theorem Circumstance.front_image {γ γ' : Type*} [Preorder γ] [Preorder γ'] {g : γ → γ'} {P : Set γ}
    (hg : ∀ x ∈ P, ∀ y ∈ P, g x ≤ g y ↔ x ≤ y) : Decompose.front (g '' P) = g '' Decompose.front P := by
  sorry

/-- (definition) The pairs of cost and bound that the top of a tree reports: its computed frontier, with the bound of
the routes that no block moves added once. -/
noncomputable def Circumstance.report (Bud : Set M) (T : Nest β) : Set (M × ℝ) :=
  (fun s => (s.1, s.2.1 + S.unmoved)) '' S.climb Bud T

/-- **Any tree gives the advice (Proposition 10.25(b)).** Let the thresholds that no block moves be met, for they are
checked once, at the whole. For every tree of disjoint subsystems whose top holds every block, the pairs of cost and
bound that the top reports are the least such pairs, no other lower in both, over every admissible configuration. The
tree does not enter the right-hand side, so all trees report the same. -/
theorem Circumstance.tree_gives_advice [Fintype β] (hU : S.UnmovedMet) {Bud : Set M} (hBud : IsLowerSet Bud)
    (T : Nest β)
    (hT : T.Valid) (hall : T.blocks = univ) :
    S.report Bud T = Decompose.front ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}) := by
  sorry

/-- **The advice's first stage, read off the top (Proposition 10.25(b)).** Every pair that the top reports is the cost
and bound of an admissible configuration, and every admissible configuration has a reported pair no worse in either.
So a reported pair of least bound among the reported has the least bound of all the admissible configurations, and no
admissible configuration with that bound costs less. -/
theorem Circumstance.first_stage [Fintype β] (hU : S.UnmovedMet) {Bud : Set M} (hBud : IsLowerSet Bud) (T : Nest β)
    (hT : T.Valid) (hall : T.blocks = univ) :
    (∀ p ∈ S.report Bud T, ∃ σ, S.Admissible Bud σ ∧ (S.totalCost σ, S.totalBound σ) = p) ∧
      (∀ σ, S.Admissible Bud σ → ∃ p ∈ S.report Bud T, p.1 ≤ S.totalCost σ ∧ p.2 ≤ S.totalBound σ) ∧
      ∀ p ∈ S.report Bud T, (∀ q ∈ S.report Bud T, p.2 ≤ q.2) → ∀ σ, S.Admissible Bud σ →
        p.2 ≤ S.totalBound σ ∧ (S.totalBound σ = p.2 → ¬S.totalCost σ < p.1) := by
  sorry

/-- **Every budget from one computation (Proposition 10.25(d)).** Compute the frontier up the tree without the budget.
For every budget, a set of costs closed downward, each configuration admissible within it has a reported pair within
it that is no worse, and that pair is the cost and bound of a configuration admissible within it. So the least bound
at every budget is read off the kept frontier, and a change of budget recomputes nothing. (Nor does a change of the
allowance, which enters none of this.) -/
theorem Circumstance.every_budget [Fintype β] (hU : S.UnmovedMet) (T : Nest β) (hT : T.Valid) (hall : T.blocks = univ)
    {Bud : Set M} (hBud : IsLowerSet Bud) (σ : β → X) (hσ : S.Admissible Bud σ) :
    ∃ p ∈ S.report Set.univ T, p.1 ∈ Bud ∧ p.1 ≤ S.totalCost σ ∧ p.2 ≤ S.totalBound σ ∧
      ∃ ρ, S.Admissible Bud ρ ∧ (S.totalCost ρ, S.totalBound ρ) = p := by
  sorry

omit [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] [Fintype R] in
/-- (definition) **A change to one block `b₀`**: its levels, their costs, and what they contribute to the terms it
moves. -/
def Circumstance.change (b₀ : β) (O : Set X) (c : X → M) (w : X → (t : τ) → W t) (hw : ∀ x t, ¬S.moves b₀ t → w x t = 0)
    (hc : ∀ x, 0 ≤ c x) : Circumstance β τ R K X W M :=
  { S with
    opts := Function.update S.opts b₀ O
    cost := Function.update S.cost b₀ c
    contrib := Function.update S.contrib b₀ w
    contrib_zero := fun b x t h => by
      rcases eq_or_ne b b₀ with rfl | hb
      · rw [Function.update_self]; exact hw x t h
      · rw [Function.update_of_ne hb]; exact S.contrib_zero b x t h
    cost_nonneg := fun b x => by
      rcases eq_or_ne b b₀ with rfl | hb
      · rw [Function.update_self]; exact hc x
      · rw [Function.update_of_ne hb]; exact S.cost_nonneg b x }

omit [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) A change to a block outside a subsystem leaves its frontier as it was. -/
theorem Circumstance.frontier_change {b₀ : β} {O : Set X} {c : X → M} {w : X → (t : τ) → W t}
    (hw : ∀ x t, ¬S.moves b₀ t → w x t = 0) (hc : ∀ x, 0 ≤ c x) (Bud : Set M) {A : Finset β} (hA : b₀ ∉ A) :
    (S.change b₀ O c w hw hc).frontier Bud A = S.frontier Bud A := by
  sorry

omit [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- **A change moves only the frontiers on its path to the top (Proposition 10.25(d)).** Change one block's levels,
costs, or contributions. The frontier computed at a subsystem that does not contain the block, by the same tree under
it, stays as it was. In a tree of disjoint subsystems at most one part of each subsystem contains the block; so the
frontiers to compute again are those on the one path from the block to the top. -/
theorem Circumstance.change_moves_path {b₀ : β} {O : Set X} {c : X → M} {w : X → (t : τ) → W t}
    (hw : ∀ x t, ¬S.moves b₀ t → w x t = 0) (hc : ∀ x, 0 ≤ c x) (Bud : Set M) :
    (∀ T : Nest β, b₀ ∉ T.blocks → (S.change b₀ O c w hw hc).climb Bud T = S.climb Bud T) ∧
      ∀ (n : ℕ) (ch : Fin n → Nest β), (Nest.node n ch).Valid → ∀ i j, b₀ ∈ (ch i).blocks → b₀ ∈ (ch j).blocks →
        i = j := by
  sorry

end Up

/-! ## 4. Subsystems that share nothing but the resources (Proposition 10.25(c)) -/

section Separate
open scoped Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq β] {parts : ι → Finset β} (S : Circumstance β τ R K X W M)

omit [Fintype ι] [DecidableEq β] in
/-- **When the boundaries are empty (Proposition 10.25(c)).** Let disjoint subsystems together hold every block. Their
boundaries are all empty exactly when every route, every threshold, and every term has all its movers in one
subsystem. -/
theorem Circumstance.boundaries_empty_iff [Fintype β] (hdis : Pairwise (Function.onFun Disjoint parts))
    (hall : ∀ b, ∃ i, b ∈ parts i) :
    (∀ i, S.boundary (parts i) = ∅) ↔
      (∀ r, (S.movers (S.reads r)).Nonempty → ∃ i, S.movers (S.reads r) ⊆ parts i) ∧
        (∀ k, (S.movers (S.treads k)).Nonempty → ∃ i, S.movers (S.treads k) ⊆ parts i) ∧
        ∀ t, (∃ b, S.moves b t) → ∃ i, ∀ b, S.moves b t → b ∈ parts i := by
  sorry

variable [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)]

/-- **Separate subsystems merge by the sum of their frontiers (Proposition 10.25(c)).** Where the parts' boundaries are
empty, each summary is a cost and a bound, with nothing on the boundary, and the subsystem's frontier is the frontier of
the sum of the parts' frontiers, point by point, within the budget. -/
theorem Circumstance.separate_merge [Fintype R] [Finite β] [Finite X] [Nonempty X]
    (hdis : Pairwise (Function.onFun Disjoint parts))
    (h0 : ∀ i, S.boundary (parts i) = ∅) {Bud : Set M} (hBud : IsLowerSet Bud) :
    (∀ i σ, (S.summary (parts i) σ).2.2 = 0) ∧
      S.frontier Bud (univ.biUnion parts) =
        Decompose.front ((∑ i, S.frontier Bud (parts i)) ∩ {s | s.1 ∈ Bud}) := by
  sorry

omit [DecidableEq β] [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)] [IsOrderedAddMonoid M]
  [∀ t, IsOrderedAddMonoid (W t)] in
/-- **A threshold that is a sum of parts is one more resource (Proposition 10.25(c)).** Let a threshold ask that `∑ u
i σ ≤ s`, with `u i` read off the subsystem `i` alone and `m i` its least value. Give each subsystem the further cost
`u i − m i`, and the budget the further limit `s − ∑ m`. The further cost is never negative, the budget so extended is
closed downward, and a configuration is within it exactly when it is within the budget and meets the threshold. -/
theorem Circumstance.threshold_as_resource {C : Type*} (cst : ι → C → M) (u : ι → C → ℝ) (m : ι → ℝ)
    (hm : ∀ i σ, m i ≤ u i σ)
    (s : ℝ) {Bud : Set M} (hBud : IsLowerSet Bud) :
    (∀ i σ, 0 ≤ u i σ - m i) ∧ IsLowerSet (Bud ×ˢ Set.Iic (s - ∑ i, m i)) ∧
      ∀ σ, ∑ i, (cst i σ, u i σ - m i) ∈ Bud ×ˢ Set.Iic (s - ∑ i, m i) ↔ ∑ i, cst i σ ∈ Bud ∧ ∑ i, u i σ ≤ s := by
  sorry

omit [Fintype ι] [DecidableEq β] [IsOrderedAddMonoid M] in
/-- **A threshold required of one subsystem alone (Proposition 10.25(e)).** Let no block raise a term: every
contribution is at most `0`. If a threshold is met with the terms at the values that one subsystem's blocks give them,
the others' blocks adding nothing, it is met at the whole. So a configuration chosen under that requirement is safe;
the requirement can shut others out (`Veil.AdviceTreeControls.one_sided_threshold_shuts_out`). -/
theorem Circumstance.threshold_of_one_part [Fintype β] (h0 : ∀ b x t, S.contrib b x t ≤ 0) (A : Finset β) (σ : β → X)
    (k : K)
    (h : S.ok k (S.value A σ)) : S.ok k (S.value univ σ) := by
  sorry

end Separate

/-! ## 5. How large a frontier is, and how many combinations a tree forms (Proposition 10.26) -/

section Size
variable [Fintype R] (S : Circumstance β τ R K X W M)

/-- **A frontier has at most one point for each cost and boundary contribution (Proposition 10.26(a)).** Two points of a
subsystem's frontier with one cost and one set of boundary contributions are the same point. So if the costs of its
feasible configurations take at most `P` values, its boundary has at most `b` terms, and what its blocks together
contribute to each takes at most `N ≥ 1` values (the text's `K`), its frontier has at most `P N^b` points. -/
theorem Circumstance.frontier_size [Finite β] [Finite X] (Bud : Set M) (A : Finset β) :
    Set.InjOn (fun s : M × ℝ × ((t : τ) → W t) => (s.1, s.2.2)) (S.frontier Bud A) ∧
      ∀ (P N b : ℕ) (E : Finset τ), (E : Set τ) = S.boundary A → E.card ≤ b → 1 ≤ N →
        ((fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ}).ncard ≤ P →
        (∀ t ∈ E, (Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) t).ncard ≤ N) →
          (S.frontier Bud A).ncard ≤ P * N ^ b := by
  sorry

end Size

/-! ## 6. The program over a tree decomposition (Proposition 10.26(a)) -/

section Program
open scoped Pointwise
variable [Fintype R] [Fintype β] [DecidableEq β] (S : Circumstance β τ R K X W M)

/-- (definition) What reads `rd` is evaluated in the part of the tree at `T`, below a bag `B`: some bag of `T` holds
all the blocks that move its terms, and `B` does not. -/
def Circumstance.EvalIn (T : Decomp β) (B : Finset β) (rd : Set τ) : Prop :=
  T.Holds (S.movers rd) ∧ ¬S.movers rd ⊆ B

open Classical in
/-- (definition) **The tables of the program (Proposition 10.26(a)).** The table at a node `T` with the bag `V`, below
a bag `B`, has an entry for the levels `σ` of the blocks in `B` (`table_index`). The entry is the staircase of cost
against bound over the levels `ρ` of the blocks in `V` that agree with `σ` on `B`: to the costs of the blocks of `V`
outside `B` and the bounds of the routes evaluated at `V`, add one point from each child's table, the one of the
child's entry at `ρ`, within the budget. The thresholds evaluated at `V` must be met. So each block's cost, each
route, and each threshold is counted at one bag, the highest that holds it. -/
noncomputable def Circumstance.table (Bud : Set M) : Decomp β → Finset β → (β → X) → Set (M × ℝ)
  | .node V n ch, B, σ => Decompose.front {p | ∃ ρ : β → X, (∀ b ∈ B, ρ b = σ b) ∧ (∀ b ∈ V \ B, ρ b ∈ S.opts b) ∧
      (∀ k, S.movers (S.treads k) ⊆ V → ¬S.movers (S.treads k) ⊆ B → S.ok k (S.value univ ρ)) ∧
      ∃ x : Fin n → M × ℝ, (∀ i, x i ∈ table Bud (ch i) V ρ) ∧ p.1 ∈ Bud ∧
        p = (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
          S.bound r (S.value univ ρ)) + ∑ i, x i}

open Classical in
/-- (definition) What the entry must hold: the pairs of cost and bound, of the blocks and routes of the part of the
tree at `T` below `B`, over all the levels of those blocks. -/
noncomputable def Circumstance.meant (Bud : Set M) (T : Decomp β) (B : Finset β) (σ : β → X) : Set (M × ℝ) :=
  {p | ∃ ρ : β → X, (∀ b ∈ B, ρ b = σ b) ∧ (∀ b ∈ T.down \ B, ρ b ∈ S.opts b) ∧
    (∀ k, S.EvalIn T B (S.treads k) → S.ok k (S.value univ ρ)) ∧ p.1 ∈ Bud ∧
      p = (∑ b ∈ T.down \ B, S.cost b (ρ b), ∑ r with S.EvalIn T B (S.reads r), S.bound r (S.value univ ρ))}

omit [Fintype R] [DecidableEq β] in
/-- (helper) What reads `rd` reads only the levels of the blocks that move its terms. -/
theorem Circumstance.value_local {σ ρ : β → X} {rd : Set τ} (h : ∀ b ∈ S.movers rd, σ b = ρ b) :
    ∀ t ∈ rd, S.value univ σ t = S.value univ ρ t := by
  sorry

omit [Fintype R] [Fintype β] in
/-- (helper) What is evaluated at a node: at its own bag, or below one child. -/
theorem Circumstance.evalIn_node {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β} {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V) (rd : Set τ) :
    S.EvalIn (.node V n ch) B rd ↔ (S.movers rd ⊆ V ∧ ¬S.movers rd ⊆ B) ∨ ∃ i, S.EvalIn (ch i) V rd := by
  sorry

omit [Fintype R] [Fintype β] in
/-- (helper) What is evaluated below a child is evaluated below no other. -/
theorem Circumstance.evalIn_unique {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β}
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) {rd : Set τ} {i j : Fin n}
    (hi : S.EvalIn (ch i) V rd) (hj : S.EvalIn (ch j) V rd) : i = j := by
  sorry

omit [Fintype R] [Fintype β] in
/-- (helper) The blocks of a node below `B`: those of its bag, and those below each child, each once. -/
theorem Circumstance.sum_below {N : Type*} [AddCommMonoid N] {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β}
    {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V)
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) (f : β → N) :
    ∑ b ∈ (Decomp.node V n ch).down \ B, f b = ∑ b ∈ V \ B, f b + ∑ i, ∑ b ∈ (ch i).down \ V, f b := by
  sorry

omit [Fintype β] in
open Classical in
/-- (helper) The routes evaluated at a node, each once. -/
theorem Circumstance.sum_evalIn {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β} {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V)
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) (f : R → ℝ) :
    ∑ r with S.EvalIn (.node V n ch) B (S.reads r), f r =
      ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, f r +
        ∑ i, ∑ r with S.EvalIn (ch i) V (S.reads r), f r := by
  sorry

variable [IsOrderedAddMonoid M]

open Classical in
/-- (helper) The pairs of a node are those of its own bag's levels, each with one pair of each child's. -/
theorem Circumstance.meant_node [Nonempty X] {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β} {B : Finset β} {Bud : Set M}
    (hBud : IsLowerSet Bud) (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V)
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) (σ : β → X) :
    S.meant Bud (.node V n ch) B σ = {p | ∃ ρ : β → X, (∀ b ∈ B, ρ b = σ b) ∧ (∀ b ∈ V \ B, ρ b ∈ S.opts b) ∧
      (∀ k, S.movers (S.treads k) ⊆ V → ¬S.movers (S.treads k) ⊆ B → S.ok k (S.value univ ρ)) ∧
      ∃ x : Fin n → M × ℝ, (∀ i, x i ∈ S.meant Bud (ch i) V ρ) ∧ p.1 ∈ Bud ∧
        p = (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
          S.bound r (S.value univ ρ)) + ∑ i, x i} := by
  sorry

/-- **Every table entry is right (Proposition 10.26(a)).** In a tree decomposition, the entry computed at a node is the
frontier of cost against bound over all the levels of the blocks in the bags at and below it, with the levels of the
parent's bag held fixed. -/
theorem Circumstance.table_eq [Finite X] [Nonempty X] {Bud : Set M} (hBud : IsLowerSet Bud) (T : Decomp β)
    (hT : T.Valid)
    (B : Finset β) (hB : ∀ b ∈ B, b ∈ T.down → b ∈ T.bag) (σ : β → X) :
    S.table Bud T B σ = Decompose.front (S.meant Bud T B σ) := by
  sorry

/-- **A table is indexed by the levels of the blocks shared with the parent (Proposition 10.26(a)).** In a tree
decomposition the entry depends on `σ` only at the blocks of `B` that are in the node's own bag. Its staircase has at
most one point for each cost, so at most `P` points when the costs in question take `P` values, those in `Q`. -/
theorem Circumstance.table_index [Finite X] [Nonempty X] {Bud : Set M} (hBud : IsLowerSet Bud) (T : Decomp β)
    (hT : T.Valid)
    (B : Finset β) (hB : ∀ b ∈ B, b ∈ T.down → b ∈ T.bag) {σ σ' : β → X} (h : ∀ b ∈ B, b ∈ T.bag → σ b = σ' b) :
    S.table Bud T B σ = S.table Bud T B σ' ∧ Set.InjOn Prod.fst (S.table Bud T B σ) ∧
      ∀ Q : Finset M, (∀ p ∈ S.meant Bud T B σ, p.1 ∈ Q) → (S.table Bud T B σ).ncard ≤ Q.card := by
  sorry

/-- **The program over a tree decomposition is exact (Proposition 10.26(a)).** Let the bags of a tree decomposition
hold every block, and every two blocks that a route, or a threshold, reads terms of. Let the thresholds that no block
moves be met. Then the table at the root, below no bag, with the bound of the routes that no block moves added once,
is the set of least pairs of cost and bound over every admissible configuration: the pairs that any tree of subsystems
reports (`tree_gives_advice`), and so the advice at its least cost (`first_stage`). -/
theorem Circumstance.program_exact [Finite X] [Nonempty X] (hU : S.UnmovedMet) {Bud : Set M} (hBud : IsLowerSet Bud)
    (T : Decomp β)
    (hT : T.Valid) (hall : T.down = univ)
    (hr : ∀ r, ∀ b ∈ S.movers (S.reads r), ∀ c ∈ S.movers (S.reads r), T.Holds {b, c})
    (hk : ∀ k, ∀ b ∈ S.movers (S.treads k), ∀ c ∈ S.movers (S.treads k), T.Holds {b, c}) (σ : β → X) :
    (fun p => (p.1, p.2 + S.unmoved)) '' S.table Bud T ∅ σ =
      Decompose.front ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}) := by
  sorry

omit [Fintype R] [Fintype β] [DecidableEq β] in
/-- (definition) One merge of two staircases: the least of their sums within the budget. -/
def Circumstance.merge (Bud : Set M) (A A' : Set (M × ℝ)) : Set (M × ℝ) := Decompose.front ((A + A') ∩ {p | p.1 ∈ Bud})

/-- **Staircases may be merged one at a time (Proposition 10.26(a)).** Finite sets of pairs, none with a cost below
zero, merged one after another, each time keeping only the least pairs within the budget, give the least pairs within
the budget of all their sums. -/
theorem Circumstance.merge_one_at_a_time {Bud : Set M} (hBud : IsLowerSet Bud) (L : List (Set (M × ℝ)))
    (hfin : ∀ A ∈ L, A.Finite) (h0 : ∀ A ∈ L, ∀ p ∈ A, (0 : M) ≤ p.1) :
    L.foldr (merge Bud) (Decompose.front (0 ∩ {p | p.1 ∈ Bud})) = Decompose.front (L.sum ∩ {p | p.1 ∈ Bud}) ∧
      L.sum.Finite ∧ ∀ p ∈ L.sum, (0 : M) ≤ p.1 := by
  sorry

open Classical in
/-- **An entry is computed by merging the children one at a time (Proposition 10.26(a)).** The entry at a node is the
frontier, over the levels `ρ` of its bag, of the staircase that starts from the bag's own cost and bound and takes in
the children's entries at `ρ` one after another, each merge within the budget. -/
theorem Circumstance.entry_merged [Finite X] [Nonempty X] {Bud : Set M} (hBud : IsLowerSet Bud) {V : Finset β} {n : ℕ}
    {ch : Fin n → Decomp β} (hT : (Decomp.node V n ch).Valid) (B : Finset β) (σ : β → X) :
    S.table Bud (.node V n ch) B σ = Decompose.front (⋃ ρ ∈ {ρ : β → X | (∀ b ∈ B, ρ b = σ b) ∧
      (∀ b ∈ V \ B, ρ b ∈ S.opts b) ∧
        ∀ k, S.movers (S.treads k) ⊆ V → ¬S.movers (S.treads k) ⊆ B → S.ok k (S.value univ ρ)},
      ({(∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
          S.bound r (S.value univ ρ))} :: List.ofFn fun i => S.table Bud (ch i) V ρ).foldr (merge Bud)
        (Decompose.front (0 ∩ {p | p.1 ∈ Bud}))) := by
  sorry

omit [Fintype R] [Fintype β] [DecidableEq β] [IsOrderedAddMonoid M] in
/-- **How many merges (Proposition 10.26(a)).** Let each block have at most `ℓ ≥ 1` levels and each bag at most `w`
blocks (the text's `tw + 1`). The levels of a bag then number at most `ℓ^w`, and `Decomp.merges`, one merge for each
child at each choice of a bag's levels, are at most `ℓ^w` times the number of bags less one. Each merge forms at most
`P²` pairs, when each staircase has at most `P` points (`table_index`). -/
theorem Circumstance.program_merges [Finite X] {w l : ℕ} (hl : 1 ≤ l) (hopts : ∀ b, (S.opts b).ncard ≤ l) (T : Decomp β)
    (hw : T.Within w) :
    (∀ V : Finset β, V.card ≤ w → Nat.card ((b : V) → S.opts b) ≤ l ^ w) ∧
      T.merges (fun V => Nat.card ((b : V) → S.opts b)) + l ^ w ≤ T.size * l ^ w := by
  sorry

end Program

end Circumstance

/-! ## 7. The number of combinations, and the best size of a subsystem (Proposition 10.26) -/

/-- (definition) The combinations formed up a tree: at each subsystem the product of the sizes of its parts'
frontiers, `f` of each, and one at each block. -/
def combos {β : Type*} (f : Nest β → ℕ) : Nest β → ℕ
  | .leaf _ => 1
  | .node _ ch => ∑ i, combos f (ch i) + ∏ i, f (ch i)

/-- (definition) Every subsystem of the tree has two parts. -/
def Binary {β : Type*} : Nest β → Prop
  | .leaf _ => True
  | .node n ch => n = 2 ∧ ∀ i, Binary (ch i)

/-- **The combinations of a binary tree (Proposition 10.26(a)).** In a binary tree over `n` disjoint blocks, whose
subsystems' frontiers have at most `F ≥ 1` points each, the combinations formed are at most `(2n − 1) F²`. -/
theorem binary_combinations {β : Type*} [DecidableEq β] {f : Nest β → ℕ} {F : ℕ} (hF : 1 ≤ F) (T : Nest β)
    (hT : T.Valid) (h2 : Binary T) (hf : T.All fun T' => f T' ≤ F) :
    combos f T ≤ (2 * T.blocks.card - 1) * F ^ 2 := by
  sorry

/-- **The count for the advice (Proposition 10.26(a)).** In a circumstance, take a binary tree over `n` disjoint blocks.
Let each of its subsystems' feasible configurations take at most `P ≥ 1` costs, let its boundary have at most `b` terms,
and let what its blocks together contribute to each take at most `N ≥ 1` values (the text's `K`). The combinations that
`Circumstance.climb` forms are at most `(2n − 1) P² N^(2b)`. -/
theorem tree_combinations {β τ R K X : Type*} {W : τ → Type*} {M : Type*} [∀ t, AddCommMonoid (W t)]
    [∀ t, PartialOrder (W t)] [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [∀ t, IsOrderedAddMonoid (W t)] [Fintype R] [DecidableEq β] [Finite β] [Finite X] [Nonempty X]
    (S : Circumstance β τ R K X W M) {Bud : Set M} (hBud : IsLowerSet Bud) {P N b : ℕ} (hP : 1 ≤ P) (hN : 1 ≤ N)
    (T : Nest β) (hT : T.Valid) (h2 : Binary T)
    (hcost : T.All fun T' =>
      ((fun σ => ∑ i ∈ T'.blocks, S.cost i (σ i)) '' {σ | S.Feasible Bud T'.blocks σ}).ncard ≤ P)
    (hbd : T.All fun T' => ∃ E : Finset τ, (E : Set τ) = S.boundary T'.blocks ∧ E.card ≤ b ∧
      ∀ t ∈ E, (Set.range fun σ : β → X => ∑ i ∈ T'.blocks, S.contrib i (σ i) t).ncard ≤ N) :
    combos (fun T' => (S.climb Bud T').ncard) T ≤ (2 * T.blocks.card - 1) * (P ^ 2 * N ^ (2 * b)) := by
  sorry

/-- (helper) The root of `x eˣ = y` in logarithms: `log y = log x + x`. -/
theorem log_root {x y : ℝ} (hx : 0 < x) (h : x * Real.exp x = y) : Real.log y = Real.log x + x := by
  sorry

/-- **The best size for a large overhead (Proposition 10.26(b)).** Let `s > 0` be the root of
`c e^(αs) (αs − 1) = a`, with `c`, `a`, `α > 0`, and `αs ≥ 2`. Then `α s` exceeds
`log(a/c) − log log(a/(e c))` by an amount between `0` and `log(αs − 1)/(αs − 1)`, which is at most `2/√(αs − 1)`. -/
theorem size_approx {c α a s : ℝ} (hc : 0 < c) (hs : 2 ≤ α * s) (h : c * Real.exp (α * s) * (α * s - 1) = a) :
    0 ≤ α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c)))) ∧
      α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c)))) ≤
        Real.log (α * s - 1) / (α * s - 1) ∧
      Real.log (α * s - 1) / (α * s - 1) ≤ 2 / √(α * s - 1) := by
  sorry

/-- **The approximation is good when the overhead is large (Proposition 10.26(b)).** For every `ε > 0` there is a ratio
`q` such that, whenever the overhead `a` is at least `q` times `c`, the root's `α s` is within `ε` of
`log(a/c) − log log(a/(e c))`. -/
theorem size_approx_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, ∀ c α a s : ℝ, 0 < c → 1 < α * s → c * Real.exp (α * s) * (α * s - 1) = a → q * c ≤ a →
      |α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c))))| ≤ ε := by
  sorry

/-- **What doubling the overhead adds (Proposition 10.26(b)).** Let `s` and `s'` be the best sizes at the overheads
`a` and `2a`, with `αs > 1`. Then `α(s' − s)` lies between `log 2 · (1 − 1/(αs − 1))` and `log 2`: about `log 2/α`
blocks more when `αs` is large. -/
theorem doubling_overhead {c α a s s' : ℝ} (hc : 0 < c) (hs : 1 < α * s) (hs' : 1 < α * s')
    (h : c * Real.exp (α * s) * (α * s - 1) = a) (h' : c * Real.exp (α * s') * (α * s' - 1) = 2 * a) :
    Real.log 2 * (1 - 1 / (α * s - 1)) ≤ α * (s' - s) ∧ α * (s' - s) ≤ Real.log 2 := by
  sorry

end Veil.AdviceTree
