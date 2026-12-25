/-
veil: release 57, the advice by subsystems: what Propositions 10.25 and 10.26 still held on paper. PROOFS,
23 December 2026.
The statements are those of statements/AdviceTree_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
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
  refine Decompose.front_eq_of_covers ⟨?_, ?_⟩
  · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, ⟨fun i => (h1 i).1, h2⟩, rfl⟩
  · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    choose y hy hyx using fun i => (Decompose.front_covers (hP i)).2 (x i) (h1 i)
    exact ⟨F y, ⟨y, ⟨hy, hD hyx h2⟩, rfl⟩, hF hyx⟩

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
  cases T with
  | leaf b => exact h
  | node n ch => exact h.1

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
  induction T with
  | node V n ch ih =>
    intro b hb
    rcases h with h | ⟨i, h⟩
    · exact mem_coe.mpr (mem_union_left _ (h hb))
    · exact mem_coe.mpr (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, ih i h hb⟩))

/-- (helper) The root's bag lies in the tree. -/
theorem Decomp.bag_subset {β : Type*} [DecidableEq β] (T : Decomp β) : T.bag ⊆ T.down := by
  cases T; exact subset_union_left

/-- **Blocks that are pairwise in a bag are all in one bag (Proposition 10.26(a)).** The blocks that a route or a
threshold reads are pairwise joined in the graph, and a tree decomposition has each joined pair in some bag; so some
bag holds them all. -/
theorem Decomp.clique_in_bag {β : Type*} [DecidableEq β] {T : Decomp β} (hT : T.Valid) {C : Set β}
    (h : ∀ b ∈ C, ∀ c ∈ C, T.Holds {b, c}) : T.Holds C := by
  induction T with
  | node V n ch ih =>
    obtain ⟨h1, h2, h3⟩ := hT
    by_cases hV : C ⊆ V
    · exact Or.inl hV
    obtain ⟨c, hc, hcV⟩ := Set.not_subset.mp hV
    -- `c` is outside the root's bag, so in one child only
    have hci : ∃ i, c ∈ (ch i).down := by
      rcases h c hc c hc with h' | ⟨i, h'⟩
      · exact absurd (h' (by simp)) hcV
      · exact ⟨i, h'.subset_down (by simp)⟩
    obtain ⟨i, hi⟩ := hci
    have hall : ∀ d ∈ C, d ∈ (ch i).down := fun d hd => by
      rcases h c hc d hd with h' | ⟨j, h'⟩
      · exact absurd (h' (by simp)) hcV
      · have hcj : c ∈ (ch j).down := h'.subset_down (by simp)
        have hij : j = i := by
          by_contra hne; exact hcV (h3 j i hne c hcj hi)
        exact hij ▸ h'.subset_down (by simp)
    refine Or.inr ⟨i, ih i (h1 i) fun d hd e he => ?_⟩
    -- a pair held elsewhere is held in the bag of this child
    have hbag : d ∈ V → e ∈ V → (ch i).Holds {d, e} := fun hdV heV => by
      have hd' := h2 i d hdV (hall d hd)
      have he' := h2 i e heV (hall e he)
      generalize ch i = T' at hd' he'
      cases T' with
      | node V' n' ch' =>
        refine Or.inl ?_
        rintro x (rfl | rfl)
        · exact hd'
        · exact he'
    rcases h d hd e he with h' | ⟨j, h'⟩
    · exact hbag (h' (by simp)) (h' (by simp))
    · by_cases hij : j = i
      · exact hij ▸ h'
      · exact hbag (h3 j i hij d (h'.subset_down (by simp)) (hall d hd))
          (h3 j i hij e (h'.subset_down (by simp)) (hall e he))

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
  exact ⟨h.1, h.2.trans (by exact_mod_cast hA)⟩

/-- (helper) A block that moves a term which `rd` reads is a mover. -/
theorem Circumstance.mem_movers {S : Circumstance β τ R K X W M} {rd : Set τ} {b : β} {t : τ} (ht : t ∈ rd)
    (h : S.moves b t) :
    b ∈ S.movers rd := by
  exact ⟨t, ht, h⟩

/-- (helper) Blocks that move none of the terms in question may be left out of a sum of contributions. -/
theorem Circumstance.sum_contrib_eq {A A' : Finset β} (hA : A ⊆ A') (σ : β → X) {t : τ} (h : ∀ b, S.moves b t → b ∈ A) :
    ∑ b ∈ A', S.contrib b (σ b) t = ∑ b ∈ A, S.contrib b (σ b) t := by
  exact (sum_subset hA fun b _ hb => S.contrib_zero _ _ _ fun hm => hb (h b hm)).symm

/-- (helper) At the terms of what is internal to `A`, a larger subsystem gives the same values. -/
theorem Circumstance.value_internal {A A' : Finset β} (hA : A ⊆ A') (σ : β → X) {rd : Set τ} (h : S.Internal A rd) :
    ∀ t ∈ rd, S.value A' σ t = S.value A σ t := by
  intro t ht
  unfold value
  rw [S.sum_contrib_eq hA σ fun b hb => by exact_mod_cast h.2 (mem_movers ht hb)]

variable [DecidableEq β] {parts : ι → Finset β}

/-- (helper) A sum over a subsystem is the sum over its parts. -/
theorem Circumstance.sum_parts {N : Type*} [AddCommMonoid N] (hdis : Pairwise (Function.onFun Disjoint parts))
    (f : β → N) :
    ∑ b ∈ univ.biUnion parts, f b = ∑ i, ∑ b ∈ parts i, f b := by
  exact sum_biUnion fun _ _ _ _ hij => hdis hij

/-- (helper) A part lies in the subsystem. -/
theorem Circumstance.part_subset (i : ι) : parts i ⊆ univ.biUnion parts := by
  exact subset_biUnion_of_mem parts (mem_univ i)

/-- (helper) A term of a boundary, or one read by what is not internal to any part, shows all its contributions in the
parts' summaries. -/
theorem Circumstance.sum_boundary [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) {t : τ}
    (h : ∀ i, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i)) :
    ∑ i, (S.summary (parts i) σ).2.2 t = ∑ b ∈ univ.biUnion parts, S.contrib b (σ b) t := by
  rw [sum_parts hdis]
  refine sum_congr rfl fun i _ => ?_
  unfold summary
  by_cases hi : ∃ b ∈ parts i, S.moves b t
  · exact ite_eq_left (h i hi)
  · push Not at hi
    have h0 : ∑ b ∈ parts i, S.contrib b (σ b) t = 0 := sum_eq_zero fun b hb => S.contrib_zero _ _ _ (hi b hb)
    simp only [h0, ite_self]

/-- (helper) The newly internal read the joined values as the whole subsystem gives them. -/
theorem Circumstance.joined_new [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) {rd : Set τ}
    (hrd : ∀ i, ¬S.Internal (parts i) rd → ∀ t ∈ rd, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i))
    (h : S.New parts (univ.biUnion parts) rd) :
    ∀ t ∈ rd, S.joined (fun i => S.summary (parts i) σ) t = S.value (univ.biUnion parts) σ t := by
  intro t ht
  unfold joined value
  rw [S.sum_boundary hdis σ fun i hi => hrd i (h.2 i) t ht hi]

omit [Fintype ι] [DecidableEq β] in
/-- (helper) A term that a route not internal to a part reads is on the part's boundary, if the part moves it. -/
theorem Circumstance.route_boundary (r : R) (i : ι) (h : ¬S.Internal (parts i) (S.reads r)) :
    ∀ t ∈ S.reads r, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i) := by
  exact fun _ ht hb => ⟨hb, Or.inr (Or.inl ⟨r, ht, h⟩)⟩

omit [Fintype ι] [DecidableEq β] in
/-- (helper) The same for a threshold. -/
theorem Circumstance.threshold_boundary (k : K) (i : ι) (h : ¬S.Internal (parts i) (S.treads k)) :
    ∀ t ∈ S.treads k, (∃ b ∈ parts i, S.moves b t) → t ∈ S.boundary (parts i) := by
  exact fun _ ht hb => ⟨hb, Or.inr (Or.inr ⟨k, ht, h⟩)⟩

/-- (helper) A term on the subsystem's boundary is on the boundary of each part that moves it. -/
theorem Circumstance.boundary_parts {t : τ} (ht : t ∈ S.boundary (univ.biUnion parts)) (i : ι)
    (hi : ∃ b ∈ parts i, S.moves b t) :
    t ∈ S.boundary (parts i) := by
  obtain ⟨_, h | ⟨r, hr, h⟩ | ⟨k, hk, h⟩⟩ := ht
  · obtain ⟨b, hb, hm⟩ := h
    exact ⟨hi, Or.inl ⟨b, fun h => hb (part_subset i h), hm⟩⟩
  · exact ⟨hi, Or.inr (Or.inl ⟨r, hr, fun h' => h (h'.mono (part_subset i))⟩)⟩
  · exact ⟨hi, Or.inr (Or.inr ⟨k, hk, fun h' => h (h'.mono (part_subset i))⟩)⟩

omit [Fintype ι] [DecidableEq β] in
/-- (helper) What is internal to two parts is internal to one: the parts are disjoint. -/
theorem Circumstance.internal_unique (hdis : Pairwise (Function.onFun Disjoint parts)) {rd : Set τ} {i j : ι}
    (hi : S.Internal (parts i) rd) (hj : S.Internal (parts j) rd) : i = j := by
  by_contra hne
  obtain ⟨b, hb⟩ := hi.1
  exact Finset.disjoint_left.mp (hdis hne) (hi.2 hb) (hj.2 hb)

/-- **A summary is a function of the parts' summaries (Proposition 10.25(a)).** Let a subsystem be the union of
finitely many disjoint parts. The summary of each of its configurations is `combine` of the summaries that the
configuration has in the parts. -/
theorem Circumstance.summary_of_parts [Fintype R] (hdis : Pairwise (Function.onFun Disjoint parts)) (σ : β → X) :
    S.summary (univ.biUnion parts) σ =
      S.combine parts (univ.biUnion parts) fun i => S.summary (parts i) σ := by
  classical
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact sum_parts hdis _
  · -- the internal routes are those of the parts and the newly internal ones
    have h1 : ∀ i, (S.summary (parts i) σ).2.1 =
        ∑ r with S.Internal (parts i) (S.reads r), S.bound r (S.value (univ.biUnion parts) σ) := fun i => by
      unfold summary
      exact sum_congr rfl fun r hr => (S.bound_reads r _ _
        (S.value_internal (part_subset i) σ (mem_filter.mp hr).2)).symm
    have h2 : ∑ r with S.New parts (univ.biUnion parts) (S.reads r),
          S.bound r (S.joined fun i => S.summary (parts i) σ) =
        ∑ r with S.New parts (univ.biUnion parts) (S.reads r), S.bound r (S.value (univ.biUnion parts) σ) :=
      sum_congr rfl fun r hr => S.bound_reads r _ _
        (S.joined_new hdis σ (fun i h => S.route_boundary r i h) (mem_filter.mp hr).2)
    have h3 : (univ.filter fun r => S.Internal (univ.biUnion parts) (S.reads r)) =
        (univ.biUnion fun i => univ.filter fun r => S.Internal (parts i) (S.reads r)) ∪
          univ.filter fun r => S.New parts (univ.biUnion parts) (S.reads r) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
      constructor
      · intro h
        by_cases hi : ∃ i, S.Internal (parts i) (S.reads r)
        · exact Or.inl hi
        · push Not at hi; exact Or.inr ⟨h, hi⟩
      · rintro (⟨i, h⟩ | h)
        · exact h.mono (part_subset i)
        · exact h.1
    show ∑ r with S.Internal (univ.biUnion parts) (S.reads r), S.bound r (S.value (univ.biUnion parts) σ) =
      ∑ i, (S.summary (parts i) σ).2.1 + ∑ r with S.New parts (univ.biUnion parts) (S.reads r),
        S.bound r (S.joined fun i => S.summary (parts i) σ)
    rw [h2, h3, sum_union, sum_biUnion]
    · rw [sum_congr rfl fun i _ => (h1 i).symm]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun r hr hr' => hij ?_
      exact S.internal_unique hdis (mem_filter.mp hr).2 (mem_filter.mp hr').2
    · refine Finset.disjoint_left.mpr fun r hr hr' => ?_
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp hr').2.2 i (mem_filter.mp hi).2
  · funext t
    show (if t ∈ S.boundary (univ.biUnion parts) then _ else _) = if t ∈ S.boundary (univ.biUnion parts) then _ else _
    by_cases ht : t ∈ S.boundary (univ.biUnion parts)
    · rw [ite_eq_left ht, ite_eq_left ht, S.sum_boundary hdis σ (S.boundary_parts ht)]
    · rw [ite_eq_right ht, ite_eq_right ht]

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
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ⟨fun b hb => h1 b (part_subset i hb), hBud ?_ h2, fun k hk => ?_⟩, ?_, fun k hk => ?_⟩
    · exact sum_le_sum_of_subset_of_nonneg (part_subset i) fun b _ _ => S.cost_nonneg _ _
    · exact S.ok_reads k _ _ (S.value_internal (part_subset i) σ hk) (h3 k (hk.mono (part_subset i)))
    · have := sum_parts hdis fun b => S.cost b (σ b)
      rw [this] at h2; exact h2
    · exact S.ok_reads k _ _ (fun t ht => (S.joined_new hdis σ (fun i h => S.threshold_boundary k i h) hk t ht).symm)
        (h3 k hk.1)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b hb => ?_, ?_, fun k hk => ?_⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
      exact (h1 i).1 b hi
    · rw [sum_parts hdis fun b => S.cost b (σ b)]; exact h2
    · by_cases hi : ∃ i, S.Internal (parts i) (S.treads k)
      · obtain ⟨i, hi⟩ := hi
        exact S.ok_reads k _ _ (fun t ht => (S.value_internal (part_subset i) σ hi t ht).symm) ((h1 i).2.2 k hi)
      · push Not at hi
        exact S.ok_reads k _ _ (S.joined_new hdis σ (fun i h => S.threshold_boundary k i h) ⟨hk, hi⟩)
          (h3 k ⟨hk, hi⟩)

variable [∀ t, IsOrderedAddMonoid (W t)]

omit [DecidableEq β] [IsOrderedAddMonoid M] in
/-- (helper) Lower summaries of the parts give lower values. -/
theorem Circumstance.joined_mono : Monotone (S.joined (ι := ι)) := by
  exact fun _ _ h t =>
  add_le_add le_rfl (sum_le_sum fun i _ => (h i).2.2 t)

omit [DecidableEq β] in
/-- **The map is monotone in each part's summary, and the set is closed downward (Proposition 10.25(a)).** -/
theorem Circumstance.combine_mono [Fintype R] (parts : ι → Finset β) (A : Finset β) {Bud : Set M}
    (hBud : IsLowerSet Bud) :
    Monotone (S.combine parts A) ∧ IsLowerSet (S.within Bud parts A) := by
  classical
  refine ⟨fun x y h => ⟨?_, ?_, fun t => ?_⟩, fun x y h hx => ⟨hBud ?_ hx.1, fun k hk => ?_⟩⟩
  · exact sum_le_sum fun i _ => (h i).1
  · exact add_le_add (sum_le_sum fun i _ => (h i).2.1) (sum_le_sum fun r _ => S.bound_mono r (S.joined_mono h))
  · show (if _ then _ else _) ≤ if _ then _ else _
    split_ifs
    · exact sum_le_sum fun i _ => (h i).2.2 t
    · exact le_rfl
  · exact sum_le_sum fun i _ => (h i).1
  · exact S.ok_anti k _ _ (S.joined_mono h) (hx.2 k hk)

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] in
/-- (helper) Summaries and feasibility read only the subsystem's own levels. -/
theorem Circumstance.summary_congr [Fintype R] {A : Finset β} {σ σ' : β → X} (h : ∀ b ∈ A, σ b = σ' b) (Bud : Set M) :
    S.summary A σ = S.summary A σ' ∧ (S.Feasible Bud A σ ↔ S.Feasible Bud A σ') := by
  have h1 : ∀ t, ∑ b ∈ A, S.contrib b (σ b) t = ∑ b ∈ A, S.contrib b (σ' b) t := fun t =>
    sum_congr rfl fun b hb => by rw [h b hb]
  have h2 : ∑ b ∈ A, S.cost b (σ b) = ∑ b ∈ A, S.cost b (σ' b) := sum_congr rfl fun b hb => by rw [h b hb]
  have h3 : S.value A σ = S.value A σ' := funext fun t => by unfold value; rw [h1]
  refine ⟨?_, ?_⟩
  · unfold summary; simp only [h1, h2, h3]
  · unfold Feasible; rw [h2, h3]
    exact and_congr_left fun _ => forall₂_congr fun b hb => by rw [h b hb]

/-- **A subsystem is a block (Proposition 10.25(a)).** A subsystem's frontier is the frontier of what its parts'
frontiers combine to, among the combinations within the budget that meet the newly internal thresholds. -/
theorem Circumstance.frontier_of_parts [Fintype R] [Finite β] [Finite X] [Nonempty X]
    (hdis : Pairwise (Function.onFun Disjoint parts)) {Bud : Set M} (hBud : IsLowerSet Bud) :
    S.frontier Bud (univ.biUnion parts) = Decompose.front (S.combine parts (univ.biUnion parts) ''
      {x | (∀ i, x i ∈ S.frontier Bud (parts i)) ∧ x ∈ S.within Bud parts (univ.biUnion parts)}) := by
  classical
  obtain ⟨hmono, hlow⟩ := S.combine_mono parts (univ.biUnion parts) hBud
  have hfin : ∀ i, (S.summary (parts i) '' {σ | S.Feasible Bud (parts i) σ}).Finite := fun i => Set.toFinite _
  unfold frontier
  rw [← front_pi hmono hlow hfin]
  congr 1
  ext s
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨h1, h2⟩ := (S.feasible_iff_parts hdis hBud σ).mp hσ
    exact ⟨fun i => S.summary (parts i) σ, ⟨fun i => ⟨σ, h1 i, rfl⟩, h2⟩, (S.summary_of_parts hdis σ).symm⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    choose ρ hρ hρx using h1
    -- glue the parts' configurations; the parts are disjoint
    set σ : β → X := fun b => if h : ∃ i, b ∈ parts i then ρ h.choose b else Classical.arbitrary X with hσ
    have hglue : ∀ i, ∀ b ∈ parts i, ρ i b = σ b := by
      intro i b hb
      have h : ∃ i, b ∈ parts i := ⟨i, hb⟩
      have hi : h.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) h.choose_spec hb
      simp only [hσ, h, dite_true, hi]
    have hx : (fun i => S.summary (parts i) σ) = x := funext fun i => by
      rw [← hρx i]; exact ((S.summary_congr (hglue i) Bud).1).symm
    refine ⟨σ, (S.feasible_iff_parts hdis hBud σ).mpr ⟨fun i => (S.summary_congr (hglue i) Bud).2.mp (hρ i), ?_⟩, ?_⟩
    · rw [hx]; exact h2
    · rw [S.summary_of_parts hdis, hx]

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
  induction T with
  | leaf b => rfl
  | node n ch ih =>
    have h : ∀ i, S.climb Bud (ch i) = S.frontier Bud (ch i).blocks := fun i => ih i (hT.1 i)
    rw [climb, Nest.blocks, S.frontier_of_parts hT.2 hBud]
    simp only [h]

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
  have h : ∀ (t : τ) (rd : Set τ), t ∈ rd → (∃ b ∈ univ, S.moves b t) → S.Internal univ rd :=
    fun t rd ht ⟨b, _, hb⟩ => ⟨⟨b, t, ht, hb⟩, fun _ _ => mem_univ _⟩
  refine Set.eq_empty_of_forall_notMem fun t ⟨hm, hr⟩ => ?_
  rcases hr with ⟨b, hb, _⟩ | ⟨r, hr, hn⟩ | ⟨k, hk, hn⟩
  · exact hb (mem_univ b)
  · exact hn (h t _ hr hm)
  · exact hn (h t _ hk hm)

omit [Fintype R] [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) Terms that no block moves keep their values. -/
theorem Circumstance.value_unmoved [Fintype β] (σ : β → X) {rd : Set τ} (h : ¬(S.movers rd).Nonempty) :
    ∀ t ∈ rd, S.value univ σ t = S.base t := by
  intro t ht
  unfold value
  rw [sum_eq_zero fun b _ => S.contrib_zero _ _ _ fun hm => h ⟨b, t, ht, hm⟩, add_zero]

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) At the top the summary is the pair of cost and bound, but for the unmoved routes. -/
theorem Circumstance.summary_whole [Fintype β] (σ : β → X) :
    S.summary univ σ = (S.totalCost σ, S.totalBound σ - S.unmoved, 0) := by
  classical
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have h1 : S.unmoved = ∑ r with ¬(S.movers (S.reads r)).Nonempty, S.bound r (S.value univ σ) :=
      sum_congr rfl fun r hr => (S.bound_reads r _ _ (S.value_unmoved σ (mem_filter.mp hr).2)).symm
    have h2 : (univ.filter fun r => S.Internal univ (S.reads r)) =
        univ.filter fun r => (S.movers (S.reads r)).Nonempty :=
      filter_congr fun r _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩
    have h3 := sum_filter_add_sum_filter_not univ (fun r => (S.movers (S.reads r)).Nonempty)
      fun r => S.bound r (S.value univ σ)
    show ∑ r with S.Internal univ (S.reads r), S.bound r (S.value univ σ) = S.totalBound σ - S.unmoved
    rw [h1, h2]; unfold totalBound; linarith
  · funext t
    show (if t ∈ S.boundary univ then _ else _) = _
    rw [S.boundary_whole]
    exact ite_eq_right (Set.notMem_empty t)

omit [Fintype R] [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] [Finite X] [Nonempty X] in
/-- (helper) Admissible is feasible for the whole, once the thresholds that no block moves are checked. -/
theorem Circumstance.admissible_iff [Fintype β] (hU : S.UnmovedMet) (Bud : Set M) (σ : β → X) :
    S.Admissible Bud σ ↔ S.Feasible Bud univ σ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun b _ => h1 b, h2, fun k _ => h3 k⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => h1 b (mem_univ b), h2, fun k => ?_⟩
    by_cases h : (S.movers (S.treads k)).Nonempty
    · exact h3 k ⟨h, fun _ _ => mem_univ _⟩
    · exact S.ok_reads k _ _ (fun t ht => (S.value_unmoved σ h t ht).symm) (hU k h)

/-- (helper) A map that keeps the order both ways on a set carries the set's frontier to the frontier of its image. -/
theorem Circumstance.front_image {γ γ' : Type*} [Preorder γ] [Preorder γ'] {g : γ → γ'} {P : Set γ}
    (hg : ∀ x ∈ P, ∀ y ∈ P, g x ≤ g y ↔ x ≤ y) : Decompose.front (g '' P) = g '' Decompose.front P := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    exact ⟨x, ⟨hx, fun y hy h => (hg x hx y hy).mp (hmin ⟨y, hy, rfl⟩ ((hg y hy x hx).mpr h))⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ h
    exact (hg x hx y hy).mpr (hmin hy ((hg y hy x hx).mp h))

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
  unfold report
  rw [S.climb_eq hBud T hT, hall]
  unfold frontier
  rw [← front_image, Set.image_image]
  · congr 1
    ext p
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ, (S.admissible_iff hU Bud σ).mpr hσ, ?_⟩
      show (S.totalCost σ, S.totalBound σ) = ((S.summary univ σ).1, (S.summary univ σ).2.1 + S.unmoved)
      rw [S.summary_whole]; simp
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ, (S.admissible_iff hU Bud σ).mp hσ, ?_⟩
      show ((S.summary univ σ).1, (S.summary univ σ).2.1 + S.unmoved) = (S.totalCost σ, S.totalBound σ)
      rw [S.summary_whole]; simp
  · rintro _ ⟨σ, _, rfl⟩ _ ⟨ρ, _, rfl⟩
    simp only [S.summary_whole]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, le_of_add_le_add_right h2, le_rfl⟩
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, by simpa using h2⟩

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
  rw [S.tree_gives_advice hU hBud T hT hall]
  have hfin : ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}).Finite := Set.toFinite _
  have h2 : ∀ σ, S.Admissible Bud σ → ∃ p ∈ Decompose.front
      ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}),
        p.1 ≤ S.totalCost σ ∧ p.2 ≤ S.totalBound σ := fun σ hσ => by
    obtain ⟨p, hp, hle⟩ := (Decompose.front_covers hfin).2 _ ⟨σ, hσ, rfl⟩
    exact ⟨p, hp, hle.1, hle.2⟩
  refine ⟨fun p hp => ?_, h2, fun p hp hmin σ hσ => ⟨?_, fun he hlt => ?_⟩⟩
  · obtain ⟨σ, hσ, h⟩ := hp.1
    exact ⟨σ, hσ, h⟩
  · obtain ⟨q, hq, _, hle⟩ := h2 σ hσ
    exact (hmin q hq).trans hle
  · have := hp.2 ⟨σ, hσ, rfl⟩ ⟨hlt.le, he.le⟩
    exact absurd this.1 (not_le_of_gt hlt)

/-- **Every budget from one computation (Proposition 10.25(d)).** Compute the frontier up the tree without the budget.
For every budget, a set of costs closed downward, each configuration admissible within it has a reported pair within
it that is no worse, and that pair is the cost and bound of a configuration admissible within it. So the least bound
at every budget is read off the kept frontier, and a change of budget recomputes nothing. (Nor does a change of the
allowance, which enters none of this.) -/
theorem Circumstance.every_budget [Fintype β] (hU : S.UnmovedMet) (T : Nest β) (hT : T.Valid) (hall : T.blocks = univ)
    {Bud : Set M} (hBud : IsLowerSet Bud) (σ : β → X) (hσ : S.Admissible Bud σ) :
    ∃ p ∈ S.report Set.univ T, p.1 ∈ Bud ∧ p.1 ≤ S.totalCost σ ∧ p.2 ≤ S.totalBound σ ∧
      ∃ ρ, S.Admissible Bud ρ ∧ (S.totalCost ρ, S.totalBound ρ) = p := by
  obtain ⟨h1, h2, _⟩ := S.first_stage hU isLowerSet_univ T hT hall
  obtain ⟨p, hp, h3, h4⟩ := h2 σ ⟨hσ.1, Set.mem_univ _, hσ.2.2⟩
  obtain ⟨ρ, hρ, hρp⟩ := h1 p hp
  have h5 : p.1 ∈ Bud := hBud h3 hσ.2.1
  exact ⟨p, hp, h5, h3, h4, ρ, ⟨hρ.1, by rw [← hρp] at h5; exact h5, hρ.2.2⟩, hρp⟩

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
  have hne : ∀ b ∈ A, b ≠ b₀ := fun b hb h => hA (h ▸ hb)
  have h1 : ∀ σ : β → X, ∀ t, ∑ b ∈ A, (S.change b₀ O c w hw hc).contrib b (σ b) t = ∑ b ∈ A, S.contrib b (σ b) t :=
    fun σ t => sum_congr rfl fun b hb => by
      show Function.update S.contrib b₀ w b (σ b) t = _
      rw [Function.update_of_ne (hne b hb)]
  have h2 : ∀ σ : β → X, ∑ b ∈ A, (S.change b₀ O c w hw hc).cost b (σ b) = ∑ b ∈ A, S.cost b (σ b) :=
    fun σ => sum_congr rfl fun b hb => by
      show Function.update S.cost b₀ c b (σ b) = _
      rw [Function.update_of_ne (hne b hb)]
  have h3 : ∀ σ : β → X, (S.change b₀ O c w hw hc).value A σ = S.value A σ := fun σ => funext fun t => by
    unfold value; rw [h1]; rfl
  have h4 : ∀ σ : β → X, (S.change b₀ O c w hw hc).summary A σ = S.summary A σ := fun σ => by
    unfold summary; simp only [h1, h2, h3]; rfl
  have h5 : ∀ σ : β → X, (S.change b₀ O c w hw hc).Feasible Bud A σ ↔ S.Feasible Bud A σ := fun σ => by
    unfold Feasible; rw [h2, h3]
    refine and_congr_left fun _ => forall₂_congr fun b hb => ?_
    show σ b ∈ Function.update S.opts b₀ O b ↔ _
    rw [Function.update_of_ne (hne b hb)]
  unfold frontier
  simp only [h4, h5]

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
  refine ⟨fun T => ?_, fun n ch hT i j hi hj => ?_⟩
  · induction T with
    | leaf b => intro hb; exact S.frontier_change hw hc Bud hb
    | node n ch ih =>
      intro hb
      have h : ∀ i, (S.change b₀ O c w hw hc).climb Bud (ch i) = S.climb Bud (ch i) := fun i =>
        ih i fun h => hb (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
      rw [climb, climb]
      simp only [h]
      rfl
  · by_contra hne
    exact Finset.disjoint_left.mp (hT.2 hne) hi hj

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
  constructor
  · intro h
    have key : ∀ i t, (∃ b ∈ parts i, S.moves b t) → t ∉ S.boundary (parts i) := fun i t _ ht => by
      rw [h i] at ht; exact Set.notMem_empty t ht
    refine ⟨fun r ⟨b, t, ht, hb⟩ => ?_, fun k ⟨b, t, ht, hb⟩ => ?_, fun t ⟨b, hb⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := hall b
      refine ⟨i, ?_⟩
      by_contra hn
      exact key i t ⟨b, hi, hb⟩ ⟨⟨b, hi, hb⟩, Or.inr (Or.inl ⟨r, ht, fun h => hn h.2⟩)⟩
    · obtain ⟨i, hi⟩ := hall b
      refine ⟨i, ?_⟩
      by_contra hn
      exact key i t ⟨b, hi, hb⟩ ⟨⟨b, hi, hb⟩, Or.inr (Or.inr ⟨k, ht, fun h => hn h.2⟩)⟩
    · obtain ⟨i, hi⟩ := hall b
      refine ⟨i, fun b' hb' => ?_⟩
      by_contra hn
      exact key i t ⟨b, hi, hb⟩ ⟨⟨b, hi, hb⟩, Or.inl ⟨b', hn, hb'⟩⟩
  · rintro ⟨h1, h2, h3⟩ i
    have huniq : ∀ {b : β} {j : ι}, b ∈ parts i → b ∈ parts j → j = i := fun hi hj => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hne) hj hi
    refine Set.eq_empty_of_forall_notMem fun t ⟨⟨b, hb, hm⟩, hr⟩ => ?_
    rcases hr with ⟨b', hb', hm'⟩ | ⟨r, hr, hn⟩ | ⟨k, hk, hn⟩
    · obtain ⟨j, hj⟩ := h3 t ⟨b, hm⟩
      exact hb' (huniq hb (hj b hm) ▸ hj b' hm')
    · have hne : (S.movers (S.reads r)).Nonempty := ⟨b, t, hr, hm⟩
      obtain ⟨j, hj⟩ := h1 r hne
      have := huniq hb (by exact_mod_cast hj ⟨t, hr, hm⟩)
      exact hn ⟨hne, this ▸ hj⟩
    · have hne : (S.movers (S.treads k)).Nonempty := ⟨b, t, hk, hm⟩
      obtain ⟨j, hj⟩ := h2 k hne
      have := huniq hb (by exact_mod_cast hj ⟨t, hk, hm⟩)
      exact hn ⟨hne, this ▸ hj⟩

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
  classical
  have hz : ∀ i σ, (S.summary (parts i) σ).2.2 = 0 := fun i σ => funext fun t => by
    show (if t ∈ S.boundary (parts i) then _ else _) = _
    rw [h0 i]; exact ite_eq_right (Set.notMem_empty t)
  refine ⟨hz, ?_⟩
  -- nothing is newly internal
  have hnew : ∀ rd : Set τ, (∀ i, ¬S.Internal (parts i) rd → ∀ t ∈ rd, (∃ b ∈ parts i, S.moves b t) →
      t ∈ S.boundary (parts i)) → ¬S.New parts (univ.biUnion parts) rd := by
    rintro rd hrd ⟨⟨⟨b, t, ht, hb⟩, hsub⟩, hn⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (by exact_mod_cast hsub ⟨t, ht, hb⟩ : b ∈ univ.biUnion parts)
    have := hrd i (hn i) t ht ⟨b, hi, hb⟩
    rw [h0 i] at this; exact Set.notMem_empty t this
  have hcomb : ∀ x : ι → M × ℝ × ((t : τ) → W t), (∀ i, (x i).2.2 = 0) →
      S.combine parts (univ.biUnion parts) x = ∑ i, x i := by
    intro x hx
    have h1 : (univ.filter fun r => S.New parts (univ.biUnion parts) (S.reads r)) = ∅ :=
      filter_eq_empty_iff.mpr fun r _ => hnew _ fun i h => S.route_boundary r i h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, Prod.fst_sum]
      show ∑ i, (x i).2.1 + ∑ r with S.New parts (univ.biUnion parts) (S.reads r), S.bound r (S.joined x) = _
      rw [h1, sum_empty, add_zero]
    · rw [Prod.snd_sum, Prod.snd_sum]
      funext t
      show (if t ∈ S.boundary (univ.biUnion parts) then ∑ i, (x i).2.2 t else 0) = _
      have h2 : ∑ i, (x i).2.2 t = 0 := sum_eq_zero fun i _ => by rw [hx i]; rfl
      rw [h2, ite_self, sum_congr rfl fun i _ => hx i, sum_const_zero]; rfl
  have hzero : ∀ i, ∀ s ∈ S.frontier Bud (parts i), s.2.2 = 0 := fun i s hs => by
    obtain ⟨σ, _, rfl⟩ := hs.1; exact hz i σ
  rw [S.frontier_of_parts hdis hBud]
  congr 1
  ext s
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    rw [hcomb x fun i => hzero i _ (h1 i)]
    refine ⟨(Set.mem_finsetSum _ _ _).mpr ⟨x, fun {i} _ => h1 i, rfl⟩, ?_⟩
    show (∑ i, x i).1 ∈ Bud
    rw [Prod.fst_sum]; exact h2.1
  · rintro ⟨hs, hB⟩
    obtain ⟨x, hx, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hs
    refine ⟨x, ⟨fun i => hx (mem_univ i), ?_, fun k hk => ?_⟩, hcomb x fun i => hzero i _ (hx (mem_univ i))⟩
    · have : (∑ i, x i).1 ∈ Bud := hB
      rwa [Prod.fst_sum] at this
    · exact absurd hk (hnew _ fun i h => S.threshold_boundary k i h)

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
  refine ⟨fun i σ => sub_nonneg.mpr (hm i σ), hBud.prod (IsLowerSet.Iic _), fun σ => ?_⟩
  rw [Set.mem_prod, Prod.fst_sum, Prod.snd_sum]
  simp only [Set.mem_Iic, sum_sub_distrib, sub_le_sub_iff_right]

omit [Fintype ι] [DecidableEq β] [IsOrderedAddMonoid M] in
/-- **A threshold required of one subsystem alone (Proposition 10.25(e)).** Let no block raise a term: every
contribution is at most `0`. If a threshold is met with the terms at the values that one subsystem's blocks give them,
the others' blocks adding nothing, it is met at the whole. So a configuration chosen under that requirement is safe;
the requirement can shut others out (`Veil.AdviceTreeControls.one_sided_threshold_shuts_out`). -/
theorem Circumstance.threshold_of_one_part [Fintype β] (h0 : ∀ b x t, S.contrib b x t ≤ 0) (A : Finset β) (σ : β → X)
    (k : K)
    (h : S.ok k (S.value A σ)) : S.ok k (S.value univ σ) := by
  classical
  refine S.ok_anti k _ _ (fun t => ?_) h
  unfold value
  refine add_le_add le_rfl ?_
  rw [← sum_sdiff (subset_univ A)]
  calc ∑ b ∈ univ \ A, S.contrib b (σ b) t + ∑ b ∈ A, S.contrib b (σ b) t ≤
        0 + ∑ b ∈ A, S.contrib b (σ b) t := add_le_add (sum_nonpos fun b _ => h0 b _ t) le_rfl
    _ = _ := zero_add _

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
  classical
  have hinj : Set.InjOn (fun s : M × ℝ × ((t : τ) → W t) => (s.1, s.2.2)) (S.frontier Bud A) := by
    rintro ⟨m, h, w⟩ hx ⟨m', h', w'⟩ hy he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases le_total h h' with hle | hle
    · have h1 : ((m, h, w) : M × ℝ × ((t : τ) → W t)) ≤ (m, h', w) := ⟨le_rfl, hle, le_rfl⟩
      exact le_antisymm h1 (hy.2 hx.1 h1)
    · have h1 : ((m, h', w) : M × ℝ × ((t : τ) → W t)) ≤ (m, h, w) := ⟨le_rfl, hle, le_rfl⟩
      exact le_antisymm (hx.2 hy.1 h1) h1
  refine ⟨hinj, fun P N b E hE hEb hN hP hK => ?_⟩
  -- a point of the frontier, read as its cost and its contributions at the boundary
  have hmemE : ∀ t : E, (t : τ) ∈ S.boundary A := fun t => by rw [← hE]; exact t.2
  have hcost : ∀ s : S.frontier Bud A,
      s.1.1 ∈ (fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ} := fun s => by
    obtain ⟨σ, hσ, h⟩ := s.2.1
    exact ⟨σ, hσ, by rw [← h]; rfl⟩
  have hcon : ∀ (s : S.frontier Bud A) (t : E),
      s.1.2.2 t ∈ Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ) := fun s t => by
    obtain ⟨σ, _, h⟩ := s.2.1
    refine ⟨σ, ?_⟩
    rw [← h]
    exact (ite_eq_left (hmemE t)).symm
  have hoff : ∀ (s : S.frontier Bud A) (t : τ), t ∉ E → s.1.2.2 t = 0 := fun s t ht => by
    obtain ⟨σ, _, h⟩ := s.2.1
    rw [← h]
    exact ite_eq_right fun hb => ht (by rw [← hE] at hb; exact hb)
  have hcard := Nat.card_le_card_of_injective
    (β := ((fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ}) ×
      ((t : E) → Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ)))
    (fun s : S.frontier Bud A => (⟨s.1.1, hcost s⟩, fun t => ⟨s.1.2.2 t, hcon s t⟩)) (by
      intro s s' he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
      refine Subtype.ext (hinj s.2 s'.2 (Prod.ext he.1 (funext fun t => ?_)))
      by_cases ht : t ∈ E
      · exact congrArg Subtype.val (congrFun he.2 ⟨t, ht⟩)
      · exact (hoff s t ht).trans (hoff s' t ht).symm)
  rw [Nat.card_prod, Nat.card_pi] at hcard
  refine hcard.trans (Nat.mul_le_mul hP ?_)
  calc ∏ t : E, Nat.card (Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ)) ≤ ∏ _t : E, N :=
        prod_le_prod fun t _ => hK t t.2
    _ = N ^ E.card := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ N ^ b := Nat.pow_le_pow_right hN hEb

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
  intro t ht
  unfold value
  congr 1
  refine sum_congr rfl fun b _ => ?_
  by_cases hm : S.moves b t
  · rw [h b ⟨t, ht, hm⟩]
  · rw [S.contrib_zero _ _ _ hm, S.contrib_zero _ _ _ hm]

omit [Fintype R] [Fintype β] in
/-- (helper) What is evaluated at a node: at its own bag, or below one child. -/
theorem Circumstance.evalIn_node {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β} {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V) (rd : Set τ) :
    S.EvalIn (.node V n ch) B rd ↔ (S.movers rd ⊆ V ∧ ¬S.movers rd ⊆ B) ∨ ∃ i, S.EvalIn (ch i) V rd := by
  constructor
  · rintro ⟨h | ⟨i, h⟩, hn⟩
    · exact Or.inl ⟨h, hn⟩
    · by_cases hV : S.movers rd ⊆ V
      · exact Or.inl ⟨hV, hn⟩
      · exact Or.inr ⟨i, h, hV⟩
  · rintro (⟨h, hn⟩ | ⟨i, h, hn⟩)
    · exact ⟨Or.inl h, hn⟩
    · refine ⟨Or.inr ⟨i, h⟩, fun hsub => hn fun b hb => hB b (hsub hb) ?_⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, h.subset_down hb⟩)

omit [Fintype R] [Fintype β] in
/-- (helper) What is evaluated below a child is evaluated below no other. -/
theorem Circumstance.evalIn_unique {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β}
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) {rd : Set τ} {i j : Fin n}
    (hi : S.EvalIn (ch i) V rd) (hj : S.EvalIn (ch j) V rd) : i = j := by
  by_contra hne
  exact hi.2 fun b hb => hT i j hne b (hi.1.subset_down hb) (hj.1.subset_down hb)

omit [Fintype R] [Fintype β] in
/-- (helper) The blocks of a node below `B`: those of its bag, and those below each child, each once. -/
theorem Circumstance.sum_below {N : Type*} [AddCommMonoid N] {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β}
    {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V)
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) (f : β → N) :
    ∑ b ∈ (Decomp.node V n ch).down \ B, f b = ∑ b ∈ V \ B, f b + ∑ i, ∑ b ∈ (ch i).down \ V, f b := by
  have h1 : (Decomp.node V n ch).down \ B = V \ B ∪ univ.biUnion fun i => (ch i).down \ V := by
    ext b
    simp only [Decomp.down, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨h | ⟨i, h⟩, hn⟩
      · exact Or.inl ⟨h, hn⟩
      · by_cases hV : b ∈ V
        · exact Or.inl ⟨hV, hn⟩
        · exact Or.inr ⟨i, h, hV⟩
    · rintro (⟨h, hn⟩ | ⟨i, h, hn⟩)
      · exact ⟨Or.inl h, hn⟩
      · exact ⟨Or.inr ⟨i, h⟩, fun hb => hn (hB b hb (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)))⟩
  rw [h1, sum_union, sum_biUnion]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun b hi hj => (mem_sdiff.mp hi).2 ?_
    exact hT i j hij b (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
  · refine Finset.disjoint_left.mpr fun b hb hb' => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb'
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hb).1

omit [Fintype β] in
open Classical in
/-- (helper) The routes evaluated at a node, each once. -/
theorem Circumstance.sum_evalIn {V : Finset β} {n : ℕ} {ch : Fin n → Decomp β} {B : Finset β}
    (hB : ∀ b ∈ B, b ∈ (Decomp.node V n ch).down → b ∈ V)
    (hT : ∀ i j, i ≠ j → ∀ b ∈ (ch i).down, b ∈ (ch j).down → b ∈ V) (f : R → ℝ) :
    ∑ r with S.EvalIn (.node V n ch) B (S.reads r), f r =
      ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, f r +
        ∑ i, ∑ r with S.EvalIn (ch i) V (S.reads r), f r := by
  have h1 : (univ.filter fun r => S.EvalIn (.node V n ch) B (S.reads r)) =
      (univ.filter fun r => S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B) ∪
        univ.biUnion fun i => univ.filter fun r => S.EvalIn (ch i) V (S.reads r) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    exact S.evalIn_node hB (S.reads r)
  rw [h1, sum_union, sum_biUnion]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun r hi hj => hij ?_
    exact S.evalIn_unique hT (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr'
    exact (mem_filter.mp hi).2.2 (mem_filter.mp hr).2.1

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
  classical
  -- the pair of a configuration, taken apart
  have hpair : ∀ ρ : β → X, ((∑ b ∈ (Decomp.node V n ch).down \ B, S.cost b (ρ b),
        ∑ r with S.EvalIn (.node V n ch) B (S.reads r), S.bound r (S.value univ ρ)) : M × ℝ) =
      (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
        S.bound r (S.value univ ρ)) + ∑ i, ((∑ b ∈ (ch i).down \ V, S.cost b (ρ b),
          ∑ r with S.EvalIn (ch i) V (S.reads r), S.bound r (S.value univ ρ)) : M × ℝ) := fun ρ => by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]; exact sum_below hB hT _
    · rw [Prod.snd_add, Prod.snd_sum]; exact S.sum_evalIn hB hT _
  ext p
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4, rfl⟩
    refine ⟨ρ, h1, fun b hb => h2 b ?_, fun k hk hn => h3 k ((S.evalIn_node hB _).mpr (Or.inl ⟨hk, hn⟩)),
      fun i => (∑ b ∈ (ch i).down \ V, S.cost b (ρ b), ∑ r with S.EvalIn (ch i) V (S.reads r),
        S.bound r (S.value univ ρ)), fun i => ⟨ρ, fun _ _ => rfl, fun b hb => h2 b ?_,
          fun k hk => h3 k ((S.evalIn_node hB _).mpr (Or.inr ⟨i, hk⟩)), hBud ?_ h4, rfl⟩, h4, hpair ρ⟩
    · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2⟩
    · have h5 : b ∈ (Decomp.node V n ch).down :=
        mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, (mem_sdiff.mp hb).1⟩)
      exact mem_sdiff.mpr ⟨h5, fun h => (mem_sdiff.mp hb).2 (hB b h h5)⟩
    · show ∑ b ∈ (ch i).down \ V, S.cost b (ρ b) ≤ ∑ b ∈ (Decomp.node V n ch).down \ B, S.cost b (ρ b)
      refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => S.cost_nonneg _ _
      have h5 : b ∈ (Decomp.node V n ch).down :=
        mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, (mem_sdiff.mp hb).1⟩)
      exact mem_sdiff.mpr ⟨h5, fun h => (mem_sdiff.mp hb).2 (hB b h h5)⟩
  · rintro ⟨ρ, h1, h2, h3, x, hx, h4, rfl⟩
    choose η hη1 hη2 hη3 _ hηx using hx
    -- glue the children's levels onto the bag's
    set ω : β → X := fun b => if b ∈ V then ρ b else if h : ∃ i, b ∈ (ch i).down then η h.choose b else ρ b with hω
    have hV : ∀ b ∈ V, ω b = ρ b := fun b hb => by simp only [hω, hb, ite_true]
    have hch : ∀ i, ∀ b ∈ (ch i).down, ω b = η i b := fun i b hb => by
      by_cases hbV : b ∈ V
      · rw [hV b hbV, hη1 i b hbV]
      · have h : ∃ i, b ∈ (ch i).down := ⟨i, hb⟩
        have hi : h.choose = i := by
          by_contra hne; exact hbV (hT _ _ hne b h.choose_spec hb)
        simp only [hω, hbV, ite_false, h, dite_true, hi]
    have hωB : ∀ b ∈ B, ω b = σ b := fun b hb => by
      rw [← h1 b hb]
      by_cases hbV : b ∈ V
      · exact hV b hbV
      · have h : ¬∃ i, b ∈ (ch i).down := fun ⟨i, hi⟩ =>
          hbV (hB b hb (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)))
        simp only [hω, hbV, ite_false, h, dite_false]
    have hsum : ((∑ b ∈ (Decomp.node V n ch).down \ B, S.cost b (ω b),
          ∑ r with S.EvalIn (.node V n ch) B (S.reads r), S.bound r (S.value univ ω)) : M × ℝ) =
        (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
          S.bound r (S.value univ ρ)) + ∑ i, x i := by
      rw [hpair ω]
      congr 1
      · refine Prod.ext (sum_congr rfl fun b hb => by rw [hV b (mem_sdiff.mp hb).1]) (sum_congr rfl fun r hr => ?_)
        exact S.bound_reads r _ _ (S.value_local fun b hb => hV b ((mem_filter.mp hr).2.1 hb))
      · refine sum_congr rfl fun i _ => ?_
        rw [hηx i]
        refine Prod.ext (sum_congr rfl fun b hb => by rw [hch i b (mem_sdiff.mp hb).1]) (sum_congr rfl fun r hr => ?_)
        exact S.bound_reads r _ _ (S.value_local fun b hb =>
          hch i b (by exact_mod_cast (mem_filter.mp hr).2.1.subset_down hb))
    refine ⟨ω, hωB, fun b hb => ?_, fun k hk => ?_, h4, hsum.symm⟩
    · obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
      by_cases hbV : b ∈ V
      · rw [hV b hbV]; exact h2 b (mem_sdiff.mpr ⟨hbV, hb2⟩)
      · rcases mem_union.mp hb1 with h | h
        · exact absurd h hbV
        · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
          rw [hch i b hi]; exact hη2 i b (mem_sdiff.mpr ⟨hi, hbV⟩)
    · rcases (S.evalIn_node hB _).mp hk with ⟨h, hn⟩ | ⟨i, h⟩
      · exact S.ok_reads k _ _ (S.value_local fun b hb => (hV b (h hb)).symm) (h3 k h hn)
      · exact S.ok_reads k _ _ (S.value_local fun b hb =>
          (hch i b (by exact_mod_cast h.1.subset_down hb)).symm) (hη3 i k h)

/-- **Every table entry is right (Proposition 10.26(a)).** In a tree decomposition, the entry computed at a node is the
frontier of cost against bound over all the levels of the blocks in the bags at and below it, with the levels of the
parent's bag held fixed. -/
theorem Circumstance.table_eq [Finite X] [Nonempty X] {Bud : Set M} (hBud : IsLowerSet Bud) (T : Decomp β)
    (hT : T.Valid)
    (B : Finset β) (hB : ∀ b ∈ B, b ∈ T.down → b ∈ T.bag) (σ : β → X) :
    S.table Bud T B σ = Decompose.front (S.meant Bud T B σ) := by
  classical
  induction T generalizing B σ with
  | node V n ch ih =>
    obtain ⟨h1, h2, h3⟩ := hT
    have hih : ∀ i ρ, S.table Bud (ch i) V ρ = Decompose.front (S.meant Bud (ch i) V ρ) := fun i ρ =>
      ih i (h1 i) V (h2 i) ρ
    have hfin : ∀ i ρ, (S.meant Bud (ch i) V ρ).Finite := fun i ρ => by
      refine (Set.toFinite (Set.range fun η : β → X => ((∑ b ∈ (ch i).down \ V, S.cost b (η b),
        ∑ r with S.EvalIn (ch i) V (S.reads r), S.bound r (S.value univ η)) : M × ℝ))).subset ?_
      rintro p ⟨η, _, _, _, _, rfl⟩
      exact ⟨η, rfl⟩
    rw [S.meant_node hBud hB h3 σ, table]
    refine (Decompose.front_eq_of_covers ⟨?_, ?_⟩).symm
    · rintro p ⟨ρ, a1, a2, a3, x, hx, a4, a5⟩
      exact ⟨ρ, a1, a2, a3, x, fun i => by have := hx i; rw [hih] at this; exact this.1, a4, a5⟩
    · rintro p ⟨ρ, a1, a2, a3, x, hx, a4, rfl⟩
      choose y hy hyx using fun i => (Decompose.front_covers (hfin i ρ)).2 (x i) (hx i)
      have hle := add_le_add (le_refl ((∑ b ∈ V \ B, S.cost b (ρ b),
        ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, S.bound r (S.value univ ρ)) : M × ℝ))
          (sum_le_sum fun i (_ : i ∈ univ) => hyx i)
      exact ⟨_, ⟨ρ, a1, a2, a3, y, fun i => by rw [hih]; exact hy i, hBud hle.1 a4, rfl⟩, hle⟩

/-- **A table is indexed by the levels of the blocks shared with the parent (Proposition 10.26(a)).** In a tree
decomposition the entry depends on `σ` only at the blocks of `B` that are in the node's own bag. Its staircase has at
most one point for each cost, so at most `P` points when the costs in question take `P` values, those in `Q`. -/
theorem Circumstance.table_index [Finite X] [Nonempty X] {Bud : Set M} (hBud : IsLowerSet Bud) (T : Decomp β)
    (hT : T.Valid)
    (B : Finset β) (hB : ∀ b ∈ B, b ∈ T.down → b ∈ T.bag) {σ σ' : β → X} (h : ∀ b ∈ B, b ∈ T.bag → σ b = σ' b) :
    S.table Bud T B σ = S.table Bud T B σ' ∧ Set.InjOn Prod.fst (S.table Bud T B σ) ∧
      ∀ Q : Finset M, (∀ p ∈ S.meant Bud T B σ, p.1 ∈ Q) → (S.table Bud T B σ).ncard ≤ Q.card := by
  classical
  have hinj : Set.InjOn Prod.fst (S.table Bud T B σ) := by
    cases T with
    | node V n ch => rw [table]; exact Decompose.front_injOn_key _
  refine ⟨?_, hinj, fun Q hQ => ?_⟩
  · -- outside the tree the levels do not matter
    have key : ∀ σ σ' : β → X, (∀ b ∈ B, b ∈ T.bag → σ b = σ' b) → S.meant Bud T B σ ⊆ S.meant Bud T B σ' := by
      rintro σ σ' h p ⟨ρ, h1, h2, h3, h4, rfl⟩
      set ω : β → X := fun b => if b ∈ T.down then ρ b else σ' b with hω
      have hin : ∀ b ∈ T.down, ω b = ρ b := fun b hb => by simp only [hω, hb, ite_true]
      have hv : ∀ rd, S.EvalIn T B rd → ∀ t ∈ rd, S.value univ ω t = S.value univ ρ t := fun rd hrd =>
        S.value_local fun b hb => hin b (by exact_mod_cast hrd.1.subset_down hb)
      refine ⟨ω, fun b hb => ?_, fun b hb => ?_, fun k hk => ?_, h4, ?_⟩
      · by_cases hbT : b ∈ T.down
        · rw [hin b hbT, h1 b hb, h b hb (hB b hb hbT)]
        · simp only [hω, hbT, ite_false]
      · rw [hin b (mem_sdiff.mp hb).1]; exact h2 b hb
      · exact S.ok_reads k _ _ (fun t ht => (hv _ hk t ht).symm) (h3 k hk)
      · refine Prod.ext (sum_congr rfl fun b hb => by rw [hin b (mem_sdiff.mp hb).1]) (sum_congr rfl fun r hr => ?_)
        exact (S.bound_reads r _ _ (hv _ (mem_filter.mp hr).2)).symm
    rw [S.table_eq hBud T hT B hB, S.table_eq hBud T hT B hB]
    exact congrArg _ (Set.Subset.antisymm (key σ σ' h) (key σ' σ fun b hb hb' => (h b hb hb').symm))
  · rw [← hinj.ncard_image, ← Set.ncard_coe_finset Q]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet Q)
    rintro _ ⟨p, hp, rfl⟩
    rw [S.table_eq hBud T hT B hB] at hp
    exact hQ p hp.1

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
  classical
  have hev : ∀ rd : Set τ, (∀ b ∈ S.movers rd, ∀ c ∈ S.movers rd, T.Holds {b, c}) →
      (S.EvalIn T ∅ rd ↔ (S.movers rd).Nonempty) := fun rd h => by
    constructor
    · rintro ⟨_, hn⟩
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      exact hn (by rw [he]; exact Set.empty_subset _)
    · rintro ⟨b, hb⟩
      exact ⟨Decomp.clique_in_bag hT h, fun hsub => absurd (hsub hb) (by simp)⟩
  have hbound : ∀ ρ : β → X, ∑ r with S.EvalIn T ∅ (S.reads r), S.bound r (S.value univ ρ) + S.unmoved =
      S.totalBound ρ := fun ρ => by
    have h1 : S.unmoved = ∑ r with ¬(S.movers (S.reads r)).Nonempty, S.bound r (S.value univ ρ) :=
      sum_congr rfl fun r hr => (S.bound_reads r _ _ (S.value_unmoved ρ (mem_filter.mp hr).2)).symm
    rw [h1, filter_congr fun r _ => hev _ (hr r)]
    exact sum_filter_add_sum_filter_not univ (fun r => (S.movers (S.reads r)).Nonempty) _
  rw [S.table_eq hBud T hT ∅ (fun b hb => absurd hb (notMem_empty b)) σ, ← front_image]
  · congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨ρ, _, h2, h3, h4, rfl⟩, rfl⟩
      rw [sdiff_empty, hall] at h2 h4 ⊢
      refine ⟨ρ, ⟨fun b => h2 b (mem_univ b), h4, fun k => ?_⟩, Prod.ext rfl (hbound ρ).symm⟩
      by_cases hne : (S.movers (S.treads k)).Nonempty
      · exact h3 k ((hev _ (hk k)).mpr hne)
      · exact S.ok_reads k _ _ (fun t ht => (S.value_unmoved ρ hne t ht).symm) (hU k hne)
    · rintro ⟨ρ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨_, ⟨ρ, fun b hb => absurd hb (notMem_empty b), fun b _ => h1 b, fun k _ => h3 k, ?_, rfl⟩, ?_⟩
      · rw [sdiff_empty, hall]; exact h2
      · rw [sdiff_empty, hall]; exact Prod.ext rfl (hbound ρ)
  · rintro x _ y _
    exact ⟨fun h => ⟨h.1, by simpa using h.2⟩, fun h => ⟨h.1, by simpa using h.2⟩⟩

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
  induction L with
  | nil =>
    refine ⟨rfl, Set.finite_zero, fun p hp => ?_⟩
    rw [List.sum_nil, Set.mem_zero] at hp
    rw [hp]; exact le_rfl
  | cons A L ih =>
    obtain ⟨h1, h2, _⟩ := ih (fun A' h => hfin A' (List.mem_cons_of_mem _ h)) fun A' h =>
      h0 A' (List.mem_cons_of_mem _ h)
    have hA := hfin A List.mem_cons_self
    have hA0 := h0 A List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.foldr_cons, h1, List.sum_cons, merge]
      refine (Decompose.front_eq_of_covers ⟨?_, ?_⟩).symm
      · exact Set.inter_subset_inter_left _ (Set.add_subset_add_left fun p hp => hp.1.1)
      · rintro _ ⟨⟨a, ha, s, hs, rfl⟩, hB⟩
        have hsB : s.1 ∈ Bud := hBud (le_add_of_nonneg_left (hA0 a ha)) hB
        have hsm : s ∈ L.sum ∩ {p | p.1 ∈ Bud} := ⟨hs, hsB⟩
        obtain ⟨s', hs', hle⟩ := (Decompose.front_covers (h2.subset Set.inter_subset_left)).2 s hsm
        have hle' : a + s' ≤ a + s := add_le_add le_rfl hle
        exact ⟨a + s', ⟨⟨a, ha, s', hs', rfl⟩, hBud hle'.1 hB⟩, hle'⟩
    · rw [List.sum_cons]; exact hA.add h2
    · rw [List.sum_cons]
      rintro _ ⟨a, ha, s, hs, rfl⟩
      exact add_nonneg (hA0 a ha) (‹∀ p ∈ L.sum, (0 : M) ≤ p.1› s hs)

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
  -- the merged staircase of one choice of the bag's levels
  have hfin : ∀ i ρ, (S.table Bud (ch i) V ρ).Finite ∧ ∀ p ∈ S.table Bud (ch i) V ρ, (0 : M) ≤ p.1 := fun i ρ => by
    rw [S.table_eq hBud (ch i) (hT.1 i) V (hT.2.1 i)]
    refine ⟨((Set.toFinite (Set.range fun η : β → X => ((∑ b ∈ (ch i).down \ V, S.cost b (η b),
      ∑ r with S.EvalIn (ch i) V (S.reads r), S.bound r (S.value univ η)) : M × ℝ))).subset ?_), ?_⟩
    · rintro p ⟨⟨η, _, _, _, _, rfl⟩, _⟩
      exact ⟨η, rfl⟩
    · rintro p ⟨⟨η, _, _, _, _, rfl⟩, _⟩
      exact sum_nonneg fun b _ => S.cost_nonneg _ _
  have hstep : ∀ ρ : β → X, ({(∑ b ∈ V \ B, S.cost b (ρ b),
        ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, S.bound r (S.value univ ρ))} ::
          List.ofFn fun i => S.table Bud (ch i) V ρ).foldr (merge Bud) (Decompose.front (0 ∩ {p | p.1 ∈ Bud})) =
      Decompose.front {p | ∃ x : Fin n → M × ℝ, (∀ i, x i ∈ S.table Bud (ch i) V ρ) ∧ p.1 ∈ Bud ∧
        p = (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
          S.bound r (S.value univ ρ)) + ∑ i, x i} := fun ρ => by
    rw [(merge_one_at_a_time hBud _ ?_ ?_).1]
    · congr 1
      ext p
      rw [List.sum_cons, List.sum_ofFn, Set.singleton_add]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hB⟩
        obtain ⟨x, hx, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hs
        exact ⟨x, fun i => hx (mem_univ i), hB, rfl⟩
      · rintro ⟨x, hx, hB, rfl⟩
        exact ⟨⟨_, (Set.mem_finsetSum _ _ _).mpr ⟨x, fun {i} _ => hx i, rfl⟩, rfl⟩, hB⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · exact Set.finite_singleton _
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hA
        exact (hfin i ρ).1
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · rintro p rfl
        exact sum_nonneg fun b _ => S.cost_nonneg _ _
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hA
        exact (hfin i ρ).2
  have hfinE : ∀ ρ : β → X, {p | ∃ x : Fin n → M × ℝ, (∀ i, x i ∈ S.table Bud (ch i) V ρ) ∧ p.1 ∈ Bud ∧
      p = (∑ b ∈ V \ B, S.cost b (ρ b), ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B,
        S.bound r (S.value univ ρ)) + ∑ i, x i}.Finite := fun ρ => by
    refine ((Set.Finite.pi' fun i => (hfin i ρ).1).image fun x => ((∑ b ∈ V \ B, S.cost b (ρ b),
      ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, S.bound r (S.value univ ρ)) : M × ℝ) +
        ∑ i, x i).subset ?_
    rintro p ⟨x, hx, _, rfl⟩
    exact ⟨x, hx, rfl⟩
  simp only [hstep]
  rw [table]
  refine Decompose.front_eq_of_covers ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨ρ, ⟨h1, h2, h3⟩, hp⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨ρ, h1, h2, h3, hp.1⟩
  · rintro p ⟨ρ, h1, h2, h3, hp⟩
    obtain ⟨q, hq, hle⟩ := (Decompose.front_covers (hfinE ρ)).2 p hp
    exact ⟨q, Set.mem_iUnion₂.mpr ⟨ρ, ⟨h1, h2, h3⟩, hq⟩, hle⟩

omit [Fintype R] [Fintype β] [DecidableEq β] [IsOrderedAddMonoid M] in
/-- **How many merges (Proposition 10.26(a)).** Let each block have at most `ℓ ≥ 1` levels and each bag at most `w`
blocks (the text's `tw + 1`). The levels of a bag then number at most `ℓ^w`, and `Decomp.merges`, one merge for each
child at each choice of a bag's levels, are at most `ℓ^w` times the number of bags less one. Each merge forms at most
`P²` pairs, when each staircase has at most `P` points (`table_index`). -/
theorem Circumstance.program_merges [Finite X] {w l : ℕ} (hl : 1 ≤ l) (hopts : ∀ b, (S.opts b).ncard ≤ l) (T : Decomp β)
    (hw : T.Within w) :
    (∀ V : Finset β, V.card ≤ w → Nat.card ((b : V) → S.opts b) ≤ l ^ w) ∧
      T.merges (fun V => Nat.card ((b : V) → S.opts b)) + l ^ w ≤ T.size * l ^ w := by
  have hent : ∀ V : Finset β, V.card ≤ w → Nat.card ((b : V) → S.opts b) ≤ l ^ w := fun V hV => by
    classical
    rw [Nat.card_pi]
    calc ∏ b : V, Nat.card (S.opts b) ≤ ∏ _b : V, l := prod_le_prod fun b _ => hopts b
      _ = l ^ V.card := by rw [prod_const, card_univ, Fintype.card_coe]
      _ ≤ l ^ w := Nat.pow_le_pow_right hl hV
  refine ⟨hent, ?_⟩
  induction T with
  | node V n ch ih =>
    obtain ⟨h1, h2⟩ := hw
    have h3 : ∀ i, (ch i).merges (fun V => Nat.card ((b : V) → S.opts b)) + l ^ w ≤ (ch i).size * l ^ w :=
      fun i => ih i (h2 i)
    have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at h4
    have h5 : n * Nat.card ((b : V) → S.opts b) ≤ n * l ^ w := Nat.mul_le_mul_left n (hent V h1)
    rw [Decomp.merges, Decomp.size, add_mul, one_mul]
    omega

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
  suffices h : 1 ≤ T.blocks.card ∧ combos f T + F ^ 2 ≤ 2 * T.blocks.card * F ^ 2 by
    rw [Nat.sub_mul, one_mul]; omega
  have hF2 : 1 ≤ F ^ 2 := Nat.one_le_pow _ _ hF
  induction T with
  | leaf b => simp only [Nest.blocks, card_singleton, combos]; omega
  | node n ch ih =>
    obtain ⟨rfl, hb⟩ := h2
    have h0 := ih 0 (hT.1 0) (hb 0) (hf.2 0)
    have h1 := ih 1 (hT.1 1) (hb 1) (hf.2 1)
    have hcard : (Nest.node 2 ch).blocks.card = (ch 0).blocks.card + (ch 1).blocks.card := by
      rw [Nest.blocks, card_biUnion fun i _ j _ hij => hT.2 hij, Fin.sum_univ_two]
    have hprod : f (ch 0) * f (ch 1) ≤ F ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul (hf.2 0).top (hf.2 1).top
    rw [hcard, combos, Fin.sum_univ_two, Fin.prod_univ_two]
    refine ⟨by omega, ?_⟩
    have e : 2 * ((ch 0).blocks.card + (ch 1).blocks.card) * F ^ 2 =
        2 * (ch 0).blocks.card * F ^ 2 + 2 * (ch 1).blocks.card * F ^ 2 := by ring
    rw [e]; omega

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
  have hF : 1 ≤ P * N ^ b := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have e : P ^ 2 * N ^ (2 * b) = (P * N ^ b) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm b 2]
  rw [e]
  refine binary_combinations hF T hT h2 ?_
  clear h2
  induction T with
  | leaf c =>
    obtain ⟨E, h1, h3, h4⟩ := hbd
    exact (S.frontier_size Bud {c}).2 P N b E h1 h3 hN hcost h4
  | node n ch ih =>
    refine ⟨?_, fun i => ih i (hT.1 i) (hcost.2 i) (hbd.2 i)⟩
    obtain ⟨E, h1, h3, h4⟩ := hbd.1
    show (S.climb Bud (.node n ch)).ncard ≤ _
    rw [S.climb_eq hBud _ hT]
    exact (S.frontier_size Bud _).2 P N b E h1 h3 hN hcost.1 h4

/-- (helper) The root of `x eˣ = y` in logarithms: `log y = log x + x`. -/
theorem log_root {x y : ℝ} (hx : 0 < x) (h : x * Real.exp x = y) : Real.log y = Real.log x + x := by
  rw [← h, Real.log_mul hx.ne' (Real.exp_ne_zero x), Real.log_exp]

/-- **The best size for a large overhead (Proposition 10.26(b)).** Let `s > 0` be the root of
`c e^(αs) (αs − 1) = a`, with `c`, `a`, `α > 0`, and `αs ≥ 2`. Then `α s` exceeds
`log(a/c) − log log(a/(e c))` by an amount between `0` and `log(αs − 1)/(αs − 1)`, which is at most `2/√(αs − 1)`. -/
theorem size_approx {c α a s : ℝ} (hc : 0 < c) (hs : 2 ≤ α * s) (h : c * Real.exp (α * s) * (α * s - 1) = a) :
    0 ≤ α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c)))) ∧
      α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c)))) ≤
        Real.log (α * s - 1) / (α * s - 1) ∧
      Real.log (α * s - 1) / (α * s - 1) ≤ 2 / √(α * s - 1) := by
  set x := α * s - 1 with hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have e1 : α * s = x + 1 := by linarith
  have hy : x * Real.exp x = a / (Real.exp 1 * c) := by
    rw [← h, e1, Real.exp_add]; field_simp
  have hy' : a / c = x * Real.exp x * Real.exp 1 := by
    rw [hy]; field_simp
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have l1 : Real.log (a / c) = Real.log x + x + 1 := by
    rw [hy', Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp, log_root hx0 rfl]
  have l2 : Real.log (a / (Real.exp 1 * c)) = Real.log x + x := log_root hx0 hy
  have e2 : α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c)))) =
      Real.log (1 + Real.log x / x) := by
    have : 1 + Real.log x / x = (Real.log x + x) / x := by field_simp; ring
    rw [l1, l2, e1, this, Real.log_div (by linarith) hx0.ne']; ring
  have hq : 0 ≤ Real.log x / x := div_nonneg hl0 hx0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; exact Real.log_nonneg (by linarith)
  · rw [e2]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log x / x)
    linarith
  · have hr : 0 < √x := Real.sqrt_pos.mpr hx0
    have h1 : Real.log x ≤ 2 * √x := by
      have h2 : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx0.le]; ring
      have := Real.log_le_sub_one_of_pos hr
      rw [h2]; linarith
    rw [div_le_div_iff₀ hx0 hr]
    calc Real.log x * √x ≤ 2 * √x * √x := mul_le_mul_of_nonneg_right h1 hr.le
      _ = 2 * x := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]

/-- **The approximation is good when the overhead is large (Proposition 10.26(b)).** For every `ε > 0` there is a ratio
`q` such that, whenever the overhead `a` is at least `q` times `c`, the root's `α s` is within `ε` of
`log(a/c) − log log(a/(e c))`. -/
theorem size_approx_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, ∀ c α a s : ℝ, 0 < c → 1 < α * s → c * Real.exp (α * s) * (α * s - 1) = a → q * c ≤ a →
      |α * s - (Real.log (a / c) - Real.log (Real.log (a / (Real.exp 1 * c))))| ≤ ε := by
  set z := max 1 ((2 / ε) ^ 2) with hz
  have hz1 : 1 ≤ z := le_max_left _ _
  refine ⟨Real.exp (z + 1) * z, fun c α a s hc hs h hq => ?_⟩
  -- the root is past `z`, since the left side of its equation rises
  have hx : z ≤ α * s - 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : Real.exp (α * s) < Real.exp (z + 1) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (α * s) * (α * s - 1) < Real.exp (z + 1) * z :=
      mul_lt_mul h1 hlt.le (by linarith) (Real.exp_pos _).le
    have h3 := mul_lt_mul_of_pos_left h2 hc
    rw [← h] at hq
    linarith
  obtain ⟨h1, h2, h3⟩ := size_approx hc (by linarith) h
  rw [abs_of_nonneg h1]
  refine h2.trans (h3.trans ?_)
  have h4 : 2 / ε ≤ √(α * s - 1) := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hx)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h4), mul_comm]
  exact (div_le_iff₀ hε).mp h4

/-- **What doubling the overhead adds (Proposition 10.26(b)).** Let `s` and `s'` be the best sizes at the overheads
`a` and `2a`, with `αs > 1`. Then `α(s' − s)` lies between `log 2 · (1 − 1/(αs − 1))` and `log 2`: about `log 2/α`
blocks more when `αs` is large. -/
theorem doubling_overhead {c α a s s' : ℝ} (hc : 0 < c) (hs : 1 < α * s) (hs' : 1 < α * s')
    (h : c * Real.exp (α * s) * (α * s - 1) = a) (h' : c * Real.exp (α * s') * (α * s' - 1) = 2 * a) :
    Real.log 2 * (1 - 1 / (α * s - 1)) ≤ α * (s' - s) ∧ α * (s' - s) ≤ Real.log 2 := by
  set x := α * s - 1 with hx
  set x' := α * s' - 1 with hx'
  have hx0 : 0 < x := by linarith
  have hx0' : 0 < x' := by linarith
  have e0 : α * (s' - s) = x' - x := by rw [hx, hx']; ring
  have hexp : x' * Real.exp x' = 2 * (x * Real.exp x) := by
    have e1 : α * s = x + 1 := by linarith
    have e2 : α * s' = x' + 1 := by linarith
    rw [e1, Real.exp_add] at h
    rw [e2, Real.exp_add, ← h] at h'
    have hce : c * Real.exp 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ hce ?_
    linear_combination h'
  have hlog : Real.log x' + x' = Real.log 2 + (Real.log x + x) := by
    rw [← log_root hx0' hexp, Real.log_mul two_ne_zero (by positivity), log_root hx0 rfl]
  have hle : x ≤ x' := by
    by_contra hlt
    push Not at hlt
    have := Real.log_lt_log hx0' hlt
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hmono := Real.log_le_log hx0 hle
  rw [e0]
  refine ⟨?_, by linarith⟩
  have h1 : Real.log x' - Real.log x ≤ (x' - x) / x := by
    rw [← Real.log_div hx0'.ne' hx0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0' hx0)).trans (le_of_eq ?_)
    field_simp
  have h3 : (x' - x) / x ≤ Real.log 2 / x := div_le_div_of_nonneg_right (by linarith) hx0.le
  have h4 : Real.log 2 * (1 - 1 / x) = Real.log 2 - Real.log 2 / x := by ring
  rw [h4]; linarith

end Veil.AdviceTree
