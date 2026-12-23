/-
veil: release 57, controls for Veil.AdviceTree. PROOFS, 23 December 2026.
The statements are those of statements/AdviceTreeControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviceTree

/-!
# Veil.AdviceTreeControls: what fails without each premise, and worked numbers

For Proposition 10.25: a subsystem's own summary does not show whether a threshold that has just become internal is
met, so the set closed downward is one of the parts' summaries (`threshold_not_in_own_summary`); a threshold that
crosses, required of one subsystem alone, can leave no configuration (`one_sided_threshold_shuts_out`); the values of
terms that the paper names, the least of certificates and a count in reverse, are ordered sums as `Circumstance` asks
(`certificates_and_counts`); and a tree whose two parts share a route (`worked_tree`). For Proposition 10.26: a block
whose bags do not hang together is counted twice (`bags_must_hang_together`); blocks that are pairwise in a bag need
not be in one bag when the bags do not form a tree decomposition (`pairs_need_tree`); a route whose blocks share no
bag is dropped, and its bound with it (`route_in_no_bag_dropped`); a cost below zero loses a configuration when
staircases are merged one at a time (`costs_below_zero_lose`); and the `0.63` blocks that doubling the overhead adds
(`worked_doubling`). -/

open Finset

namespace Veil.AdviceTreeControls

open Veil.AdviceTree

/-- (definition) Two blocks that each add `0` or `1` to one term, which one threshold holds to at most `1`. No route,
and no cost. -/
def quota : Circumstance Bool Unit Empty Unit Bool (fun _ => ℝ) ℕ where
  moves _ _ := True
  opts _ := Set.univ
  cost _ _ := 0
  contrib _ x _ := if x then 1 else 0
  base _ := 0
  reads r := r.elim
  bound r := r.elim
  treads _ := Set.univ
  ok _ w := w () ≤ 1
  contrib_zero _ _ _ h := absurd trivial h
  cost_nonneg _ _ := le_rfl
  bound_reads r := r.elim
  bound_mono r := r.elim
  ok_reads _ w w' h hw := by rw [← h () (Set.mem_univ _)]; exact hw
  ok_anti _ _ _ h hw := (h ()).trans hw

/-- **The set closed downward is one of the parts' summaries, not of the subsystem's own (Proposition 10.25(a)).** In
`quota` the threshold becomes internal at the whole, whose summary no longer shows the term. The two configurations that
add `0` and `0`, or `1` and `1`, have feasible parts and one summary at the whole; the first meets the threshold and the
second does not. So no set of the whole's summaries, closed downward or not, tells the feasible from the others. -/
theorem threshold_not_in_own_summary :
    (∀ x b, quota.Feasible Set.univ {b} fun _ => x) ∧
      quota.summary univ (fun _ => false) = quota.summary univ (fun _ => true) ∧
      ¬∃ D : Set (ℕ × ℝ × (Unit → ℝ)), ∀ σ : Bool → Bool, (∀ b, quota.Feasible Set.univ {b} σ) →
        (quota.Feasible Set.univ univ σ ↔ quota.summary univ σ ∈ D) := by
  have hmov : ∀ rd : Set Unit, (() : Unit) ∈ rd → quota.movers rd = Set.univ := fun rd h =>
    Set.eq_univ_of_forall fun _ => ⟨(), h, trivial⟩
  have hin : quota.Internal univ (quota.treads ()) :=
    ⟨by rw [hmov (quota.treads ()) (Set.mem_univ _)]; exact Set.univ_nonempty, fun _ _ => mem_univ _⟩
  have hnot : ∀ b : Bool, ∀ k, ¬quota.Internal {b} (quota.treads k) := fun b k h => by
    have h1 := h.2
    rw [hmov (quota.treads k) (Set.mem_univ _)] at h1
    have h2 : (!b) ∈ (({b} : Finset Bool) : Set Bool) := h1 (Set.mem_univ _)
    simp at h2
  have hpart : ∀ (σ : Bool → Bool) b, quota.Feasible Set.univ {b} σ := fun σ b =>
    ⟨fun _ _ => Set.mem_univ _, Set.mem_univ _, fun k hk => absurd hk (hnot b k)⟩
  have hsum : quota.summary univ (fun _ => false) = quota.summary univ (fun _ => true) := by
    rw [quota.summary_whole, quota.summary_whole]
    simp [Circumstance.totalCost, Circumstance.totalBound, quota]
  refine ⟨fun x b => hpart _ b, hsum, ?_⟩
  rintro ⟨D, hD⟩
  have h1 : quota.Feasible Set.univ univ fun _ => false := by
    refine ⟨fun _ _ => Set.mem_univ _, Set.mem_univ _, fun k _ => ?_⟩
    show (0 : ℝ) + ∑ _b : Bool, (if false = true then (1 : ℝ) else 0) ≤ 1
    norm_num
  have h2 : ¬quota.Feasible Set.univ univ fun _ => true := fun h => by
    have h3 := h.2.2 () hin
    have h4 : (0 : ℝ) + ∑ _b : Bool, (if true = true then (1 : ℝ) else 0) ≤ 1 := h3
    norm_num at h4
  exact h2 ((hD _ (hpart _)).mpr (hsum ▸ (hD _ (hpart _)).mp h1))

/-- (definition) Two blocks that each lower one term from `2` by `1` at the cost `1`, and a threshold that asks for
`0`. -/
def both : Circumstance Bool Unit Empty Unit Bool (fun _ => ℝ) ℕ where
  moves _ _ := True
  opts _ := Set.univ
  cost _ x := if x then 1 else 0
  contrib _ x _ := if x then -1 else 0
  base _ := 2
  reads r := r.elim
  bound r := r.elim
  treads _ := Set.univ
  ok _ w := w () ≤ 0
  contrib_zero _ _ _ h := absurd trivial h
  cost_nonneg _ _ := Nat.zero_le _
  bound_reads r := r.elim
  bound_mono r := r.elim
  ok_reads _ w w' h hw := by rw [← h () (Set.mem_univ _)]; exact hw
  ok_anti _ _ _ h hw := (h ()).trans hw

/-- **A threshold required of one subsystem can shut the best out (Proposition 10.25(e)).** In `both`, the two blocks
together meet the threshold, and neither does alone, whatever its level. So requiring it of one block, the other's term
at its value without new safeguards, leaves no configuration. -/
theorem one_sided_threshold_shuts_out :
    both.Admissible Set.univ (fun _ => true) ∧ (∀ b x t, both.contrib b x t ≤ 0) ∧
      ∀ b σ, ¬both.ok () (both.value {b} σ) := by
  refine ⟨⟨fun _ => Set.mem_univ _, Set.mem_univ _, fun k => ?_⟩, fun b x t => ?_, fun b σ h => ?_⟩
  · show (2 : ℝ) + ∑ _b : Bool, (if true = true then (-1 : ℝ) else 0) ≤ 0
    norm_num
  · show (if x = true then (-1 : ℝ) else 0) ≤ 0
    split_ifs <;> norm_num
  · have h1 : (2 : ℝ) + ∑ b ∈ {b}, (if σ b = true then (-1 : ℝ) else 0) ≤ 0 := h
    rw [sum_singleton] at h1
    split_ifs at h1 <;> norm_num at h1

/-- **The paper's terms fit (Proposition 10.25).** Certificates combined by the least of them, with "no certificate" as
nothing, and counts in reverse order are ordered sums, as `Circumstance` asks of a term's values: the sum of two
certificates is their least, and the sum of two counts is their sum. -/
theorem certificates_and_counts :
    IsOrderedAddMonoid (MinTropical (WithTop ℝ)) ∧ IsOrderedAddMonoid ℕᵒᵈ ∧
      (∀ a b : MinTropical (WithTop ℝ), (a + b).untrop = min a.untrop b.untrop) ∧
      (0 : MinTropical (WithTop ℝ)).untrop = ⊤ ∧
      ∀ a b : ℕ, OrderDual.toDual a + OrderDual.toDual b = OrderDual.toDual (a + b) := by
  exact ⟨{ add_le_add_left := fun _ _ h c => add_le_add_left h c }, inferInstance, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- (definition) Two blocks, each of which can halve its own term at the cost `1`, and one route, the product of the two
terms: the route crosses. -/
noncomputable def crossing : Circumstance Bool Bool Unit Empty Bool (fun _ => ℝ) ℕ where
  moves b t := b = t
  opts _ := Set.univ
  cost _ x := if x then 1 else 0
  contrib b x t := if b = t ∧ x = true then -(1 / 2) else 0
  base _ := 1
  reads _ := Set.univ
  bound _ w := max (w false) 0 * max (w true) 0
  treads k := k.elim
  ok k := k.elim
  contrib_zero _ _ _ h := ite_eq_right fun h' => h h'.1
  cost_nonneg _ _ := Nat.zero_le _
  bound_reads _ w w' h := by rw [h false (Set.mem_univ _), h true (Set.mem_univ _)]
  bound_mono _ _ _ h := mul_le_mul (max_le_max (h false) le_rfl) (max_le_max (h true) le_rfl) (le_max_right _ _)
    (le_max_right _ _)
  ok_reads k := k.elim
  ok_anti k := k.elim

/-- **A tree with a route that crosses (Proposition 10.25(b)).** In `crossing`, the tree of the two blocks reports the
pairs `(0, 1)`, `(1, 1/2)`, and `(2, 1/4)`: the least bound at each cost, though neither block's own summary holds the
route. -/
theorem worked_tree :
    crossing.report Set.univ (.node 2 ![.leaf false, .leaf true]) = {(0, 1), (1, 1 / 2), (2, 1 / 4)} := by
  have hval : (Nest.node 2 ![Nest.leaf false, Nest.leaf true]).Valid := by
    refine ⟨fun i => by fin_cases i <;> trivial, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, Nest.blocks]
  have hall : (Nest.node 2 ![Nest.leaf false, Nest.leaf true]).blocks = univ := by
    ext b
    simp only [Nest.blocks, mem_biUnion, mem_univ, true_and, iff_true]
    cases b
    · exact ⟨0, by simp [Nest.blocks]⟩
    · exact ⟨1, by simp [Nest.blocks]⟩
  rw [crossing.tree_gives_advice (fun k => k.elim) isLowerSet_univ _ hval hall]
  have hpair : ∀ σ : Bool → Bool, (crossing.totalCost σ, crossing.totalBound σ) =
      (((if σ true then 1 else 0) + (if σ false then 1 else 0) : ℕ),
        ((if σ false then 1 / 2 else 1) * (if σ true then 1 / 2 else 1) : ℝ)) := fun σ => by
    refine Prod.ext ?_ ?_
    · simp only [Circumstance.totalCost, crossing, Fintype.sum_bool]
    · simp only [Circumstance.totalBound, crossing, Circumstance.value, univ_unique, sum_singleton, Fintype.sum_bool]
      cases σ false <;> cases σ true <;> norm_num
  have hset : ((fun σ => (crossing.totalCost σ, crossing.totalBound σ)) '' {σ | crossing.Admissible Set.univ σ}) =
      ({(0, 1), (1, 1 / 2), (2, 1 / 4)} : Set (ℕ × ℝ)) := by
    ext p
    simp only [hpair]
    constructor
    · rintro ⟨σ, _, rfl⟩
      cases h1 : σ false <;> cases h2 : σ true <;> norm_num [h1, h2]
    · have hadm : ∀ σ, crossing.Admissible Set.univ σ := fun σ =>
        ⟨fun _ => Set.mem_univ _, Set.mem_univ _, fun k => k.elim⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨fun _ => false, hadm _, by norm_num⟩
      · exact ⟨fun b => b, hadm _, by norm_num⟩
      · exact ⟨fun _ => true, hadm _, by norm_num⟩
  rw [hset]
  refine Set.Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, fun q hq hle => ?_⟩
  obtain ⟨h1, h2⟩ := hle
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact le_rfl | (exfalso; revert h1 h2; norm_num)

/-- (definition) One block of cost `1`, with nothing to choose. -/
def single : Circumstance Unit Empty Empty Empty Unit (fun _ => ℝ) ℕ where
  moves _ _ := True
  opts _ := Set.univ
  cost _ _ := 1
  contrib _ _ _ := 0
  base _ := 0
  reads r := r.elim
  bound r := r.elim
  treads k := k.elim
  ok k := k.elim
  contrib_zero _ _ _ _ := rfl
  cost_nonneg _ _ := Nat.zero_le _
  bound_reads r := r.elim
  bound_mono r := r.elim
  ok_reads k := k.elim
  ok_anti k := k.elim

/-- (helper) The least points of a single point. -/
theorem front_singleton {γ : Type*} [Preorder γ] (a : γ) : Decompose.front {a} = {a} := by
  exact Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun y hy _ => by rw [hx, hy]⟩

/-- **The bags that hold a block must hang together (Proposition 10.26(a)).** One block of cost `1` stands in the
root's bag and in the bag two steps below it, but not in the one between. Every other premise of `program_exact`
holds, and the table at the root reports the cost `2`: the block is counted twice. -/
theorem bags_must_hang_together :
    ∃ T : Decomp Unit, ¬T.Valid ∧ T.down = univ ∧ single.table Set.univ T ∅ (fun _ => ()) = {(2, 0)} ∧
      ((fun σ => (single.totalCost σ, single.totalBound σ)) '' {σ | single.Admissible Set.univ σ}) = {(1, 0)} := by
  have h1 : ∀ σ : Unit → Unit, single.table Set.univ (.node {()} 0 Fin.elim0) ∅ σ = {(1, 0)} := fun σ => by
    rw [Circumstance.table, ← front_singleton]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, _, _, x, _, _, rfl⟩
      simp [single]
    · rintro rfl
      exact ⟨σ, by simp, fun _ _ => Set.mem_univ _, fun k => k.elim, Fin.elim0, fun i => i.elim0, Set.mem_univ _,
        by simp [single]⟩
  have h2 : ∀ σ : Unit → Unit,
      single.table Set.univ (.node ∅ 1 fun _ => .node {()} 0 Fin.elim0) {()} σ = {(1, 0)} := fun σ => by
    rw [Circumstance.table, ← front_singleton]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h1]
    constructor
    · rintro ⟨_, _, _, _, x, hx, _, rfl⟩
      simp [single, hx]
    · rintro rfl
      exact ⟨σ, by simp, by simp, fun k => k.elim, fun _ => (1, 0), fun _ => rfl, Set.mem_univ _,
        by simp [single]⟩
  refine ⟨.node {()} 1 fun _ => .node ∅ 1 fun _ => .node {()} 0 Fin.elim0, fun h => ?_, by ext u; simp [Decomp.down],
    ?_, ?_⟩
  · have := h.2.1 0 () (by simp) (by simp [Decomp.down])
    simp [Decomp.bag] at this
  · rw [Circumstance.table, ← front_singleton]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h2]
    constructor
    · rintro ⟨_, _, _, _, x, hx, _, rfl⟩
      simp [single, hx]
    · rintro rfl
      exact ⟨fun _ => (), by simp, fun _ _ => Set.mem_univ _, fun k => k.elim, fun _ => (1, 0), fun _ => rfl,
        Set.mem_univ _, by simp [single]⟩
  · ext p
    constructor
    · rintro ⟨σ, _, rfl⟩
      simp [Circumstance.totalCost, Circumstance.totalBound, single]
    · rintro rfl
      exact ⟨fun _ => (), ⟨fun _ => Set.mem_univ _, Set.mem_univ _, fun k => k.elim⟩,
        by simp [Circumstance.totalCost, Circumstance.totalBound, single]⟩

/-- **Blocks pairwise in a bag need the tree (Proposition 10.26(a)).** Three bags hold each two of three blocks. Every
pair is in a bag, and no bag holds all three: the bags do not form a tree decomposition. -/
theorem pairs_need_tree :
    ∃ T : Decomp (Fin 3), (∀ b c, T.Holds {b, c}) ∧ ¬T.Holds Set.univ ∧ ¬T.Valid := by
  have h1 : ∀ b c : Fin 3, (Decomp.node {0, 1} 2 ![.node {1, 2} 0 Fin.elim0, .node {0, 2} 0 Fin.elim0]).Holds
      {b, c} := fun b c => by
    simp only [Decomp.Holds, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.insert_subset_iff,
      Set.singleton_subset_iff, IsEmpty.exists_iff, or_false]
    fin_cases b <;> fin_cases c <;> simp
  have h2 : ¬(Decomp.node {0, 1} 2 ![.node {1, 2} 0 Fin.elim0, .node {0, 2} 0 Fin.elim0]).Holds
      (Set.univ : Set (Fin 3)) := by
    simp only [Decomp.Holds, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, IsEmpty.exists_iff,
      or_false]
    rintro (h | h | h)
    · exact absurd (h (Set.mem_univ 2)) (by simp)
    · exact absurd (h (Set.mem_univ 0)) (by simp)
    · exact absurd (h (Set.mem_univ 1)) (by simp)
  exact ⟨_, h1, h2, fun hv => h2 (Decomp.clique_in_bag hv fun b _ c _ => h1 b c)⟩

/-- (definition) One route of bound `1`, whose term two blocks move, though neither has anything to choose. -/
def joint : Circumstance Bool Unit Unit Empty Unit (fun _ => ℝ) ℕ where
  moves _ _ := True
  opts _ := Set.univ
  cost _ _ := 0
  contrib _ _ _ := 0
  base _ := 1
  reads _ := Set.univ
  bound _ w := w ()
  treads k := k.elim
  ok k := k.elim
  contrib_zero _ _ _ _ := rfl
  cost_nonneg _ _ := le_rfl
  bound_reads _ _ _ h := h () (Set.mem_univ _)
  bound_mono _ _ _ h := h ()
  ok_reads k := k.elim
  ok_anti k := k.elim

/-- **A route whose blocks share no bag is dropped (Proposition 10.26(a)).** In `joint`, put each block in a bag of
its own. The two bags form a tree decomposition of the blocks, but none holds both blocks that the route reads. The
table at the root claims the bound `0`; the true bound is `1`. -/
theorem route_in_no_bag_dropped :
    ∃ T : Decomp Bool, T.Valid ∧ T.down = univ ∧ (∀ k, ¬(joint.movers (joint.treads k)).Nonempty) ∧
      joint.unmoved = 0 ∧ joint.table Set.univ T ∅ (fun _ => ()) = {(0, 0)} ∧
      ((fun σ => (joint.totalCost σ, joint.totalBound σ)) '' {σ | joint.Admissible Set.univ σ}) = {(0, 1)} := by
  have hmov : ∀ r, joint.movers (joint.reads r) = Set.univ := fun r =>
    Set.eq_univ_of_forall fun _ => ⟨(), Set.mem_univ _, trivial⟩
  have hnot : ∀ (b : Bool) r, ¬joint.movers (joint.reads r) ⊆ (({b} : Finset Bool) : Set Bool) := fun b r h => by
    rw [hmov] at h
    have h2 : (!b) ∈ (({b} : Finset Bool) : Set Bool) := h (Set.mem_univ _)
    simp at h2
  have h1 : ∀ σ : Bool → Unit, joint.table Set.univ (.node {true} 0 Fin.elim0) {false} σ = {(0, 0)} := fun σ => by
    rw [Circumstance.table, ← front_singleton]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hnot, false_and, filter_false, sum_empty]
    constructor
    · rintro ⟨_, _, _, _, x, _, _, rfl⟩
      simp [joint]
    · rintro rfl
      exact ⟨σ, by simp, fun _ _ => Set.mem_univ _, fun k => k.elim, Fin.elim0, fun i => i.elim0, Set.mem_univ _,
        by simp [joint]⟩
  refine ⟨.node {false} 1 fun _ => .node {true} 0 Fin.elim0, ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun _ => by simp [Decomp.down], fun i j h => absurd (Subsingleton.elim i j) h⟩, ?_,
    fun k => k.elim, ?_, ?_, ?_⟩
  · ext b; cases b <;> simp [Decomp.down]
  · classical
    refine sum_eq_zero fun r hr => absurd ?_ (mem_filter.mp hr).2
    rw [hmov]; exact Set.univ_nonempty
  · rw [Circumstance.table, ← front_singleton]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hnot, false_and, filter_false, sum_empty, h1]
    constructor
    · rintro ⟨_, _, _, _, x, hx, _, rfl⟩
      simp [joint, hx]
    · rintro rfl
      exact ⟨fun _ => (), by simp, fun _ _ => Set.mem_univ _, fun k => k.elim, fun _ => (0, 0), fun _ => rfl,
        Set.mem_univ _, by simp [joint]⟩
  · ext p
    constructor
    · rintro ⟨σ, _, rfl⟩
      simp [Circumstance.totalCost, Circumstance.totalBound, Circumstance.value, joint]
    · rintro rfl
      exact ⟨fun _ => (), ⟨fun _ => Set.mem_univ _, Set.mem_univ _, fun k => k.elim⟩,
        by simp [Circumstance.totalCost, Circumstance.totalBound, Circumstance.value, joint]⟩

open scoped Pointwise in
/-- **A cost below zero loses a configuration (Proposition 10.26(a)).** With the budget `0`, merge the single pairs of
cost `−1` and `1` one at a time, the second first: it is over the budget alone and is dropped, though the two together
cost `0`. So `merge_one_at_a_time` needs costs that are never below zero. -/
theorem costs_below_zero_lose :
    ([{((-1 : ℤ), (0 : ℝ))}, {(1, 0)}] : List (Set (ℤ × ℝ))).foldr (Circumstance.merge (Set.Iic 0))
        (Decompose.front (0 ∩ {p | p.1 ∈ Set.Iic 0})) = ∅ ∧
      Decompose.front (([{((-1 : ℤ), (0 : ℝ))}, {(1, 0)}] : List (Set (ℤ × ℝ))).sum ∩ {p | p.1 ∈ Set.Iic 0}) =
        {(0, 0)} := by
  have h0 : ∀ A : Set (ℤ × ℝ), Circumstance.merge (Set.Iic 0) A ∅ = ∅ := fun A => by
    rw [Circumstance.merge, Set.add_empty, Set.empty_inter]
    exact Set.eq_empty_of_forall_notMem fun _ h => h.1
  refine ⟨?_, ?_⟩
  · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil]
    have h1 : Circumstance.merge (Set.Iic 0) {((1 : ℤ), (0 : ℝ))} (Decompose.front (0 ∩ {p | p.1 ∈ Set.Iic 0})) =
        ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro p ⟨⟨⟨a, rfl, s, hs, rfl⟩, hB⟩, _⟩
      have hs0 : s = 0 := hs.1.1
      rw [hs0] at hB
      have : ((1 : ℤ) + 0) ≤ 0 := hB
      norm_num at this
    rw [h1, h0]
  · have h1 : (([{((-1 : ℤ), (0 : ℝ))}, {(1, 0)}] : List (Set (ℤ × ℝ))).sum ∩ {p | p.1 ∈ Set.Iic 0}) = {(0, 0)} := by
      simp only [List.sum_cons, List.sum_nil, add_zero, Set.singleton_add_singleton]
      ext p
      constructor
      · rintro ⟨h, _⟩
        rw [Set.mem_singleton_iff] at h
        rw [h]; norm_num
      · rintro rfl
        exact ⟨by norm_num, show (0 : ℤ) ≤ 0 from le_rfl⟩
    rw [h1, front_singleton]

/-- **The figure for three levels (Proposition 10.26(b)).** `log 2 / log 3`, what doubling the overhead adds at `α =
log 3`, rounds to `0.63`. -/
theorem worked_doubling : 0.625 < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 0.635 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [lt_div_iff₀ h3]
    have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  · rw [div_lt_iff₀ h3]
    have h : Real.log ((2 : ℝ) ^ 200) < Real.log ((3 : ℝ) ^ 127) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith

end Veil.AdviceTreeControls
