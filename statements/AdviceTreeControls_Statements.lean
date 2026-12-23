/-
veil: release 57, controls for Veil.AdviceTree. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdviceTreeControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`.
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
  sorry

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
  sorry

/-- **The paper's terms fit (Proposition 10.25).** Certificates combined by the least of them, with "no certificate" as
nothing, and counts in reverse order are ordered sums, as `Circumstance` asks of a term's values: the sum of two
certificates is their least, and the sum of two counts is their sum. -/
theorem certificates_and_counts :
    IsOrderedAddMonoid (MinTropical (WithTop ℝ)) ∧ IsOrderedAddMonoid ℕᵒᵈ ∧
      (∀ a b : MinTropical (WithTop ℝ), (a + b).untrop = min a.untrop b.untrop) ∧
      (0 : MinTropical (WithTop ℝ)).untrop = ⊤ ∧
      ∀ a b : ℕ, OrderDual.toDual a + OrderDual.toDual b = OrderDual.toDual (a + b) := by
  sorry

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
  sorry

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
  sorry

/-- **The bags that hold a block must hang together (Proposition 10.26(a)).** One block of cost `1` stands in the
root's bag and in the bag two steps below it, but not in the one between. Every other premise of `program_exact`
holds, and the table at the root reports the cost `2`: the block is counted twice. -/
theorem bags_must_hang_together :
    ∃ T : Decomp Unit, ¬T.Valid ∧ T.down = univ ∧ single.table Set.univ T ∅ (fun _ => ()) = {(2, 0)} ∧
      ((fun σ => (single.totalCost σ, single.totalBound σ)) '' {σ | single.Admissible Set.univ σ}) = {(1, 0)} := by
  sorry

/-- **Blocks pairwise in a bag need the tree (Proposition 10.26(a)).** Three bags hold each two of three blocks. Every
pair is in a bag, and no bag holds all three: the bags do not form a tree decomposition. -/
theorem pairs_need_tree :
    ∃ T : Decomp (Fin 3), (∀ b c, T.Holds {b, c}) ∧ ¬T.Holds Set.univ ∧ ¬T.Valid := by
  sorry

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
  sorry

open scoped Pointwise in
/-- **A cost below zero loses a configuration (Proposition 10.26(a)).** With the budget `0`, merge the single pairs of
cost `−1` and `1` one at a time, the second first: it is over the budget alone and is dropped, though the two together
cost `0`. So `merge_one_at_a_time` needs costs that are never below zero. -/
theorem costs_below_zero_lose :
    ([{((-1 : ℤ), (0 : ℝ))}, {(1, 0)}] : List (Set (ℤ × ℝ))).foldr (Circumstance.merge (Set.Iic 0))
        (Decompose.front (0 ∩ {p | p.1 ∈ Set.Iic 0})) = ∅ ∧
      Decompose.front (([{((-1 : ℤ), (0 : ℝ))}, {(1, 0)}] : List (Set (ℤ × ℝ))).sum ∩ {p | p.1 ∈ Set.Iic 0}) =
        {(0, 0)} := by
  sorry

/-- **The figure for three levels (Proposition 10.26(b)).** `log 2 / log 3`, what doubling the overhead adds at `α =
log 3`, rounds to `0.63`. -/
theorem worked_doubling : 0.625 < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 0.635 := by
  sorry

end Veil.AdviceTreeControls
