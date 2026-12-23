/- veil: release 57, controls for Veil.StepCounts. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/StepCountsControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts

/-!
# Veil.StepCountsControls: what the counts of Veil.StepCounts need, and figures

1. The two terms that the text's `O` leaves out are needed. The levels that safeguards list: `every_level_matters` (no
   program can leave one unread) and `level_term_needed` (Proposition 10.32(e)). The evaluation of the routes:
   `every_route_matters` and `route_term_needed` (Proposition 10.26(a)).
2. The premises. `once_needed`: with a term that appears twice the table is wrong. `grid_of_costs`: costs on a grid
   meet the premises on the list of costs. `sums_all_distinct`: off a grid, `P` costs and `P` more can have `P²` sums,
   so `P` must count the costs that the budget allows, sums included. `pairwise_alone`: comparing each of `P²` points
   with each takes the order of `P⁴` steps, so the pass that leaves one point for each cost must come first.
3. `splits_in_digits`: the splits grow with the budget, not with its digits, which is why Proposition 10.33(d) rounds.
4. Figures: `worked_route`, `worked_scheme`, `worked_runs`, `worked_search`, `worked_decomp`. -/

open Finset

namespace Veil.StepCountsControls

open Veil.StepCounts

/-! ## 1. What the text's `O` leaves out -/

/-- **Every level must be read (Proposition 10.32(e)).** A route of one term, whose safeguard has levels `0, …, m`,
all at cost `0`. For each level `j` there are two tables of values that differ at `j` only and have different least
values. So no program can leave a level unread, and `m` can be any number while `n = 1` and `B = 0`. -/
theorem every_level_matters (m j : ℕ) (hj : j ≤ m) : ∃ x x' : ℕ → ℝ, (∀ i, i ≠ j → x i = x' i) ∧
    IsLeast (x '' {i | i ≤ m}) 1 ∧ IsLeast (x' '' {i | i ≤ m}) 0 := by
  sorry

/-- (helper) The pass over `n` levels of cost `0` makes two comparisons for each. -/
theorem free_levels (x : Unit → ℕ → ℕ) (n : ℕ) : (leafPass 1 (fun _ _ => 0) x 0 () n).steps = 2 * n := by
  sorry

/-- **The term for the levels is needed (Proposition 10.32(e)).** No constant `C` bounds the steps by `C n (B + 1)²`:
on a route of one node, at the budget `0`, with `m` levels of cost `0`, the program takes `2 m` steps. -/
theorem level_term_needed (C : ℕ) : ∃ m : ℕ, C * (Route.leaf () : Route Unit ℕ).nodes * (0 + 1) ^ 2 <
    ((Route.leaf () : Route Unit ℕ).table 1 1 (fun _ => m) (fun _ _ => 0) (fun _ _ => 0) 0).steps := by
  sorry

/-- (definition) One block with one level, at cost `0`, and routes `r` whose bounds are the numbers `v r`. -/
def oneBlock {R : Type} (v : R → ℝ) : AdviceTree.Circumstance Unit Unit R Empty Unit (fun _ => ℕ) ℕ where
  moves := fun _ _ => True
  opts := fun _ => Set.univ
  cost := fun _ _ => 0
  contrib := fun _ _ _ => 0
  base := fun _ => 0
  reads := fun _ => Set.univ
  bound := fun r _ => v r
  treads := fun k => k.elim
  ok := fun k => k.elim
  contrib_zero := fun _ _ _ _ => rfl
  cost_nonneg := fun _ _ => le_rfl
  bound_reads := fun _ _ _ _ => rfl
  bound_mono := fun _ _ _ _ => le_rfl
  ok_reads := fun k => k.elim
  ok_anti := fun k => k.elim

/-- **Every route must be evaluated (Proposition 10.26(a)).** With one block, one level, and one cost, `n ℓ^w P² = 1`.
For each route there are two circumstances that differ in its bound only, and whose one configuration has different
bounds. -/
theorem every_route_matters {R : Type} [Fintype R] (r : R) : ∃ v v' : R → ℝ, (∀ r', r' ≠ r → v r' = v' r') ∧
    ∀ σ, (oneBlock v).totalBound σ ≠ (oneBlock v').totalBound σ := by
  sorry

/-- (helper) One pass over a list of choices takes at least the steps of each. -/
theorem gather_ge {κ Γ Γ' : Type} [DecidableEq κ] [DecidableEq Γ'] (q : ℕ) (Q : List κ) (key : Γ → Γ')
    (f : Γ → Timed (κ → Option ℝ)) (l : List Γ) (g : Γ) (hg : g ∈ l) : (f g).steps ≤ (gather q Q key f l).steps := by
  sorry

/-- **The term for the routes is needed (Proposition 10.26(a)).** No constant `C` bounds the steps of the program over
a tree decomposition by `C m ℓ^w P²`: with one bag, one block at one level, one cost, and `C + 1` routes, each
evaluated in one step, it takes more. -/
theorem route_term_needed (C : ℕ) :
    C * (AdviceTree.Decomp.node {()} 0 Fin.elim0 : AdviceTree.Decomp Unit).size * 1 ^ 1 * [(0 : ℕ)].length ^ 2 <
      (decompRun (oneBlock fun _ : Fin (C + 1) => 0) (Set.univ : Set ℕ) 3 1 2
        (bagSteps (oneBlock fun _ : Fin (C + 1) => 0) (fun _ => 1) (fun _ => 0)) [0] () (fun _ => {()})
        (.node {()} 0 Fin.elim0) ∅).steps := by
  sorry

/-! ## 2. The premises -/

/-- **Each term must appear once (Proposition 10.32(e)).** On the route `x₀ · x₀`, with `x₀` at `2`, or at `1` for a
cost of `1`, the program returns `2` within the budget `1`, where one safeguard already gives `1`: it splits the
budget between two copies of one term. -/
theorem once_needed :
    let T : Route (Fin 1) ℕ := .node (· * ·) (.leaf 0) (.leaf 0)
    let c : Fin 1 → ℕ → ℕ := fun _ j => j
    let x : Fin 1 → ℕ → ℕ := fun _ j => 2 - j
    ((T.table 1 1 (fun _ => 1) c x 1).val 1).1 = 2 ∧ T.eval x (fun _ => 1) = 1 ∧ T.cost c (fun _ => 1) = 1 := by
  sorry

/-- **Costs on a grid meet the premises on the list of costs (Proposition 10.26(a)).** With whole costs and the budget
`B`, the list `0, 1, …, B` holds `0`, every cost within the budget, and every sum within it of two of them. So `P = B +
1`. -/
theorem grid_of_costs (B : ℕ) : (List.range (B + 1)).length = B + 1 ∧ 0 ∈ List.range (B + 1) ∧
    (∀ c, c ∈ {c : ℕ | c ≤ B} → c ∈ List.range (B + 1)) ∧
      ∀ c ∈ List.range (B + 1), ∀ c' ∈ List.range (B + 1), c + c' ∈ {c : ℕ | c ≤ B} → c + c' ∈ List.range (B + 1) := by
  sorry

/-- **Off a grid the sums can all be different (Proposition 10.26(a)).** The `P` costs `0, …, P − 1` and the `P` costs
`0, P, 2P, …` have `P²` sums. So the `P` that bounds a staircase must count every cost that the budget allows, the sums
among them. -/
theorem sums_all_distinct (P : ℕ) :
    ((range P ×ˢ range P).image fun p : ℕ × ℕ => p.1 + P * p.2).card = P ^ 2 := by
  sorry

/-- (helper) Comparing each entry with each takes `d` steps for each pair, when every entry is there. -/
theorem keepFront_full (d : ℕ) (Q : List ℕ) (l : List ℕ) :
    (keepFront d (fun _ : ℕ => some (0 : ℕ)) Q l).steps = l.length * (d * Q.length) := by
  sorry

/-- **The pass over the pairs must come first (Proposition 10.26(a)).** Keep the frontier of the `P²` points of a
merge by comparing each with each, without first leaving one point at each cost, and no constant `C` bounds the steps
by `C P²`: they are `2 P⁴`. -/
theorem pairwise_alone (C : ℕ) : ∃ P : ℕ, C * P ^ 2 <
    (keepFront 2 (fun _ : ℕ => some (0 : ℕ)) (List.range (P ^ 2)) (List.range (P ^ 2))).steps := by
  sorry

/-! ## 3. The budget and its digits -/

/-- **The splits grow with the budget, not with its digits (Proposition 10.32(e)).** On a route of two terms within
budgets up to `2 ^ j`, a number of `j + 1` binary digits, the program makes more than `4 ^ j / 2` splits. So it is
polynomial in the budget, and Proposition 10.33(d) rounds costs to be polynomial in the size of the circumstance. -/
theorem splits_in_digits (op : ℕ → ℕ → ℕ) (m : Bool → ℕ) (c x : Bool → ℕ → ℕ) (h0 : ∀ i, c i 0 = 0) (j : ℕ) :
    4 ^ j < 2 * ((Route.node op (.leaf false) (.leaf true) : Route Bool ℕ).table 1 0 m c x (2 ^ j)).steps := by
  sorry

/-! ## 4. Figures -/

/-- **A route, run (Proposition 10.32(e)).** On `(x₀ + x₁) · x₂`, five nodes, with `x₀` from `5` to `2` for a cost of
`1`, `x₁` from `4` to `1` for `2`, and `x₂` from `3` to `1` for `2`, within the budgets `0, …, 3`: the least values
are `27`, `18`, `9`, `6`; the program makes `20` splits, `10` for each operation, and takes `47` steps. -/
theorem worked_route :
    let T : Route (Fin 3) ℕ := .node (· * ·) (.node (· + ·) (.leaf 0) (.leaf 1)) (.leaf 2)
    let c : Fin 3 → ℕ → ℕ := ![fun j => j, fun j => 2 * j, fun j => 2 * j]
    let x : Fin 3 → ℕ → ℕ := ![fun j => 5 - 3 * j, fun j => 4 - 3 * j, fun j => 3 - 2 * j]
    (List.range 4).map (fun b => ((T.table 1 1 (fun _ => 1) c x 3).val b).1) = [27, 18, 9, 6] ∧
      (T.table 1 0 (fun _ => 1) c x 3).steps = 20 ∧ (T.table 1 1 (fun _ => 1) c x 3).steps = 47 := by
  sorry

/-- **The scheme, in figures (Proposition 10.33(d)).** With `100` safeguards and `K₀ = 1.1`, the budget is `1000`
steps of the grid of costs, and the bound of `Route.scheme_steps`, at one step for an operation and one for a
comparison, is `398,796,398`, besides three steps for each level. -/
theorem worked_scheme : (100 : ℝ) / (1.1 - 1) = 1000 ∧
    ((1 : ℝ) + 1) * (2 * 100 - 1) * (100 / (1.1 - 1) + 1) ^ 2 = 398796398 := by
  sorry

/-- **The runs, in figures (Proposition 10.33(d)).** Where the largest cost is a million times the least, and `K₀ =
1.1`, at most `148` runs give the approximate Pareto set. -/
theorem worked_runs : 3 + Real.log 1000000 / Real.log 1.1 ≤ 148 := by
  sorry

/-- **The search over levels, in figures (Proposition 10.33(d)).** With `5` levels, `8` moved terms, and `20` routes of
`3` terms each: `1,679,616` choices, and at most `151,165,440` steps. -/
theorem worked_search : (5 + 1) ^ 8 = 1679616 ∧
    (5 + 1) ^ 8 * (8 + 2 + ((List.replicate 20 3).map fun k => k + 1).sum) = 151165440 := by
  sorry

/-- **The program over a tree decomposition, in figures (Proposition 10.26(a)).** With `40` blocks of `4` levels, `40`
bags of at most `4` blocks (treewidth `3`), `200` steps to evaluate every route and threshold once, and `100` costs
within the budget, the bound of `decomp_steps` is `921,661,440` steps, where the configurations are `4 ^ 40`, more
than `10 ^ 24`. -/
theorem worked_decomp : 4 ^ 4 * (40 + 200 + 9 * 40 * 100 ^ 2) = 921661440 ∧ 10 ^ 24 < 4 ^ 40 := by
  sorry

end Veil.StepCountsControls
