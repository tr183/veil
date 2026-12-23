/-
veil: release 57, the counts of steps: the dynamic programs of Propositions 10.32(e) and 10.26(a), and the scheme and
the search of Proposition 10.33(d). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/StepCounts.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.AdviceHardness
import Veil.AdviceRest
import Veil.AdviceTree

/-!
# Veil.StepCounts: how many steps the programs for the advice take

**The counting model.** `Timed` is a value with the steps taken to get it, and programs run one after another add their
steps. Steps are charged in two places only: `work w a`, a value `a` made by `w` additions, products, or roundings, and
`ask q p`, a question `p` answered by `q` comparisons. Each program below is written with them, so its count is computed
from what it does, and one theorem says both that it returns the right thing and how many steps it takes. Not charged:
reading or writing the entry of a table at a given place, moving to the next place, and keeping two configurations
together. An entry for given costs, or for a given choice of levels, is taken to be found at its place, as on a grid of
costs. The bounds count every place that a loop visits, so charging a fixed number for each of these too would change
the constants only.

1. *Read-once routes (Proposition 10.32(e)).* `Route` is a tree of operations over terms, `Route.table` the program.
   `Route.table_best`: each entry is a configuration of least value within its budget; `Route.table_least`: its value
   is the one of `Veil.AdviceHardness.node_least`. `Route.table_splits`: exactly `(B + 1)(B + 2)/2` splits at each
   operation, at most `n (B + 1)(B + 2)/2` on `n` nodes. `Route.table_steps`: at most `(e + q) n (B + 1)²` steps and
   `2 q` for each level listed, `e` for an operation and `q` for a comparison; so `O(n B²)`, `Route.table_order`. An
   operation takes one step if it is `×`, `+`, the least, or the greatest, three if it is `⊕`, and at most `k` if it
   is a power `ρ ^ k`, which `power_rises` makes an operation that rises in both arguments.
2. *Rounded costs, the grid, the search (Proposition 10.33(d)).* `Route.scheme` rounds each cost down to a multiple of
   `(K₀ − 1) B / |𝓢|` and runs that program. `Route.scheme_right`: it returns a configuration of cost at most `K₀ B`
   and bound at most that of any within `B`; `Route.scheme_steps`: in a number of steps polynomial in `|𝓢|` and `1/(K₀
   − 1)`, linear in the levels listed. `Route.pareto_steps`: the approximate Pareto set, by at most `3 +
   log(cmax/c₀)/log K₀` runs. `search_spec`, `level_search_steps`: the search over `(|𝓛| + 1) ^ |𝓣|` choices.
3. *Combinations and merges (Proposition 10.26(a)).* `combine_spec`: two frontiers of at most `F` points are combined,
   and the frontier of the result kept, in at most `(w + q + d) F²` steps: one pass over the pairs leaves the least
   bound at each key, and then each key is compared with each. `mergeTwo_spec`: a merge of two staircases over `P`
   costs, at most `6 P²` with one resource. `climbRun_spec`, `tree_steps`: a whole binary tree of subsystems, `(w + q
   + d)(2n − 1) P² N^(2b)`. `decompRun_spec`, `decomp_steps`: the whole program over a tree decomposition gives the
   advice in at most `ℓ^(tw+1) (n + E + 9 m P²)` steps, for `n` blocks, `m` bags, and `E` the steps to evaluate every
   route and every threshold once.

What the text leaves unsaid, and these theorems state: the levels that safeguards list must be read, one or two
comparisons each, and each route is evaluated at every choice of the levels of its bag. Neither is within the `O` of
the text when levels, or routes, are more than its other counts (`Veil.StepCountsControls`).

Premises are those of the text: each term once, operations nondecreasing, whole costs in 1; costs at least `0` in 2;
in 3 those of `Veil.AdviceTree`, with the costs that the budget allows on a list `Q` of `P`, closed under the sums
within the budget. Outside: NP-completeness, and anything that rests on P ≠ NP. -/

open Finset

namespace Veil.StepCounts

/-! ## 0. The counting model -/

/-- (definition) A value with the steps taken to get it. -/
structure Timed (α : Type) where
  /-- the value -/
  val : α
  /-- the steps taken -/
  steps : ℕ

/-- (definition) Programs are run one after another: what comes next reads the value, and the steps add. -/
instance : Monad Timed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.steps + (f x.val).steps⟩

/-- (definition) A value that takes `w` steps to make: `w` additions, products, or roundings. -/
def work {α : Type} (w : ℕ) (a : α) : Timed α := ⟨a, w⟩

/-- (definition) A question answered by `q` comparisons. -/
def ask (q : ℕ) (p : Prop) [Decidable p] : Timed Bool := ⟨decide p, q⟩

section Rules
variable {α β : Type}

/-- (helper) A value at hand takes no step. -/
@[simp]
theorem pure_val (a : α) : (pure a : Timed α).val = a := by
  sorry

/-- (helper) A value at hand takes no step. -/
@[simp]
theorem pure_steps (a : α) : (pure a : Timed α).steps = 0 := by
  sorry

/-- (helper) The value of two programs in a row. -/
@[simp]
theorem bind_val (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := by
  sorry

/-- (helper) The steps of two programs in a row add. -/
@[simp]
theorem bind_steps (x : Timed α) (f : α → Timed β) : (x >>= f).steps = x.steps + (f x.val).steps := by
  sorry

/-- (helper) What `work` makes. -/
@[simp]
theorem work_val (w : ℕ) (a : α) : (work w a).val = a := by
  sorry

/-- (helper) What `work` takes. -/
@[simp]
theorem work_steps (w : ℕ) (a : α) : (work w a).steps = w := by
  sorry

/-- (helper) What `ask` answers. -/
@[simp]
theorem ask_val (q : ℕ) (p : Prop) [Decidable p] : (ask q p).val = decide p := by
  sorry

/-- (helper) What `ask` takes. -/
@[simp]
theorem ask_steps (q : ℕ) (p : Prop) [Decidable p] : (ask q p).steps = q := by
  sorry

end Rules

/-! ## 1. The tables of a read-once route (Proposition 10.32(e)) -/

section Loops
variable {α C : Type} [LinearOrder α]

/-- (definition) The better of two entries, a value and the configuration that gives it: one comparison of `q` steps. -/
def better (q : ℕ) (p p' : α × C) : Timed (α × C) := do
  let b ← ask q (p.1 ≤ p'.1)
  pure (if b then p else p')

/-- (helper) `better` takes one comparison. -/
@[simp]
theorem better_steps (q : ℕ) (p p' : α × C) : (better q p p').steps = q := by
  sorry

/-- (helper) `better` returns one of the two, no greater than either. -/
theorem better_spec (q : ℕ) (p p' : α × C) :
    ((better q p p').val = p ∨ (better q p p').val = p') ∧ (better q p p').val.1 ≤ p.1 ∧
      (better q p p').val.1 ≤ p'.1 := by
  sorry

/-- (definition) The least of `f 0, …, f n`, made one after another, each compared with the least so far. -/
def leastUpTo (q : ℕ) (f : ℕ → Timed (α × C)) : ℕ → Timed (α × C)
  | 0 => f 0
  | n + 1 => do
    let p ← leastUpTo q f n
    let p' ← f (n + 1)
    better q p p'

/-- (helper) What `leastUpTo` returns: one of them, no greater than any; and its steps. -/
theorem leastUpTo_spec (q : ℕ) (f : ℕ → Timed (α × C)) (n : ℕ) :
    (∃ k ≤ n, (leastUpTo q f n).val = (f k).val) ∧ (∀ k ≤ n, (leastUpTo q f n).val.1 ≤ (f k).val.1) ∧
      (leastUpTo q f n).steps = ∑ k ∈ range (n + 1), (f k).steps + n * q := by
  sorry

/-- (definition) A table of the entries `f 0, …, f n`. -/
def fill {E : Type} (f : ℕ → Timed E) : ℕ → Timed (ℕ → E)
  | 0 => do
    let p ← f 0
    pure fun _ => p
  | n + 1 => do
    let t ← fill f n
    let p ← f (n + 1)
    pure (Function.update t (n + 1) p)

/-- (helper) What `fill` returns, and its steps. -/
theorem fill_spec {E : Type} (f : ℕ → Timed E) (n : ℕ) :
    (∀ k ≤ n, (fill f n).val k = (f k).val) ∧ (fill f n).steps = ∑ k ∈ range (n + 1), (f k).steps := by
  sorry

/-- (definition) The running least of a table: each entry `1, …, n` compared with the one before it. -/
def runLeast (q : ℕ) (t : ℕ → α × C) : ℕ → Timed (ℕ → α × C)
  | 0 => pure t
  | n + 1 => do
    let t' ← runLeast q t n
    let p ← better q (t' n) (t (n + 1))
    pure (Function.update t' (n + 1) p)

/-- (helper) What `runLeast` returns, and its steps. -/
theorem runLeast_spec (q : ℕ) (t : ℕ → α × C) (n : ℕ) :
    (∀ b ≤ n, (∃ b' ≤ b, (runLeast q t n).val b = t b') ∧ ∀ b' ≤ b, ((runLeast q t n).val b).1 ≤ (t b').1) ∧
      (runLeast q t n).steps = n * q := by
  sorry

end Loops

section ReadOnce
variable {ι α : Type}

/-- (definition) **A route as a tree of operations.** A leaf is a term, `i`, with a safeguard of its own; a node is an
operation on two parts. (An operation on more parts is taken two at a time.) -/
inductive Route (ι α : Type) : Type
  | leaf (i : ι) : Route ι α
  | node (op : α → α → α) (l r : Route ι α) : Route ι α

/-- (definition) The terms of a route. -/
def Route.terms [DecidableEq ι] : Route ι α → Finset ι
  | .leaf i => {i}
  | .node _ l r => l.terms ∪ r.terms

/-- (definition) Each term appears once. -/
def Route.Once [DecidableEq ι] : Route ι α → Prop
  | .leaf _ => True
  | .node _ l r => l.Once ∧ r.Once ∧ Disjoint l.terms r.terms

/-- (definition) The number of nodes, the leaves among them. -/
def Route.nodes : Route ι α → ℕ
  | .leaf _ => 1
  | .node _ l r => l.nodes + r.nodes + 1

/-- (definition) The number of operations. -/
def Route.inner : Route ι α → ℕ
  | .leaf _ => 0
  | .node _ l r => l.inner + r.inner + 1

/-- (definition) The value of a route when the safeguard of each term `i` is at its level `σ i`, and the term then has
the value `x i (σ i)`. -/
def Route.eval (x : ι → ℕ → α) : Route ι α → (ι → ℕ) → α
  | .leaf i, σ => x i (σ i)
  | .node op l r, σ => op (l.eval x σ) (r.eval x σ)

/-- (definition) What a configuration's levels cost on a route's terms. -/
def Route.cost [DecidableEq ι] {κ : Type} [AddCommMonoid κ] (c : ι → ℕ → κ) (T : Route ι α) (σ : ι → ℕ) : κ :=
  ∑ i ∈ T.terms, c i (σ i)

/-- (definition) The values that a route takes at the levels `0, …, m i` of its safeguards. -/
def Route.values (m : ι → ℕ) (x : ι → ℕ → α) (T : Route ι α) : Set α := {v | ∃ σ, (∀ i, σ i ≤ m i) ∧ T.eval x σ = v}

/-- (definition) **Every operation is nondecreasing in each argument**, on the values that its two parts take. -/
def Route.Rising [LE α] (m : ι → ℕ) (x : ι → ℕ → α) : Route ι α → Prop
  | .leaf _ => True
  | .node op l r => l.Rising m x ∧ r.Rising m x ∧ ∀ a ∈ l.values m x, ∀ a' ∈ l.values m x, ∀ b ∈ r.values m x,
      ∀ b' ∈ r.values m x, a ≤ a' → b ≤ b' → op a b ≤ op a' b'

variable [DecidableEq ι] [LinearOrder α]

/-- (definition) **An entry is right** for the budget `b`: a configuration within `b`, its value, and no configuration
within `b` has a lower one. -/
def Route.Best (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (T : Route ι α) (b : ℕ) (p : α × (ι → ℕ)) : Prop :=
  (∀ i, p.2 i ≤ m i) ∧ T.cost c p.2 ≤ b ∧ p.1 = T.eval x p.2 ∧
    ∀ σ, (∀ i, σ i ≤ m i) → T.cost c σ ≤ b → p.1 ≤ T.eval x σ

/-- (definition) One pass over the levels `1, …, j` of the safeguard `i`. Every entry of the table starts with the
safeguard off, at cost `0`. Each level's cost is compared with the budget `B`, and its value with the entry at its
cost. -/
def leafPass (q : ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (i : ι) : ℕ → Timed (ℕ → α × (ι → ℕ))
  | 0 => pure fun _ => (x i 0, fun _ => 0)
  | j + 1 => do
    let t ← leafPass q c x B i j
    let within ← ask q (c i (j + 1) ≤ B)
    if within then do
      let p ← better q (t (c i (j + 1))) (x i (j + 1), Function.update (fun _ => 0) i (j + 1))
      pure (Function.update t (c i (j + 1)) p)
    else pure t

/-- (definition) **The program of Proposition 10.32(e).** At a leaf, one pass over the levels of its safeguard, then the
running least. At a node, for each budget `b ≤ B`, the least over the splits `k + (b − k) = b` of the node's operation,
which takes `e` steps, at the two parts' entries. The configurations of the two parts are kept together. -/
def Route.table (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) :
    Route ι α → Timed (ℕ → α × (ι → ℕ))
  | .leaf i => do
    let t ← leafPass q c x B i (m i)
    runLeast q t B
  | .node op l r => do
    let L ← l.table e q m c x B
    let R ← r.table e q m c x B
    fill (fun b => leastUpTo q (fun k => do
      let v ← work e (op (L k).1 (R (b - k)).1)
      pure (v, fun i => if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i)) b) B

omit [LinearOrder α] in
/-- (helper) A route reads the levels of its own terms only. -/
theorem Route.eval_congr (x : ι → ℕ → α) (T : Route ι α) {σ σ' : ι → ℕ} (h : ∀ i ∈ T.terms, σ i = σ' i) :
    T.eval x σ = T.eval x σ' := by
  sorry

/-- (helper) What the pass over a safeguard's levels leaves in the table, and its steps. -/
theorem leafPass_spec (q : ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (i : ι) (h0 : c i 0 = 0) (n : ℕ) :
    (∀ b, ∃ j ≤ n, (leafPass q c x B i n).val b = (x i j, Function.update (fun _ => 0) i j) ∧ c i j ≤ b) ∧
      (∀ j ≤ n, c i j ≤ B → ((leafPass q c x B i n).val (c i j)).1 ≤ x i j) ∧
        (leafPass q c x B i n).steps ≤ 2 * q * n := by
  sorry

/-- **The program is right (Proposition 10.32(e)).** On a route in which each term appears once and each operation is
nondecreasing in each argument, with a safeguard of its own for each term, at levels of whole cost, the first (off) at
cost `0`: the entry for each budget `b ≤ B` is a configuration within `b`, with its value, and no configuration within
`b` has a lower one. -/
theorem Route.table_best (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) (hT : T.Once) (hr : T.Rising m x) :
    ∀ b ≤ B, T.Best m c x b ((T.table e q m c x B).val b) := by
  sorry

/-- (helper) Twice the numbers of splits, and of comparisons, of a node over the budgets `0, …, B`. -/
theorem two_sums (e q B : ℕ) : 2 * ∑ b ∈ range (B + 1), ((b + 1) * e + b * q) =
    e * ((B + 1) * (B + 2)) + q * (B * (B + 1)) := by
  sorry

/-- (helper) The steps of a node: its two parts', and the splits of every budget. -/
theorem Route.node_steps (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (op : α → α → α)
    (l r : Route ι α) : 2 * ((Route.node op l r).table e q m c x B).steps =
      2 * (l.table e q m c x B).steps + 2 * (r.table e q m c x B).steps +
        (e * ((B + 1) * (B + 2)) + q * (B * (B + 1))) := by
  sorry

omit [LinearOrder α] in
/-- (helper) The operations are fewer than the nodes by the number of terms, and the terms one more than the
operations. -/
theorem Route.count_nodes (T : Route ι α) (hT : T.Once) :
    T.nodes = 2 * T.inner + 1 ∧ T.terms.card = T.inner + 1 := by
  sorry

/-- **The splits (Proposition 10.32(e)).** Count the evaluations of an operation alone (`e = 1`, a comparison `0`). The
program makes exactly `(B + 1)(B + 2) / 2` at each operation, so at most `n (B + 1)(B + 2) / 2` on a route of `n`
nodes. -/
theorem Route.table_splits (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) : 2 * (T.table 1 0 m c x B).steps = T.inner * ((B + 1) * (B + 2)) ∧
      2 * (T.table 1 0 m c x B).steps ≤ T.nodes * ((B + 1) * (B + 2)) := by
  sorry

/-- **The steps (Proposition 10.32(e)).** Let one evaluation of an operation take at most `e` steps, and one comparison
`q`. On a route of `n` nodes, within every budget `0, …, B`, the program takes at most `(e + q) n (B + 1)²` steps, and
`2 q` for each level that its safeguards list. -/
theorem Route.table_steps (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) (hT : T.Once) :
    (T.table e q m c x B).steps ≤ (e + q) * T.nodes * (B + 1) ^ 2 + 2 * q * ∑ i ∈ T.terms, m i := by
  sorry

/-- **`O(n B²)` steps (Proposition 10.32(e)).** For a budget `B ≥ 1` and safeguards with at most one level at each whole
cost from `1` to `B`, or `B` levels in any case, the program takes at most `(4 e + 6 q) n B²` steps on a route of `n`
nodes. Listing more levels adds `2 q` for each (`Route.table_steps`). -/
theorem Route.table_order (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) {B : ℕ} (hB : 1 ≤ B)
    (h0 : ∀ i, c i 0 = 0) (T : Route ι α) (hT : T.Once) (hm : ∀ i, m i ≤ B) :
    (T.table e q m c x B).steps ≤ (4 * e + 6 * q) * T.nodes * B ^ 2 := by
  sorry

/-- **The table holds the least values, and a node's is `Veil.AdviceHardness.node_least`'s (Proposition 10.32(e)).** The
value of the entry for `b ≤ B` is the least value of the route over the configurations within `b`; at a node it is the
least, over the splits `b₁ + b₂ = b`, of the operation at the two parts' entries. -/
theorem Route.table_least (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0) :
    (∀ T : Route ι α, T.Once → T.Rising m x → ∀ b ≤ B,
      IsLeast (T.eval x '' {σ | (∀ i, σ i ≤ m i) ∧ T.cost c σ ≤ b}) ((T.table e q m c x B).val b).1) ∧
    ∀ (op : α → α → α) (l r : Route ι α), ∀ b ≤ B, (((Route.node op l r).table e q m c x B).val b).1 =
      (antidiagonal b).inf' ⟨(0, b), by simp⟩ fun p =>
        op ((l.table e q m c x B).val p.1).1 ((r.table e q m c x B).val p.2).1 := by
  sorry

end ReadOnce

/-- **A power as an operation (Proposition 10.32(e)).** Carry the count of a power `ρ ^ k` with its sign turned, as
`y = -k`, so that the least `y` is the greatest count. Then the power rises with both arguments, on chances `ρ` and on
counts of at least `0`; a sum or a product of counts, so carried, rises too. So a route with powers is a `Route` over
the reals whose operations are nondecreasing. -/
theorem power_rises :
    (∀ (ρ : ℝ) (k : ℕ), ρ ^ (-(-(k : ℝ))) = ρ ^ k) ∧
      (∀ ρ ρ' y y' : ℝ, 0 ≤ ρ → ρ' ≤ 1 → y' ≤ 0 → ρ ≤ ρ' → y ≤ y' → ρ ^ (-y) ≤ ρ' ^ (-y')) ∧
        (∀ y y' z z' : ℝ, y ≤ y' → z ≤ z' → y + z ≤ y' + z') ∧
          (∀ y y' z z' : ℝ, y' ≤ 0 → z' ≤ 0 → y ≤ y' → z ≤ z' → -(y * z) ≤ -(y' * z')) := by
  sorry

/-! ## 2. Costs rounded down, the grid of budgets, and the search over levels (Proposition 10.33(d)) -/

section Rounding
variable {ι α : Type} [DecidableEq ι] [LinearOrder α]

/-- (definition) The step `(K₀ − 1) B / |𝓢|` to which costs are rounded down, `𝓢` the safeguards of the route. -/
noncomputable def Route.unit (T : Route ι α) (K B : ℝ) : ℝ := (K - 1) * B / T.terms.card

/-- (definition) The costs in steps, rounded down. At the budget `0`, where no cost needs rounding, a level that costs
nothing is at `0` and any other at `1`. -/
noncomputable def Route.rounded (T : Route ι α) (K B : ℝ) (c : ι → ℕ → ℝ) (i : ι) (j : ℕ) : ℕ :=
  if B = 0 then if c i j = 0 then 0 else 1 else ⌊c i j / T.unit K B⌋₊

/-- (definition) The budget in steps: `|𝓢| / (K₀ − 1)`, rounded down, and `0` at the budget `0`. -/
noncomputable def Route.budget (T : Route ι α) (K B : ℝ) : ℕ :=
  if B = 0 then 0 else ⌊(T.terms.card : ℝ) / (K - 1)⌋₊

/-- (definition) **The scheme of Proposition 10.33(d)** at the budget `B`: round each level's cost, `h` steps each, run
the program of Proposition 10.32(e) on the rounded costs, and return the configuration of its last entry. -/
noncomputable def Route.scheme (e q h : ℕ) (K : ℝ) (m : ι → ℕ) (c : ι → ℕ → ℝ) (x : ι → ℕ → α) (T : Route ι α) (B : ℝ) :
    Timed (ι → ℕ) := do
  let c' ← work (h * ∑ i ∈ T.terms, m i) (T.rounded K B c)
  let t ← T.table e q m c' x (T.budget K B)
  pure (t (T.budget K B)).2

/-- **What the scheme returns (Proposition 10.33(d)).** On a route in which each term appears once and each operation is
nondecreasing in each argument, with real costs of at least `0`, a budget `B ≥ 0`, and `K₀ > 1`: a configuration that
costs at most `K₀ B`, and whose bound is at most that of every configuration that costs at most `B`. At `B = 0` it costs
`0`. -/
theorem Route.scheme_right (e q h : ℕ) {K : ℝ} (hK : 1 < K) (m : ι → ℕ) (c : ι → ℕ → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (h0 : ∀ i, c i 0 = 0) (x : ι → ℕ → α) (T : Route ι α) (hT : T.Once) (hr : T.Rising m x) {B : ℝ} (hB : 0 ≤ B) :
    (∀ i, (T.scheme e q h K m c x B).val i ≤ m i) ∧ T.cost c (T.scheme e q h K m c x B).val ≤ K * B ∧
      ∀ σ, (∀ i, σ i ≤ m i) → T.cost c σ ≤ B → T.eval x (T.scheme e q h K m c x B).val ≤ T.eval x σ := by
  sorry

/-- **The scheme is polynomial in `|𝓢|` and `1/(K₀ − 1)` (Proposition 10.33(d)).** The budget is at most `|𝓢|/(K₀ − 1)`
steps of the grid, and a route on `|𝓢|` safeguards has `2|𝓢| − 1` nodes, so a run takes at most
`(e + q)(2|𝓢| − 1)(|𝓢|/(K₀ − 1) + 1)²` steps, and `2 q + h` for each level that the safeguards list. -/
theorem Route.scheme_steps (e q h : ℕ) {K : ℝ} (hK : 1 < K) (m : ι → ℕ) (c : ι → ℕ → ℝ) (h0 : ∀ i, c i 0 = 0)
    (x : ι → ℕ → α) (T : Route ι α) (hT : T.Once) (B : ℝ) :
    (T.budget K B : ℝ) ≤ T.terms.card / (K - 1) ∧ T.nodes = 2 * T.terms.card - 1 ∧
      ((T.scheme e q h K m c x B).steps : ℝ) ≤
        (e + q) * (2 * T.terms.card - 1) * (T.terms.card / (K - 1) + 1) ^ 2 +
          (2 * q + h) * ∑ i ∈ T.terms, (m i : ℝ) := by
  sorry

/-- (definition) The runs at the budget `0` and at the budgets `c₀, c₀ K₀, …, c₀ K₀^J` of the grid, one product for each
new budget. -/
noncomputable def gridRuns {C : Type} (f : ℝ → Timed C) (K c₀ : ℝ) : ℕ → Timed (List C)
  | 0 => do
    let a ← f 0
    let b ← f c₀
    pure [a, b]
  | J + 1 => do
    let l ← gridRuns f K c₀ J
    let B ← work 1 (c₀ * K ^ (J + 1))
    let a ← f B
    pure (a :: l)

/-- (helper) What the runs return, and their steps, when each takes at most `V`. -/
theorem gridRuns_spec {C : Type} (f : ℝ → Timed C) (K c₀ V : ℝ) (hV : ∀ B, ((f B).steps : ℝ) ≤ V) (J : ℕ) :
    (∀ a, a ∈ (gridRuns f K c₀ J).val ↔ a = (f 0).val ∨ ∃ n ≤ J, a = (f (c₀ * K ^ n)).val) ∧
      ((gridRuns f K c₀ J).steps : ℝ) ≤ (J + 2) * (V + 1) := by
  sorry

/-- **An approximate Pareto set in polynomial time (Proposition 10.33(d)).** Let `c₀ > 0` be at most every level's
positive cost, and `cmax ≥ c₀` at least every configuration's cost. Run the scheme at the budget `0` and at the budgets
`c₀ K₀ ^ n` for `n ≤ J`, with `J = ⌈log(cmax / c₀) / log K₀⌉`: at most `3 + log(cmax / c₀) / log K₀` runs. For every
configuration `σ`, one of the configurations returned has no larger bound and at most `K₀²` times the cost. The steps
are at most the number of runs times those of `Route.scheme_steps`, and one a run. -/
theorem Route.pareto_steps (e q h : ℕ) {K : ℝ} (hK : 1 < K) (m : ι → ℕ) (c : ι → ℕ → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (h0 : ∀ i, c i 0 = 0) (x : ι → ℕ → ℝ) (T : Route ι ℝ) (hT : T.Once) (hr : T.Rising m x) {c₀ cmax : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ i j, j ≤ m i → 0 < c i j → c₀ ≤ c i j) (hhigh : ∀ σ, (∀ i, σ i ≤ m i) → T.cost c σ ≤ cmax)
    (hle : c₀ ≤ cmax) :
    let J := ⌈Real.logb K (cmax / c₀)⌉₊
    let run := gridRuns (T.scheme e q h K m c x) K c₀ J
    (J : ℝ) + 2 < 3 + Real.log (cmax / c₀) / Real.log K ∧
      (∀ σ, (∀ i, σ i ≤ m i) → ∃ ρ ∈ run.val, (∀ i, ρ i ≤ m i) ∧ T.eval x ρ ≤ T.eval x σ ∧
        T.cost c ρ ≤ K ^ 2 * T.cost c σ) ∧
      (run.steps : ℝ) ≤ (3 + Real.log (cmax / c₀) / Real.log K) *
        ((e + q) * (2 * T.terms.card - 1) * (T.terms.card / (K - 1) + 1) ^ 2 +
          (2 * q + h) * ∑ i ∈ T.terms, (m i : ℝ) + 1) := by
  sorry

end Rounding

section Search
variable {Γ α δ : Type} [LinearOrder α]

/-- (definition) **A search over a list of choices.** `f` finds a choice's bound, or that it is not feasible (`none`);
each bound found is compared with the least so far. -/
def search (q : ℕ) (f : Γ → Timed (Option α)) : List Γ → Timed (Option (α × Γ))
  | [] => pure none
  | g :: l => do
    let best ← search q f l
    let v ← f g
    match v, best with
    | none, _ => pure best
    | some a, none => pure (some (a, g))
    | some a, some p => do
      let p' ← better q (a, g) p
      pure (some p')

/-- **What the search returns, and its steps (Proposition 10.33(d)).** Nothing exactly when no choice on the list is
feasible, and otherwise a feasible choice of least bound. It takes the steps to evaluate each choice, and one
comparison of `q` steps for each. -/
theorem search_spec (q : ℕ) (f : Γ → Timed (Option α)) (l : List Γ) :
    ((search q f l).val = none ↔ ∀ g ∈ l, (f g).val = none) ∧
      (∀ a g, (search q f l).val = some (a, g) → g ∈ l ∧ (f g).val = some a ∧
        ∀ g' ∈ l, ∀ a', (f g').val = some a' → a ≤ a') ∧
      (search q f l).steps ≤ (l.map fun g => (f g).steps + q).sum := by
  sorry

/-- (definition) A sum, or a product, taken up a list one operation at a time. -/
noncomputable def foldUp (op : ℝ → ℝ → ℝ) (z : ℝ) (f : δ → Timed ℝ) : List δ → Timed ℝ
  | [] => pure z
  | d :: l => do
    let s ← foldUp op z f l
    let a ← f d
    work 1 (op a s)

/-- (helper) What `foldUp` returns, and its steps. -/
theorem foldUp_spec (op : ℝ → ℝ → ℝ) (z : ℝ) (f : δ → Timed ℝ) (l : List δ) :
    (foldUp op z f l).val = (l.map fun d => (f d).val).foldr op z ∧
      (foldUp op z f l).steps = (l.map fun d => (f d).steps + 1).sum := by
  sorry

/-- (definition) A choice `g` of a level, or none, for each moved term, evaluated: add up the costs, compare them with
the budget, and add up the routes, each the product of the terms it reads. -/
noncomputable def tryChoice {τ L : Type} (terms : List τ) (routes : List (List τ)) (B : ℝ) (cost val : τ → Option L → ℝ)
    (g : τ → Option L) : Timed (Option ℝ) := do
  let k ← foldUp (· + ·) 0 (fun t => pure (cost t (g t))) terms
  let within ← ask 1 (k ≤ B)
  if within then do
    let v ← foldUp (· + ·) 0 (fun r => foldUp (· * ·) 1 (fun t => pure (val t (g t))) r) routes
    pure (some v)
  else pure none

/-- (helper) What `tryChoice` finds, and its steps. -/
theorem tryChoice_spec {τ L : Type} (terms : List τ) (routes : List (List τ)) (B : ℝ) (cost val : τ → Option L → ℝ)
    (g : τ → Option L) :
    (tryChoice terms routes B cost val g).val = (if (terms.map fun t => cost t (g t)).sum ≤ B then
      some (routes.map fun r => (r.map fun t => val t (g t)).prod).sum else none) ∧
      (tryChoice terms routes B cost val g).steps ≤ terms.length + 1 + (routes.map fun r => r.length + 1).sum := by
  sorry

/-- **The search over one level or none for each moved term (Proposition 10.33(d)).** With `𝓛` the levels and `𝓣` the
moved terms, there are `(|𝓛| + 1) ^ |𝓣|` choices (some configuration of least bound is one of them,
`Veil.AdviceRest.one_level_search`). Where the bound is a sum of routes, each the product of the terms it reads, the
search takes at most `|𝓣| + 2` steps for each choice, and one for each route and each term that a route reads. It
returns a choice within the budget whose bound is at most that of every other. -/
theorem level_search_steps {τ L : Type} [Fintype τ] [DecidableEq τ] [Fintype L] [DecidableEq L]
    (routes : List (List τ)) (B : ℝ) (cost val : τ → Option L → ℝ) :
    let run := search 1 (tryChoice univ.toList routes B cost val) (univ : Finset (τ → Option L)).toList
    let bound := fun g : τ → Option L => (routes.map fun r => (r.map fun t => val t (g t)).prod).sum
    run.steps ≤ (Fintype.card L + 1) ^ Fintype.card τ *
        (Fintype.card τ + 2 + (routes.map fun r => r.length + 1).sum) ∧
      ∀ g : τ → Option L, ∑ t, cost t (g t) ≤ B → ∃ ρ, run.val = some (bound ρ, ρ) ∧ ∑ t, cost t (ρ t) ≤ B ∧
        bound ρ ≤ bound g := by
  sorry

end Search

/-! ## 3. Combinations and merges (Proposition 10.26(a)) -/

section Combine
variable {κ₁ κ₂ κ α : Type}

/-- (definition) A frontier held as an array over its keys, the costs, or the costs with what the subsystem gives to
the terms it shares: the bound at each key, or none. These are its points. -/
def pts (s : κ → Option α) : Set (κ × α) := {p | s p.1 = some p.2}

/-- (definition) What the pairs of points on a list of pairs of keys combine to: the key `f a b`, where the two keys
combine within the budget (`some`), with the bound `g a b v₁ v₂`. -/
def combined (f : κ₁ → κ₂ → Option κ) (g : κ₁ → κ₂ → α → α → α) (s₁ : κ₁ → Option α) (s₂ : κ₂ → Option α)
    (l : List (κ₁ × κ₂)) : Set (κ × α) :=
  {p | ∃ a b v₁ v₂, (a, b) ∈ l ∧ s₁ a = some v₁ ∧ s₂ b = some v₂ ∧ f a b = some p.1 ∧ g a b v₁ v₂ = p.2}

variable [DecidableEq κ] [LinearOrder α]

/-- (definition) A bound put into the entry of its key, where it stays if it is the least so far: one comparison. -/
def put (q : ℕ) (s : κ → Option α) (k : κ) (v : α) : Timed (κ → Option α) :=
  match s k with
  | none => pure (Function.update s k (some v))
  | some v' => do
    let lower ← ask q (v < v')
    pure (if lower then Function.update s k (some v) else s)

/-- (helper) What `put` leaves, and its steps. -/
theorem put_spec (q : ℕ) (s : κ → Option α) (k : κ) (v : α) :
    pts (put q s k v).val ⊆ insert (k, v) (pts s) ∧ (∃ v' ≤ v, (put q s k v).val k = some v') ∧
      (∀ p ∈ pts s, ∃ v' ≤ p.2, (put q s k v).val p.1 = some v') ∧ (put q s k v).steps ≤ q := by
  sorry

/-- (definition) **One pass over the pairs.** Each pair of points is combined, `w` steps, and put into the entry of
its key, one comparison of `q` steps. -/
def pairPass (w q : ℕ) (f : κ₁ → κ₂ → Option κ) (g : κ₁ → κ₂ → α → α → α) (s₁ : κ₁ → Option α) (s₂ : κ₂ → Option α) :
    List (κ₁ × κ₂) → Timed (κ → Option α)
  | [] => pure fun _ => none
  | (a, b) :: l => do
    let s ← pairPass w q f g s₁ s₂ l
    match s₁ a, s₂ b with
    | some v₁, some v₂ => do
      let r ← work w ((f a b).map fun k => (k, g a b v₁ v₂))
      match r with
      | some (k, v) => put q s k v
      | none => pure s
    | _, _ => pure s

/-- (helper) What the pass leaves: some of the combinations, one no greater than each at its key; and its steps. -/
theorem pairPass_spec (w q : ℕ) (f : κ₁ → κ₂ → Option κ) (g : κ₁ → κ₂ → α → α → α) (s₁ : κ₁ → Option α)
    (s₂ : κ₂ → Option α) (l : List (κ₁ × κ₂)) :
    pts (pairPass w q f g s₁ s₂ l).val ⊆ combined f g s₁ s₂ l ∧
      (∀ p ∈ combined f g s₁ s₂ l, ∃ v ≤ p.2, (pairPass w q f g s₁ s₂ l).val p.1 = some v) ∧
        (pairPass w q f g s₁ s₂ l).steps ≤ (w + q) * l.length := by
  sorry

variable [PartialOrder κ] [DecidableLE κ]

/-- (definition) Whether another entry, at a lower key, has a bound no greater: each key on the list is compared, `d`
steps each. -/
def beaten (d : ℕ) (s : κ → Option α) (k : κ) (v : α) : List κ → Timed Bool
  | [] => pure false
  | k' :: l => do
    let r ← beaten d s k v l
    match s k' with
    | none => pure r
    | some v' => do
      let b ← ask d ((k' ≤ k ∧ k' ≠ k) ∧ v' ≤ v)
      pure (b || r)

/-- (helper) What `beaten` answers, and its steps. -/
theorem beaten_spec (d : ℕ) (s : κ → Option α) (k : κ) (v : α) (l : List κ) :
    ((beaten d s k v l).val = true ↔ ∃ k' ∈ l, ∃ v', s k' = some v' ∧ (k' ≤ k ∧ k' ≠ k) ∧ v' ≤ v) ∧
      (beaten d s k v l).steps ≤ d * l.length := by
  sorry

/-- (definition) The frontier of an array: each entry on the list `l` stays unless one of the keys `Q` beats it. -/
def keepFront (d : ℕ) (s : κ → Option α) (Q : List κ) : List κ → Timed (κ → Option α)
  | [] => pure fun _ => none
  | k :: l => do
    let t ← keepFront d s Q l
    match s k with
    | none => pure t
    | some v => do
      let b ← beaten d s k v Q
      pure (if b then t else Function.update t k (some v))

/-- (helper) What `keepFront` keeps, and its steps. -/
theorem keepFront_spec (d : ℕ) (s : κ → Option α) (Q l : List κ) :
    (∀ k v, (keepFront d s Q l).val k = some v ↔ k ∈ l ∧ s k = some v ∧
      ¬∃ k' ∈ Q, ∃ v', s k' = some v' ∧ (k' ≤ k ∧ k' ≠ k) ∧ v' ≤ v) ∧
      (keepFront d s Q l).steps ≤ d * Q.length * l.length := by
  sorry

/-- (helper) The frontier of an array whose keys are all on the list `Q`. -/
theorem keepFront_front (d : ℕ) (s : κ → Option α) (Q : List κ) (hQ : ∀ k v, s k = some v → k ∈ Q) :
    pts (keepFront d s Q Q).val = Decompose.front (pts s) := by
  sorry

/-- (definition) **Two frontiers combined:** one pass over the pairs of their keys, then the frontier of the array it
leaves, each of the keys `Q` compared with each. -/
def combine (w q d : ℕ) (f : κ₁ → κ₂ → Option κ) (g : κ₁ → κ₂ → α → α → α) (Q₁ : List κ₁) (Q₂ : List κ₂) (Q : List κ)
    (s₁ : κ₁ → Option α) (s₂ : κ₂ → Option α) : Timed (κ → Option α) := do
  let s ← pairPass w q f g s₁ s₂ (Q₁ ×ˢ Q₂)
  keepFront d s Q Q

/-- **What a combination costs, its frontier kept (Proposition 10.26(a)).** Let the keys of two frontiers be on lists
of `|Q₁|` and `|Q₂|`, and the keys they combine to within the budget on a list of `|Q|`. The program returns the
frontier of all the combinations of their points, and takes at most `(w + q)|Q₁||Q₂| + d|Q|²` steps: `w` to combine
two points and `q` to compare with the entry at the key, for each pair, and `d` to compare two points, for each pair
of keys. So keeping the frontier does not change the order of the count when there are no more keys than pairs. -/
theorem combine_spec (w q d : ℕ) (f : κ₁ → κ₂ → Option κ) (g : κ₁ → κ₂ → α → α → α) (Q₁ : List κ₁) (Q₂ : List κ₂)
    (Q : List κ) (s₁ : κ₁ → Option α) (s₂ : κ₂ → Option α) (h₁ : ∀ k v, s₁ k = some v → k ∈ Q₁)
    (h₂ : ∀ k v, s₂ k = some v → k ∈ Q₂)
    (hQ : ∀ a b v₁ v₂ k, s₁ a = some v₁ → s₂ b = some v₂ → f a b = some k → k ∈ Q) :
    pts (combine w q d f g Q₁ Q₂ Q s₁ s₂).val =
        Decompose.front {p | ∃ x ∈ pts s₁, ∃ y ∈ pts s₂, f x.1 y.1 = some p.1 ∧ g x.1 y.1 x.2 y.2 = p.2} ∧
      (∀ k v, (combine w q d f g Q₁ Q₂ Q s₁ s₂).val k = some v → k ∈ Q) ∧
      (combine w q d f g Q₁ Q₂ Q s₁ s₂).steps ≤ (w + q) * (Q₁.length * Q₂.length) + d * Q.length ^ 2 := by
  sorry

end Combine

/-! ### The program over a tree decomposition -/

section Loops
variable {κ α Γ Γ' E : Type} [DecidableEq κ] [LinearOrder α]

/-- (definition) The programs `f 0, …, f (n − 1)`, one after another, and what they return. -/
def each : (n : ℕ) → (Fin n → Timed E) → Timed (Fin n → E)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let a ← f 0
    let t ← each n fun i => f i.succ
    pure (Fin.cons a t)

/-- (helper) What `each` returns, and its steps. -/
theorem each_spec : ∀ (n : ℕ) (f : Fin n → Timed E),
    (∀ i, (each n f).val i = (f i).val) ∧ (each n f).steps = ∑ i, (f i).steps := by
  sorry

/-- (definition) The points of the array `s`, at the keys on a list, put one by one into the array `t`. -/
def putAll (q : ℕ) (s : κ → Option α) (t : κ → Option α) : List κ → Timed (κ → Option α)
  | [] => pure t
  | k :: l => do
    let t' ← putAll q s t l
    match s k with
    | none => pure t'
    | some v => put q t' k v

/-- (helper) What `putAll` leaves, and its steps. -/
theorem putAll_spec (q : ℕ) (s t : κ → Option α) (l : List κ) :
    pts (putAll q s t l).val ⊆ pts s ∪ pts t ∧ (∀ p ∈ pts t, ∃ v ≤ p.2, (putAll q s t l).val p.1 = some v) ∧
      (∀ p ∈ pts s, p.1 ∈ l → ∃ v ≤ p.2, (putAll q s t l).val p.1 = some v) ∧
        (putAll q s t l).steps ≤ q * l.length := by
  sorry

variable [DecidableEq Γ']

/-- (definition) One pass over the choices on a list: the array of each, `f g`, is put into the entry `key g` of a
table, at the keys `Q`. -/
def gather (q : ℕ) (Q : List κ) (key : Γ → Γ') (f : Γ → Timed (κ → Option α)) : List Γ → Timed (Γ' → κ → Option α)
  | [] => pure fun _ _ => none
  | g :: l => do
    let t ← gather q Q key f l
    let s ← f g
    let t' ← putAll q s (t (key g)) Q
    pure (Function.update t (key g) t')

/-- (helper) What `gather` leaves in an entry: points of its choices' arrays, one no greater than each at its key; and
its steps. -/
theorem gather_spec (q : ℕ) (Q : List κ) (key : Γ → Γ') (f : Γ → Timed (κ → Option α)) (l : List Γ)
    (hf : ∀ g ∈ l, ∀ k v, (f g).val k = some v → k ∈ Q) :
    (∀ γ, ∀ p ∈ pts ((gather q Q key f l).val γ), ∃ g ∈ l, key g = γ ∧ p ∈ pts (f g).val) ∧
      (∀ g ∈ l, ∀ p ∈ pts (f g).val, ∃ v ≤ p.2, (gather q Q key f l).val (key g) p.1 = some v) ∧
        (gather q Q key f l).steps ≤ (l.map fun g => (f g).steps + q * Q.length).sum := by
  sorry

variable [PartialOrder κ] [DecidableLE κ]

/-- (definition) The frontier of each entry of a table on a list. -/
def finish (d : ℕ) (Q : List κ) (t : Γ' → κ → Option α) : List Γ' → Timed (Γ' → κ → Option α)
  | [] => pure fun _ _ => none
  | γ :: l => do
    let u ← finish d Q t l
    let s ← keepFront d (t γ) Q Q
    pure (Function.update u γ s)

/-- (helper) What `finish` leaves, and its steps. -/
theorem finish_spec (d : ℕ) (Q : List κ) (t : Γ' → κ → Option α) (l : List Γ') :
    (∀ γ ∈ l, (finish d Q t l).val γ = (keepFront d (t γ) Q Q).val) ∧
      (∀ γ k v, (finish d Q t l).val γ k = some v → k ∈ Q) ∧
        (finish d Q t l).steps ≤ l.length * (d * Q.length ^ 2) := by
  sorry

end Loops

section Merges
open scoped Pointwise
variable {M : Type} [AddCommMonoid M] [PartialOrder M] [DecidableEq M] [DecidableLE M] (Bud : Set M)

open Classical in
/-- (definition) One merge of two staircases, held as arrays over the costs `Q` within the budget. -/
noncomputable def mergeTwo (w q d : ℕ) (Q : List M) (s s' : M → Option ℝ) : Timed (M → Option ℝ) :=
  combine w q d (fun a b => if a + b ∈ Bud then some (a + b) else none) (fun _ _ v v' => v + v') Q Q Q s s'

/-- **What a merge costs (Proposition 10.26(a)).** Let the budget allow the costs on a list `Q` of `P`, which holds
every sum within the budget of two of them. A merge of two staircases with costs on `Q` returns the staircase that
`Veil.AdviceTree.Circumstance.merge` defines, and takes at most `(w + q + d) P²` steps. With one resource, two points
are combined by two additions and one comparison with the budget (`w = 3`), the sum is compared with the entry at its
cost (`q = 1`), and two points are compared by two comparisons (`d = 2`): at most `6 P²` steps. -/
theorem mergeTwo_spec (w q d : ℕ) (Q : List M) (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Bud → a + b ∈ Q)
    (s s' : M → Option ℝ) (h : ∀ k v, s k = some v → k ∈ Q) (h' : ∀ k v, s' k = some v → k ∈ Q) :
    pts (mergeTwo Bud w q d Q s s').val = AdviceTree.Circumstance.merge Bud (pts s) (pts s') ∧
      (∀ k v, (mergeTwo Bud w q d Q s s').val k = some v → k ∈ Q) ∧
        (mergeTwo Bud w q d Q s s').steps ≤ (w + q + d) * Q.length ^ 2 := by
  sorry

/-- (definition) The staircases on a list merged into `s₀`, one at a time. -/
noncomputable def mergeAll (w q d : ℕ) (Q : List M) (s₀ : M → Option ℝ) :
    List (M → Option ℝ) → Timed (M → Option ℝ)
  | [] => pure s₀
  | s :: l => do
    let t ← mergeAll w q d Q s₀ l
    mergeTwo Bud w q d Q s t

/-- (helper) What `mergeAll` returns, and its steps. -/
theorem mergeAll_spec (w q d : ℕ) (Q : List M) (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Bud → a + b ∈ Q)
    (s₀ : M → Option ℝ) (h₀ : ∀ k v, s₀ k = some v → k ∈ Q) (l : List (M → Option ℝ))
    (hl : ∀ s ∈ l, ∀ k v, s k = some v → k ∈ Q) :
    pts (mergeAll Bud w q d Q s₀ l).val =
        (l.map pts).foldr (AdviceTree.Circumstance.merge Bud) (pts s₀) ∧
      (∀ k v, (mergeAll Bud w q d Q s₀ l).val k = some v → k ∈ Q) ∧
        (mergeAll Bud w q d Q s₀ l).steps ≤ l.length * ((w + q + d) * Q.length ^ 2) := by
  sorry

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) Merging the children into a point of cost within the budget is merging the point into the merged
children. -/
theorem merge_point [IsOrderedAddMonoid M] (hBud : IsLowerSet Bud) (p : M × ℝ) (hp0 : 0 ≤ p.1) (L : List (Set (M × ℝ)))
    (hfin : ∀ A ∈ L, A.Finite) (h0 : ∀ A ∈ L, ∀ x ∈ A, (0 : M) ≤ x.1) :
    (p.1 ∈ Bud → L.foldr (AdviceTree.Circumstance.merge Bud) {p} =
      ({p} :: L).foldr (AdviceTree.Circumstance.merge Bud) (Decompose.front (0 ∩ {x | x.1 ∈ Bud}))) ∧
      (p.1 ∉ Bud → ({p} :: L).foldr (AdviceTree.Circumstance.merge Bud)
        (Decompose.front (0 ∩ {x | x.1 ∈ Bud})) = ∅) := by
  sorry

end Merges

section Decomposition
open AdviceTree
open scoped Pointwise
variable {β τ R K X M : Type} {W : τ → Type} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M] [DecidableEq M] [DecidableLE M] [Fintype R] [Fintype β]
  (S : Circumstance β τ R K X W M) (Bud : Set M)

open Classical in
/-- (definition) The point of a bag `V` below the bag `B` at the levels `ρ`: the costs of the blocks of `V` outside
`B`, and the bounds of the routes evaluated at `V`. -/
noncomputable def ownPoint [DecidableEq β] (V B : Finset β) (ρ : β → X) : M × ℝ :=
  (∑ b ∈ V \ B, S.cost b (ρ b),
    ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, S.bound r (S.value univ ρ))

/-- (definition) The thresholds evaluated at `V` are met. -/
def ownMet (V B : Finset β) (ρ : β → X) : Prop :=
  ∀ k, S.movers (S.treads k) ⊆ V → ¬S.movers (S.treads k) ⊆ B → S.ok k (S.value univ ρ)

/-- (definition) The levels `ρ` at the blocks `D`, and one fixed level `x₀` at the others. -/
def restrict [DecidableEq β] (x₀ : X) (D : Finset β) (ρ : β → X) (b : β) : X := if b ∈ D then ρ b else x₀

/-- (definition) The choices of an allowed level for each block of `D`, with `x₀` at the others, on a list. -/
noncomputable def choices [DecidableEq β] [DecidableEq X] (x₀ : X) (lev : β → Finset X) (D : Finset β) :
    List (β → X) :=
  (Fintype.piFinset fun b => if b ∈ D then lev b else {x₀}).toList

open Classical in
/-- (definition) **The program over a tree decomposition (Proposition 10.26(a)).** At a node with the bag `V`, below
the bag `B`: the children's tables, each made once; for each choice `ρ` of the levels of `V`, the point of the bag,
which takes `a V B` steps to evaluate with the thresholds and the budget, and, if it is feasible, the children's entries
at `ρ` merged into it one at a time; the result put into the entry of the levels that `V` shares with `B`; last, the
frontier of each entry. -/
noncomputable def decompRun [DecidableEq β] [DecidableEq X] (w q d : ℕ) (a : Finset β → Finset β → ℕ) (Q : List M)
    (x₀ : X) (lev : β → Finset X) :
    Decomp β → Finset β → Timed ((β → X) → M → Option ℝ)
  | .node V n ch, B => do
    let tabs ← each n fun i => decompRun w q d a Q x₀ lev (ch i) V
    let t ← gather q Q (restrict x₀ (V ∩ B)) (fun ρ => do
      let own ← work (a V B) (if ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud then some (ownPoint S V B ρ) else none)
      match own with
      | none => pure fun _ => none
      | some p => mergeAll Bud w q d Q (Function.update (fun _ => none) p.1 (some p.2)) (List.ofFn fun i => tabs i ρ))
      (choices x₀ lev V)
    let u ← finish d Q t (choices x₀ lev (V ∩ B))
    pure fun σ => u (restrict x₀ (V ∩ B) σ)

/-- (definition) The steps to evaluate every bag's own point once. -/
def ownSteps (a : Finset β → Finset β → ℕ) : Decomp β → Finset β → ℕ
  | .node V _ ch, B => a V B + ∑ i, ownSteps a (ch i) V

omit [Fintype R] [Fintype β] [DecidableEq M] [DecidableLE M] in
/-- (helper) What reads terms moved within `V` has the same values at levels that agree on `V`. -/
theorem value_agree [Fintype β] {V : Finset β} {ρ ρ' : β → X} (h : ∀ b ∈ V, ρ b = ρ' b) {rd : Set τ}
    (hrd : S.movers rd ⊆ V) : ∀ t ∈ rd, S.value univ ρ t = S.value univ ρ' t := by
  sorry

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) A bag's point and its thresholds depend on the levels of its own blocks only. -/
theorem own_congr [DecidableEq β] {V B : Finset β} {ρ ρ' : β → X} (h : ∀ b ∈ V, ρ b = ρ' b) :
    ownPoint S V B ρ = ownPoint S V B ρ' ∧ (ownMet S V B ρ → ownMet S V B ρ') := by
  sorry

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) An entry of a table depends on the levels of the parent's bag only. -/
theorem table_congr [DecidableEq β] (T : Decomp β) (V : Finset β) {ρ ρ' : β → X} (h : ∀ b ∈ V, ρ b = ρ' b) :
    S.table Bud T V ρ = S.table Bud T V ρ' := by
  sorry

/-- (helper) The points of an array whose keys are on a list are finitely many. -/
theorem pts_finite {κ α : Type} (Q : List κ) (s : κ → Option α) (h : ∀ k v, s k = some v → k ∈ Q) :
    (pts s).Finite := by
  sorry

/-- (helper) How many choices of levels there are. -/
theorem choices_length [DecidableEq β] [DecidableEq X] (x₀ : X) (lev : β → Finset X) {l w : ℕ} (hl : 1 ≤ l)
    (hlev : ∀ b, (lev b).card ≤ l) (D : Finset β) (hD : D.card ≤ w) : (choices x₀ lev D).length ≤ l ^ w := by
  sorry

/-- (helper) Which choices are on the list. -/
theorem mem_choices [DecidableEq β] [DecidableEq X] {x₀ : X} {lev : β → Finset X} {D : Finset β} {ρ : β → X} :
    ρ ∈ choices x₀ lev D ↔ (∀ b ∈ D, ρ b ∈ lev b) ∧ ∀ b, b ∉ D → ρ b = x₀ := by
  sorry

omit [AddCommMonoid M] [PartialOrder M] [DecidableLE M] in
/-- (helper) An array with one entry holds one point. -/
theorem pts_single (p : M × ℝ) : pts (Function.update (fun _ => none) p.1 (some p.2) : M → Option ℝ) = {p} := by
  sorry

variable [DecidableEq β] [IsOrderedAddMonoid M]

/-- **The program is right, and its steps (Proposition 10.26(a)).** Let the budget allow the costs on the list `Q`, `P`
of them: `0` and up, with every block's cost within the budget and every sum within it of two of them. Let each block
have at most `ℓ ≥ 1` levels, and each bag of the tree decomposition at most `w` blocks (the text's `tw + 1`). Then the
entry that the program computes at a node is the staircase `Circumstance.table` defines, at every allowed choice of the
levels of the bag above. The steps are at most `ℓ^w` times the steps to evaluate every bag's own point once
(`ownSteps`: the costs of its blocks, the routes and the thresholds evaluated at it) and `(w' + 2q + 2d) P²` for each
bag, less one merge: `w'` to combine two points, `q` to compare a bound with the entry at its cost, and `d` to compare
two points. -/
theorem decompRun_spec [DecidableEq X] [Finite X] (w' q d : ℕ) (a : Finset β → Finset β → ℕ) {Q : List M} (x₀ : X)
    (lev : β → Finset X) (hlev : ∀ b, (lev b : Set X) = S.opts b) (hBud : IsLowerSet Bud) (hQ0 : ∀ c ∈ Q, 0 ≤ c)
    (hQz : 0 ∈ Q) (hQ1 : ∀ b, ∀ x ∈ S.opts b, S.cost b x ∈ Bud → S.cost b x ∈ Q)
    (hQ2 : ∀ c ∈ Q, ∀ c' ∈ Q, c + c' ∈ Bud → c + c' ∈ Q) {l w : ℕ} (hl : 1 ≤ l) (hcard : ∀ b, (lev b).card ≤ l)
    (T : Decomp β) (hT : T.Valid) (hw : T.Within w) (B : Finset β) :
    (∀ σ, (∀ b ∈ B, σ b ∈ S.opts b) →
      pts ((decompRun S Bud w' q d a Q x₀ lev T B).val σ) = S.table Bud T B σ) ∧
      (∀ σ k v, (decompRun S Bud w' q d a Q x₀ lev T B).val σ k = some v → k ∈ Q) ∧
      (decompRun S Bud w' q d a Q x₀ lev T B).steps + l ^ w * ((w' + q + d) * Q.length ^ 2) ≤
        l ^ w * (ownSteps a T B + T.size * ((w' + 2 * q + 2 * d) * Q.length ^ 2)) := by
  sorry

open Classical in
/-- (definition) What it takes to evaluate the point of the bag `V` below `B`: one addition for each of its blocks, and
the steps `e r` and `e' k` to evaluate, and to add or to check, each route and each threshold evaluated at it. -/
noncomputable def bagSteps [Fintype K] (e : R → ℕ) (e' : K → ℕ) (V B : Finset β) : ℕ :=
  (V \ B).card + ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, e r +
    ∑ k with S.movers (S.treads k) ⊆ V ∧ ¬S.movers (S.treads k) ⊆ B, e' k

/-- (definition) The thresholds of a circumstance in the place of its routes. -/
def asRoutes : Circumstance β τ K K X W M where
  moves := S.moves
  opts := S.opts
  cost := S.cost
  contrib := S.contrib
  base := S.base
  reads := S.treads
  bound := fun _ _ => 0
  treads := S.treads
  ok := S.ok
  contrib_zero := S.contrib_zero
  cost_nonneg := S.cost_nonneg
  bound_reads := fun _ _ _ _ => rfl
  bound_mono := fun _ _ _ _ => le_rfl
  ok_reads := S.ok_reads
  ok_anti := S.ok_anti

omit [DecidableEq M] [DecidableLE M] [IsOrderedAddMonoid M] in
/-- **Each block, route, and threshold is evaluated at one bag (Proposition 10.26(a)).** So the steps to evaluate every
bag's point once are at most one for each block, and those to evaluate each route and each threshold once. -/
theorem ownSteps_le [Fintype K] (e : R → ℕ) (e' : K → ℕ) (T : Decomp β) (hT : T.Valid) :
    ownSteps (bagSteps S e e') T ∅ ≤ Fintype.card β + ∑ r, e r + ∑ k, e' k := by
  sorry

/-- **The program over a tree decomposition gives the advice in `O(n ℓ^(tw+1) P²)` steps, and the evaluation of the
routes (Proposition 10.26(a)).** Take the premises of `Veil.AdviceTree.Circumstance.program_exact`: a tree
decomposition whose bags hold every block and every two blocks that a route or a threshold reads terms of. Let there
be one resource, let the budget allow `P` costs, let each block have at most `ℓ` levels and each bag at most `w`
blocks (the text's `tw + 1`), and let the route `r` take `e r` steps to evaluate at given levels, and the threshold
`k` take `e' k`. Then the program's entry at the root, with the bound of the routes that no block moves added once, is
the set of least pairs of cost and bound over every admissible configuration, and the program takes at most `ℓ^w (n +
∑ e r + ∑ e' k + 9 m P²)` steps, for `n` blocks and `m` bags. -/
theorem decomp_steps [Fintype K] [DecidableEq X] [Finite X] (e : R → ℕ) (e' : K → ℕ) {Q : List M} (x₀ : X)
    (lev : β → Finset X) (hlev : ∀ b, (lev b : Set X) = S.opts b) (hBud : IsLowerSet Bud) (hQ0 : ∀ c ∈ Q, 0 ≤ c)
    (hQz : 0 ∈ Q) (hQ1 : ∀ b, ∀ x ∈ S.opts b, S.cost b x ∈ Bud → S.cost b x ∈ Q)
    (hQ2 : ∀ c ∈ Q, ∀ c' ∈ Q, c + c' ∈ Bud → c + c' ∈ Q) {l w : ℕ} (hl : 1 ≤ l) (hcard : ∀ b, (lev b).card ≤ l)
    (T : Decomp β) (hT : T.Valid) (hw : T.Within w) (hall : T.down = univ) (hU : S.UnmovedMet)
    (hr : ∀ r, ∀ b ∈ S.movers (S.reads r), ∀ c ∈ S.movers (S.reads r), T.Holds {b, c})
    (hk : ∀ k, ∀ b ∈ S.movers (S.treads k), ∀ c ∈ S.movers (S.treads k), T.Holds {b, c}) (σ : β → X) :
    let run := decompRun S Bud 3 1 2 (bagSteps S e e') Q x₀ lev T ∅
    (fun p => (p.1, p.2 + S.unmoved)) '' pts (run.val σ) =
        Decompose.front ((fun σ => (S.totalCost σ, S.totalBound σ)) '' {σ | S.Admissible Bud σ}) ∧
      run.steps ≤ l ^ w * (Fintype.card β + ∑ r, e r + ∑ k, e' k + 9 * T.size * Q.length ^ 2) := by
  sorry

end Decomposition

/-! ### The tree of subsystems -/

section Tree
open AdviceTree
variable {β τ R K X M : Type} {W : τ → Type} [∀ t, AddCommMonoid (W t)] [∀ t, PartialOrder (W t)]
  [AddCommMonoid M] [PartialOrder M] [Fintype R] [DecidableEq β]
  (S : Circumstance β τ R K X W M) (Bud : Set M)

/-- (definition) A summary's key: its cost, and what it gives to the boundary's terms. The rest of it is its bound. -/
def keyOf (s : M × ℝ × ((t : τ) → W t)) : M × ((t : τ) → W t) := (s.1, s.2.2)

/-- (definition) A key with a bound, read as a summary. -/
def asSummary (p : (M × ((t : τ) → W t)) × ℝ) : M × ℝ × ((t : τ) → W t) := (p.1.1, p.2, p.1.2)

/-- (definition) The first part's point and the second's, as the family that `Circumstance.combine` takes. -/
def pairPt {n : ℕ} (s s' : M × ℝ × ((t : τ) → W t)) (i : Fin n) : M × ℝ × ((t : τ) → W t) :=
  if (i : ℕ) = 0 then s else s'

omit [DecidableEq β] in
/-- (helper) A subsystem's feasible configurations have finitely many keys. -/
theorem keys_finite [Finite β] [Finite X] (A : Finset β) :
    ((fun σ => keyOf (S.summary A σ)) '' {σ | S.Feasible Bud A σ}).Finite := by
  sorry

/-- (definition) The keys of a subsystem's feasible configurations, on a list. -/
noncomputable def keyList [Finite β] [Finite X] (A : Finset β) : List (M × ((t : τ) → W t)) :=
  (keys_finite S Bud A).toFinset.toList

open Classical in
/-- (definition) **The program up a binary tree of subsystems (Proposition 10.26(a)).** At a block, one pass over its
levels, and the frontier of the points that are feasible. At a subsystem, its two parts' frontiers, each made once, are
combined by `combine`: the key and the bound of a pair are those of `Circumstance.combine`, where the pair is within
the budget and meets the thresholds newly internal. -/
noncomputable def climbRun [Finite β] [Finite X] (w q d : ℕ) (lev : β → Finset X) :
    Nest β → Timed (M × ((t : τ) → W t) → Option ℝ)
  | .leaf b => combine w q d
      (fun x (_ : Unit) => if S.Feasible Bud {b} (fun _ => x) then some (keyOf (S.summary {b} fun _ => x)) else none)
      (fun x _ _ _ => (S.summary {b} fun _ => x).2.1) (lev b).toList [()] (keyList S Bud {b})
      (fun x => if x ∈ lev b then some 0 else none) (fun _ => some 0)
  | .node n ch => if h : n = 2 then do
      let s ← climbRun w q d lev (ch ⟨0, by omega⟩)
      let s' ← climbRun w q d lev (ch ⟨1, by omega⟩)
      combine w q d
        (fun a b => if pairPt (asSummary (a, 0)) (asSummary (b, 0)) ∈
            S.within Bud (fun i => (ch i).blocks) (univ.biUnion fun i => (ch i).blocks) then
          some (keyOf (S.combine (fun i => (ch i).blocks) (univ.biUnion fun i => (ch i).blocks)
            (pairPt (asSummary (a, 0)) (asSummary (b, 0))))) else none)
        (fun a b v v' => (S.combine (fun i => (ch i).blocks) (univ.biUnion fun i => (ch i).blocks)
          (pairPt (asSummary (a, v)) (asSummary (b, v')))).2.1)
        (keyList S Bud (ch ⟨0, by omega⟩).blocks) (keyList S Bud (ch ⟨1, by omega⟩).blocks)
        (keyList S Bud (univ.biUnion fun i => (ch i).blocks)) s s'
    else pure fun _ => none

omit [DecidableEq β] in
/-- (helper) The key of a feasible configuration is on the list. -/
theorem mem_keyList [Finite β] [Finite X] {A : Finset β} {k : M × ((t : τ) → W t)} :
    k ∈ keyList S Bud A ↔ ∃ σ, S.Feasible Bud A σ ∧ keyOf (S.summary A σ) = k := by
  sorry

omit [DecidableEq β] in
/-- (helper) The parts' bounds do not enter a combination's key, nor whether it is within the budget. -/
theorem key_only {n : ℕ} (parts : Fin n → Finset β) (A : Finset β) (a b : M × ((t : τ) → W t)) (v v' : ℝ) :
    (pairPt (asSummary (a, v)) (asSummary (b, v')) ∈ S.within Bud parts A ↔
      pairPt (asSummary (a, 0)) (asSummary (b, 0)) ∈ S.within Bud parts A) ∧
      keyOf (S.combine parts A (pairPt (asSummary (a, v)) (asSummary (b, v')))) =
        keyOf (S.combine parts A (pairPt (asSummary (a, 0)) (asSummary (b, 0)))) := by
  sorry

omit [∀ t, AddCommMonoid (W t)] [AddCommMonoid M] in
/-- (helper) A frontier's points, read as summaries, are the frontier of the points so read. -/
theorem asSummary_front (Z : Set ((M × ((t : τ) → W t)) × ℝ)) :
    asSummary '' Decompose.front Z = Decompose.front (asSummary '' Z) := by
  sorry

variable [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)]

omit [∀ t, IsOrderedAddMonoid (W t)] in
/-- (helper) A combination of the parts' frontier points within the budget is a feasible configuration's summary. -/
theorem combine_feasible [Finite β] [Finite X] [Nonempty X] (hBud : IsLowerSet Bud) {n : ℕ} {parts : Fin n → Finset β}
    (hdis : Pairwise (Function.onFun Disjoint parts)) {x : Fin n → M × ℝ × ((t : τ) → W t)}
    (h1 : ∀ i, x i ∈ S.frontier Bud (parts i)) (h2 : x ∈ S.within Bud parts (univ.biUnion parts)) :
    ∃ σ, S.Feasible Bud (univ.biUnion parts) σ ∧
      S.summary (univ.biUnion parts) σ = S.combine parts (univ.biUnion parts) x := by
  sorry

/-- **The program up a binary tree is right, and its steps (Proposition 10.26(a)).** In a binary tree over `n` disjoint
blocks, let each subsystem's feasible configurations have at most `F` keys. Then the program returns the frontier that
`Circumstance.climb` defines, which is that of the subsystem at the top. It takes at most `(w + q + d) F²` steps for
each of the `2n − 1` subsystems, and `w + q` for each level of a block: `w` to combine two points, `q` to compare a
bound with the entry at its key, `d` to compare two points. -/
theorem climbRun_spec [Finite β] [Finite X] [Nonempty X] (w q d : ℕ) (lev : β → Finset X)
    (hlev : ∀ b, (lev b : Set X) = S.opts b) (hBud : IsLowerSet Bud) {F : ℕ} (T : Nest β) (hT : T.Valid) (h2 : Binary T)
    (hF : T.All fun T' => (keyList S Bud T'.blocks).length ≤ F) :
    asSummary '' pts (climbRun S Bud w q d lev T).val = S.climb Bud T ∧
      (∀ k v, (climbRun S Bud w q d lev T).val k = some v → k ∈ keyList S Bud T.blocks) ∧
      (climbRun S Bud w q d lev T).steps + (w + q + d) * F ^ 2 ≤
        (w + q) * ∑ b ∈ T.blocks, (lev b).card + 2 * T.blocks.card * ((w + q + d) * F ^ 2) := by
  sorry

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] in
/-- **How many keys (Proposition 10.26(a)).** If the costs of a subsystem's feasible configurations take at most `P`
values, its boundary has at most `b` terms, and what its blocks together contribute to each takes at most `N ≥ 1` values
(the text's `K`), its keys are at most `P N^b`. -/
theorem keyList_length [Finite β] [Finite X] (A : Finset β) {P N b : ℕ} (hN : 1 ≤ N) (E : Finset τ)
    (hE : (E : Set τ) = S.boundary A) (hEb : E.card ≤ b)
    (hP : ((fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ}).ncard ≤ P)
    (hK : ∀ t ∈ E, (Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) t).ncard ≤ N) :
    (keyList S Bud A).length ≤ P * N ^ b := by
  sorry

/-- **The tree of subsystems in steps (Proposition 10.26(a)).** Under the premises of
`Veil.AdviceTree.tree_combinations`, for a binary tree over `n` disjoint blocks: the program returns the frontier of
the subsystem at the top, and takes at most `(w + q + d)(2n − 1) P² N^(2b)` steps, and `w + q` for each level of a
block. So the count of combinations in the text is the count of steps, up to the steps of one combination: keeping
every frontier adds `d P² N^(2b)` at each subsystem. -/
theorem tree_steps [Finite β] [Finite X] [Nonempty X] (w q d : ℕ) (lev : β → Finset X)
    (hlev : ∀ b, (lev b : Set X) = S.opts b) (hBud : IsLowerSet Bud) {P N b : ℕ} (hN : 1 ≤ N) (T : Nest β)
    (hT : T.Valid) (h2 : Binary T)
    (hcost : T.All fun T' =>
      ((fun σ => ∑ i ∈ T'.blocks, S.cost i (σ i)) '' {σ | S.Feasible Bud T'.blocks σ}).ncard ≤ P)
    (hbd : T.All fun T' => ∃ E : Finset τ, (E : Set τ) = S.boundary T'.blocks ∧ E.card ≤ b ∧
      ∀ t ∈ E, (Set.range fun σ : β → X => ∑ i ∈ T'.blocks, S.contrib i (σ i) t).ncard ≤ N) :
    asSummary '' pts (climbRun S Bud w q d lev T).val = S.frontier Bud T.blocks ∧
      (climbRun S Bud w q d lev T).steps ≤ (w + q + d) * ((2 * T.blocks.card - 1) * (P ^ 2 * N ^ (2 * b))) +
        (w + q) * ∑ b ∈ T.blocks, (lev b).card := by
  sorry

end Tree

end Veil.StepCounts
