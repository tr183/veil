/-
veil: release 57, the counts of steps: the dynamic programs of Propositions 10.32(e) and 10.26(a), and the scheme and
the search of Proposition 10.33(d). PROOFS, 23 December 2026.
The statements are those of statements/StepCounts_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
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
theorem pure_val (a : α) : (pure a : Timed α).val = a := by rfl

/-- (helper) A value at hand takes no step. -/
@[simp]
theorem pure_steps (a : α) : (pure a : Timed α).steps = 0 := by rfl

/-- (helper) The value of two programs in a row. -/
@[simp]
theorem bind_val (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := by rfl

/-- (helper) The steps of two programs in a row add. -/
@[simp]
theorem bind_steps (x : Timed α) (f : α → Timed β) : (x >>= f).steps = x.steps + (f x.val).steps := by rfl

/-- (helper) What `work` makes. -/
@[simp]
theorem work_val (w : ℕ) (a : α) : (work w a).val = a := by rfl

/-- (helper) What `work` takes. -/
@[simp]
theorem work_steps (w : ℕ) (a : α) : (work w a).steps = w := by rfl

/-- (helper) What `ask` answers. -/
@[simp]
theorem ask_val (q : ℕ) (p : Prop) [Decidable p] : (ask q p).val = decide p := by rfl

/-- (helper) What `ask` takes. -/
@[simp]
theorem ask_steps (q : ℕ) (p : Prop) [Decidable p] : (ask q p).steps = q := by rfl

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
  simp [better]

/-- (helper) `better` returns one of the two, no greater than either. -/
theorem better_spec (q : ℕ) (p p' : α × C) :
    ((better q p p').val = p ∨ (better q p p').val = p') ∧ (better q p p').val.1 ≤ p.1 ∧
      (better q p p').val.1 ≤ p'.1 := by
  by_cases h : p.1 ≤ p'.1
  · simp [better, h]
  · simp [better, h, (not_le.1 h).le]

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
  induction n with
  | zero => exact ⟨⟨0, le_rfl, rfl⟩, fun k hk => by rw [Nat.le_zero.1 hk]; exact le_rfl, by simp [leastUpTo]⟩
  | succ n ih =>
    obtain ⟨⟨k, hk, h1⟩, h2, h3⟩ := ih
    obtain ⟨h4, h5, h6⟩ := better_spec q (leastUpTo q f n).val (f (n + 1)).val
    have hv : (leastUpTo q f (n + 1)).val = (better q (leastUpTo q f n).val (f (n + 1)).val).val := rfl
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · rcases h4 with h | h
      · exact ⟨k, hk.trans (Nat.le_succ n), by rw [hv, h, h1]⟩
      · exact ⟨n + 1, le_rfl, by rw [hv, h]⟩
    · rw [hv]
      rcases Nat.lt_or_ge n k with h | h
      · rw [show k = n + 1 by omega]; exact h6
      · exact h5.trans (h2 k h)
    · simp only [leastUpTo, bind_steps, better_steps, h3]
      rw [sum_range_succ _ (n + 1)]; ring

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
  induction n with
  | zero => exact ⟨fun k hk => by rw [Nat.le_zero.1 hk]; rfl, by simp [fill]⟩
  | succ n ih =>
    refine ⟨fun k hk => ?_, ?_⟩
    · have hv : (fill f (n + 1)).val = Function.update (fill f n).val (n + 1) (f (n + 1)).val := rfl
      rcases Nat.lt_or_ge n k with h | h
      · rw [show k = n + 1 by omega, hv, Function.update_self]
      · rw [hv, Function.update_of_ne (by omega), ih.1 k h]
    · simp only [fill, bind_steps, pure_steps, ih.2]
      rw [sum_range_succ _ (n + 1)]; ring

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
  induction n with
  | zero =>
    refine ⟨fun b hb => ?_, by simp [runLeast]⟩
    rw [Nat.le_zero.1 hb]
    exact ⟨⟨0, le_rfl, rfl⟩, fun b' hb' => by rw [Nat.le_zero.1 hb']; exact le_rfl⟩
  | succ n ih =>
    have hv : (runLeast q t (n + 1)).val =
        Function.update (runLeast q t n).val (n + 1) (better q ((runLeast q t n).val n) (t (n + 1))).val := rfl
    refine ⟨fun b hb => ?_, ?_⟩
    · rcases Nat.lt_or_ge n b with h | h
      · obtain rfl : b = n + 1 := by omega
        obtain ⟨h4, h5, h6⟩ := better_spec q ((runLeast q t n).val n) (t (n + 1))
        obtain ⟨⟨k, hk, h1⟩, h2⟩ := ih.1 n le_rfl
        rw [hv, Function.update_self]
        refine ⟨?_, fun b' hb' => ?_⟩
        · rcases h4 with h | h
          · exact ⟨k, by omega, by rw [h, h1]⟩
          · exact ⟨n + 1, le_rfl, h⟩
        · rcases Nat.lt_or_ge n b' with h | h
          · rw [show b' = n + 1 by omega]; exact h6
          · exact h5.trans (h2 b' h)
      · rw [hv, Function.update_of_ne (by omega)]; exact ih.1 b h
    · simp only [runLeast, bind_steps, better_steps, pure_steps, ih.2]; ring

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
  induction T with
  | leaf i => simp only [Route.eval]; rw [h i (by simp [Route.terms])]
  | node op l r hl hr =>
    simp only [Route.eval]
    rw [hl fun i hi => h i (mem_union_left _ hi), hr fun i hi => h i (mem_union_right _ hi)]

/-- (helper) What the pass over a safeguard's levels leaves in the table, and its steps. -/
theorem leafPass_spec (q : ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (i : ι) (h0 : c i 0 = 0) (n : ℕ) :
    (∀ b, ∃ j ≤ n, (leafPass q c x B i n).val b = (x i j, Function.update (fun _ => 0) i j) ∧ c i j ≤ b) ∧
      (∀ j ≤ n, c i j ≤ B → ((leafPass q c x B i n).val (c i j)).1 ≤ x i j) ∧
        (leafPass q c x B i n).steps ≤ 2 * q * n := by
  induction n with
  | zero =>
    refine ⟨fun b => ⟨0, le_rfl, ?_, by omega⟩, fun j hj _ => ?_, by simp [leafPass]⟩
    · simp only [leafPass, pure_val]
      rw [show Function.update (fun _ : ι => 0) i 0 = fun _ => 0 from Function.update_eq_self i _]
    · rw [Nat.le_zero.1 hj]; exact le_rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases hB : c i (n + 1) ≤ B
    · obtain ⟨h4, h5, h6⟩ := better_spec q ((leafPass q c x B i n).val (c i (n + 1)))
        (x i (n + 1), Function.update (fun _ => 0) i (n + 1))
      have hv : (leafPass q c x B i (n + 1)).val = Function.update (leafPass q c x B i n).val (c i (n + 1))
          (better q ((leafPass q c x B i n).val (c i (n + 1)))
            (x i (n + 1), Function.update (fun _ => 0) i (n + 1))).val := by
        simp [leafPass, hB]
      refine ⟨fun b => ?_, fun j hj hjB => ?_, ?_⟩
      · rw [hv]
        by_cases hb : b = c i (n + 1)
        · rw [hb, Function.update_self]
          rcases h4 with h | h
          · obtain ⟨j, hj, h7, h8⟩ := h1 (c i (n + 1))
            exact ⟨j, by omega, by rw [h, h7], h8⟩
          · exact ⟨n + 1, le_rfl, h, le_rfl⟩
        · rw [Function.update_of_ne hb]
          obtain ⟨j, hj, h7, h8⟩ := h1 b
          exact ⟨j, by omega, h7, h8⟩
      · rw [hv]
        rcases Nat.lt_or_ge n j with h | h
        · obtain rfl : j = n + 1 := by omega
          rw [Function.update_self]; exact h6
        · by_cases hb : c i j = c i (n + 1)
          · rw [hb, Function.update_self]
            refine h5.trans ?_
            rw [← hb]; exact h2 j h hjB
          · rw [Function.update_of_ne hb]; exact h2 j h hjB
      · have : (leafPass q c x B i (n + 1)).steps = (leafPass q c x B i n).steps + 2 * q := by
          simp [leafPass, hB]; ring
        rw [this, mul_add, mul_one]; omega
    · have hv : (leafPass q c x B i (n + 1)).val = (leafPass q c x B i n).val := by simp [leafPass, hB]
      have hs : (leafPass q c x B i (n + 1)).steps = (leafPass q c x B i n).steps + q := by simp [leafPass, hB]
      refine ⟨fun b => ?_, fun j hj hjB => ?_, ?_⟩
      · obtain ⟨j, hj, h7, h8⟩ := h1 b
        exact ⟨j, by omega, by rw [hv, h7], h8⟩
      · have : j ≠ n + 1 := fun h => hB (h ▸ hjB)
        rw [hv]; exact h2 j (by omega) hjB
      · rw [hs, mul_add, mul_one]; omega

/-- **The program is right (Proposition 10.32(e)).** On a route in which each term appears once and each operation is
nondecreasing in each argument, with a safeguard of its own for each term, at levels of whole cost, the first (off) at
cost `0`: the entry for each budget `b ≤ B` is a configuration within `b`, with its value, and no configuration within
`b` has a lower one. -/
theorem Route.table_best (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) (hT : T.Once) (hr : T.Rising m x) :
    ∀ b ≤ B, T.Best m c x b ((T.table e q m c x B).val b) := by
  induction T with
  | leaf i =>
    intro b hb
    obtain ⟨h1, h2, -⟩ := leafPass_spec q c x B i (h0 i) (m i)
    obtain ⟨⟨b', hb', h3⟩, h4⟩ := (runLeast_spec q (leafPass q c x B i (m i)).val B).1 b hb
    have hv : ((Route.leaf i : Route ι α).table e q m c x B).val b =
      (runLeast q (leafPass q c x B i (m i)).val B).val b := rfl
    obtain ⟨j, hj, h5, h6⟩ := h1 b'
    rw [hv]
    refine ⟨fun k => ?_, ?_, ?_, fun σ hσ hc => ?_⟩
    · rw [h3, h5]
      by_cases hk : k = i
      · subst hk; simpa using hj
      · simp [hk]
    · rw [h3, h5]; simp only [Route.cost, Route.terms, sum_singleton, Function.update_self]; omega
    · rw [h3, h5]; simp [Route.eval]
    · simp only [Route.cost, Route.terms, sum_singleton] at hc
      exact (h4 _ hc).trans (h2 _ (hσ i) (hc.trans hb))
  | node op l r hl hrr =>
    obtain ⟨hl1, hr1, hd⟩ := hT
    obtain ⟨hl2, hr2, hop⟩ := hr
    have hL := hl hl1 hl2
    have hR := hrr hr1 hr2
    intro b hb
    set L := (l.table e q m c x B).val with hLd
    set R := (r.table e q m c x B).val with hRd
    set f : ℕ → ℕ → Timed (α × (ι → ℕ)) := fun b k => do
      let v ← work e (op (L k).1 (R (b - k)).1)
      pure (v, fun i => if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) with hf
    have hv : ((Route.node op l r).table e q m c x B).val b = (leastUpTo q (f b) b).val :=
      (fill_spec (fun b => leastUpTo q (f b) b) B).1 b hb
    have hfv : ∀ k, (f b k).val =
      (op (L k).1 (R (b - k)).1, fun i => if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) := fun k => rfl
    obtain ⟨⟨k, hk, h1⟩, h2, -⟩ := leastUpTo_spec q (f b) b
    have hcost : ∀ σ, (Route.node op l r).cost c σ = l.cost c σ + r.cost c σ := fun σ => by
      simp only [Route.cost, Route.terms]; exact sum_union hd
    obtain ⟨l1, l2, l3, l4⟩ := hL k (hk.trans hb)
    obtain ⟨r1, r2, r3, r4⟩ := hR (b - k) ((Nat.sub_le b k).trans hb)
    have hgl : ∀ i ∈ l.terms, (if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) = (L k).2 i :=
      fun i hi => by simp [hi]
    have hgr : ∀ i ∈ r.terms, (if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) = (R (b - k)).2 i :=
      fun i hi => by simp [disjoint_right.1 hd hi]
    rw [hv]
    refine ⟨fun i => ?_, ?_, ?_, fun σ hσ hc => ?_⟩
    · rw [h1, hfv]; dsimp only
      split_ifs
      · exact l1 i
      · exact r1 i
    · rw [h1, hfv, hcost]
      have h3 : l.cost c (fun i => if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) = l.cost c (L k).2 :=
        sum_congr rfl fun i hi => by dsimp only; rw [hgl i hi]
      have h4 : r.cost c (fun i => if i ∈ l.terms then (L k).2 i else (R (b - k)).2 i) = r.cost c (R (b - k)).2 :=
        sum_congr rfl fun i hi => by dsimp only; rw [hgr i hi]
      dsimp only
      rw [h3, h4]; omega
    · rw [h1, hfv]
      simp only [Route.eval]
      rw [l.eval_congr x hgl, r.eval_congr x hgr, l3, r3]
    · rw [hcost] at hc
      have h3 : l.cost c σ ≤ b := by omega
      obtain ⟨a1, a2, a3, a4⟩ := hL _ (h3.trans hb)
      obtain ⟨b1, b2, b3, b4⟩ := hR (b - l.cost c σ) ((Nat.sub_le b _).trans hb)
      refine (h2 _ h3).trans ?_
      rw [hfv]
      exact hop _ ⟨_, a1, a3.symm⟩ _ ⟨σ, hσ, rfl⟩ _ ⟨_, b1, b3.symm⟩ _ ⟨σ, hσ, rfl⟩ (a4 σ hσ le_rfl)
        (b4 σ hσ (by omega))

/-- (helper) Twice the numbers of splits, and of comparisons, of a node over the budgets `0, …, B`. -/
theorem two_sums (e q B : ℕ) : 2 * ∑ b ∈ range (B + 1), ((b + 1) * e + b * q) =
    e * ((B + 1) * (B + 2)) + q * (B * (B + 1)) := by
  induction B with
  | zero => simp; ring
  | succ B ih => rw [sum_range_succ, mul_add, ih]; ring

/-- (helper) The steps of a node: its two parts', and the splits of every budget. -/
theorem Route.node_steps (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (op : α → α → α)
    (l r : Route ι α) : 2 * ((Route.node op l r).table e q m c x B).steps =
      2 * (l.table e q m c x B).steps + 2 * (r.table e q m c x B).steps +
        (e * ((B + 1) * (B + 2)) + q * (B * (B + 1))) := by
  rw [← two_sums]
  simp only [Route.table, bind_steps]
  rw [(fill_spec _ B).2, sum_congr rfl fun b _ => (leastUpTo_spec q _ b).2.2]
  simp only [bind_steps, work_steps, pure_steps, sum_const, card_range, smul_eq_mul, add_zero]
  ring

omit [LinearOrder α] in
/-- (helper) The operations are fewer than the nodes by the number of terms, and the terms one more than the
operations. -/
theorem Route.count_nodes (T : Route ι α) (hT : T.Once) :
    T.nodes = 2 * T.inner + 1 ∧ T.terms.card = T.inner + 1 := by
  induction T with
  | leaf i => simp [Route.nodes, Route.inner, Route.terms]
  | node op l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := hT
    obtain ⟨a1, a2⟩ := hl h1
    obtain ⟨b1, b2⟩ := hr h2
    simp only [Route.nodes, Route.inner, Route.terms]
    rw [card_union_of_disjoint h3]
    omega

/-- **The splits (Proposition 10.32(e)).** Count the evaluations of an operation alone (`e = 1`, a comparison `0`). The
program makes exactly `(B + 1)(B + 2) / 2` at each operation, so at most `n (B + 1)(B + 2) / 2` on a route of `n`
nodes. -/
theorem Route.table_splits (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) : 2 * (T.table 1 0 m c x B).steps = T.inner * ((B + 1) * (B + 2)) ∧
      2 * (T.table 1 0 m c x B).steps ≤ T.nodes * ((B + 1) * (B + 2)) := by
  have h : 2 * (T.table 1 0 m c x B).steps = T.inner * ((B + 1) * (B + 2)) ∧ T.inner ≤ T.nodes := by
    induction T with
    | leaf i =>
      have h1 := (leafPass_spec 0 c x B i (h0 i) (m i)).2.2
      have h2 := (runLeast_spec 0 (leafPass 0 c x B i (m i)).val B).2
      simp only [Route.table, bind_steps, Route.inner, h2, Route.nodes]
      omega
    | node op l r hl hr =>
      rw [Route.node_steps, hl.1, hr.1]
      simp only [Route.inner, Route.nodes]
      exact ⟨by ring, by omega⟩
  exact ⟨h.1, h.1 ▸ Nat.mul_le_mul_right _ h.2⟩

/-- **The steps (Proposition 10.32(e)).** Let one evaluation of an operation take at most `e` steps, and one comparison
`q`. On a route of `n` nodes, within every budget `0, …, B`, the program takes at most `(e + q) n (B + 1)²` steps, and
`2 q` for each level that its safeguards list. -/
theorem Route.table_steps (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0)
    (T : Route ι α) (hT : T.Once) :
    (T.table e q m c x B).steps ≤ (e + q) * T.nodes * (B + 1) ^ 2 + 2 * q * ∑ i ∈ T.terms, m i := by
  induction T with
  | leaf i =>
    have h1 := (leafPass_spec q c x B i (h0 i) (m i)).2.2
    have h2 := (runLeast_spec q (leafPass q c x B i (m i)).val B).2
    simp only [Route.table, bind_steps, h2, Route.nodes, Route.terms, sum_singleton]
    nlinarith [Nat.zero_le (e * (B + 1) ^ 2), Nat.zero_le (q * B ^ 2), Nat.zero_le (q * B)]
  | node op l r hl hr =>
    have h := Route.node_steps e q m c x B op l r
    have h1 := hl hT.1
    have h2 := hr hT.2.1
    have h3 : e * ((B + 1) * (B + 2)) + q * (B * (B + 1)) ≤ 2 * ((e + q) * (B + 1) ^ 2) := by
      nlinarith [Nat.zero_le (e * (B * (B + 1))), Nat.zero_le (q * ((B + 1) * (B + 2)))]
    simp only [Route.nodes, Route.terms]
    rw [sum_union hT.2.2]
    nlinarith

/-- **`O(n B²)` steps (Proposition 10.32(e)).** For a budget `B ≥ 1` and safeguards with at most one level at each whole
cost from `1` to `B`, or `B` levels in any case, the program takes at most `(4 e + 6 q) n B²` steps on a route of `n`
nodes. Listing more levels adds `2 q` for each (`Route.table_steps`). -/
theorem Route.table_order (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) {B : ℕ} (hB : 1 ≤ B)
    (h0 : ∀ i, c i 0 = 0) (T : Route ι α) (hT : T.Once) (hm : ∀ i, m i ≤ B) :
    (T.table e q m c x B).steps ≤ (4 * e + 6 * q) * T.nodes * B ^ 2 := by
  have h1 := T.table_steps e q m c x B h0 hT
  have h2 : ∑ i ∈ T.terms, m i ≤ T.nodes * B ^ 2 := by
    obtain ⟨h3, h4⟩ := T.count_nodes hT
    calc ∑ i ∈ T.terms, m i ≤ ∑ _i ∈ T.terms, B := sum_le_sum fun i _ => hm i
      _ = T.terms.card * B := by rw [sum_const, smul_eq_mul]
      _ ≤ T.nodes * B ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow (by norm_num) B)
  have h3 : (B + 1) ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  calc _ ≤ (e + q) * T.nodes * (4 * B ^ 2) + 2 * q * (T.nodes * B ^ 2) :=
        h1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h2))
    _ = _ := by ring

/-- **The table holds the least values, and a node's is `Veil.AdviceHardness.node_least`'s (Proposition 10.32(e)).** The
value of the entry for `b ≤ B` is the least value of the route over the configurations within `b`; at a node it is the
least, over the splits `b₁ + b₂ = b`, of the operation at the two parts' entries. -/
theorem Route.table_least (e q : ℕ) (m : ι → ℕ) (c : ι → ℕ → ℕ) (x : ι → ℕ → α) (B : ℕ) (h0 : ∀ i, c i 0 = 0) :
    (∀ T : Route ι α, T.Once → T.Rising m x → ∀ b ≤ B,
      IsLeast (T.eval x '' {σ | (∀ i, σ i ≤ m i) ∧ T.cost c σ ≤ b}) ((T.table e q m c x B).val b).1) ∧
    ∀ (op : α → α → α) (l r : Route ι α), ∀ b ≤ B, (((Route.node op l r).table e q m c x B).val b).1 =
      (antidiagonal b).inf' ⟨(0, b), by simp⟩ fun p =>
        op ((l.table e q m c x B).val p.1).1 ((r.table e q m c x B).val p.2).1 := by
  constructor
  · intro T hT hr b hb
    obtain ⟨h1, h2, h3, h4⟩ := T.table_best e q m c x B h0 hT hr b hb
    exact ⟨⟨_, ⟨h1, h2⟩, h3.symm⟩, by rintro _ ⟨σ, ⟨h5, h6⟩, rfl⟩; exact h4 σ h5 h6⟩
  · intro op l r b hb
    have hv : ((Route.node op l r).table e q m c x B).val b = _ := (fill_spec _ B).1 b hb
    rw [hv]
    obtain ⟨⟨k, hk, h1⟩, h2, -⟩ := leastUpTo_spec q (fun k => do
      let v ← work e (op ((l.table e q m c x B).val k).1 ((r.table e q m c x B).val (b - k)).1)
      pure (v, fun i => if i ∈ l.terms then ((l.table e q m c x B).val k).2 i
        else ((r.table e q m c x B).val (b - k)).2 i)) b
    refine le_antisymm (le_inf' _ _ fun p hp => ?_) ?_
    · have h3 := HasAntidiagonal.mem_antidiagonal.1 hp
      refine (h2 p.1 (by omega)).trans (le_of_eq ?_)
      rw [show p.2 = b - p.1 by omega]; rfl
    · have h5 : (k, b - k) ∈ antidiagonal b := by rw [HasAntidiagonal.mem_antidiagonal]; dsimp only; omega
      rw [h1]
      exact inf'_le (fun p : ℕ × ℕ => op ((l.table e q m c x B).val p.1).1 ((r.table e q m c x B).val p.2).1) h5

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
  refine ⟨fun ρ k => by rw [neg_neg, Real.rpow_natCast], fun ρ ρ' y y' h0 h1 h2 h3 h4 => ?_,
    fun y y' z z' h1 h2 => add_le_add h1 h2, fun y y' z z' h1 h2 h3 h4 => by nlinarith⟩
  exact (Real.rpow_le_rpow_of_exponent_ge' h0 (h3.trans h1) (by linarith) (by linarith)).trans
    (Real.rpow_le_rpow h0 h3 (by linarith))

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
  have hr0 : ∀ i, T.rounded K B c i 0 = 0 := fun i => by simp [Route.rounded, h0 i]
  obtain ⟨h1, h2, h3, h4⟩ := T.table_best e q m (T.rounded K B c) x (T.budget K B) hr0 hT hr _ le_rfl
  set σr := (((T.table e q m (T.rounded K B c) x (T.budget K B)).val (T.budget K B)).2) with hσr
  have hv : (T.scheme e q h K m c x B).val = σr := rfl
  rw [hv]
  have hn : 0 < (T.terms.card : ℝ) := by
    have := (T.count_nodes hT).2
    exact_mod_cast (by omega : 0 < T.terms.card)
  have hK1 : 0 < K - 1 := by linarith
  rcases hB.eq_or_lt with rfl | hB
  · refine ⟨h1, ?_, fun σ hσ hcσ => ?_⟩
    · have h5 : T.cost (T.rounded K 0 c) σr ≤ 0 := h2.trans (le_of_eq (by simp [Route.budget]))
      have h6 : ∀ i ∈ T.terms, T.rounded K 0 c i (σr i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 (Nat.le_zero.1 h5)
      rw [mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
      have h7 := h6 i hi
      by_contra h8
      simp [Route.rounded, h8] at h7
    · rw [← h3]
      refine h4 σ hσ ?_
      have h5 : ∀ i ∈ T.terms, c i (σ i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i _).1 (le_antisymm hcσ (Finset.sum_nonneg fun i _ => hc i _))
      refine le_of_eq_of_le (Finset.sum_eq_zero fun i hi => ?_) (Nat.zero_le _)
      simp [Route.rounded, h5 i hi]
  · have hu : 0 < T.unit K B := div_pos (mul_pos hK1 hB) hn
    have hBu : B / T.unit K B = T.terms.card / (K - 1) := by
      unfold Route.unit; field_simp
    have hrd : ∀ i j, T.rounded K B c i j = ⌊c i j / T.unit K B⌋₊ := fun i j => by simp [Route.rounded, hB.ne']
    have hbd : T.budget K B = ⌊B / T.unit K B⌋₊ := by rw [hBu]; simp [Route.budget, hB.ne']
    refine ⟨h1, ?_, fun σ hσ hcσ => ?_⟩
    · have h5 : ((T.cost (T.rounded K B c) σr : ℕ) : ℝ) ≤ B / T.unit K B := by
        refine (Nat.cast_le.2 h2).trans ?_
        rw [hbd]; exact Nat.floor_le (div_nonneg hB.le hu.le)
      have h6 : T.cost c σr ≤ ((T.cost (T.rounded K B c) σr : ℕ) : ℝ) * T.unit K B + T.terms.card * T.unit K B := by
        simp only [Route.cost]
        rw [Nat.cast_sum, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h7 := (div_lt_iff₀ hu).1 (Nat.lt_floor_add_one (c i (σr i) / T.unit K B))
        rw [hrd]; linarith
      have h7 : (T.terms.card : ℝ) * T.unit K B = (K - 1) * B := by unfold Route.unit; field_simp
      have h8 := (le_div_iff₀ hu).1 h5
      linarith
    · rw [← h3]
      refine h4 σ hσ ?_
      rw [hbd]
      refine Nat.le_floor ?_
      refine le_trans ?_ (div_le_div_of_nonneg_right hcσ hu.le)
      simp only [Route.cost]
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hrd]; exact Nat.floor_le (div_nonneg (hc i _) hu.le)

/-- **The scheme is polynomial in `|𝓢|` and `1/(K₀ − 1)` (Proposition 10.33(d)).** The budget is at most `|𝓢|/(K₀ − 1)`
steps of the grid, and a route on `|𝓢|` safeguards has `2|𝓢| − 1` nodes, so a run takes at most
`(e + q)(2|𝓢| − 1)(|𝓢|/(K₀ − 1) + 1)²` steps, and `2 q + h` for each level that the safeguards list. -/
theorem Route.scheme_steps (e q h : ℕ) {K : ℝ} (hK : 1 < K) (m : ι → ℕ) (c : ι → ℕ → ℝ) (h0 : ∀ i, c i 0 = 0)
    (x : ι → ℕ → α) (T : Route ι α) (hT : T.Once) (B : ℝ) :
    (T.budget K B : ℝ) ≤ T.terms.card / (K - 1) ∧ T.nodes = 2 * T.terms.card - 1 ∧
      ((T.scheme e q h K m c x B).steps : ℝ) ≤
        (e + q) * (2 * T.terms.card - 1) * (T.terms.card / (K - 1) + 1) ^ 2 +
          (2 * q + h) * ∑ i ∈ T.terms, (m i : ℝ) := by
  have hr0 : ∀ i, T.rounded K B c i 0 = 0 := fun i => by simp [Route.rounded, h0 i]
  have hK1 : 0 < K - 1 := by linarith
  have h1 : (T.budget K B : ℝ) ≤ T.terms.card / (K - 1) := by
    have h2 : (0 : ℝ) ≤ T.terms.card / (K - 1) := div_nonneg (Nat.cast_nonneg _) hK1.le
    unfold Route.budget
    split_ifs
    · simpa using h2
    · exact Nat.floor_le h2
  obtain ⟨h3, h4⟩ := T.count_nodes hT
  refine ⟨h1, by omega, ?_⟩
  have h5 : (T.scheme e q h K m c x B).steps =
      h * ∑ i ∈ T.terms, m i + (T.table e q m (T.rounded K B c) x (T.budget K B)).steps := by
    simp [Route.scheme]
  have h6 := T.table_steps e q m (T.rounded K B c) x (T.budget K B) hr0 hT
  have h7 : (T.nodes : ℝ) = 2 * T.terms.card - 1 := by
    have : T.nodes + 1 = 2 * T.terms.card := by omega
    have h8 : (T.nodes : ℝ) + 1 = 2 * T.terms.card := by exact_mod_cast this
    linarith
  have h8 : ((T.table e q m (T.rounded K B c) x (T.budget K B)).steps : ℝ) ≤
      (e + q) * T.nodes * ((T.budget K B : ℝ) + 1) ^ 2 + 2 * q * ∑ i ∈ T.terms, (m i : ℝ) := by exact_mod_cast h6
  have h9 : (e + q : ℝ) * T.nodes * ((T.budget K B : ℝ) + 1) ^ 2 ≤
      (e + q) * T.nodes * (T.terms.card / (K - 1) + 1) ^ 2 := by gcongr
  rw [h5, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ← h7]
  linarith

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
  induction J with
  | zero =>
    refine ⟨fun a => by simp [gridRuns], ?_⟩
    have h1 := hV 0
    have h2 := hV c₀
    simp only [gridRuns, bind_steps, pure_steps, Nat.cast_add, Nat.cast_zero]
    linarith
  | succ J ih =>
    refine ⟨fun a => ?_, ?_⟩
    · have hv : (gridRuns f K c₀ (J + 1)).val = (f (c₀ * K ^ (J + 1))).val :: (gridRuns f K c₀ J).val := rfl
      rw [hv, List.mem_cons, ih.1]
      constructor
      · rintro (h | h | ⟨n, hn, h⟩)
        · exact Or.inr ⟨J + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨n, by omega, h⟩
      · rintro (h | ⟨n, hn, h⟩)
        · exact Or.inr (Or.inl h)
        · rcases Nat.lt_or_ge J n with h1 | h1
          · exact Or.inl (by rw [h, show n = J + 1 by omega])
          · exact Or.inr (Or.inr ⟨n, h1, h⟩)
    · have h1 := hV (c₀ * K ^ (J + 1))
      have h2 := ih.2
      simp only [gridRuns, bind_steps, pure_steps, work_steps, work_val, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith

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
  intro J run
  obtain ⟨h1, h2⟩ := gridRuns_spec (T.scheme e q h K m c x) K c₀ _
    (fun B => (T.scheme_steps e q h hK m c h0 x hT B).2.2) J
  let out : ℝ → {σ : ι → ℕ // ∀ i, σ i ≤ m i} := fun B =>
    if hB : 0 ≤ B then ⟨(T.scheme e q h K m c x B).val, (T.scheme_right e q h hK m c hc h0 x hT hr hB).1⟩
    else ⟨fun _ => 0, fun _ => Nat.zero_le _⟩
  have hout : ∀ B, 0 ≤ B → (out B).1 = (T.scheme e q h K m c x B).val := fun B hB => by simp [out, hB]
  have hnn : ∀ σ : ι → ℕ, 0 ≤ T.cost c σ := fun σ => Finset.sum_nonneg fun i _ => hc i _
  have hP := AdviceRest.pareto_list (fun σ : {σ : ι → ℕ // ∀ i, σ i ≤ m i} => T.cost c σ.1)
    (fun σ => T.eval x σ.1) (fun σ => hnn σ.1) hK hc₀ (fun σ hσ => ?_) (fun σ => hhigh σ.1 σ.2) hle out ?_ ?_
  · obtain ⟨h3, h4⟩ := hP
    have h5 : (J : ℝ) + 2 < 3 + Real.log (cmax / c₀) / Real.log K := by linarith
    refine ⟨h5, fun σ hσ => ?_, h2.trans ?_⟩
    · obtain ⟨ρ, hρ, h6, h7⟩ := h3 ⟨σ, hσ⟩
      refine ⟨ρ.1, (h1 _).2 ?_, ρ.2, h6, h7⟩
      rcases hρ with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl (hout 0 le_rfl)
      · exact Or.inr ⟨n, hn, hout _ (by positivity)⟩
    · refine mul_le_mul_of_nonneg_right h5.le ?_
      have h6 := (T.scheme_steps e q h hK m c h0 x hT 0).2.2
      linarith [Nat.cast_nonneg (α := ℝ) (T.scheme e q h K m c x 0).steps]
  · obtain ⟨i, hi, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hσ.ne' : T.cost c σ.1 ≠ 0)
    exact (hlow i _ (σ.2 i) ((hc i _).lt_of_ne' h3)).trans
      (Finset.single_le_sum (f := fun i => c i (σ.1 i)) (fun i _ => hc i _) hi)
  · obtain ⟨-, h3, h4⟩ := T.scheme_right e q h hK m c hc h0 x hT hr (le_refl (0 : ℝ))
    rw [mul_zero] at h3
    exact ⟨by rw [hout 0 le_rfl]; exact le_antisymm h3 (hnn _),
      fun σ hσ => by rw [hout 0 le_rfl]; exact h4 σ.1 σ.2 (le_of_eq hσ)⟩
  · intro B hB
    obtain ⟨-, h3, h4⟩ := T.scheme_right e q h hK m c hc h0 x hT hr hB.le
    rw [hout B hB.le]
    exact ⟨h3, fun σ hσ => h4 σ.1 σ.2 hσ⟩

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
  induction l with
  | nil => simp [search]
  | cons g l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.map_cons, List.sum_cons]
    rcases hv : (f g).val with _ | a
    · have hval : (search q f (g :: l)).val = (search q f l).val := by simp [search, hv]
      have hs : (search q f (g :: l)).steps = (search q f l).steps + (f g).steps := by simp [search, hv]
      refine ⟨?_, fun a' g' h => ?_, by omega⟩
      · rw [hval, h1]; simp [hv]
      · obtain ⟨h4, h5, h6⟩ := h2 a' g' (hval ▸ h)
        refine ⟨List.mem_cons_of_mem _ h4, h5, fun g'' hg a'' ha => ?_⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · rw [hv] at ha; exact absurd ha (by simp)
        · exact h6 g'' hg a'' ha
    · rcases hb : (search q f l).val with _ | p
      · have hval : (search q f (g :: l)).val = some (a, g) := by simp [search, hv, hb]
        have hs : (search q f (g :: l)).steps = (search q f l).steps + (f g).steps := by simp [search, hv, hb]
        refine ⟨by rw [hval]; simp [hv], fun a' g' h => ?_, by omega⟩
        rw [hval] at h
        obtain ⟨rfl, rfl⟩ : a = a' ∧ g = g' := by simpa using h
        refine ⟨List.mem_cons_self, hv, fun g'' hg a'' ha => ?_⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · rw [hv] at ha; exact le_of_eq (Option.some.inj ha)
        · rw [h1.1 hb g'' hg] at ha; exact absurd ha (by simp)
      · have hval : (search q f (g :: l)).val = some (better q (a, g) p).val := by simp [search, hv, hb]
        have hs : (search q f (g :: l)).steps = (search q f l).steps + ((f g).steps + q) := by
          simp [search, hv, hb]
        obtain ⟨h7, h8, h9⟩ := better_spec q (a, g) p
        obtain ⟨h4, h5, h6⟩ := h2 p.1 p.2 hb
        refine ⟨by rw [hval]; simp [hv], fun a' g' h => ?_, by omega⟩
        rw [hval] at h
        have h10 : (better q (a, g) p).val = (a', g') := Option.some.inj h
        rw [h10] at h7 h8 h9
        refine ⟨?_, ?_, fun g'' hg a'' ha => ?_⟩
        · rcases h7 with h | h
          · rw [Prod.mk.injEq] at h; rw [h.2]; exact List.mem_cons_self
          · rw [← h] at h4; exact List.mem_cons_of_mem _ h4
        · rcases h7 with h | h
          · rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact hv
          · rw [← h] at h5; exact h5
        · rcases List.mem_cons.1 hg with rfl | hg
          · rw [hv] at ha; rw [← Option.some.inj ha]; exact h8
          · exact h9.trans (h6 g'' hg a'' ha)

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
  induction l with
  | nil => simp [foldUp]
  | cons d l ih => simp [foldUp, ih.1, ih.2]; ring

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
  have h1 := foldUp_spec (· + ·) 0 (fun t => (pure (cost t (g t)) : Timed ℝ)) terms
  have h2 := foldUp_spec (· + ·) 0 (fun r => foldUp (· * ·) 1 (fun t => (pure (val t (g t)) : Timed ℝ)) r) routes
  have h3 : ∀ r : List τ, _ := fun r => foldUp_spec (· * ·) 1 (fun t => (pure (val t (g t)) : Timed ℝ)) r
  simp only [pure_val, pure_steps, zero_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1 h2 h3
  simp only [h3] at h2
  have h4 : (foldUp (· + ·) 0 (fun t => (pure (cost t (g t)) : Timed ℝ)) terms).val =
      (terms.map fun t => cost t (g t)).sum := h1.1
  by_cases h : (terms.map fun t => cost t (g t)).sum ≤ B
  · constructor
    · simp only [tryChoice, bind_val, ask_val, h4, h, decide_true, ite_true, h2.1, pure_val]; rfl
    · simp only [tryChoice, bind_steps, ask_val, ask_steps, h4, h, decide_true, ite_true, h2.2, h1.2, pure_steps]
      omega
  · constructor
    · simp [tryChoice, h4, h]
    · simp only [tryChoice, bind_steps, ask_val, ask_steps, h4, h, decide_false, h1.2]
      simp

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
  intro run bound
  have hsum : ∀ g : τ → Option L, ((univ : Finset τ).toList.map fun t => cost t (g t)).sum = ∑ t, cost t (g t) :=
    fun g => Finset.sum_map_toList _ _
  have hspec := fun g => tryChoice_spec (univ : Finset τ).toList routes B cost val g
  obtain ⟨h1, h2, h3⟩ := search_spec 1 (tryChoice (univ : Finset τ).toList routes B cost val)
    (univ : Finset (τ → Option L)).toList
  constructor
  · refine h3.trans ((List.sum_le_length_nsmul _ (Fintype.card τ + 2 + (routes.map fun r => r.length + 1).sum)
      fun n hn => ?_).trans (le_of_eq ?_))
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hn
      have h4 := (hspec g).2
      rw [Finset.length_toList, Finset.card_univ] at h4
      omega
    · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_option, smul_eq_mul]
  · intro g hg
    have h4 : (tryChoice (univ : Finset τ).toList routes B cost val g).val = some (bound g) := by
      rw [(hspec g).1, hsum, ite_eq_left hg]
    rcases h5 : run.val with _ | ⟨a, ρ⟩
    · have := h1.1 h5 g (by simp)
      rw [h4] at this; exact absurd this (by simp)
    · obtain ⟨-, h6, h7⟩ := h2 a ρ h5
      rw [(hspec ρ).1, hsum] at h6
      split_ifs at h6 with h8
      have h9 : bound ρ = a := Option.some.inj h6
      exact ⟨ρ, by rw [h9], h8, by rw [h9]; exact h7 g (by simp) _ h4⟩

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
  have hup : pts (Function.update s k (some v)) ⊆ insert (k, v) (pts s) := by
    rintro ⟨k', v'⟩ h
    by_cases hk : k' = k
    · subst hk
      have h' : (Function.update s k' (some v)) k' = some v' := h
      rw [Function.update_self] at h'
      exact Or.inl (by rw [Option.some.inj h'])
    · have h' : (Function.update s k (some v)) k' = some v' := h
      rw [Function.update_of_ne hk] at h'
      exact Or.inr h'
  rcases hs : s k with _ | v'
  · have hval : (put q s k v).val = Function.update s k (some v) := by simp [put, hs]
    refine ⟨by rw [hval]; exact hup, ⟨v, le_rfl, by rw [hval, Function.update_self]⟩, fun p hp => ?_,
      by simp [put, hs]⟩
    have hk : p.1 ≠ k := fun h => by
      have h1 : s p.1 = some p.2 := hp
      rw [h, hs] at h1; exact absurd h1 (by simp)
    exact ⟨p.2, le_rfl, by rw [hval, Function.update_of_ne hk]; exact hp⟩
  · by_cases h : v < v'
    · have hval : (put q s k v).val = Function.update s k (some v) := by simp [put, hs, h]
      refine ⟨by rw [hval]; exact hup, ⟨v, le_rfl, by rw [hval, Function.update_self]⟩, fun p hp => ?_,
        by simp [put, hs]⟩
      by_cases hk : p.1 = k
      · have h1 : s p.1 = some p.2 := hp
        rw [hk, hs] at h1
        exact ⟨v, by rw [← Option.some.inj h1]; exact h.le, by rw [hval, hk, Function.update_self]⟩
      · exact ⟨p.2, le_rfl, by rw [hval, Function.update_of_ne hk]; exact hp⟩
    · have hval : (put q s k v).val = s := by simp [put, hs, h]
      exact ⟨by rw [hval]; exact Set.subset_insert _ _, ⟨v', not_lt.1 h, by rw [hval, hs]⟩,
        fun p hp => ⟨p.2, le_rfl, by rw [hval]; exact hp⟩, by simp [put, hs]⟩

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
  induction l with
  | nil =>
    refine ⟨fun p hp => absurd (show (none : Option α) = some p.2 from hp) (by simp), ?_, by simp [pairPass]⟩
    rintro p ⟨a, b, v₁, v₂, h, -⟩
    exact absurd h (by simp)
  | cons ab l ih =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨h1, h2, h3⟩ := ih
    have hmono : combined f g s₁ s₂ l ⊆ combined f g s₁ s₂ ((a, b) :: l) := by
      rintro p ⟨a', b', v₁, v₂, h, h'⟩
      exact ⟨a', b', v₁, v₂, List.mem_cons_of_mem _ h, h'⟩
    have hlen : (w + q) * ((a, b) :: l).length = (w + q) * l.length + (w + q) := by rw [List.length_cons]; ring
    rw [hlen]
    -- when the pair gives nothing, the pass leaves the table as it was
    have hskip : (∀ p ∈ combined f g s₁ s₂ ((a, b) :: l), p ∈ combined f g s₁ s₂ l) →
        (pairPass w q f g s₁ s₂ ((a, b) :: l)).val = (pairPass w q f g s₁ s₂ l).val →
        pts (pairPass w q f g s₁ s₂ ((a, b) :: l)).val ⊆ combined f g s₁ s₂ ((a, b) :: l) ∧
          ∀ p ∈ combined f g s₁ s₂ ((a, b) :: l), ∃ v ≤ p.2,
            (pairPass w q f g s₁ s₂ ((a, b) :: l)).val p.1 = some v := by
      intro h4 h5
      rw [h5]
      exact ⟨h1.trans hmono, fun p hp => h2 p (h4 p hp)⟩
    rcases ha : s₁ a with _ | v₁
    · obtain ⟨h4, h5⟩ := hskip (by
        rintro p ⟨a', b', u₁, u₂, h, h6, h'⟩
        rcases List.mem_cons.1 h with h | h
        · rw [Prod.mk.injEq] at h; rw [h.1, ha] at h6; exact absurd h6 (by simp)
        · exact ⟨a', b', u₁, u₂, h, h6, h'⟩) (by simp [pairPass, ha])
      exact ⟨h4, h5, by simp only [pairPass, bind_steps, ha, pure_steps]; omega⟩
    · rcases hb : s₂ b with _ | v₂
      · obtain ⟨h4, h5⟩ := hskip (by
          rintro p ⟨a', b', u₁, u₂, h, h6, h7, h'⟩
          rcases List.mem_cons.1 h with h | h
          · rw [Prod.mk.injEq] at h; rw [h.2, hb] at h7; exact absurd h7 (by simp)
          · exact ⟨a', b', u₁, u₂, h, h6, h7, h'⟩) (by simp [pairPass, ha, hb])
        exact ⟨h4, h5, by simp only [pairPass, bind_steps, ha, hb, pure_steps]; omega⟩
      · rcases hf : f a b with _ | k
        · obtain ⟨h4, h5⟩ := hskip (by
            rintro p ⟨a', b', u₁, u₂, h, h6, h7, h8, h'⟩
            rcases List.mem_cons.1 h with h | h
            · rw [Prod.mk.injEq] at h; rw [h.1, h.2, hf] at h8; exact absurd h8 (by simp)
            · exact ⟨a', b', u₁, u₂, h, h6, h7, h8, h'⟩) (by simp [pairPass, ha, hb, hf])
          exact ⟨h4, h5, by simp only [pairPass, bind_steps, ha, hb, hf, pure_steps, work_steps, work_val,
            Option.map_none]; omega⟩
        · have hval : (pairPass w q f g s₁ s₂ ((a, b) :: l)).val =
              (put q (pairPass w q f g s₁ s₂ l).val k (g a b v₁ v₂)).val := by simp [pairPass, ha, hb, hf]
          have hst : (pairPass w q f g s₁ s₂ ((a, b) :: l)).steps = (pairPass w q f g s₁ s₂ l).steps +
              (w + (put q (pairPass w q f g s₁ s₂ l).val k (g a b v₁ v₂)).steps) := by simp [pairPass, ha, hb, hf]
          obtain ⟨h4, h5, h6, h7⟩ := put_spec q (pairPass w q f g s₁ s₂ l).val k (g a b v₁ v₂)
          rw [hval, hst]
          refine ⟨h4.trans (Set.insert_subset ⟨a, b, v₁, v₂, List.mem_cons_self, ha, hb, hf, rfl⟩ (h1.trans hmono)),
            ?_, by omega⟩
          rintro p ⟨a', b', u₁, u₂, h, h8, h9, h10, h11⟩
          rcases List.mem_cons.1 h with h | h
          · rw [Prod.mk.injEq] at h
            rw [h.1, ha] at h8; rw [h.2, hb] at h9; rw [h.1, h.2, hf] at h10
            rw [h.1, h.2, ← Option.some.inj h8, ← Option.some.inj h9] at h11
            rw [← Option.some.inj h10, ← h11]
            exact h5
          · obtain ⟨v, hv, h12⟩ := h2 p ⟨a', b', u₁, u₂, h, h8, h9, h10, h11⟩
            obtain ⟨v', hv', h13⟩ := h6 (p.1, v) h12
            exact ⟨v', hv'.trans hv, h13⟩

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
  induction l with
  | nil => simp [beaten]
  | cons k' l ih =>
    rcases hs : s k' with _ | v'
    · refine ⟨?_, ?_⟩
      · simp only [beaten, bind_val, hs, pure_val, ih.1, List.exists_mem_cons_iff]
        simp
      · simp only [beaten, bind_steps, hs, pure_steps, List.length_cons]
        nlinarith [ih.2]
    · refine ⟨?_, ?_⟩
      · simp only [beaten, bind_val, hs, pure_val, ask_val, Bool.or_eq_true, ih.1, List.exists_mem_cons_iff,
          decide_eq_true_eq]
        refine or_congr ⟨fun h => ⟨v', rfl, h⟩, ?_⟩ Iff.rfl
        rintro ⟨v'', h1, h2⟩
        rw [Option.some.inj h1]; exact h2
      · simp only [beaten, bind_steps, hs, pure_steps, ask_steps, List.length_cons]
        nlinarith [ih.2]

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
  induction l with
  | nil => simp [keepFront]
  | cons k₀ l ih =>
    rcases hs : s k₀ with _ | v₀
    · refine ⟨fun k v => ?_, ?_⟩
      · simp only [keepFront, bind_val, hs, pure_val, ih.1, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2, h3⟩
          · rw [hs] at h2; exact absurd h2 (by simp)
          · exact ⟨h1, h2, h3⟩
      · simp only [keepFront, bind_steps, hs, pure_steps, List.length_cons]
        nlinarith [ih.2]
    · obtain ⟨h1, h2⟩ := beaten_spec d s k₀ v₀ Q
      refine ⟨fun k v => ?_, ?_⟩
      · simp only [keepFront, bind_val, hs, pure_val]
        by_cases hb : (beaten d s k₀ v₀ Q).val = true
        · rw [ite_eq_left hb, ih.1, List.mem_cons]
          constructor
          · rintro ⟨h3, h4⟩; exact ⟨Or.inr h3, h4⟩
          · rintro ⟨rfl | h3, h4, h5⟩
            · rw [hs] at h4
              rw [← Option.some.inj h4] at h5
              exact absurd (h1.1 hb) h5
            · exact ⟨h3, h4, h5⟩
        · rw [ite_eq_right hb]
          by_cases hk : k = k₀
          · subst hk
            rw [Function.update_self, hs]
            constructor
            · intro h3
              rw [← Option.some.inj h3]
              exact ⟨List.mem_cons_self, rfl, fun h => hb (h1.2 h)⟩
            · rintro ⟨-, h4, -⟩; exact h4
          · rw [Function.update_of_ne hk, ih.1, List.mem_cons]
            simp [hk]
      · simp only [keepFront, bind_steps, hs, pure_steps, List.length_cons]
        nlinarith [ih.2]

/-- (helper) The frontier of an array whose keys are all on the list `Q`. -/
theorem keepFront_front (d : ℕ) (s : κ → Option α) (Q : List κ) (hQ : ∀ k v, s k = some v → k ∈ Q) :
    pts (keepFront d s Q Q).val = Decompose.front (pts s) := by
  ext ⟨k, v⟩
  show (keepFront d s Q Q).val k = some v ↔ Minimal (· ∈ pts s) (k, v)
  rw [(keepFront_spec d s Q Q).1]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨h2, ?_⟩
    rintro ⟨k', v'⟩ h4 ⟨h5, h6⟩
    by_cases hk : k' = k
    · subst hk
      have h7 : s k' = some v' := h4
      rw [h2] at h7
      rw [Option.some.inj h7]
    · exact absurd ⟨k', hQ k' v' h4, v', h4, ⟨h5, hk⟩, h6⟩ h3
  · rintro ⟨h1, h2⟩
    refine ⟨hQ k v h1, h1, ?_⟩
    rintro ⟨k', -, v', h3, ⟨h4, h5⟩, h6⟩
    exact h5 (le_antisymm h4 (h2 (show (k', v') ∈ pts s from h3) ⟨h4, h6⟩).1)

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
  obtain ⟨h3, h4, h5⟩ := pairPass_spec w q f g s₁ s₂ (Q₁ ×ˢ Q₂)
  have hk : ∀ k v, (pairPass w q f g s₁ s₂ (Q₁ ×ˢ Q₂)).val k = some v → k ∈ Q := by
    intro k v h
    obtain ⟨a, b, v₁, v₂, -, h6, h7, h8, -⟩ := h3 (show (k, v) ∈ pts _ from h)
    exact hQ a b v₁ v₂ k h6 h7 h8
  have hset : {p | ∃ x ∈ pts s₁, ∃ y ∈ pts s₂, f x.1 y.1 = some p.1 ∧ g x.1 y.1 x.2 y.2 = p.2} =
      combined f g s₁ s₂ (Q₁ ×ˢ Q₂) := by
    ext p
    constructor
    · rintro ⟨x, hx, y, hy, h6, h7⟩
      exact ⟨x.1, y.1, x.2, y.2, List.mem_product.2 ⟨h₁ _ _ hx, h₂ _ _ hy⟩, hx, hy, h6, h7⟩
    · rintro ⟨a, b, v₁, v₂, -, h6, h7, h8⟩
      exact ⟨(a, v₁), h6, (b, v₂), h7, h8⟩
  refine ⟨?_, fun k v h => ?_, ?_⟩
  · show pts (keepFront d _ Q Q).val = _
    rw [keepFront_front d _ Q hk, hset]
    refine (Decompose.front_eq_of_covers ⟨h3, fun p hp => ?_⟩).symm
    obtain ⟨v, hv, h6⟩ := h4 p hp
    exact ⟨(p.1, v), h6, le_rfl, hv⟩
  · exact (((keepFront_spec d _ Q Q).1 k v).1 h).1
  · have h6 := (keepFront_spec d (pairPass w q f g s₁ s₂ (Q₁ ×ˢ Q₂)).val Q Q).2
    rw [List.length_product] at h5
    show (pairPass w q f g s₁ s₂ (Q₁ ×ˢ Q₂)).steps + (keepFront d _ Q Q).steps ≤ _
    calc _ ≤ (w + q) * (Q₁.length * Q₂.length) + d * Q.length * Q.length := add_le_add h5 h6
      _ = _ := by ring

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
  intro n
  induction n with
  | zero => exact fun f => ⟨fun i => i.elim0, by simp [each]⟩
  | succ n ih =>
    intro f
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [each]
      · simp only [each, bind_val, pure_val, Fin.cons_succ]; exact (ih _).1 j
    · simp only [each, bind_steps, pure_steps, (ih _).2, Fin.sum_univ_succ, add_zero]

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
  induction l with
  | nil => exact ⟨Set.subset_union_right, fun p hp => ⟨p.2, le_rfl, hp⟩, fun p _ h => absurd h (by simp),
      by simp [putAll]⟩
  | cons k l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rcases hs : s k with _ | v
    · have hval : (putAll q s t (k :: l)).val = (putAll q s t l).val := by simp [putAll, hs]
      rw [hval]
      refine ⟨h1, h2, fun p hp hl => ?_, ?_⟩
      · rcases List.mem_cons.1 hl with h | h
        · have h5 : s p.1 = some p.2 := hp
          rw [h, hs] at h5; exact absurd h5 (by simp)
        · exact h3 p hp h
      · simp only [putAll, bind_steps, hs, pure_steps, List.length_cons]; nlinarith
    · have hval : (putAll q s t (k :: l)).val = (put q (putAll q s t l).val k v).val := by simp [putAll, hs]
      have hst : (putAll q s t (k :: l)).steps =
          (putAll q s t l).steps + (put q (putAll q s t l).val k v).steps := by simp [putAll, hs]
      obtain ⟨h5, h6, h7, h8⟩ := put_spec q (putAll q s t l).val k v
      have h9 : ∀ p : κ × α, (∃ v ≤ p.2, (putAll q s t l).val p.1 = some v) →
          ∃ v' ≤ p.2, (put q (putAll q s t l).val k v).val p.1 = some v' := by
        rintro p ⟨u, hu, h⟩
        obtain ⟨v', hv', h'⟩ := h7 (p.1, u) h
        exact ⟨v', hv'.trans hu, h'⟩
      rw [hval, hst, List.length_cons, mul_add, mul_one]
      refine ⟨h5.trans (Set.insert_subset (Or.inl hs) h1), fun p hp => h9 p (h2 p hp), fun p hp hl => ?_, by omega⟩
      rcases List.mem_cons.1 hl with h | h
      · have h10 : s p.1 = some p.2 := hp
        rw [h, hs] at h10
        rw [h, ← Option.some.inj h10]; exact h6
      · exact h9 p (h3 p hp h)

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
  induction l with
  | nil =>
    exact ⟨fun γ p hp => absurd (show (none : Option α) = some p.2 from hp) (by simp),
      fun g hg => absurd hg (by simp), by simp [gather]⟩
  | cons g l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun g' hg' => hf g' (List.mem_cons_of_mem _ hg')
    obtain ⟨h4, h5, h6, h7⟩ := putAll_spec q (f g).val ((gather q Q key f l).val (key g)) Q
    have hval : (gather q Q key f (g :: l)).val = Function.update (gather q Q key f l).val (key g)
      (putAll q (f g).val ((gather q Q key f l).val (key g)) Q).val := rfl
    refine ⟨fun γ p hp => ?_, fun g' hg p hp => ?_, ?_⟩
    · rw [hval] at hp
      by_cases hγ : γ = key g
      · subst hγ
        rw [Function.update_self] at hp
        rcases h4 hp with h | h
        · exact ⟨g, List.mem_cons_self, rfl, h⟩
        · obtain ⟨g', h8, h9⟩ := h1 _ p h
          exact ⟨g', List.mem_cons_of_mem _ h8, h9⟩
      · rw [Function.update_of_ne hγ] at hp
        obtain ⟨g', h8, h9⟩ := h1 _ p hp
        exact ⟨g', List.mem_cons_of_mem _ h8, h9⟩
    · rw [hval]
      rcases List.mem_cons.1 hg with rfl | hg
      · rw [Function.update_self]; exact h6 p hp (hf _ List.mem_cons_self _ _ hp)
      · obtain ⟨v, hv, h8⟩ := h2 g' hg p hp
        by_cases hγ : key g' = key g
        · rw [hγ, Function.update_self]
          rw [hγ] at h8
          obtain ⟨v', hv', h9⟩ := h5 (p.1, v) h8
          exact ⟨v', hv'.trans hv, h9⟩
        · rw [Function.update_of_ne hγ]; exact ⟨v, hv, h8⟩
    · simp only [gather, bind_steps, pure_steps, List.map_cons, List.sum_cons]
      omega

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
  induction l with
  | nil => exact ⟨fun γ h => absurd h (by simp), fun γ k v h => absurd h (by simp [finish]), by simp [finish]⟩
  | cons γ₀ l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hval : (finish d Q t (γ₀ :: l)).val = Function.update (finish d Q t l).val γ₀
      (keepFront d (t γ₀) Q Q).val := rfl
    have h4 := (keepFront_spec d (t γ₀) Q Q)
    refine ⟨fun γ hγ => ?_, fun γ k v h => ?_, ?_⟩
    · rw [hval]
      by_cases h : γ = γ₀
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
        exact h1 γ ((List.mem_cons.1 hγ).resolve_left h)
    · rw [hval] at h
      by_cases h5 : γ = γ₀
      · rw [h5, Function.update_self] at h
        exact ((h4.1 k v).1 h).1
      · rw [Function.update_of_ne h5] at h; exact h2 γ k v h
    · simp only [finish, bind_steps, pure_steps, List.length_cons]
      have h5 := h4.2
      nlinarith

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
  classical
  obtain ⟨h1, h2, h3⟩ := combine_spec w q d (fun a b => if a + b ∈ Bud then some (a + b) else none)
    (fun _ _ v v' => v + v') Q Q Q s s' h h' fun a b v₁ v₂ k ha hb hk => by
      split_ifs at hk with hB
      rw [← Option.some.inj hk]; exact hQ a (h a v₁ ha) b (h' b v₂ hb) hB
  refine ⟨h1.trans ?_, h2, h3.trans (le_of_eq (by ring))⟩
  unfold AdviceTree.Circumstance.merge
  congr 1
  ext p
  constructor
  · rintro ⟨x, hx, y, hy, h4, h5⟩
    split_ifs at h4 with hB
    have h6 := Option.some.inj h4
    refine ⟨⟨x, hx, y, hy, Prod.ext h6 h5⟩, ?_⟩
    show p.1 ∈ Bud
    rw [← h6]; exact hB
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hB⟩
    exact ⟨x, hx, y, hy, ite_eq_left hB, rfl⟩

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
  induction l with
  | nil => exact ⟨rfl, h₀, by simp [mergeAll]⟩
  | cons s l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
    obtain ⟨h4, h5, h6⟩ := mergeTwo_spec Bud w q d Q hQ s (mergeAll Bud w q d Q s₀ l).val
      (hl s List.mem_cons_self) h2
    refine ⟨?_, h5, ?_⟩
    · rw [List.map_cons, List.foldr_cons, ← h1]; exact h4
    · simp only [mergeAll, bind_steps, List.length_cons]
      linarith [h3, h6]

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) Merging the children into a point of cost within the budget is merging the point into the merged
children. -/
theorem merge_point [IsOrderedAddMonoid M] (hBud : IsLowerSet Bud) (p : M × ℝ) (hp0 : 0 ≤ p.1) (L : List (Set (M × ℝ)))
    (hfin : ∀ A ∈ L, A.Finite) (h0 : ∀ A ∈ L, ∀ x ∈ A, (0 : M) ≤ x.1) :
    (p.1 ∈ Bud → L.foldr (AdviceTree.Circumstance.merge Bud) {p} =
      ({p} :: L).foldr (AdviceTree.Circumstance.merge Bud) (Decompose.front (0 ∩ {x | x.1 ∈ Bud}))) ∧
      (p.1 ∉ Bud → ({p} :: L).foldr (AdviceTree.Circumstance.merge Bud)
        (Decompose.front (0 ∩ {x | x.1 ∈ Bud})) = ∅) := by
  have hfin' : ∀ A ∈ {p} :: L, A.Finite := fun A hA => by
    rcases List.mem_cons.1 hA with rfl | h
    · exact Set.finite_singleton p
    · exact hfin A h
  have h0' : ∀ A ∈ {p} :: L, ∀ x ∈ A, (0 : M) ≤ x.1 := fun A hA x hx => by
    rcases List.mem_cons.1 hA with rfl | h
    · rw [Set.mem_singleton_iff.1 hx]; exact hp0
    · exact h0 A h x hx
  have h1 := (AdviceTree.Circumstance.merge_one_at_a_time hBud ({p} :: L) hfin' h0').1
  constructor
  · intro hp
    have hsing : ∀ x : M × ℝ, Decompose.front ({x} : Set (M × ℝ)) = {x} := fun x => by
      ext y
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun z hz _ => le_of_eq (Set.mem_singleton_iff.1 hz).symm⟩
    have hz : (0 : Set (M × ℝ)) ∩ {x | x.1 ∈ Bud} = {0} := by
      ext y
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hBud hp0 hp⟩
    have hone : ({p} : Set (M × ℝ)) ∩ {x | x.1 ∈ Bud} = {p} :=
      Set.inter_eq_left.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hp
    have hstart : AdviceTree.Circumstance.merge Bud {p} (Decompose.front (0 ∩ {x | x.1 ∈ Bud})) = {p} := by
      rw [hz, hsing, AdviceTree.Circumstance.merge, Set.singleton_add_singleton, add_zero, hone,
        hsing]
    have h2 := (AdviceTree.Circumstance.merge_one_at_a_time hBud (L ++ [{p}])
      (fun A hA => hfin' A (by simp at hA ⊢; tauto)) (fun A hA => h0' A (by simp at hA ⊢; tauto))).1
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, hstart] at h2
    rw [h2, h1, List.sum_append, List.sum_cons, List.sum_nil, List.sum_cons, add_zero, add_comm]
  · intro hp
    rw [h1, List.sum_cons]
    refine Set.eq_empty_of_forall_notMem fun x hx => hp ?_
    obtain ⟨⟨⟨y, hy, z, hz, rfl⟩, h2⟩, -⟩ := hx
    rw [Set.mem_singleton_iff.1 hy] at h2
    have h3 : (0 : M) ≤ z.1 :=
      (AdviceTree.Circumstance.merge_one_at_a_time hBud L hfin h0).2.2 z hz
    exact hBud (le_add_of_nonneg_right h3) h2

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
  exact S.value_local fun b hb => h b (hrd hb)

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) A bag's point and its thresholds depend on the levels of its own blocks only. -/
theorem own_congr [DecidableEq β] {V B : Finset β} {ρ ρ' : β → X} (h : ∀ b ∈ V, ρ b = ρ' b) :
    ownPoint S V B ρ = ownPoint S V B ρ' ∧ (ownMet S V B ρ → ownMet S V B ρ') := by
  classical
  constructor
  · unfold ownPoint
    refine Prod.ext (sum_congr rfl fun b hb => by rw [h b (mem_sdiff.1 hb).1]) (sum_congr rfl fun r hr => ?_)
    exact S.bound_reads r _ _ (value_agree S h (mem_filter.1 hr).2.1)
  · exact fun hm k hk hk' => S.ok_reads k _ _ (value_agree S h hk) (hm k hk hk')

omit [DecidableEq M] [DecidableLE M] in
/-- (helper) An entry of a table depends on the levels of the parent's bag only. -/
theorem table_congr [DecidableEq β] (T : Decomp β) (V : Finset β) {ρ ρ' : β → X} (h : ∀ b ∈ V, ρ b = ρ' b) :
    S.table Bud T V ρ = S.table Bud T V ρ' := by
  cases T with
  | node V' n ch =>
    have h1 : ∀ η : β → X, (∀ b ∈ V, η b = ρ b) ↔ ∀ b ∈ V, η b = ρ' b := fun η =>
      forall₂_congr fun b hb => by rw [h b hb]
    simp only [Circumstance.table, h1]

/-- (helper) The points of an array whose keys are on a list are finitely many. -/
theorem pts_finite {κ α : Type} (Q : List κ) (s : κ → Option α) (h : ∀ k v, s k = some v → k ∈ Q) :
    (pts s).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := Prod.fst) (Q.toFinset.finite_toSet.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_coe.2 (List.mem_toFinset.2 (h p.1 p.2 hp))
  · intro p hp p' hp' hpp
    have h1 : s p.1 = some p.2 := hp
    have h2 : s p'.1 = some p'.2 := hp'
    rw [show p.1 = p'.1 from hpp, h2] at h1
    exact Prod.ext hpp (Option.some.inj h1).symm

/-- (helper) How many choices of levels there are. -/
theorem choices_length [DecidableEq β] [DecidableEq X] (x₀ : X) (lev : β → Finset X) {l w : ℕ} (hl : 1 ≤ l)
    (hlev : ∀ b, (lev b).card ≤ l) (D : Finset β) (hD : D.card ≤ w) : (choices x₀ lev D).length ≤ l ^ w := by
  rw [choices, length_toList, Fintype.card_piFinset]
  calc ∏ b, (if b ∈ D then lev b else {x₀}).card ≤ ∏ b, if b ∈ D then l else 1 := by
        refine Finset.prod_le_prod fun b _ => ?_
        split_ifs
        · exact hlev b
        · simp
    _ = l ^ D.card := by rw [Finset.prod_ite_mem, univ_inter, prod_const]
    _ ≤ l ^ w := Nat.pow_le_pow_right hl hD

/-- (helper) Which choices are on the list. -/
theorem mem_choices [DecidableEq β] [DecidableEq X] {x₀ : X} {lev : β → Finset X} {D : Finset β} {ρ : β → X} :
    ρ ∈ choices x₀ lev D ↔ (∀ b ∈ D, ρ b ∈ lev b) ∧ ∀ b, b ∉ D → ρ b = x₀ := by
  rw [choices, mem_toList, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun b hb => by simpa [hb] using h b, fun b hb => by simpa [hb] using h b⟩
  · rintro ⟨h1, h2⟩ b
    by_cases hb : b ∈ D
    · simpa [hb] using h1 b hb
    · simpa [hb] using h2 b hb

omit [AddCommMonoid M] [PartialOrder M] [DecidableLE M] in
/-- (helper) An array with one entry holds one point. -/
theorem pts_single (p : M × ℝ) : pts (Function.update (fun _ => none) p.1 (some p.2) : M → Option ℝ) = {p} := by
  ext x
  show (Function.update (fun _ => none) p.1 (some p.2) : M → Option ℝ) x.1 = some x.2 ↔ x = p
  by_cases h : x.1 = p.1
  · rw [h, Function.update_self]
    exact ⟨fun h1 => Prod.ext h (Option.some.inj h1).symm, fun h1 => by rw [h1]⟩
  · rw [Function.update_of_ne h]
    exact ⟨fun h1 => absurd h1 (by simp), fun h1 => absurd (by rw [h1]) h⟩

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
  classical
  have : Nonempty X := ⟨x₀⟩
  induction T generalizing B with
  | node V n ch ih =>
    have hch := fun i => ih i (hT.1 i) (hw.2 i) V
    set tabs := (each n fun i => decompRun S Bud w' q d a Q x₀ lev (ch i) V).val with htabs
    have htab : ∀ i, tabs i = (decompRun S Bud w' q d a Q x₀ lev (ch i) V).val := (each_spec n _).1
    have hP : 1 ≤ Q.length := List.length_pos_of_mem hQz
    -- the array of one choice of the bag's levels
    set f : (β → X) → Timed (M → Option ℝ) := fun ρ => do
      let own ← work (a V B) (if ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud then some (ownPoint S V B ρ) else none)
      match own with
      | none => pure fun _ => none
      | some p => mergeAll Bud w' q d Q (Function.update (fun _ => none) p.1 (some p.2)) (List.ofFn fun i => tabs i ρ)
      with hf
    set G := gather q Q (restrict x₀ (V ∩ B)) f (choices x₀ lev V) with hG
    set F := finish d Q G.val (choices x₀ lev (V ∩ B)) with hF
    have hval : ∀ σ, (decompRun S Bud w' q d a Q x₀ lev (.node V n ch) B).val σ =
      F.val (restrict x₀ (V ∩ B) σ) := fun σ => rfl
    have hsteps : (decompRun S Bud w' q d a Q x₀ lev (.node V n ch) B).steps =
        (∑ i, (decompRun S Bud w' q d a Q x₀ lev (ch i) V).steps) + (G.steps + F.steps) := by
      rw [← (each_spec n fun i => decompRun S Bud w' q d a Q x₀ lev (ch i) V).2]
      rfl
    -- the cost of a set of blocks, within the budget, is on the list
    have hsumQ : ∀ (D : Finset β) (ρ : β → X), (∀ b ∈ D, ρ b ∈ S.opts b) → ∑ b ∈ D, S.cost b (ρ b) ∈ Bud →
        ∑ b ∈ D, S.cost b (ρ b) ∈ Q := by
      intro D ρ
      induction D using Finset.induction_on with
      | empty => intro _ _; rw [sum_empty]; exact hQz
      | insert b D hb ihD =>
        intro h1 h2
        rw [sum_insert hb] at h2 ⊢
        have h3 : (0 : M) ≤ ∑ b ∈ D, S.cost b (ρ b) := sum_nonneg fun b _ => S.cost_nonneg b _
        exact hQ2 _ (hQ1 b _ (h1 b (mem_insert_self b D)) (hBud (le_add_of_nonneg_right h3) h2)) _
          (ihD (fun b' hb' => h1 b' (mem_insert_of_mem hb')) (hBud (le_add_of_nonneg_left (S.cost_nonneg b _)) h2)) h2
    -- the merged staircase of one choice, as `entry_merged` writes it
    set mset : (β → X) → Set (M × ℝ) := fun ρ => ({ownPoint S V B ρ} :: List.ofFn fun i => S.table Bud (ch i) V ρ).foldr
      (Circumstance.merge Bud) (Decompose.front (0 ∩ {p | p.1 ∈ Bud})) with hmset
    have hkeys : ∀ ρ, ∀ s ∈ List.ofFn (fun i => tabs i ρ), ∀ k v, s k = some v → k ∈ Q := by
      intro ρ s hs k v h
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hs
      exact (hch i).2.1 ρ k v (htab i ▸ h)
    have hstart : ∀ p : M × ℝ, p.1 ∈ Q → ∀ k v,
        (Function.update (fun _ => none) p.1 (some p.2) : M → Option ℝ) k = some v → k ∈ Q := by
      intro p hp k v h
      by_cases hk : k = p.1
      · rw [hk]; exact hp
      · rw [Function.update_of_ne hk] at h; exact absurd h (by simp)
    have hown0 : ∀ ρ, 0 ≤ (ownPoint S V B ρ).1 := fun ρ => sum_nonneg fun b _ => S.cost_nonneg b _
    have hf1 : ∀ ρ, ownMet S V B ρ → (ownPoint S V B ρ).1 ∈ Bud → f ρ = ⟨(mergeAll Bud w' q d Q
        (Function.update (fun _ => none) (ownPoint S V B ρ).1 (some (ownPoint S V B ρ).2))
          (List.ofFn fun i => tabs i ρ)).val, a V B + (mergeAll Bud w' q d Q
        (Function.update (fun _ => none) (ownPoint S V B ρ).1 (some (ownPoint S V B ρ).2))
          (List.ofFn fun i => tabs i ρ)).steps⟩ := by
      intro ρ h1 h2
      have h3 : (if ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud then some (ownPoint S V B ρ) else none) =
        some (ownPoint S V B ρ) := ite_eq_left ⟨h1, h2⟩
      simp only [hf, h3]; rfl
    have hf2 : ∀ ρ, ¬(ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud) → f ρ = ⟨fun _ => none, a V B⟩ := by
      intro ρ h1
      have h3 : (if ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud then some (ownPoint S V B ρ) else none) =
        none := ite_eq_right h1
      simp only [hf, h3]; rfl
    have htabfin : ∀ ρ, (∀ b ∈ V, ρ b ∈ S.opts b) → ∀ A ∈ List.ofFn (fun i => S.table Bud (ch i) V ρ),
        A.Finite ∧ ∀ x ∈ A, (0 : M) ≤ x.1 := by
      intro ρ hρ A hA
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
      dsimp only
      rw [← (hch i).1 ρ hρ]
      exact ⟨pts_finite Q _ ((hch i).2.1 ρ), fun x hx => hQ0 _ ((hch i).2.1 ρ _ _ hx)⟩
    have hmap : ∀ ρ, (∀ b ∈ V, ρ b ∈ S.opts b) → (List.ofFn fun i => tabs i ρ).map pts =
        List.ofFn fun i => S.table Bud (ch i) V ρ := by
      intro ρ hρ
      rw [List.map_ofFn]
      congr 1
      funext i
      exact (congrArg (fun t => pts (t ρ)) (htab i)).trans ((hch i).1 ρ hρ)
    have hnone : pts (fun _ : M => (none : Option ℝ)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => absurd (show (none : Option ℝ) = some x.2 from hx) (by simp)
    -- what the array of one choice holds, and what it takes
    have hfA : ∀ ρ, (∀ b ∈ V, ρ b ∈ S.opts b) → (ownMet S V B ρ → pts (f ρ).val = mset ρ) ∧
        (¬ownMet S V B ρ → pts (f ρ).val = ∅) := by
      intro ρ hρ
      have hmp := merge_point Bud hBud (ownPoint S V B ρ) (hown0 ρ) (List.ofFn fun i => S.table Bud (ch i) V ρ)
        (fun A hA => (htabfin ρ hρ A hA).1) (fun A hA => (htabfin ρ hρ A hA).2)
      refine ⟨fun h1 => ?_, fun h1 => by rw [hf2 ρ fun h => h1 h.1]; exact hnone⟩
      by_cases h2 : (ownPoint S V B ρ).1 ∈ Bud
      · rw [hf1 ρ h1 h2]
        have hQo : (ownPoint S V B ρ).1 ∈ Q := hsumQ _ ρ (fun b hb => hρ b (mem_sdiff.1 hb).1) h2
        refine (mergeAll_spec Bud w' q d Q hQ2 _ (hstart _ hQo) _ (hkeys ρ)).1.trans ?_
        rw [pts_single, hmap ρ hρ]
        exact hmp.1 h2
      · rw [hf2 ρ fun h => h2 h.2]
        exact hnone.trans (hmp.2 h2).symm
    have hfB : ∀ ρ, (∀ b ∈ V, ρ b ∈ S.opts b) → (∀ k v, (f ρ).val k = some v → k ∈ Q) := by
      intro ρ hρ k v h
      by_cases h1 : ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud
      · rw [hf1 ρ h1.1 h1.2] at h
        have hQo : (ownPoint S V B ρ).1 ∈ Q := hsumQ _ ρ (fun b hb => hρ b (mem_sdiff.1 hb).1) h1.2
        exact (mergeAll_spec Bud w' q d Q hQ2 _ (hstart _ hQo) _ (hkeys ρ)).2.1 k v h
      · rw [hf2 ρ h1] at h; exact absurd h (by simp)
    have hfC : ∀ ρ, (∀ b ∈ V, ρ b ∈ S.opts b) → (f ρ).steps ≤ a V B + n * ((w' + q + d) * Q.length ^ 2) := by
      intro ρ hρ
      by_cases h1 : ownMet S V B ρ ∧ (ownPoint S V B ρ).1 ∈ Bud
      · rw [hf1 ρ h1.1 h1.2]
        have hQo : (ownPoint S V B ρ).1 ∈ Q := hsumQ _ ρ (fun b hb => hρ b (mem_sdiff.1 hb).1) h1.2
        have h2 := (mergeAll_spec Bud w' q d Q hQ2 _ (hstart _ hQo) _ (hkeys ρ)).2.2
        rw [List.length_ofFn] at h2
        exact Nat.add_le_add_left h2 _
      · rw [hf2 ρ h1]; exact Nat.le_add_right _ _
    have hcV : ∀ ρ ∈ choices x₀ lev V, ∀ b ∈ V, ρ b ∈ S.opts b := fun ρ hρ b hb => by
      rw [← hlev b]; exact (mem_choices.1 hρ).1 b hb
    have hms : ∀ ρ ρ' : β → X, (∀ b ∈ V, ρ b = ρ' b) → mset ρ = mset ρ' := by
      intro ρ ρ' hag
      have h1 : (fun i => S.table Bud (ch i) V ρ) = fun i => S.table Bud (ch i) V ρ' :=
        funext fun i => table_congr S Bud (ch i) V hag
      simp only [hmset, (own_congr S (B := B) hag).1, h1]
    obtain ⟨g1, g2, g3⟩ := gather_spec q Q (restrict x₀ (V ∩ B)) f (choices x₀ lev V) fun ρ hρ => hfB ρ (hcV ρ hρ)
    obtain ⟨u1, u2, u3⟩ := finish_spec d Q G.val (choices x₀ lev (V ∩ B))
    refine ⟨fun σ hσ => ?_, fun σ k v h => u2 _ k v h, ?_⟩
    · have hγ : restrict x₀ (V ∩ B) σ ∈ choices x₀ lev (V ∩ B) := by
        refine mem_choices.2 ⟨fun b hb => ?_, fun b hb => by simp only [restrict, ite_eq_right hb]⟩
        simp only [restrict, ite_eq_left hb]
        have h1 := hσ b (mem_inter.1 hb).2
        rw [← hlev b] at h1; exact h1
      have hsupp : ∀ k v, G.val (restrict x₀ (V ∩ B) σ) k = some v → k ∈ Q := by
        intro k v h
        obtain ⟨ρ, hρ, -, h1⟩ := g1 _ (k, v) h
        exact hfB ρ (hcV ρ hρ) k v h1
      rw [hval, u1 _ hγ, keepFront_front d _ Q hsupp, S.entry_merged hBud hT B σ]
      refine (Decompose.front_eq_of_covers ⟨fun p hp => ?_, fun p hp => ?_⟩).symm
      · obtain ⟨ρ, hρ, hkey, hp'⟩ := g1 _ p hp
        have hρV := hcV ρ hρ
        by_cases hm : ownMet S V B ρ
        · rw [(hfA ρ hρV).1 hm] at hp'
          set ρ' : β → X := fun b => if b ∈ B then σ b else ρ b with hρ'
          have hag : ∀ b ∈ V, ρ b = ρ' b := by
            intro b hb
            by_cases hbB : b ∈ B
            · have h1 := congrFun hkey b
              simp only [restrict, ite_eq_left (mem_inter.2 ⟨hb, hbB⟩)] at h1
              simp only [hρ', ite_eq_left hbB]; exact h1
            · simp only [hρ', ite_eq_right hbB]
          refine Set.mem_iUnion₂.2 ⟨ρ', ⟨fun b hb => ?_, fun b hb => ?_, (own_congr S hag).2 hm⟩, ?_⟩
          · simp only [hρ', ite_eq_left hb]
          · rw [← hag b (mem_sdiff.1 hb).1]; exact hρV b (mem_sdiff.1 hb).1
          · rw [hms ρ ρ' hag] at hp'; exact hp'
        · rw [(hfA ρ hρV).2 hm] at hp'; exact absurd hp' (Set.notMem_empty p)
      · obtain ⟨ρ', ⟨e1, e2, e3⟩, hp'⟩ := Set.mem_iUnion₂.1 hp
        have hag : ∀ b ∈ V, restrict x₀ V ρ' b = ρ' b := fun b hb => by simp only [restrict, ite_eq_left hb]
        have hopt : ∀ b ∈ V, ρ' b ∈ S.opts b := by
          intro b hb
          by_cases hbB : b ∈ B
          · rw [e1 b hbB]; exact hσ b hbB
          · exact e2 b (mem_sdiff.2 ⟨hb, hbB⟩)
        have hρ : restrict x₀ V ρ' ∈ choices x₀ lev V := by
          refine mem_choices.2 ⟨fun b hb => ?_, fun b hb => by simp only [restrict, ite_eq_right hb]⟩
          have h1 := hopt b hb
          rw [hag b hb]; rw [← hlev b] at h1; exact h1
        have hkey : restrict x₀ (V ∩ B) (restrict x₀ V ρ') = restrict x₀ (V ∩ B) σ := by
          funext b
          by_cases hb : b ∈ V ∩ B
          · simp only [restrict, ite_eq_left hb, ite_eq_left (mem_inter.1 hb).1]; exact e1 b (mem_inter.1 hb).2
          · simp only [restrict, ite_eq_right hb]
        have hp2 : p ∈ pts (f (restrict x₀ V ρ')).val := by
          rw [(hfA _ (hcV _ hρ)).1 ((own_congr S fun b hb => (hag b hb).symm).2 e3), hms _ ρ' hag]
          exact hp'
        obtain ⟨v, hv, h1⟩ := g2 _ hρ p hp2
        rw [hkey] at h1
        exact ⟨(p.1, v), h1, le_rfl, hv⟩
    · have hG1 : G.steps ≤ l ^ w * (a V B + n * ((w' + q + d) * Q.length ^ 2) + q * Q.length) := by
        refine g3.trans ((List.sum_le_length_nsmul _ (a V B + n * ((w' + q + d) * Q.length ^ 2) + q * Q.length)
          fun m hm => ?_).trans ?_)
        · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hm
          exact Nat.add_le_add_right (hfC ρ (hcV ρ hρ)) _
        · rw [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (choices_length x₀ lev hl hcard V hw.1)
      have hF1 : F.steps ≤ l ^ w * (d * Q.length ^ 2) :=
        u3.trans (Nat.mul_le_mul_right _ (choices_length x₀ lev hl hcard (V ∩ B)
          ((card_le_card inter_subset_left).trans hw.1)))
      have hS1 : ∑ i, (decompRun S Bud w' q d a Q x₀ lev (ch i) V).steps +
          n * (l ^ w * ((w' + q + d) * Q.length ^ 2)) ≤
          l ^ w * (∑ i, ownSteps a (ch i) V + (∑ i, (ch i).size) * ((w' + 2 * q + 2 * d) * Q.length ^ 2)) := by
        have h1 := sum_le_sum fun i (_ : i ∈ univ) => (hch i).2.2
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, sum_add_distrib,
          ← sum_mul] at h1
        exact h1
      have hq : q * Q.length ≤ q * Q.length ^ 2 := Nat.mul_le_mul_left q (Nat.le_self_pow (by norm_num) _)
      have hq' : l ^ w * (q * Q.length) ≤ l ^ w * (q * Q.length ^ 2) := Nat.mul_le_mul_left _ hq
      rw [hsteps]
      simp only [ownSteps, Decomp.size]
      nlinarith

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
  classical
  have h : ∀ (T : Decomp β), T.Valid → ∀ B : Finset β, (∀ b ∈ B, b ∈ T.down → b ∈ T.bag) →
      ownSteps (bagSteps S e e') T B = (T.down \ B).card + ∑ r with S.EvalIn T B (S.reads r), e r +
        ∑ k with S.EvalIn T B (S.treads k), e' k := by
    intro T
    induction T with
    | node V n ch ih =>
      intro hT B hB
      have h1 : ((Decomp.node V n ch).down \ B).card = (V \ B).card + ∑ i, ((ch i).down \ V).card := by
        have h2 := Circumstance.sum_below (N := ℕ) hB hT.2.2 fun _ => 1
        simpa using h2
      have h3 : ∑ r with S.EvalIn (.node V n ch) B (S.reads r), e r =
          ∑ r with S.movers (S.reads r) ⊆ V ∧ ¬S.movers (S.reads r) ⊆ B, e r +
            ∑ i, ∑ r with S.EvalIn (ch i) V (S.reads r), e r := by
        have h2 := S.sum_evalIn hB hT.2.2 fun r => (e r : ℝ)
        exact_mod_cast h2
      have h4 : ∑ k with S.EvalIn (.node V n ch) B (S.treads k), e' k =
          ∑ k with S.movers (S.treads k) ⊆ V ∧ ¬S.movers (S.treads k) ⊆ B, e' k +
            ∑ i, ∑ k with S.EvalIn (ch i) V (S.treads k), e' k := by
        have h2 := (asRoutes S).sum_evalIn hB hT.2.2 fun k => (e' k : ℝ)
        exact_mod_cast h2
      rw [h1, h3, h4, ownSteps, sum_congr rfl fun i _ => ih i (hT.1 i) V (hT.2.1 i), sum_add_distrib, sum_add_distrib,
        bagSteps]
      ring
  rw [h T hT ∅ fun b hb => absurd hb (notMem_empty b)]
  exact Nat.add_le_add (Nat.add_le_add (card_le_univ _) (sum_le_sum_of_subset (filter_subset _ _)))
    (sum_le_sum_of_subset (filter_subset _ _))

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
  intro run
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨h1, -, h3⟩ := decompRun_spec S Bud 3 1 2 (bagSteps S e e') x₀ lev hlev hBud hQ0 hQz hQ1 hQ2 hl hcard T hT hw ∅
  constructor
  · rw [h1 σ fun b hb => absurd hb (notMem_empty b)]
    exact S.program_exact hU hBud T hT hall hr hk σ
  · refine (Nat.le_of_add_right_le h3).trans (Nat.mul_le_mul_left _ ?_)
    have h4 := ownSteps_le S e e' T hT
    calc _ ≤ Fintype.card β + ∑ r, e r + ∑ k, e' k + T.size * ((3 + 2 * 1 + 2 * 2) * Q.length ^ 2) :=
          Nat.add_le_add_right h4 _
      _ = _ := by ring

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
  exact Set.toFinite _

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
  rw [keyList, mem_toList, Set.Finite.mem_toFinset]; rfl

omit [DecidableEq β] in
/-- (helper) The parts' bounds do not enter a combination's key, nor whether it is within the budget. -/
theorem key_only {n : ℕ} (parts : Fin n → Finset β) (A : Finset β) (a b : M × ((t : τ) → W t)) (v v' : ℝ) :
    (pairPt (asSummary (a, v)) (asSummary (b, v')) ∈ S.within Bud parts A ↔
      pairPt (asSummary (a, 0)) (asSummary (b, 0)) ∈ S.within Bud parts A) ∧
      keyOf (S.combine parts A (pairPt (asSummary (a, v)) (asSummary (b, v')))) =
        keyOf (S.combine parts A (pairPt (asSummary (a, 0)) (asSummary (b, 0)))) := by
  have h1 : ∀ i : Fin n, ((pairPt (asSummary (a, v)) (asSummary (b, v'))) i).1 =
      ((pairPt (asSummary (a, 0)) (asSummary (b, 0))) i).1 := fun i => by
    unfold pairPt; split_ifs <;> rfl
  have h2 : ∀ i : Fin n, ((pairPt (asSummary (a, v)) (asSummary (b, v'))) i).2.2 =
      ((pairPt (asSummary (a, 0)) (asSummary (b, 0))) i).2.2 := fun i => by
    unfold pairPt; split_ifs <;> rfl
  have h3 : S.joined (pairPt (n := n) (asSummary (a, v)) (asSummary (b, v'))) =
      S.joined (pairPt (n := n) (asSummary (a, 0)) (asSummary (b, 0))) := by
    funext t; simp only [Circumstance.joined, h2]
  constructor
  · simp only [Circumstance.within, Set.mem_ofPred_eq, h1, h3]
  · simp only [keyOf, Circumstance.combine, h1, h2]

omit [∀ t, AddCommMonoid (W t)] [AddCommMonoid M] in
/-- (helper) A frontier's points, read as summaries, are the frontier of the points so read. -/
theorem asSummary_front (Z : Set ((M × ((t : τ) → W t)) × ℝ)) :
    asSummary '' Decompose.front Z = Decompose.front (asSummary '' Z) := by
  have h : ∀ x ∈ Z, ∀ y ∈ Z, asSummary x ≤ asSummary y ↔ x ≤ y := fun x _ y _ => by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
  exact (Circumstance.front_image h).symm

variable [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)]

omit [∀ t, IsOrderedAddMonoid (W t)] in
/-- (helper) A combination of the parts' frontier points within the budget is a feasible configuration's summary. -/
theorem combine_feasible [Finite β] [Finite X] [Nonempty X] (hBud : IsLowerSet Bud) {n : ℕ} {parts : Fin n → Finset β}
    (hdis : Pairwise (Function.onFun Disjoint parts)) {x : Fin n → M × ℝ × ((t : τ) → W t)}
    (h1 : ∀ i, x i ∈ S.frontier Bud (parts i)) (h2 : x ∈ S.within Bud parts (univ.biUnion parts)) :
    ∃ σ, S.Feasible Bud (univ.biUnion parts) σ ∧
      S.summary (univ.biUnion parts) σ = S.combine parts (univ.biUnion parts) x := by
  classical
  choose ρ hρ hρx using fun i => (h1 i).1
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
  classical
  induction T with
  | leaf b =>
    have hspec := combine_spec w q d
      (fun x (_ : Unit) => if S.Feasible Bud {b} (fun _ => x) then some (keyOf (S.summary {b} fun _ => x)) else none)
      (fun x _ _ _ => (S.summary {b} fun _ => x).2.1) (lev b).toList [()] (keyList S Bud {b})
      (fun x => if x ∈ lev b then some (0 : ℝ) else none) (fun _ => some (0 : ℝ))
      (fun x v h => by
        by_cases hx : x ∈ lev b
        · exact mem_toList.2 hx
        · rw [ite_eq_right hx] at h; exact absurd h (by simp))
      (fun _ _ _ => by simp)
      (fun x _ v₁ v₂ k _ _ hk => by
        split_ifs at hk with hx
        exact (mem_keyList S Bud).2 ⟨_, hx, Option.some.inj hk⟩)
    obtain ⟨h3, h4, h5⟩ := hspec
    refine ⟨?_, h4, ?_⟩
    · have h6 : (climbRun S Bud w q d lev (.leaf b)).val = _ := rfl
      refine (congrArg (asSummary '' ·) h3).trans ?_
      rw [asSummary_front, Circumstance.climb, Circumstance.frontier]
      congr 1
      ext s
      constructor
      · rintro ⟨p, ⟨x, hx, y, -, h7, h8⟩, rfl⟩
        split_ifs at h7 with hx'
        refine ⟨_, hx', ?_⟩
        rw [asSummary, ← Option.some.inj h7, ← h8]; rfl
      · rintro ⟨σ, hσ, rfl⟩
        have hc := S.summary_congr (σ := σ) (σ' := fun _ => σ b) (A := {b})
          (fun b' hb' => by rw [mem_singleton.1 hb']) Bud
        have hmem : σ b ∈ lev b := by
          have := hσ.1 b (mem_singleton_self b)
          rw [← hlev b] at this; exact this
        refine ⟨(keyOf (S.summary {b} σ), (S.summary {b} σ).2.1), ⟨(σ b, 0), ?_, ((), 0), rfl, ?_, ?_⟩, rfl⟩
        · show (if σ b ∈ lev b then some (0 : ℝ) else none) = some 0
          rw [ite_eq_left hmem]
        · dsimp only
          rw [ite_eq_left (hc.2.1 hσ), hc.1]
        · dsimp only; rw [hc.1]
    · have h6 : (climbRun S Bud w q d lev (.leaf b)).steps ≤
          (w + q) * ((lev b).card * 1) + d * (keyList S Bud {b}).length ^ 2 := by
        refine h5.trans (le_of_eq ?_); rw [length_toList]; rfl
      have h7 : (keyList S Bud {b}).length ^ 2 ≤ F ^ 2 := Nat.pow_le_pow_left hF 2
      have h8 := Nat.mul_le_mul_left d h7
      simp only [Nest.blocks, sum_singleton, card_singleton]
      nlinarith [Nat.zero_le (w * F ^ 2), Nat.zero_le (q * F ^ 2)]
  | node n ch ih =>
    obtain ⟨rfl, hb⟩ := h2
    obtain ⟨a1, a2, a3⟩ := ih 0 (hT.1 0) (hb 0) (hF.2 0)
    obtain ⟨b1, b2, b3⟩ := ih 1 (hT.1 1) (hb 1) (hF.2 1)
    set parts : Fin 2 → Finset β := fun i => (ch i).blocks with hparts
    set A : Finset β := univ.biUnion parts with hA
    set s := (climbRun S Bud w q d lev (ch 0)).val with hs
    set s' := (climbRun S Bud w q d lev (ch 1)).val with hs'
    have hx : ∀ p ∈ pts s, ∀ p' ∈ pts s', ∀ i : Fin 2,
        pairPt (asSummary p) (asSummary p') i ∈ S.climb Bud (ch i) := by
      intro p hp p' hp' i
      fin_cases i
      · exact a1 ▸ ⟨p, hp, rfl⟩
      · exact b1 ▸ ⟨p', hp', rfl⟩
    obtain ⟨h3, h4, h5⟩ := combine_spec w q d
      (fun a b => if pairPt (asSummary (a, 0)) (asSummary (b, 0)) ∈ S.within Bud parts A then
        some (keyOf (S.combine parts A (pairPt (asSummary (a, 0)) (asSummary (b, 0))))) else none)
      (fun a b v v' => (S.combine parts A (pairPt (asSummary (a, v)) (asSummary (b, v')))).2.1)
      (keyList S Bud (ch 0).blocks) (keyList S Bud (ch 1).blocks) (keyList S Bud A) s s' a2 b2
      (fun a b v₁ v₂ k ha hb' hk => by
        split_ifs at hk with hw
        have h6 := hx (a, v₁) ha (b, v₂) hb'
        obtain ⟨h7, h8⟩ := key_only S Bud parts A a b v₁ v₂
        obtain ⟨σ, h9, h10⟩ := combine_feasible S Bud hBud hT.2
          (fun i => (S.climb_eq hBud (ch i) (hT.1 i)) ▸ h6 i) (h7.2 hw)
        refine (mem_keyList S Bud).2 ⟨σ, h9, ?_⟩
        rw [h10, ← Option.some.inj hk]; exact h8)
    have hrun : climbRun S Bud w q d lev (.node 2 ch) = (do
      let s ← climbRun S Bud w q d lev (ch 0)
      let s' ← climbRun S Bud w q d lev (ch 1)
      combine w q d (fun a b => if pairPt (asSummary (a, 0)) (asSummary (b, 0)) ∈ S.within Bud parts A then
          some (keyOf (S.combine parts A (pairPt (asSummary (a, 0)) (asSummary (b, 0))))) else none)
        (fun a b v v' => (S.combine parts A (pairPt (asSummary (a, v)) (asSummary (b, v')))).2.1)
        (keyList S Bud (ch 0).blocks) (keyList S Bud (ch 1).blocks) (keyList S Bud A) s s') := rfl
    refine ⟨?_, fun k v h => h4 k v (by rw [hrun] at h; exact h), ?_⟩
    · rw [hrun]
      refine (congrArg (asSummary '' ·) h3).trans ?_
      rw [asSummary_front, Circumstance.climb]
      congr 1
      ext z
      constructor
      · rintro ⟨p, ⟨x, hx1, y, hy1, h7, h8⟩, rfl⟩
        split_ifs at h7 with hw
        obtain ⟨h9, h10⟩ := key_only S Bud parts A x.1 y.1 x.2 y.2
        refine ⟨pairPt (asSummary x) (asSummary y), ⟨hx x hx1 y hy1, h9.2 hw⟩, ?_⟩
        rw [← h10] at h7
        have h11 : asSummary p = (p.1.1, p.2, p.1.2) := rfl
        rw [h11, ← Option.some.inj h7, ← h8]; rfl
      · rintro ⟨x, ⟨hx1, hw⟩, rfl⟩
        obtain ⟨p, hp, hp'⟩ := a1.symm ▸ hx1 0
        obtain ⟨p', hq, hq'⟩ := b1.symm ▸ hx1 1
        have hxe : x = pairPt (asSummary p) (asSummary p') := by
          funext i
          fin_cases i
          · exact hp'.symm
          · exact hq'.symm
        obtain ⟨h9, h10⟩ := key_only S Bud parts A p.1 p'.1 p.2 p'.2
        rw [hxe] at hw ⊢
        refine ⟨(keyOf (S.combine parts A (pairPt (asSummary p) (asSummary p'))),
          (S.combine parts A (pairPt (asSummary p) (asSummary p'))).2.1), ⟨p, hp, p', hq, ?_, rfl⟩, rfl⟩
        dsimp only
        rw [ite_eq_left (h9.1 hw)]
        exact congrArg some h10.symm
    · have hdis : Disjoint (ch 0).blocks (ch 1).blocks := hT.2 (by decide : (0 : Fin 2) ≠ 1)
      have hbl : (Nest.node 2 ch).blocks = (ch 0).blocks ∪ (ch 1).blocks := by
        ext b; simp [Nest.blocks, Fin.exists_fin_two]
      have h6 : (climbRun S Bud w q d lev (.node 2 ch)).steps ≤ (climbRun S Bud w q d lev (ch 0)).steps +
          ((climbRun S Bud w q d lev (ch 1)).steps + ((w + q) * (F * F) + d * F ^ 2)) := by
        rw [hrun]
        refine Nat.add_le_add_left (Nat.add_le_add_left (h5.trans ?_) _) _
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hF.2 0).top (hF.2 1).top))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF.1 2))
      rw [hbl, sum_union hdis, card_union_of_disjoint hdis]
      nlinarith

omit [DecidableEq β] [IsOrderedAddMonoid M] [∀ t, IsOrderedAddMonoid (W t)] in
/-- **How many keys (Proposition 10.26(a)).** If the costs of a subsystem's feasible configurations take at most `P`
values, its boundary has at most `b` terms, and what its blocks together contribute to each takes at most `N ≥ 1` values
(the text's `K`), its keys are at most `P N^b`. -/
theorem keyList_length [Finite β] [Finite X] (A : Finset β) {P N b : ℕ} (hN : 1 ≤ N) (E : Finset τ)
    (hE : (E : Set τ) = S.boundary A) (hEb : E.card ≤ b)
    (hP : ((fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ}).ncard ≤ P)
    (hK : ∀ t ∈ E, (Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) t).ncard ≤ N) :
    (keyList S Bud A).length ≤ P * N ^ b := by
  classical
  set KS := (fun σ => keyOf (S.summary A σ)) '' {σ | S.Feasible Bud A σ} with hKS
  have hlen : (keyList S Bud A).length = Nat.card KS := by
    rw [keyList, length_toList, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (keys_finite S Bud A)]
  rw [hlen]
  have hmemE : ∀ t : E, (t : τ) ∈ S.boundary A := fun t => by rw [← hE]; exact t.2
  have hcost : ∀ s : KS, s.1.1 ∈ (fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ} := fun s => by
    obtain ⟨σ, hσ, h⟩ := s.2
    exact ⟨σ, hσ, by rw [← h]; rfl⟩
  have hcon : ∀ (s : KS) (t : E), s.1.2 t ∈ Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ) :=
    fun s t => by
      obtain ⟨σ, _, h⟩ := s.2
      refine ⟨σ, ?_⟩
      rw [← h]
      exact (ite_eq_left (hmemE t)).symm
  have hoff : ∀ (s : KS) (t : τ), t ∉ E → s.1.2 t = 0 := fun s t ht => by
    obtain ⟨σ, _, h⟩ := s.2
    rw [← h]
    exact ite_eq_right fun hb => ht (by rw [← hE] at hb; exact hb)
  have h1 := Nat.card_le_card_of_injective
    (β := ((fun σ => ∑ i ∈ A, S.cost i (σ i)) '' {σ | S.Feasible Bud A σ}) ×
      ((t : E) → Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ)))
    (fun s : KS => (⟨s.1.1, hcost s⟩, fun t => ⟨s.1.2 t, hcon s t⟩)) (by
      intro s s' he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
      refine Subtype.ext (Prod.ext he.1 (funext fun t => ?_))
      by_cases ht : t ∈ E
      · exact congrArg Subtype.val (congrFun he.2 ⟨t, ht⟩)
      · exact (hoff s t ht).trans (hoff s' t ht).symm)
  rw [Nat.card_prod, Nat.card_pi] at h1
  refine h1.trans (Nat.mul_le_mul hP ?_)
  calc ∏ t : E, Nat.card (Set.range fun σ : β → X => ∑ i ∈ A, S.contrib i (σ i) (t : τ)) ≤ ∏ _t : E, N :=
        prod_le_prod fun t _ => hK t t.2
    _ = N ^ E.card := by rw [prod_const, card_univ, Fintype.card_coe]
    _ ≤ N ^ b := Nat.pow_le_pow_right hN hEb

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
  have hF : T.All fun T' => (keyList S Bud T'.blocks).length ≤ P * N ^ b := by
    clear h2 hT
    induction T with
    | leaf c =>
      obtain ⟨E, h1, h3, h4⟩ := hbd
      exact keyList_length S Bud _ hN E h1 h3 hcost h4
    | node n ch ih =>
      obtain ⟨E, h1, h3, h4⟩ := hbd.1
      exact ⟨keyList_length S Bud _ hN E h1 h3 hcost.1 h4, fun i => ih i (hcost.2 i) (hbd.2 i)⟩
  obtain ⟨h1, -, h3⟩ := climbRun_spec S Bud w q d lev hlev hBud T hT h2 hF
  refine ⟨h1.trans (S.climb_eq hBud T hT), ?_⟩
  have e : (P * N ^ b) ^ 2 = P ^ 2 * N ^ (2 * b) := by rw [mul_pow, ← pow_mul, mul_comm b 2]
  rw [e] at h3
  have h4 : (w + q + d) * ((2 * T.blocks.card - 1) * (P ^ 2 * N ^ (2 * b))) =
      2 * T.blocks.card * ((w + q + d) * (P ^ 2 * N ^ (2 * b))) - (w + q + d) * (P ^ 2 * N ^ (2 * b)) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_sub]; congr 1; ring
  rw [h4]; omega

end Tree

end Veil.StepCounts
