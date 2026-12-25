/-
veil: what the hardness of the advice costs, part 4: a scheme and an approximate Pareto set in polynomial time where
each term appears once, and neither on every circumstance unless P = NP (Proposition 10.33(d)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCost.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables

/-!
# Veil.AdviceCost: the scheme of Proposition 10.33(d), where it exists and where it cannot

`IsScheme K A` says what Proposition 10.33(d) asks of a scheme `A` on the circumstances of a class `K`: given the
circumstance, a budget `B ≥ 0`, and `n ≥ 1`, so that `K₀ = 1 + 1 / n`, it returns a configuration that costs at most
`K₀ B` and whose bound is at most that of every configuration within `B`. `IsList K A` says the same of an approximate
Pareto set: a list in which every configuration is matched by one with no larger bound and at most `K₀²` times its cost.
The number `n = 1 / (K₀ - 1)` is written in unary, so a map in `PT` runs in time polynomial in the size of the
circumstance and in `1 / (K₀ - 1)`. Costs and values are in binary.

* `scheme_polynomial`: **where each term appears once there is such a scheme.** It is `scheme`: costs rounded down to a
  multiple of `(K₀ - 1) B / m`, `m` the length of the written bound, and the dynamic program of `Veil.AdviceCostTables`.
* `list_polynomial`: there too is such a list: runs at the budget `0` and at the budgets `K₀ ^ j`.
* `no_scheme`, `no_list`: **if vertex cover is NP-hard and either exists on every circumstance, then P = NP**; the
  circumstances of graphs, with unit costs, values `0` and `1`, and two terms to a route, are enough.

The premise `cover_hard` of the last two is a textbook theorem (Karp 1972; Garey, Johnson, and Stockmeyer 1976), taken
as a hypothesis. The first two have no premise on hardness. The two pairs speak of the same definitions, and differ in
the class only: `fun _ T => T.route.Once` in one, `fun _ _ => True` in the other.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.HardProblems Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. What is asked -/

/-- (definition) A circumstance `C` whose bound is the tree `T`: written out, with levels that cost nothing when off and
ratios with a denominator, with chances where the bound needs them, and with room `R` for the digits of its values. -/
structure Meets (C : Circ) (T : Form) (R : ℕ) : Prop where
  /-- the bound is written out -/
  post : C.2 = T.post
  /-- off costs nothing, and no denominator is `0` -/
  proper : Proper C
  /-- chances where a `⊕` or a power needs them -/
  chances : T.Chances C
  /-- room for digits -/
  room : T.need C ≤ R

/-- (definition) What a scheme is given: the circumstance, the room for digits in unary, the budget, and
`n = 1 / (K₀ - 1)` in unary. -/
abbrev Ask : Type := (Circ × ℕ) × (Val × ℕ)

/-- (definition) **A scheme on the circumstances of a class** (Proposition 10.33(d)): a configuration that costs at most
`K₀ B = (1 + 1 / n) B`, and whose bound is at most that of every configuration that costs at most `B`. -/
def IsScheme (K : Circ → Form → Prop) (A : Ask → Config) : Prop :=
  ∀ (C : Circ) (T : Form) (R : ℕ) (q : Val) (n : ℕ), Meets C T R → K C T → 0 < q.2.n → 0 < n →
    (∀ i, choice (A ((C, R), (q, n))) i ≤ top C i) ∧
      (T.price C (choice (A ((C, R), (q, n)))) : ℚ) ≤ (1 + 1 / n) * rat q ∧
        ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ rat q → T.eval C (choice (A ((C, R), (q, n)))) ≤ T.eval C σ

/-- (definition) **An approximate Pareto set on the circumstances of a class** (Proposition 10.33(d)): a list in which
every configuration is matched by one with no larger bound and at most `K₀² = (1 + 1 / n)²` times its cost. -/
def IsList (K : Circ → Form → Prop) (A : (Circ × ℕ) × ℕ → List Config) : Prop :=
  ∀ (C : Circ) (T : Form) (R n : ℕ), Meets C T R → K C T → 0 < n →
    (∀ ρ ∈ A ((C, R), n), ∀ i, choice ρ i ≤ top C i) ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → ∃ ρ ∈ A ((C, R), n), T.eval C (choice ρ) ≤ T.eval C σ ∧
        (T.price C (choice ρ) : ℚ) ≤ (1 + 1 / n) ^ 2 * T.price C σ

/-! ## 2. The scheme -/

/-- (definition) **The scheme**: at a budget `B > 0`, costs rounded down to a multiple of `B / (n m)`, `m` the length of
the written bound, and a budget of `n m` steps; at `0`, a step for each cost above `0`, and no steps. -/
def scheme (x : Ask) : Config :=
  if bigLe x.2.1.1 ⟨0⟩ = true then tables x.1.1 (⟨1⟩, ⟨1⟩) 0 x.1.2
  else tables x.1.1 (bigMul (ofNat (x.2.2 * x.1.1.2.length)) x.2.1.2, x.2.1.1) (x.2.2 * x.1.1.2.length) x.1.2

/-- **The scheme runs in polynomial time**: in the size of the circumstance and of the budget, in `1 / (K₀ - 1)`, and in
the room for digits. -/
theorem pt_scheme : PT scheme := by
  sorry

/-- (helper) The number of terms is at most the length of the written bound. -/
theorem Form.card_terms_le (T : Form) : T.route.terms.card ≤ T.post.length := by
  sorry

/-- **What the scheme returns, where each term appears once.** -/
theorem scheme_right : IsScheme (fun _ T => T.route.Once) scheme := by
  sorry

/-- **Proposition 10.33(d), the scheme.** There is a map, computed in time polynomial in the size of the circumstance and
in `1 / (K₀ - 1)`, that is a scheme on every circumstance in whose bound each term appears once. (No premise on
hardness. With powers in the bound the time is polynomial also in the digits that its values need, `Form.need`; without
them see `scheme_no_power`.) -/
theorem scheme_polynomial : ∃ A, PT A ∧ IsScheme (fun _ T => T.route.Once) A := by
  sorry

/-- **The scheme where no power is used**: polynomial in the size of the circumstance and of the budget and in
`1 / (K₀ - 1)`, and in nothing else. -/
theorem scheme_no_power : ∃ A : Circ × (Val × ℕ) → Config, PT A ∧ ∀ (C : Circ) (T : Form) (q : Val) (n : ℕ), C.2 = T.post →
    Proper C → T.Chances C → T.NoPower → T.route.Once → 0 < q.2.n → 0 < n → (∀ i, choice (A (C, (q, n))) i ≤ top C i) ∧
      (T.price C (choice (A (C, (q, n)))) : ℚ) ≤ (1 + 1 / n) * rat q ∧
        ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ rat q → T.eval C (choice (A (C, (q, n)))) ≤ T.eval C σ := by
  sorry

/-! ## 3. The list -/

/-- (definition) How many budgets of the grid are enough: `K₀ ^ j` for `j ≤ n D`, `2 ^ D` above every cost. -/
def runs (C : Circ) (n : ℕ) : ℕ := n * (C.2.length + esize C)

/-- (definition) The budget `K₀ ^ j = (n + 1) ^ j / n ^ j`, for `j ≤ J`. -/
def gridBudget (n J j : ℕ) : Val :=
  (bigPow ((n + 1) * J + 1) (ofNat (n + 1)) j, bigPow ((n + 1) * J + 1) (ofNat n) j)

/-- (definition) **The approximate Pareto set**: what a scheme returns at the budget `0`, and at the budgets of the grid. -/
def gridList (A : Ask → Config) (x : (Circ × ℕ) × ℕ) : List Config :=
  A (x.1, ((⟨0⟩, ⟨1⟩), x.2)) :: (List.range (runs x.1.1 x.2 + 1)).map fun j => A (x.1, (gridBudget x.2 (runs x.1.1 x.2) j, x.2))

/-- (helper) -/
theorem pt_gridList {A : Ask → Config} (hA : PT A) : PT (gridList A) := by
  sorry

/-- (helper) A configuration costs less than `2 ^ D`. -/
theorem Form.price_lt {C : Circ} {T : Form} (hpost : C.2 = T.post) (σ : Datum → ℕ) :
    T.price C σ < 2 ^ (C.2.length + esize C) := by
  sorry

/-- **A scheme on a class gives an approximate Pareto set on it.** -/
theorem gridList_right {K : Circ → Form → Prop} {A : Ask → Config} (hA : IsScheme K A) : IsList K (gridList A) := by
  sorry

/-- **Proposition 10.33(d), the approximate Pareto set.** There is a map, computed in time polynomial in the size of the
circumstance and in `1 / (K₀ - 1)`, that returns an approximate Pareto set on every circumstance in whose bound each
term appears once. (No premise on hardness.) -/
theorem list_polynomial : ∃ A, PT A ∧ IsList (fun _ T => T.route.Once) A := by
  sorry

/-! ## 4. The circumstance of a graph -/

/-- (definition) The term of a vertex. -/
def vert (v : Datum) : Datum := node v Datum.leaf

/-- (definition) **The bound of a graph**: `x_a x_b` for each edge, added up, after one term at `0`. -/
def graphForm : List (Datum × Datum) → Form
  | [] => .term Datum.leaf
  | e :: E => .node .add (graphForm E) (.node .mul (.term (vert e.1)) (.term (vert e.2)))

/-- (definition) **The circumstance of a graph** (Proposition 10.32(a)): each vertex a term at `1`, with a safeguard of its
own that sets it to `0` at a cost of `1`. -/
def graphCirc (G : Graph) : Circ :=
  ((Datum.leaf, [(⟨0⟩, (⟨0⟩, ⟨1⟩))]) :: G.1.map fun v => (vert v, [(⟨0⟩, (⟨1⟩, ⟨1⟩)), (⟨1⟩, (⟨0⟩, ⟨1⟩))]),
    [(0, Datum.leaf)] ++ G.2.reverse.flatMap fun e =>
      [(0, vert e.1), (0, vert e.2), (1, Datum.leaf), (2, Datum.leaf)])

/-- (helper) -/
theorem pt_graphCirc : PT graphCirc := by
  sorry

/-- (helper) -/
theorem graphForm_post (E : List (Datum × Datum)) : (graphForm E).post = [(0, Datum.leaf)] ++ E.reverse.flatMap fun e =>
    [(0, vert e.1), (0, vert e.2), (1, Datum.leaf), (2, Datum.leaf)] := by
  sorry

/-- (helper) -/
theorem lvls_eq {C : Circ} {i : Datum} {L : List Level} (h1 : ∃ s ∈ C.1, s.1 = i) (h2 : ∀ s ∈ C.1, s.1 = i → s.2 = L) :
    lvls C i = L := by
  sorry

/-- (helper) -/
theorem lvls_vert {G : Graph} {v : Datum} (hv : v ∈ G.1) :
    lvls (graphCirc G) (vert v) = [(⟨0⟩, (⟨1⟩, ⟨1⟩)), (⟨1⟩, (⟨0⟩, ⟨1⟩))] := by
  sorry

/-- (helper) -/
theorem lvls_zero (G : Graph) : lvls (graphCirc G) Datum.leaf = [(⟨0⟩, (⟨0⟩, ⟨1⟩))] := by
  sorry

/-- (helper) -/
theorem graph_proper (G : Graph) : Proper (graphCirc G) := by
  sorry

/-- (helper) -/
theorem graph_noPower (E : List (Datum × Datum)) : (graphForm E).NoPower := by
  sorry

/-- (helper) -/
theorem graph_chances (C : Circ) (E : List (Datum × Datum)) : (graphForm E).Chances C := by
  sorry

/-- (helper) The circumstance of a graph meets every premise. -/
theorem graph_meets (G : Graph) : Meets (graphCirc G) (graphForm G.2) (room (graphCirc G)) := by
  sorry

/-- (helper) -/
theorem value_vert {G : Graph} {v : Datum} (hv : v ∈ G.1) :
    top (graphCirc G) (vert v) = 1 ∧ cost (graphCirc G) (vert v) 0 = 0 ∧ cost (graphCirc G) (vert v) 1 = 1 ∧
      value (graphCirc G) (vert v) 0 = 1 ∧ value (graphCirc G) (vert v) 1 = 0 := by
  sorry

/-- (helper) The bound is the sum over the edges. -/
theorem graph_eval (G : Graph) (E : List (Datum × Datum)) (σ : Datum → ℕ) : (graphForm E).eval (graphCirc G) σ =
    (E.map fun e => value (graphCirc G) (vert e.1) (σ (vert e.1)) * value (graphCirc G) (vert e.2) (σ (vert e.2))).sum := by
  sorry

/-- (helper) Its terms: the one at `0`, and the ends of the edges. -/
theorem graph_terms (E : List (Datum × Datum)) (i : Datum) :
    i ∈ (graphForm E).route.terms ↔ i = Datum.leaf ∨ ∃ e ∈ E, i = vert e.1 ∨ i = vert e.2 := by
  sorry

/-- (helper) A set of vertices, as a configuration. -/
theorem cover_config {G : Graph} (hG : IsGraph G) {S : Finset Datum} (hS : S ⊆ G.1.toFinset)
    (hc : ∀ e ∈ G.2, e.1 ∈ S ∨ e.2 ∈ S) : ∃ σ : Datum → ℕ, (∀ i, σ i ≤ top (graphCirc G) i) ∧
      (graphForm G.2).price (graphCirc G) σ ≤ S.card ∧ (graphForm G.2).eval (graphCirc G) σ = 0 := by
  sorry

/-- (definition) Whether a configuration of the circumstance of a graph is a cover within `k`: the vertices that it sets
and that some edge has are at most `k`, and every edge has one. -/
def isCover (p : Graph × ℕ) (l : Config) : Bool :=
  isGraph p.1 && (decide ((p.1.1.filter fun v => decide (1 ≤ choice l (vert v)) &&
      p.1.2.any fun e => decide (e.1 = v) || decide (e.2 = v)).length ≤ p.2) &&
    p.1.2.all fun e => decide (1 ≤ choice l (vert e.1)) || decide (1 ≤ choice l (vert e.2)))

/-- (helper) -/
@[fun_prop] theorem pt_isCover {γ : Type} [PolyTime.Rep γ] {p : γ → Graph × ℕ} {l : γ → Config} (hp : PT p) (hl : PT l) :
    PT fun x => isCover (p x) (l x) := by
  sorry

/-- (helper) What passes the check is a cover. -/
theorem isCover_sound {p : Graph × ℕ} {l : Config} (h : isCover p l = true) : HasCover p := by
  sorry

/-- (helper) A configuration of bound `0` that costs at most `k` passes it. -/
theorem isCover_complete {p : Graph × ℕ} {l : Config} (hG : IsGraph p.1)
    (htop : ∀ i, choice l i ≤ top (graphCirc p.1) i) (hprice : (graphForm p.1.2).price (graphCirc p.1) (choice l) ≤ p.2)
    (hzero : (graphForm p.1.2).eval (graphCirc p.1) (choice l) ≤ 0) : isCover p l = true := by
  sorry

/-! ## 5. No scheme on every circumstance unless P = NP -/

/-- (helper) A property that a check in `PT` decides is in P. -/
theorem inP_of_pt {α : Type} [PolyTime.Rep α] {Q : α → Prop} {c : α → Bool} (hc : PT c) (h : ∀ a, Q a ↔ c a = true) :
    InP InPolyTime (lang Q) := by
  sorry

/-- **Proposition 10.33(d), last sentence, the scheme.** Let vertex cover be NP-hard, and let a map computed in time
polynomial in the size of the circumstance and in `1 / (K₀ - 1)` be a scheme on a class that holds the circumstances of
graphs, as the class of all circumstances does. Then P = NP. -/
theorem no_scheme (cover_hard : NPHard InPolyTime (lang HasCover)) {K : Circ → Form → Prop}
    (hK : ∀ G, IsGraph G → K (graphCirc G) (graphForm G.2)) {A : Ask → Config} (hA : PT A) (h : IsScheme K A) :
    PEqNP InPolyTime := by
  sorry

/-- **Proposition 10.33(d), last sentence, the approximate Pareto set.** The same for a list in which every configuration
is matched by one with no larger bound and at most `K₀²` times its cost. -/
theorem no_list (cover_hard : NPHard InPolyTime (lang HasCover)) {K : Circ → Form → Prop}
    (hK : ∀ G, IsGraph G → K (graphCirc G) (graphForm G.2)) {A : (Circ × ℕ) × ℕ → List Config} (hA : PT A) (h : IsList K A) :
    PEqNP InPolyTime := by
  sorry

/-- **Unless P = NP no algorithm does this in time polynomial in `1 / (K₀ - 1)` on every circumstance** (Proposition
10.33(d)): neither the scheme nor the approximate Pareto set, if vertex cover is NP-hard. -/
theorem nowhere_near (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) :
    (¬ ∃ A, PT A ∧ IsScheme (fun _ _ => True) A) ∧ ¬ ∃ A, PT A ∧ IsList (fun _ _ => True) A := by
  sorry

end Veil.AdviceCost
