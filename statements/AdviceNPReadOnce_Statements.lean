/-
veil: how hard the advice is, part 4: read-once routes in polynomial time, bit by bit (Proposition 10.32(e)). STATEMENTS,
24 December 2026.
Every proof here is `sorry`; `Veil/AdviceNPReadOnce.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.AdviceNPTools
import Veil.StepCounts

/-!
# Veil.AdviceNPReadOnce: the least value of a read-once route, within every budget, in polynomial time

`Veil.StepCounts` counts the steps of the program of Proposition 10.32(e) in operations on values, `O(n B²)` of them. Here the same
question is answered by a program of `Veil.PolyTime`, whose steps count the digits too: values are fractions of whole numbers in
binary (`Val`), read exactly; the costs of levels and the budget are whole numbers in unary.

An instance (`RO`) is a tree. A leaf is a term with its value when its safeguard is off, at cost `0`, and a list of levels, each a
cost and a value; a node is `x y`, `x + y`, the least, the greatest, or `x ⊕ y = x + y - x y`. The program keeps, at each node, for
each budget up to `B`, an option of least value within it: at most `B + 1` options, whose values have at most as many digits as the
part of the tree below them has nodes, up to a constant factor (`tab_small`).

* `readOnce_inPolyTime`: one map, computed in polynomial time, gives for each route in which each term appears once, and each budget
  `B`, the list of the least values of the route within `0, …, B`; `IsLeast` over the configurations of `Veil.StepCounts.Route`.
  `Proper` asks that `⊕` be taken of chances only, as the proposition does. No premise on hardness.
* `readOnce_table`: these are the values that `Veil.StepCounts.Route.table` finds.
* **Powers are left out, and must be.** `power_not_written`: no polynomial-time map writes the fraction that `n` squares, one of the
  other, make of `1/2`: it has `2 ^ n` digits. So with powers `ρ ^ k` as nodes, part (e)'s `O(n B²)` counts operations on numbers,
  and is no bound on the time to write the numbers down.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.AdviceNPTools Finset

namespace Veil.AdviceNPReadOnce

/-! ## 1. Fractions in binary -/

/-- (definition) A value: a fraction of two whole numbers in binary. -/
abbrev Val : Type := Bin × Bin

/-- (definition) The number below the line, `1` where `0` is written. -/
def den (v : Val) : ℕ := v.2.val + (1 - v.2.val)

/-- (definition) The value as a fraction. -/
def toRat (v : Val) : ℚ := (v.1.val : ℚ) / den v

/-- (definition) The operations of a node. -/
inductive Op where
  /-- `x y` -/
  | times
  /-- `x + y` -/
  | plus
  /-- the least -/
  | least
  /-- the greatest -/
  | greatest
  /-- `x ⊕ y = x + y - x y` -/
  | either
  deriving DecidableEq

/-- (definition) What an operation does to two values. -/
def Op.fn : Op → ℚ → ℚ → ℚ
  | .times, x, y => x * y
  | .plus, x, y => x + y
  | .least, x, y => min x y
  | .greatest, x, y => max x y
  | .either, x, y => x + y - x * y

/-- (definition) The numbers above the line, over the common number below it. -/
def cross₁ (a b : Val) : ℕ := a.1.val * den b

/-- (definition) The comparison of two fractions. -/
def vle (a b : Val) : Bool := decide (cross₁ a b ≤ cross₁ b a)

/-- (definition) **An operation on fractions, as it is computed**, with no fraction put in lowest terms. -/
def Op.val : Op → Val → Val → Val
  | .times, a, b => (⟨a.1.val * b.1.val⟩, ⟨den a * den b⟩)
  | .plus, a, b => (⟨cross₁ a b + cross₁ b a⟩, ⟨den a * den b⟩)
  | .least, a, b => if vle a b = true then a else b
  | .greatest, a, b => if vle a b = true then b else a
  | .either, a, b => (⟨cross₁ a b + cross₁ b a - a.1.val * b.1.val⟩, ⟨den a * den b⟩)

/-- (helper) -/
theorem den_pos (v : Val) : 0 < den v := by
  sorry

/-- (helper) -/
theorem den_of_pos {n d : ℕ} (h : 0 < d) : den (⟨n⟩, ⟨d⟩) = d := by
  sorry

/-- (helper) -/
theorem toRat_nonneg (v : Val) : 0 ≤ toRat v := by
  sorry

/-- (helper) -/
theorem vle_iff (a b : Val) : vle a b = true ↔ toRat a ≤ toRat b := by
  sorry

/-- **The computed operation is the operation**, `⊕` on chances. -/
theorem toRat_op (o : Op) (a b : Val) (h : o = .either → toRat a ≤ 1 ∧ toRat b ≤ 1) : toRat (o.val a b) = o.fn (toRat a) (toRat b) := by
  sorry

/-- (definition) The digits of a fraction: the more of the two numbers'. -/
def wid (v : Val) : ℕ := max (Nat.size v.1.val) (Nat.size v.2.val)

/-- (helper) -/
theorem size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  sorry

/-- (helper) -/
theorem size_add {a b n : ℕ} (ha : Nat.size a ≤ n) (hb : Nat.size b ≤ n) : Nat.size (a + b) ≤ n + 1 := by
  sorry

/-- (helper) -/
theorem size_den (v : Val) : Nat.size (den v) ≤ wid v + 1 := by
  sorry

/-- **The digits add up**: an operation gives a fraction of at most the digits of the two together, and three more. -/
theorem wid_op (o : Op) (a b : Val) : wid (o.val a b) ≤ wid a + wid b + 3 := by
  sorry

section Programs
variable {α β : Type} [Rep α] [Rep β]

/-- (helper) -/
theorem fn_den {f : α → Val} (hf : Fn f) : Fn fun x => (⟨den (f x)⟩ : Bin) := by
  sorry

/-- (helper) -/
theorem fn_cross₁ {f g : α → Val} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨cross₁ (f x) (g x)⟩ : Bin) := by
  sorry

/-- (helper) -/
theorem fn_vle {f g : α → Val} (hf : Fn f) (hg : Fn g) : Fn fun x => vle (f x) (g x) := by
  sorry

/-- An operation is read from the length of a list. -/
instance : Rep Op := ⟨fun x => match x.items.length with
  | 0 => .times | 1 => .plus | 2 => .least | 3 => .greatest | _ => .either, fun o => by
    cases o
    · exact ⟨Datum.leaf, rfl⟩
    · exact ⟨ofItems (List.replicate 1 Datum.leaf), rfl⟩
    · exact ⟨ofItems (List.replicate 2 Datum.leaf), rfl⟩
    · exact ⟨ofItems (List.replicate 3 Datum.leaf), rfl⟩
    · exact ⟨ofItems (List.replicate 4 Datum.leaf), rfl⟩⟩

/-- (helper) A tree at hand, read as a value. -/
theorem fn_read {f : α → Datum} (hf : Fn f) : Fn fun x => (read (f x) : β) := by
  sorry

/-- (helper) -/
theorem fn_left {f : α → Datum} (hf : Fn f) : Fn fun x => (f x).fst := by
  sorry

/-- (helper) -/
theorem fn_right {f : α → Datum} (hf : Fn f) : Fn fun x => (f x).snd := by
  sorry

/-- (helper) -/
theorem fn_op {o : α → Op} {f g : α → Val} (ho : Fn o) (hf : Fn f) (hg : Fn g) : Fn fun x => (o x).val (f x) (g x) := by
  sorry

end Programs

/-! ## 2. Options, and the best within each budget -/

/-- (definition) Options: each a cost and a value. -/
abbrev Table : Type := List (ℕ × Val)

/-- (definition) An option of least value among those that cost at most `b`, the first there is; none if there is none. -/
def leastIn (b : ℕ) (cs : Table) : Table :=
  ((cs.filter fun e => decide (e.1 ≤ b)).filter fun e => (cs.filter fun e => decide (e.1 ≤ b)).all fun e' => vle e.2 e'.2).take 1

/-- (definition) The options kept: one for each budget up to `B`. -/
def prune (B : ℕ) (cs : Table) : Table := (List.range (B + 1)).flatMap fun b => leastIn b cs

/-- (helper) -/
theorem mem_leastIn {b : ℕ} {cs : Table} {e : ℕ × Val} (h : e ∈ leastIn b cs) :
    e ∈ cs ∧ e.1 ≤ b ∧ ∀ e' ∈ cs, e'.1 ≤ b → toRat e.2 ≤ toRat e'.2 := by
  sorry

/-- (helper) -/
theorem leastIn_some {b : ℕ} {cs : Table} (h : ∃ e ∈ cs, e.1 ≤ b) : ∃ e, leastIn b cs = [e] := by
  sorry

/-- (helper) -/
theorem prune_sub {B : ℕ} {cs : Table} {e : ℕ × Val} (h : e ∈ prune B cs) : e ∈ cs ∧ e.1 ≤ B := by
  sorry

/-- (helper) -/
theorem prune_cover {B : ℕ} {cs : Table} {e : ℕ × Val} (h : e ∈ cs) (hB : e.1 ≤ B) : ∃ e' ∈ prune B cs, e'.1 ≤ e.1 ∧ toRat e'.2 ≤ toRat e.2 := by
  sorry

/-- (helper) -/
theorem prune_length (B : ℕ) (cs : Table) : (prune B cs).length ≤ B + 1 := by
  sorry

/-- (helper) The first item of a list, as a list. -/
theorem fn_take_one {α β : Type} [Rep α] [Rep β] {l : α → List β} (hl : Fn l) : Fn fun x => (l x).take 1 := by
  sorry

/-- (helper) -/
theorem fn_leastIn {α : Type} [Rep α] {b : α → ℕ} {cs : α → Table} (hb : Fn b) (hc : Fn cs) : Fn fun x => leastIn (b x) (cs x) := by
  sorry

/-- (helper) -/
theorem fn_prune {α : Type} [Rep α] {B : α → ℕ} {cs : α → Table} (hB : Fn B) (hc : Fn cs) : Fn fun x => prune (B x) (cs x) := by
  sorry

/-! ## 3. The instance and the program -/

/-- (definition) **A route as a tree.** A leaf is a term: its name, its value with its safeguard off, at cost `0`, and the levels of
its safeguard, each a cost and a value. A node is an operation on two parts. -/
inductive RO where
  /-- a term -/
  | leaf (i : Datum) (v : Val) (lv : Table) : RO
  /-- an operation on two parts -/
  | node (o : Op) (l r : RO) : RO

/-- (definition) The route that a tree is read as. -/
def readRO : Datum → RO
  | .leaf => .leaf Datum.leaf (read Datum.leaf) []
  | .node .leaf d => .leaf d.fst (read d.snd.fst) (read d.snd.snd)
  | .node (.node _ t) .leaf => .node (read t) (.leaf Datum.leaf (read Datum.leaf) []) (.leaf Datum.leaf (read Datum.leaf) [])
  | .node (.node _ t) (.node l r) => .node (read t) (readRO l) (readRO r)

instance : Rep RO := ⟨readRO, fun R => by
  induction R with
  | leaf i v lv =>
    obtain ⟨v, rfl⟩ := Rep.onto v
    obtain ⟨lv, rfl⟩ := Rep.onto lv
    exact ⟨node Datum.leaf (node i (node v lv)), rfl⟩
  | node o l r hl hr =>
    obtain ⟨o, rfl⟩ := Rep.onto o
    obtain ⟨l, rfl⟩ := hl
    obtain ⟨r, rfl⟩ := hr
    exact ⟨node (node Datum.leaf o) (node l r), rfl⟩⟩

/-- (definition) The options of a term, kept. -/
def leafTab (B : ℕ) (v : Val) (lv : Table) : Table := prune B ((0, v) :: lv)

/-- (definition) The options of a node, kept: every option of one part with every option of the other, their costs added. -/
def nodeTab (B : ℕ) (o : Op) (s t : Table) : Table := prune B (s.flatMap fun a => t.map fun b => (a.1 + b.1, o.val a.2 b.2))

/-- (definition) **The program's options at a route.** -/
def tab (B : ℕ) : RO → Table
  | .leaf _ v lv => leafTab B v lv
  | .node o l r => nodeTab B o (tab B l) (tab B r)

/-- (definition) **The least values within the budgets `0, …, B`.** -/
def answer (p : RO × ℕ) : List Val := (List.range (p.2 + 1)).map fun b => ((leastIn b (tab p.2 p.1)).headD (read Datum.leaf)).2

/-! ## 4. The program runs in polynomial time -/

/-- (helper) An option's cost is at most `B`, and its value has no more digits than four times the size of the tree. -/
theorem tab_small (B : ℕ) (T : Datum) : ∀ e ∈ tab B (readRO T), e.1 ≤ B ∧ wid e.2 ≤ 4 * T.size := by
  sorry

/-- (helper) -/
theorem tab_length (B : ℕ) (R : RO) : (tab B R).length ≤ B + 1 := by
  sorry

/-- (definition) What the recursion carries: the options at a tree, and at its two parts. -/
abbrev Carried : Type := Table × (Table × Table)

/-- (definition) What the recursion carries at `T`. -/
def carry (B : ℕ) (T : Datum) : Carried := (tab B (readRO T), (tab B (readRO T.fst), tab B (readRO T.snd)))

/-- (definition) The options at a tree, from what was carried at its two parts. -/
def stepTab (y : Datum × ((Carried × Carried) × ℕ)) : Table :=
  if decide (y.1.fst = Datum.leaf) = true then leafTab y.2.2 (read y.1.snd.snd.fst) (read y.1.snd.snd.snd)
  else nodeTab y.2.2 (read y.1.fst.snd) y.2.1.2.2.1 y.2.1.2.2.2

/-- (definition) One step of the recursion. -/
def step (y : Datum × ((Carried × Carried) × ℕ)) : Carried :=
  (stepTab y, if decide (y.1 = Datum.leaf) = true then (stepTab y, stepTab y) else (y.2.1.1.1, y.2.1.2.1))

/-- (helper) -/
theorem fn_nodeTab {α : Type} [Rep α] {B : α → ℕ} {o : α → Op} {s t : α → Table} (hB : Fn B) (ho : Fn o) (hs : Fn s) (ht : Fn t) :
    Fn fun x => nodeTab (B x) (o x) (s x) (t x) := by
  sorry

/-- (helper) -/
theorem fn_step : Fn step := by
  sorry

/-- (helper) The recursion carries what it should. -/
theorem trec_step (c T : Datum) : trec (fun y => enc (step (read y))) c T = enc (carry (read c) T) := by
  sorry

/-- **The options at a route are made in polynomial time.** -/
theorem fn_tab : Fn fun p : RO × ℕ => tab p.2 p.1 := by
  sorry

/-- **The least values within every budget up to `B` are made in polynomial time.** -/
theorem fn_answer : Fn answer := by
  sorry

/-! ## 5. The program is right -/

/-- (definition) Some choice of levels costs `k` and gives the route the value `q`. -/
def Reach : RO → ℕ → ℚ → Prop
  | .leaf _ v lv, k, q => (k = 0 ∧ q = toRat v) ∨ ∃ e ∈ lv, k = e.1 ∧ q = toRat e.2
  | .node o l r, k, q => ∃ k₁ q₁ k₂ q₂, Reach l k₁ q₁ ∧ Reach r k₂ q₂ ∧ k = k₁ + k₂ ∧ q = o.fn q₁ q₂

/-- (definition) **`⊕` is taken of chances only**: at each such node, neither part has a value above `1` at any choice of levels. -/
def Proper : RO → Prop
  | .leaf _ _ _ => True
  | .node o l r => Proper l ∧ Proper r ∧ (o = .either → (∀ k q, Reach l k q → q ≤ 1) ∧ ∀ k q, Reach r k q → q ≤ 1)

/-- (helper) -/
theorem fn_nonneg (o : Op) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : o = .either → x ≤ 1 ∧ y ≤ 1) : 0 ≤ o.fn x y := by
  sorry

/-- **Every operation of a node is nondecreasing in each argument**, on values at least `0`, and `⊕` on chances. -/
theorem fn_mono (o : Op) {x x' y y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ x') (h2 : y ≤ y') (h : o = .either → x' ≤ 1 ∧ y' ≤ 1) :
    o.fn x y ≤ o.fn x' y' := by
  sorry

/-- (helper) -/
theorem reach_nonneg {R : RO} (hR : Proper R) {k : ℕ} {q : ℚ} (h : Reach R k q) : 0 ≤ q := by
  sorry

/-- **Every option kept is a choice of levels.** -/
theorem tab_sound (B : ℕ) {R : RO} (hR : Proper R) : ∀ e ∈ tab B R, Reach R e.1 (toRat e.2) := by
  sorry

/-- **Every choice of levels within `B` is matched by an option kept**, no dearer and with no larger value. -/
theorem tab_complete (B : ℕ) {R : RO} (hR : Proper R) {k : ℕ} {q : ℚ} (h : Reach R k q) (hk : k ≤ B) :
    ∃ e ∈ tab B R, e.1 ≤ k ∧ toRat e.2 ≤ q := by
  sorry

/-- (helper) Every route has a value at cost `0`. -/
theorem reach_zero (R : RO) : ∃ q, Reach R 0 q := by
  sorry

/-- **The answer is right**: `B + 1` values, the one at `b` the least that a choice of levels within `b` gives. -/
theorem answer_right {R : RO} (hR : Proper R) (B : ℕ) : (answer (R, B)).length = B + 1 ∧
    ∀ b ≤ B, ∃ v, (answer (R, B))[b]? = some v ∧ IsLeast {q | ∃ k ≤ b, Reach R k q} (toRat v) := by
  sorry

/-! ## 6. The routes of `Veil.StepCounts` -/

open Veil.StepCounts

/-- (definition) The route as `Veil.StepCounts` has it. -/
def RO.route : RO → Route Datum ℚ
  | .leaf i _ _ => .leaf i
  | .node o l r => .node o.fn l.route r.route

/-- (definition) The terms, each with its value with its safeguard off and its levels. -/
def RO.leaves : RO → List (Datum × (Val × Table))
  | .leaf i v lv => [(i, (v, lv))]
  | .node _ l r => l.leaves ++ r.leaves

/-- (definition) What a route lists for a term. -/
def RO.own (R : RO) (i : Datum) : Val × Table := ((R.leaves.find? fun a => decide (a.1 = i)).map fun a => a.2).getD (read Datum.leaf, [])

/-- (definition) The levels `1, 2, …` of a list, and `0`: off. -/
def optAt (p : Val × Table) : ℕ → ℕ × Val
  | 0 => (0, p.1)
  | j + 1 => p.2.getD j (0, p.1)

/-- (definition) The number of levels of a term's safeguard. -/
def RO.levels (R : RO) (i : Datum) : ℕ := (R.own i).2.length

/-- (definition) What a level costs. -/
def RO.price (R : RO) (i : Datum) (j : ℕ) : ℕ := (optAt (R.own i) j).1

/-- (definition) A term's value at a level. -/
def RO.term (R : RO) (i : Datum) (j : ℕ) : ℚ := toRat (optAt (R.own i) j).2

/-- (helper) -/
theorem mem_terms (R : RO) (i : Datum) : i ∈ R.route.terms ↔ ∃ p, (i, p) ∈ R.leaves := by
  sorry

/-- (helper) Where each term appears once, what a route lists for a term is what its leaf has. -/
theorem own_eq {R : RO} (h : R.route.Once) {i : Datum} {p : Val × Table} (hi : (i, p) ∈ R.leaves) : R.own i = p := by
  sorry

/-- (helper) The choices of levels of `Veil.StepCounts` reach what `Reach` says. -/
theorem reach_iff_of {R : RO} (h : R.route.Once) {m : Datum → ℕ} {c : Datum → ℕ → ℕ} {x : Datum → ℕ → ℚ}
    (hag : ∀ i p, (i, p) ∈ R.leaves → m i = p.2.length ∧ ∀ j, c i j = (optAt p j).1 ∧ x i j = toRat (optAt p j).2) (k : ℕ) (q : ℚ) :
    Reach R k q ↔ ∃ σ : Datum → ℕ, (∀ i, σ i ≤ m i) ∧ R.route.cost c σ = k ∧ R.route.eval x σ = q := by
  sorry

/-- **A route's choices of levels, as `Veil.StepCounts` counts and values them.** -/
theorem reach_iff {R : RO} (h : R.route.Once) (k : ℕ) (q : ℚ) :
    Reach R k q ↔ ∃ σ : Datum → ℕ, (∀ i, σ i ≤ R.levels i) ∧ R.route.cost R.price σ = k ∧ R.route.eval R.term σ = q := by
  sorry

/-- **Proposition 10.32(e), in polynomial time.** One map, computed in polynomial time in the size of its input, digits counted, gives
for each route in which each term appears once, with nodes `x y`, `x + y`, the least, the greatest, and `⊕` on chances, with a
safeguard of its own for each term, at levels of whole cost written in unary, and with values that are fractions in binary, and for
each budget `B` in unary: the least value of the route within each budget `b ≤ B`. -/
theorem readOnce_inPolyTime : ∃ f : RO × ℕ → List Val, Fn f ∧ ∀ (R : RO) (B : ℕ), R.route.Once → Proper R →
    (f (R, B)).length = B + 1 ∧ ∀ b ≤ B, ∃ v, (f (R, B))[b]? = some v ∧
      IsLeast (R.route.eval R.term '' {σ | (∀ i, σ i ≤ R.levels i) ∧ R.route.cost R.price σ ≤ b}) (toRat v) := by
  sorry

/-- (helper) -/
theorem rising_of {R : RO} (h : R.route.Once) (hR : Proper R) {m : Datum → ℕ} {c : Datum → ℕ → ℕ} {x : Datum → ℕ → ℚ}
    (hag : ∀ i p, (i, p) ∈ R.leaves → m i = p.2.length ∧ ∀ j, c i j = (optAt p j).1 ∧ x i j = toRat (optAt p j).2) : R.route.Rising m x := by
  sorry

/-- **These are the values that the program of `Veil.StepCounts` finds**, whose steps it counts there: `(answer (R, B))[b]` is the
value in the entry for `b` of `Route.table`. -/
theorem readOnce_table {R : RO} (h : R.route.Once) (hR : Proper R) (e q B : ℕ) : ∀ b ≤ B, ∃ v, (answer (R, B))[b]? = some v ∧
    toRat v = ((R.route.table e q R.levels R.price R.term B).val b).1 := by
  sorry

/-! ## 7. Powers -/

/-- (helper) A polynomial falls below `2 ^ n`. -/
theorem poly_lt_two_pow (P : Polynomial ℕ) : ∃ n, P.eval (2 * n + 1) < 2 ^ n := by
  sorry

/-- **With powers the values cannot be written down in polynomial time (a limit of Proposition 10.32(e)).** Square `1/2`, and square what
comes out, `n` times in all: a read-once route of `n` powers `ρ ^ 2`, one on top of the other, its counts terms at `2`. No
polynomial-time map gives its value as a fraction, for every `n` in unary: the number below the line has more than `2 ^ n`
digits. -/
theorem power_not_written : ¬ ∃ f : ℕ → Val, Fn f ∧ ∀ n, toRat (f n) = (fun ρ : ℚ => ρ ^ 2)^[n] (1 / 2) := by
  sorry

end Veil.AdviceNPReadOnce
