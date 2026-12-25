/-
veil: what the hardness of the advice costs, part 3: circumstances written out in full, and the tables of a read-once
route as a program in polynomial time (for Proposition 10.33(d)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostTables.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.AdviceCostTools
import Veil.AdviceCostBinary

/-!
# Veil.AdviceCostTables: a circumstance as data, and the dynamic program on it

**A circumstance** (`Circ`) is what a program is given: for each term the levels of the safeguard that sets it, each
with its cost, a whole number in binary, and the certified value it gives, a ratio of two of them; and the bound,
written with its operations after their parts. `Form` is the bound as a tree: a term, the operations `×`, `+`, the
least, the greatest, and `⊕`, and a power `ρ ^ k` whose count `k` is set by a safeguard of its own. A term may appear
more than once. A count is carried as `1 / (k + 1)`, so that more seats are a lesser value (`powV_count`). `Form.route`
is the same tree as a `Veil.StepCounts.Route`, and its value (`Form.eval`), its costs, and `Route.Best` are those of
that module.

**Premises.** `Proper`: the first level of each safeguard, off, costs `0`, and no ratio has the denominator `0`.
`Form.Chances`: the parts of a `⊕` and the base of a power are chances, and a count is above `0` as carried. Then every
operation rises with each argument (`Form.rising`).

**The program** (`tables`): the dynamic program of Proposition 10.32(e), one pass along the written bound with a stack of
tables, costs being rounded by a scale. `tables_good`: on a route in which each term appears once, the last entry is a
configuration of least bound within the budget of steps. `pt_tables`: it runs in polynomial time in the model of
`Veil.PolyTime`, on every input.

**The room for digits.** `Form.need` bounds the digits of every value of a route: they add at each operation, and a
power multiplies them by its count. The program is given a number `R` in unary, which must be at least that. It is
needed: powers of powers, `((ρ ^ k) ^ k) ^ k`, have values whose digits grow as `k ^ d` with the depth `d`, so no program
that writes them out is polynomial in the size of the circumstance alone. Where no power is used, `Form.need` is at
most a number computed from the circumstance (`Form.need_le_room`).
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. Values and operations -/

/-- (definition) A certified value: a ratio of two whole numbers in binary. -/
abbrev Val : Type := Big × Big

/-- (definition) The number it writes. -/
def rat (x : Val) : ℚ := (x.1.n : ℚ) / x.2.n

/-- (helper) -/
theorem rat_nonneg (x : Val) : 0 ≤ rat x := by
  sorry

/-- (definition) The comparison of two values. -/
def leV (x y : Val) : Bool := bigLe (bigMul x.1 y.2) (bigMul y.1 x.2)

/-- (helper) -/
theorem leV_iff {x y : Val} (hx : 0 < x.2.n) (hy : 0 < y.2.n) : leV x y = true ↔ rat x ≤ rat y := by
  sorry

/-- (helper) -/
@[fun_prop] theorem pt_leV {γ : Type} [PolyTime.Rep γ] {x y : γ → Val} (hx : PT x) (hy : PT y) :
    PT fun a => leV (x a) (y a) := by
  sorry

/-- (definition) The operations on two parts, but for the power. -/
inductive Op where
  /-- `x y` -/
  | mul
  /-- `x + y` -/
  | add
  /-- the least -/
  | least
  /-- the greatest -/
  | greatest
  /-- `x ⊕ y`, the chance of either -/
  | either
  deriving DecidableEq

/-- (definition) What an operation does. -/
def Op.app : Op → ℚ → ℚ → ℚ
  | .mul, x, y => x * y
  | .add, x, y => x + y
  | .least, x, y => min x y
  | .greatest, x, y => max x y
  | .either, x, y => x + y - x * y

/-- (definition) The power `ρ ^ k`, the count `k` carried as `y = 1 / (k + 1)`. -/
def powV (x y : ℚ) : ℚ := x ^ (⌊1 / y⌋₊ - 1)

/-- **A count carried as `1 / (k + 1)` gives the power `ρ ^ k`.** -/
theorem powV_count (ρ : ℚ) (k : ℕ) : powV ρ (1 / (k + 1)) = ρ ^ k := by
  sorry

/-- (definition) The number by which a written bound names an operation; `0` is a term, and `6` the power. -/
def Op.code : Op → ℕ
  | .mul => 1
  | .add => 2
  | .least => 3
  | .greatest => 4
  | .either => 5

/-- (definition) An operation on written values, by its number; a power is given up past `R` digits. -/
def opQ (R o : ℕ) (x y : Val) : Val :=
  if decide (o = 1) = true then (bigMul x.1 y.1, bigMul x.2 y.2)
  else if decide (o = 2) = true then (bigAdd (bigMul x.1 y.2) (bigMul y.1 x.2), bigMul x.2 y.2)
  else if decide (o = 3) = true then (if leV x y = true then x else y)
  else if decide (o = 4) = true then (if leV x y = true then y else x)
  else if decide (o = 5) = true then
    (bigSub (bigAdd (bigMul x.1 y.2) (bigMul y.1 x.2)) (bigMul x.1 y.1), bigMul x.2 y.2)
  else (bigPow (R + 1) x.1 (capDiv R y.2 y.1 - 1), bigPow (R + 1) x.2 (capDiv R y.2 y.1 - 1))

/-- (helper) -/
@[fun_prop] theorem pt_opQ {γ : Type} [PolyTime.Rep γ] {R o : γ → ℕ} {x y : γ → Val} (hR : PT R) (ho : PT o) (hx : PT x)
    (hy : PT y) : PT fun a => opQ (R a) (o a) (x a) (y a) := by
  sorry

/-- (definition) A written value of at most `w` digits, above and below, whose denominator is not `0`. -/
def Fits (w : ℕ) (x : Val) : Prop := x.1.n < 2 ^ w ∧ x.2.n < 2 ^ w ∧ 0 < x.2.n

/-- (helper) -/
theorem Fits.mono {w w' : ℕ} {x : Val} (h : Fits w x) (hw : w ≤ w') : Fits w' x := by
  sorry

/-- (helper) An operation on written values is the operation, and adds up their digits. -/
theorem opQ_spec (R : ℕ) (o : Op) {x y : Val} {v w : ℕ} (hx : Fits v x) (hy : Fits w y)
    (he : o = .either → rat x ≤ 1) : rat (opQ R o.code x y) = o.app (rat x) (rat y) ∧ Fits (v + w + 1) (opQ R o.code x y) := by
  sorry

/-- (helper) A power on written values, whose count is at most `R`. -/
theorem opQ_pow {R : ℕ} {x y : Val} {v K : ℕ} (hx : Fits v x) (hy : 0 < y.1.n) (hK : y.2.n / y.1.n ≤ K) (hR : v * K ≤ R)
    (hKR : K ≤ R) : rat (opQ R 6 x y) = powV (rat x) (rat y) ∧ Fits (v * K + 1) (opQ R 6 x y) := by
  sorry

/-! ## 2. Circumstances -/

/-- (definition) A level of a safeguard: its cost, and the certified value it gives the term. -/
abbrev Level : Type := Big × Val

/-- (definition) **A circumstance**: for each term, by its name, the levels of the safeguard that sets it, the first of
them off; and the bound, written with each operation after its parts. -/
abbrev Circ : Type := List (Datum × List Level) × List (ℕ × Datum)

/-- (definition) The levels of the safeguard of a term. -/
def lvls (C : Circ) (i : Datum) : List Level := ((C.1.filter fun s => decide (s.1 = i)).map fun s => s.2).headD []

/-- (definition) One of them; past the end, a level that costs nothing and gives `0`. -/
def lvl (C : Circ) (i : Datum) (j : ℕ) : Level := (lvls C i).getD j (⟨0⟩, (⟨0⟩, ⟨1⟩))

/-- (definition) The number of the last level. -/
def top (C : Circ) (i : Datum) : ℕ := (lvls C i).length - 1

/-- (definition) The cost of a level. -/
def cost (C : Circ) (i : Datum) (j : ℕ) : ℕ := (lvl C i j).1.n

/-- (definition) The value that a term takes at a level. -/
def value (C : Circ) (i : Datum) (j : ℕ) : ℚ := rat (lvl C i j).2

/-- (definition) **Off costs nothing, and no ratio has the denominator `0`.** -/
def Proper (C : Circ) : Prop := ∀ s ∈ C.1, ((s.2.headD (⟨0⟩, (⟨0⟩, ⟨1⟩))).1.n = 0) ∧ ∀ v ∈ s.2, 0 < v.2.2.n

/-- (definition) A configuration, written: a level for each term it names. -/
abbrev Config : Type := List (Datum × ℕ)

/-- (definition) The level at which it puts a term's safeguard; `0`, off, for a term it does not name. -/
def choice (l : Config) (i : Datum) : ℕ := ((l.filter fun p => decide (p.1 = i)).map fun p => p.2).headD 0

section PTs
variable {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {i : γ → Datum} {j : γ → ℕ}

/-- (helper) -/
@[fun_prop] theorem pt_lvls (hC : PT C) (hi : PT i) : PT fun x => lvls (C x) (i x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_lvl (hC : PT C) (hi : PT i) (hj : PT j) : PT fun x => lvl (C x) (i x) (j x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_top (hC : PT C) (hi : PT i) : PT fun x => top (C x) (i x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_choice {l : γ → Config} (hl : PT l) (hi : PT i) : PT fun x => choice (l x) (i x) := by
  sorry

end PTs

/-- (helper) -/
theorem lvls_mem (C : Circ) (i : Datum) : lvls C i = [] ∨ ∃ s ∈ C.1, s.1 = i ∧ lvls C i = s.2 := by
  sorry

/-- (helper) -/
theorem lvl_mem (C : Circ) (i : Datum) (j : ℕ) : lvl C i j = (⟨0⟩, (⟨0⟩, ⟨1⟩)) ∨ lvl C i j ∈ lvls C i := by
  sorry

/-- (helper) -/
theorem Proper.cost_zero {C : Circ} (h : Proper C) (i : Datum) : cost C i 0 = 0 := by
  sorry

/-- (helper) -/
theorem Proper.den_pos {C : Circ} (h : Proper C) (i : Datum) (j : ℕ) : 0 < (lvl C i j).2.2.n := by
  sorry

/-- (helper) -/
theorem choice_mem (l : Config) (i : Datum) : choice l i = 0 ∨ (i, choice l i) ∈ l := by
  sorry

/-- (helper) -/
theorem choice_single (i : Datum) (j : ℕ) : choice [(i, j)] i = j := by
  sorry

/-- (helper) -/
theorem choice_append_right {l m : Config} {i : Datum} (h : i ∉ l.map Prod.fst) : choice (l ++ m) i = choice m i := by
  sorry

/-- (helper) -/
theorem choice_append_left {l m : Config} {i : Datum} (h : i ∈ l.map Prod.fst) : choice (l ++ m) i = choice l i := by
  sorry

/-! ## 3. The bound as a tree -/

/-- (definition) **A bound**: a term; an operation on two parts; or a power of a part, whose count a term carries. -/
inductive Form where
  /-- a term, by its name -/
  | term (i : Datum) : Form
  /-- an operation on two parts -/
  | node (o : Op) (l r : Form) : Form
  /-- the power `ρ ^ k`: `ρ` a part, and `k` the count that the term `i` carries as `1 / (k + 1)` -/
  | seats (l : Form) (i : Datum) : Form

/-- (definition) A bound as it is written: each operation after its parts. -/
def Form.post : Form → List (ℕ × Datum)
  | .term i => [(0, i)]
  | .node o l r => l.post ++ (r.post ++ [(o.code, Datum.leaf)])
  | .seats l i => l.post ++ ([(0, i)] ++ [(6, Datum.leaf)])

/-- (definition) The names of its terms, as often as they appear. -/
def Form.names : Form → List Datum
  | .term i => [i]
  | .node _ l r => l.names ++ r.names
  | .seats l i => l.names ++ [i]

/-- (definition) The same tree as a route of `Veil.StepCounts`. -/
def Form.route : Form → Route Datum ℚ
  | .term i => .leaf i
  | .node o l r => .node o.app l.route r.route
  | .seats l i => .node powV l.route (.leaf i)

/-- (definition) **The bound of a configuration.** -/
def Form.eval (C : Circ) (T : Form) (σ : Datum → ℕ) : ℚ := T.route.eval (value C) σ

/-- (definition) **What it costs**: its levels on the terms of the bound. -/
def Form.price (C : Circ) (T : Form) (σ : Datum → ℕ) : ℕ := T.route.cost (cost C) σ

/-- (definition) **The parts of a `⊕` and the base of a power are chances, and a count is above `0` as carried.** -/
def Form.Chances (C : Circ) : Form → Prop
  | .term _ => True
  | .node o l r => l.Chances C ∧ r.Chances C ∧ (o = .either → ∀ σ, (∀ i, σ i ≤ top C i) → l.eval C σ ≤ 1 ∧ r.eval C σ ≤ 1)
  | .seats l i => l.Chances C ∧ (∀ σ, (∀ i, σ i ≤ top C i) → l.eval C σ ≤ 1) ∧ ∀ j ≤ top C i, 0 < value C i j

/-- (helper) -/
theorem Form.mem_terms (T : Form) (i : Datum) : i ∈ T.route.terms ↔ i ∈ T.names := by
  sorry

/-- (helper) Each operation keeps values at least `0`, and rises, on chances where it asks for them. -/
theorem Op.app_mono (o : Op) {x x' y y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ x') (h2 : y ≤ y')
    (he : o = .either → x' ≤ 1 ∧ y' ≤ 1) : 0 ≤ o.app x y ∧ o.app x y ≤ o.app x' y' := by
  sorry

/-- (helper) A power rises with its base, and with its count as carried. -/
theorem powV_mono {x x' y y' : ℚ} (hx : 0 ≤ x) (h1 : x ≤ x') (h2 : x' ≤ 1) (hy : 0 < y) (h3 : y ≤ y') :
    powV x y ≤ powV x' y' := by
  sorry

/-- (helper) -/
theorem Form.eval_nonneg {C : Circ} (T : Form) (hT : T.Chances C) {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) :
    0 ≤ T.eval C σ := by
  sorry

/-- **Every operation of the bound rises with each argument, on the values that its parts take.** -/
theorem Form.rising {C : Circ} (T : Form) (hT : T.Chances C) : T.route.Rising (top C) (value C) := by
  sorry

/-! ## 4. Digits -/

/-- (definition) The most digits in a value of the term `i`. -/
def dig (C : Circ) (i : Datum) : ℕ :=
  ((lvls C i).map fun v => max (Nat.size v.2.1.n) (Nat.size v.2.2.n)).foldr max 1

/-- (definition) The greatest count, plus one, that the term `i` carries. -/
def count (C : Circ) (i : Datum) : ℕ := ((lvls C i).map fun v => v.2.2.n / v.2.1.n).foldr max 0

/-- (definition) **How many digits the values of a bound need.** They add at an operation; a power multiplies them by its
count. -/
def Form.need (C : Circ) : Form → ℕ
  | .term i => dig C i
  | .node _ l r => l.need C + r.need C + 1
  | .seats l i => (l.need C + 1) * (count C i + 1) + dig C i

/-- (helper) -/
theorem le_foldr_max {l : List ℕ} {a d : ℕ} (h : a ∈ l ∨ a = d) : a ≤ l.foldr max d := by
  sorry

/-- (helper) -/
theorem lvl_fits {C : Circ} (h : Proper C) (i : Datum) (j : ℕ) : Fits (dig C i) (lvl C i j).2 := by
  sorry

/-- (helper) -/
theorem lvl_count {C : Circ} (i : Datum) (j : ℕ) (h0 : 0 < value C i j) :
    0 < (lvl C i j).2.1.n ∧ (lvl C i j).2.2.n / (lvl C i j).2.1.n ≤ count C i := by
  sorry

/-! ## 5. The tables -/

/-- (definition) An entry of a table: a value, and a configuration that has it. -/
abbrev Entry : Type := Val × Config

/-- (definition) An entry that stands in for one that is missing. -/
def noEntry : Entry := ((⟨0⟩, ⟨1⟩), [])

/-- (definition) The comparison of two entries. -/
def leE (p q : Entry) : Bool := leV p.1 q.1

/-- (helper) -/
@[fun_prop] theorem pt_leE : PT fun p : Entry × Entry => leE p.1 p.2 := by
  sorry

/-- (definition) **A cost in steps**: `c s₁ / s₂`, rounded down, for the scale `s = s₁ / s₂`, and `β + 1` when it passes the
budget of `β` steps. -/
def steps (C : Circ) (s : Val) (β : ℕ) (i : Datum) (j : ℕ) : ℕ := capDiv (β + 1) (bigMul (lvl C i j).1 s.1) s.2

/-- (definition) An entry of the table of one term. -/
def leafE (C : Circ) (i : Datum) (j : ℕ) : Entry := ((lvl C i j).2, [(i, j)])

/-- (definition) The table of one term: for each budget `b ≤ β`, the least of the levels within it. -/
def leafT (C : Circ) (s : Val) (β : ℕ) (i : Datum) : List Entry :=
  (List.range (β + 1)).map fun b => best leE (leafE C i 0)
    (((List.range (top C i + 1)).filter fun j => decide (steps C s β i j ≤ b)).map fun j => leafE C i j)

/-- (definition) An entry of an operation's table: the budget `b` split as `k` and `b - k`. -/
def nodeE (R o : ℕ) (L M : List Entry) (b k : ℕ) : Entry :=
  (opQ R o (L.getD k noEntry).1 (M.getD (b - k) noEntry).1, (L.getD k noEntry).2 ++ (M.getD (b - k) noEntry).2)

/-- (definition) The table of an operation: for each budget, the least over its splits. -/
def nodeT (R β o : ℕ) (L M : List Entry) : List Entry :=
  (List.range (β + 1)).map fun b => best leE (nodeE R o L M b 0) ((List.range (b + 1)).map fun k => nodeE R o L M b k)

section PTs
variable {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {s : γ → Val} {i : γ → Datum} {R β o b k j : γ → ℕ}
  {L M : γ → List Entry}

/-- (helper) -/
@[fun_prop] theorem pt_steps (hC : PT C) (hs : PT s) (hβ : PT β) (hi : PT i) (hj : PT j) :
    PT fun x => steps (C x) (s x) (β x) (i x) (j x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_leafE (hC : PT C) (hi : PT i) (hj : PT j) : PT fun x => leafE (C x) (i x) (j x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_leafT (hC : PT C) (hs : PT s) (hβ : PT β) (hi : PT i) :
    PT fun x => leafT (C x) (s x) (β x) (i x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_nodeE (hR : PT R) (ho : PT o) (hL : PT L) (hM : PT M) (hb : PT b) (hk : PT k) :
    PT fun x => nodeE (R x) (o x) (L x) (M x) (b x) (k x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_nodeT (hR : PT R) (hβ : PT β) (ho : PT o) (hL : PT L) (hM : PT M) :
    PT fun x => nodeT (R x) (β x) (o x) (L x) (M x) := by
  sorry

end PTs

/-- (definition) What an entry for the budget `b` is to be: written with at most `w` digits, naming the terms `ns`, each
at one of its levels, and the best within `b` for the costs `c`. -/
structure Good (C : Circ) (c : Datum → ℕ → ℕ) (ns : List Datum) (w : ℕ) (T : Route Datum ℚ) (b : ℕ) (e : Entry) : Prop where
  /-- its digits -/
  fits : Fits w e.1
  /-- the terms named -/
  names : e.2.map Prod.fst = ns
  /-- each at one of its levels -/
  small : ∀ p ∈ e.2, p.2 ≤ top C p.1
  /-- the best within `b` -/
  best : T.Best (top C) c (value C) b (rat e.1, choice e.2)

/-- (helper) -/
theorem choice_le_top {C : Circ} {l : Config} (h : ∀ p ∈ l, p.2 ≤ top C p.1) (i : Datum) : choice l i ≤ top C i := by
  sorry

/-- (helper) An entry of a table made budget by budget. -/
theorem getD_table {f : ℕ → Entry} {β b : ℕ} (hb : b ≤ β) : ((List.range (β + 1)).map f).getD b noEntry = f b := by
  sorry

/-- (helper) The table of one term is right. -/
theorem leafT_good {C : Circ} (hC : Proper C) {c : Datum → ℕ → ℕ} {s : Val} {β : ℕ} {i : Datum}
    (hc : ∀ j, c i j = steps C s β i j) (h0 : c i 0 = 0) {b : ℕ} (hb : b ≤ β) :
    Good C c [i] (dig C i) (.leaf i) b ((leafT C s β i).getD b noEntry) := by
  sorry

/-- (helper) The table of an operation is right when its parts' tables are, the parts have no term in common, and the
operation on written values is `f`, which rises. -/
theorem nodeT_good {C : Circ} {c : Datum → ℕ → ℕ} {R β o v w u : ℕ} {ns ms : List Datum} {S T : Route Datum ℚ}
    {f : ℚ → ℚ → ℚ} {L M : List Entry} (hL : ∀ b ≤ β, Good C c ns v S b (L.getD b noEntry))
    (hM : ∀ b ≤ β, Good C c ms w T b (M.getD b noEntry)) (hns : ∀ i, i ∈ S.terms ↔ i ∈ ns)
    (hd : Disjoint S.terms T.terms)
    (hop : ∀ x y, Fits v x → Fits w y → rat x ∈ S.values (top C) (value C) → rat y ∈ T.values (top C) (value C) →
      rat (opQ R o x y) = f (rat x) (rat y) ∧ Fits u (opQ R o x y))
    (hf : ∀ a ∈ S.values (top C) (value C), ∀ a' ∈ S.values (top C) (value C), ∀ b ∈ T.values (top C) (value C),
      ∀ b' ∈ T.values (top C) (value C), a ≤ a' → b ≤ b' → f a b ≤ f a' b') {b : ℕ} (hb : b ≤ β) :
    Good C c (ns ++ ms) u (.node f S T) b ((nodeT R β o L M).getD b noEntry) := by
  sorry

/-- (definition) The tables of a bound, part by part. -/
def Form.table (C : Circ) (s : Val) (β R : ℕ) : Form → List Entry
  | .term i => leafT C s β i
  | .node o l r => nodeT R β o.code (l.table C s β R) (r.table C s β R)
  | .seats l i => nodeT R β 6 (l.table C s β R) (leafT C s β i)

/-- (helper) The digits that a part needs are no more than the whole. -/
theorem Form.count_le_need (C : Circ) (l : Form) (i : Datum) :
    l.need C ≤ (Form.seats l i).need C ∧ l.need C * count C i ≤ (Form.seats l i).need C ∧ count C i ≤ (Form.seats l i).need C ∧
      l.need C * count C i + 1 ≤ (Form.seats l i).need C := by
  sorry

/-- **The tables are right**: on a bound in which each term appears once, with room for its digits, each entry is a
configuration of least bound within its budget of steps. -/
theorem Form.table_good {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} (T : Form) (hT : T.Chances C)
    (hO : T.route.Once) (hR : T.need C ≤ R) {b : ℕ} (hb : b ≤ β) :
    Good C (steps C s β) T.names (T.need C) T.route b ((T.table C s β R).getD b noEntry) := by
  sorry

/-! ## 6. The program -/

/-- (definition) One item of the written bound: a term puts its table on the stack; an operation takes two tables from it
and puts one back. -/
def turn (C : Circ) (s : Val) (β R : ℕ) (st : List (List Entry)) (t : ℕ × Datum) : List (List Entry) :=
  if decide (t.1 = 0) = true then leafT C s β t.2 :: st
  else nodeT R β t.1 (st.tail.headD []) (st.headD []) :: st.tail.tail

/-- (definition) A limit on the size of a table. -/
def tableSize (C : Circ) (β R : ℕ) : ℕ := (β + 1) * (8 * R + C.2.length * (4 * esize C + 4) + 8) + 1

/-- (definition) **The dynamic program**: one pass along the written bound. It returns the configuration in the last
entry of the last table. -/
def tables (C : Circ) (s : Val) (β R : ℕ) : Config :=
  (((foldG [] (C.2.length * (tableSize C β R + 1) + 1) (turn C s β R) [] C.2).headD []).getD β noEntry).2

/-- **The dynamic program runs in polynomial time**, on every input, in the size of the circumstance, of the scale, and in
the budget of steps and the room for digits, both in unary. -/
@[fun_prop] theorem pt_tables {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {s : γ → Val} {β R : γ → ℕ} (hC : PT C) (hs : PT s)
    (hβ : PT β) (hR : PT R) : PT fun x => tables (C x) (s x) (β x) (R x) := by
  sorry

/-- (helper) A name in the written bound. -/
theorem Form.mem_post {T : Form} {i : Datum} (h : i ∈ T.names) : (0, i) ∈ T.post := by
  sorry

/-- (helper) -/
theorem Form.names_length (T : Form) : T.names.length ≤ T.post.length ∧ 1 ≤ T.post.length := by
  sorry

/-- (helper) -/
theorem top_lt_esize (C : Circ) (i : Datum) : top C i < esize C := by
  sorry

/-- (helper) The size of an entry. -/
theorem Good.esize_le {C : Circ} {c : Datum → ℕ → ℕ} {ns : List Datum} {w R b : ℕ} {T : Route Datum ℚ} {e : Entry}
    (h : Good C c ns w T b e) (hw : w ≤ R) (hns : ∀ i ∈ ns, (0, i) ∈ C.2) (hlen : ns.length ≤ C.2.length) :
    esize e ≤ 8 * R + C.2.length * (4 * esize C + 4) + 5 := by
  sorry

/-- (helper) The size of a table. -/
theorem table_esize {C : Circ} {c : Datum → ℕ → ℕ} {ns : List Datum} {w R β : ℕ} {T : Route Datum ℚ} {L : List Entry}
    (hL : L.length = β + 1) (h : ∀ b ≤ β, Good C c ns w T b (L.getD b noEntry)) (hw : w ≤ R)
    (hns : ∀ i ∈ ns, (0, i) ∈ C.2) (hlen : ns.length ≤ C.2.length) : esize L ≤ tableSize C β R := by
  sorry

/-- (helper) -/
theorem Form.table_length (C : Circ) (s : Val) (β R : ℕ) (T : Form) : (T.table C s β R).length = β + 1 := by
  sorry

/-- (helper) A pass along a part of the written bound puts its table on the stack. -/
theorem tables_run {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} (T : Form) (hT : T.Chances C)
    (hO : T.route.Once) (hR : T.need C ≤ R) (hsub : ∀ t ∈ T.post, t ∈ C.2) (st : List (List Entry))
    (hst : ∀ L ∈ st, esize L ≤ tableSize C β R) (hlen : st.length + T.post.length ≤ C.2.length) (rest : List (ℕ × Datum)) :
    foldG [] (C.2.length * (tableSize C β R + 1) + 1) (turn C s β R) st (T.post ++ rest) =
      foldG [] (C.2.length * (tableSize C β R + 1) + 1) (turn C s β R) (T.table C s β R :: st) rest := by
  sorry

/-- **What the program returns.** On a circumstance whose bound, a tree in which each term appears once, is written out,
with room for its digits: a level for each term, whose cost is within the budget of `β` steps, each level's cost being
rounded down to steps, and whose bound is at most that of every configuration within it. -/
theorem tables_good {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} {T : Form} (hpost : C.2 = T.post)
    (hT : T.Chances C) (hO : T.route.Once) (hR : T.need C ≤ R) :
    (∀ i, choice (tables C s β R) i ≤ top C i) ∧ T.route.cost (steps C s β) (choice (tables C s β R)) ≤ β ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → T.route.cost (steps C s β) σ ≤ β → T.eval C (choice (tables C s β R)) ≤ T.eval C σ := by
  sorry

/-- (definition) Whether a bound has a power in it. -/
def Form.NoPower : Form → Prop
  | .term _ => True
  | .node _ l r => l.NoPower ∧ r.NoPower
  | .seats _ _ => False

/-- (definition) Room for the digits of a bound with no power, computed from the circumstance. -/
def room (C : Circ) : ℕ := C.2.length * (esize C + 1)

/-- (helper) -/
@[fun_prop] theorem pt_room {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} (hC : PT C) : PT fun x => room (C x) := by
  sorry

/-- (helper) -/
theorem dig_le (C : Circ) (i : Datum) : dig C i ≤ esize C := by
  sorry

/-- **Where no power is used, the room for digits is computed from the circumstance.** -/
theorem Form.need_le_room {C : Circ} {T : Form} (hpost : C.2 = T.post) (hT : T.NoPower) : T.need C ≤ room C := by
  sorry

end Veil.AdviceCost
