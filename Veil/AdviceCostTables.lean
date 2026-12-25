/-
veil: what the hardness of the advice costs, part 3: circumstances written out in full, and the tables of a read-once
route as a program in polynomial time (for Proposition 10.33(d)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostTables_Statements.lean, word for word. Helper lemmas carry docstrings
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
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- (definition) The comparison of two values. -/
def leV (x y : Val) : Bool := bigLe (bigMul x.1 y.2) (bigMul y.1 x.2)

/-- (helper) -/
theorem leV_iff {x y : Val} (hx : 0 < x.2.n) (hy : 0 < y.2.n) : leV x y = true ↔ rat x ≤ rat y := by
  have h1 : (0 : ℚ) < x.2.n := by exact_mod_cast hx
  have h2 : (0 : ℚ) < y.2.n := by exact_mod_cast hy
  rw [leV, bigLe_iff, bigMul_n, bigMul_n, rat, rat, div_le_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

/-- (helper) -/
@[fun_prop] theorem pt_leV {γ : Type} [PolyTime.Rep γ] {x y : γ → Val} (hx : PT x) (hy : PT y) :
    PT fun a => leV (x a) (y a) := by unfold leV; fun_prop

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
  have : ⌊(1 : ℚ) / (1 / (k + 1))⌋₊ = k + 1 := by
    rw [one_div_one_div]; exact_mod_cast Nat.floor_natCast (R := ℚ) (k + 1)
  rw [powV, this, Nat.add_sub_cancel]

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
    (hy : PT y) : PT fun a => opQ (R a) (o a) (x a) (y a) := by unfold opQ; fun_prop

/-- (definition) A written value of at most `w` digits, above and below, whose denominator is not `0`. -/
def Fits (w : ℕ) (x : Val) : Prop := x.1.n < 2 ^ w ∧ x.2.n < 2 ^ w ∧ 0 < x.2.n

/-- (helper) -/
theorem Fits.mono {w w' : ℕ} {x : Val} (h : Fits w x) (hw : w ≤ w') : Fits w' x := by
  exact ⟨h.1.trans_le (Nat.pow_le_pow_right two_pos hw), h.2.1.trans_le (Nat.pow_le_pow_right two_pos hw), h.2.2⟩

/-- (helper) An operation on written values is the operation, and adds up their digits. -/
theorem opQ_spec (R : ℕ) (o : Op) {x y : Val} {v w : ℕ} (hx : Fits v x) (hy : Fits w y)
    (he : o = .either → rat x ≤ 1) : rat (opQ R o.code x y) = o.app (rat x) (rat y) ∧ Fits (v + w + 1) (opQ R o.code x y) := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  have a3 : (x.2.n : ℚ) ≠ 0 := by exact_mod_cast h3.ne'
  have b3 : (y.2.n : ℚ) ≠ 0 := by exact_mod_cast k3.ne'
  have p1 : 2 ^ (v + w + 1) = 2 ^ v * 2 ^ w + 2 ^ v * 2 ^ w := by rw [pow_succ, pow_add]; ring
  have m11 : x.1.n * y.1.n < 2 ^ v * 2 ^ w := Nat.mul_lt_mul'' h1 k1
  have m22 : x.2.n * y.2.n < 2 ^ v * 2 ^ w := Nat.mul_lt_mul'' h2 k2
  have m12 : x.1.n * y.2.n < 2 ^ v * 2 ^ w := Nat.mul_lt_mul'' h1 k2
  have m21 : y.1.n * x.2.n < 2 ^ v * 2 ^ w := by rw [mul_comm]; exact Nat.mul_lt_mul'' h2 k1
  have d0 : 0 < x.2.n * y.2.n := Nat.mul_pos h3 k3
  have fx : Fits (v + w + 1) x := Fits.mono ⟨h1, h2, h3⟩ (by omega)
  have fy : Fits (v + w + 1) y := Fits.mono ⟨k1, k2, k3⟩ (by omega)
  cases o with
  | mul =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [opQ, Op.code, Op.app, rat, decide_true, ite_true, bigMul_n]
    · push_cast; field_simp
    · omega
    · omega
    · exact d0
  | add =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [opQ, Op.code, Op.app, rat]
    · field_simp
    · omega
    · omega
    · exact ⟨h3, k3⟩
  | least =>
    have := leV_iff h3 k3
    simp only [opQ, Op.code, Op.app]
    by_cases h : rat x ≤ rat y
    · simp [this.2 h, min_eq_left h, fx]
    · simp [mt this.1 h, min_eq_right (not_le.1 h).le, fy]
  | greatest =>
    have := leV_iff h3 k3
    simp only [opQ, Op.code, Op.app]
    by_cases h : rat x ≤ rat y
    · simp [this.2 h, max_eq_right h, fy]
    · simp [mt this.1 h, max_eq_left (not_le.1 h).le, fx]
  | either =>
    have hle : x.1.n * y.1.n ≤ x.1.n * y.2.n + y.1.n * x.2.n := by
      have h4 := he rfl
      rw [rat, div_le_one (by exact_mod_cast h3)] at h4
      have h5 : x.1.n ≤ x.2.n := by exact_mod_cast h4
      have := Nat.mul_le_mul_right y.1.n h5
      rw [mul_comm y.1.n]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [opQ, Op.code, Op.app, rat, decide_true, decide_false, ite_true, ite_false,
      bigMul_n, bigAdd_n, bigSub_n, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Bool.false_eq_true]
    · rw [Nat.cast_sub hle]; push_cast; field_simp
    · omega
    · omega
    · exact d0

/-- (helper) A power on written values, whose count is at most `R`. -/
theorem opQ_pow {R : ℕ} {x y : Val} {v K : ℕ} (hx : Fits v x) (hy : 0 < y.1.n) (hK : y.2.n / y.1.n ≤ K) (hR : v * K ≤ R)
    (hKR : K ≤ R) : rat (opQ R 6 x y) = powV (rat x) (rat y) ∧ Fits (v * K + 1) (opQ R 6 x y) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hk : capDiv R y.2 y.1 = y.2.n / y.1.n := by rw [capDiv_eq _ _ _ hy]; omega
  set k := y.2.n / y.1.n - 1 with hkd
  have h4 : v * k ≤ v * K := Nat.mul_le_mul_left _ (by omega)
  have e1 : (bigPow (R + 1) x.1 k).n = x.1.n ^ k := bigPow_n h1 (by omega)
  have e2 : (bigPow (R + 1) x.2 k).n = x.2.n ^ k := bigPow_n h2 (by omega)
  have h5 : ⌊1 / rat y⌋₊ = y.2.n / y.1.n := by rw [rat, one_div_div]; exact Nat.floor_div_eq_div _ _
  have hb : ∀ a : ℕ, a < 2 ^ v → a ^ k < 2 ^ (v * K + 1) := fun a ha =>
    calc a ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left ha.le k
      _ = 2 ^ (v * k) := by rw [pow_mul]
      _ < 2 ^ (v * K + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have h6 : opQ R 6 x y = (bigPow (R + 1) x.1 k, bigPow (R + 1) x.2 k) := by simp [opQ, hk, hkd]
  rw [h6]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powV, h5, rat, e1, e2, rat, div_pow]; push_cast; rfl
  · change (bigPow (R + 1) x.1 k).n < _; rw [e1]; exact hb _ h1
  · change (bigPow (R + 1) x.2 k).n < _; rw [e2]; exact hb _ h2
  · change 0 < (bigPow (R + 1) x.2 k).n; rw [e2]; exact pow_pos h3 k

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
@[fun_prop] theorem pt_lvls (hC : PT C) (hi : PT i) : PT fun x => lvls (C x) (i x) := by unfold lvls; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_lvl (hC : PT C) (hi : PT i) (hj : PT j) : PT fun x => lvl (C x) (i x) (j x) := by
  unfold lvl; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_top (hC : PT C) (hi : PT i) : PT fun x => top (C x) (i x) := by unfold top; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_choice {l : γ → Config} (hl : PT l) (hi : PT i) : PT fun x => choice (l x) (i x) := by
  unfold choice; fun_prop

end PTs

/-- (helper) -/
theorem lvls_mem (C : Circ) (i : Datum) : lvls C i = [] ∨ ∃ s ∈ C.1, s.1 = i ∧ lvls C i = s.2 := by
  unfold lvls
  rcases h : C.1.filter fun s => decide (s.1 = i) with _ | ⟨s, l⟩
  · rw [h]; exact Or.inl rfl
  · have h1 : s ∈ C.1.filter fun s => decide (s.1 = i) := by rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_iff] at h1
    rw [h]; exact Or.inr ⟨s, h1.1, h1.2, rfl⟩

/-- (helper) -/
theorem lvl_mem (C : Circ) (i : Datum) (j : ℕ) : lvl C i j = (⟨0⟩, (⟨0⟩, ⟨1⟩)) ∨ lvl C i j ∈ lvls C i := by
  unfold lvl
  rcases Nat.lt_or_ge j (lvls C i).length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact Or.inr (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; exact Or.inl rfl

/-- (helper) -/
theorem Proper.cost_zero {C : Circ} (h : Proper C) (i : Datum) : cost C i 0 = 0 := by
  unfold cost lvl
  rcases lvls_mem C i with h1 | ⟨s, hs, -, h1⟩
  · rw [h1]; rfl
  · rw [h1]; have := (h s hs).1; cases h2 : s.2 <;> simp_all

/-- (helper) -/
theorem Proper.den_pos {C : Circ} (h : Proper C) (i : Datum) (j : ℕ) : 0 < (lvl C i j).2.2.n := by
  rcases lvl_mem C i j with h1 | h1
  · rw [h1]; exact one_pos
  · rcases lvls_mem C i with h2 | ⟨s, hs, -, h2⟩
    · rw [h2] at h1; simp at h1
    · rw [h2] at h1; exact (h s hs).2 _ h1

/-- (helper) -/
theorem choice_mem (l : Config) (i : Datum) : choice l i = 0 ∨ (i, choice l i) ∈ l := by
  unfold choice
  rcases h : l.filter fun p => decide (p.1 = i) with _ | ⟨p, m⟩
  · rw [h]; exact Or.inl rfl
  · have h1 : p ∈ l.filter fun p => decide (p.1 = i) := by rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_iff] at h1
    rw [h]
    obtain ⟨h1, rfl⟩ := h1
    exact Or.inr h1

/-- (helper) -/
theorem choice_single (i : Datum) (j : ℕ) : choice [(i, j)] i = j := by simp [choice]

/-- (helper) -/
theorem choice_append_right {l m : Config} {i : Datum} (h : i ∉ l.map Prod.fst) : choice (l ++ m) i = choice m i := by
  have : l.filter (fun p => decide (p.1 = i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp h1
    rw [decide_eq_true_iff] at h1
    exact h (List.mem_map.2 ⟨p, hp, h1⟩)
  rw [choice, List.filter_append, this]; rfl

/-- (helper) -/
theorem choice_append_left {l m : Config} {i : Datum} (h : i ∈ l.map Prod.fst) : choice (l ++ m) i = choice l i := by
  obtain ⟨p, hp, h1⟩ := List.mem_map.1 h
  have h2 : p ∈ l.filter fun p => decide (p.1 = i) := List.mem_filter.2 ⟨hp, by simpa using h1⟩
  rw [choice, choice, List.filter_append]
  cases h3 : l.filter fun p => decide (p.1 = i) with
  | nil => rw [h3] at h2; simp at h2
  | cons a b => rfl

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
  induction T with
  | term k => simp [Form.route, Route.terms, Form.names]
  | node o l r hl hr => simp [Form.route, Route.terms, Form.names, hl, hr]
  | seats l k hl => simp [Form.route, Route.terms, Form.names, hl, or_comm]

/-- (helper) Each operation keeps values at least `0`, and rises, on chances where it asks for them. -/
theorem Op.app_mono (o : Op) {x x' y y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ x') (h2 : y ≤ y')
    (he : o = .either → x' ≤ 1 ∧ y' ≤ 1) : 0 ≤ o.app x y ∧ o.app x y ≤ o.app x' y' := by
  cases o with
  | mul => exact ⟨mul_nonneg hx hy, mul_le_mul h1 h2 hy (hx.trans h1)⟩
  | add => exact ⟨add_nonneg hx hy, add_le_add h1 h2⟩
  | least => exact ⟨le_min hx hy, min_le_min h1 h2⟩
  | greatest => exact ⟨hx.trans (le_max_left _ _), max_le_max h1 h2⟩
  | either =>
    obtain ⟨h3, h4⟩ := he rfl
    simp only [Op.app]
    exact ⟨by nlinarith [mul_nonneg hx (sub_nonneg.2 (h2.trans h4))],
      by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h2.trans h4)), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]⟩

/-- (helper) A power rises with its base, and with its count as carried. -/
theorem powV_mono {x x' y y' : ℚ} (hx : 0 ≤ x) (h1 : x ≤ x') (h2 : x' ≤ 1) (hy : 0 < y) (h3 : y ≤ y') :
    powV x y ≤ powV x' y' := by
  have h4 : ⌊1 / y'⌋₊ ≤ ⌊1 / y⌋₊ := Nat.floor_le_floor (one_div_le_one_div_of_le hy h3)
  exact (pow_le_pow_of_le_one hx (h1.trans h2) (Nat.sub_le_sub_right h4 1)).trans (pow_le_pow_left₀ (hx.trans le_rfl) h1 _)

/-- (helper) -/
theorem Form.eval_nonneg {C : Circ} (T : Form) (hT : T.Chances C) {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) :
    0 ≤ T.eval C σ := by
  induction T with
  | term i => exact rat_nonneg _
  | node o l r hl hr => exact (o.app_mono (hl hT.1) (hr hT.2.1) le_rfl le_rfl fun h => hT.2.2 h σ hσ).1
  | seats l i hl => exact pow_nonneg (hl hT.1) _

/-- **Every operation of the bound rises with each argument, on the values that its parts take.** -/
theorem Form.rising {C : Circ} (T : Form) (hT : T.Chances C) : T.route.Rising (top C) (value C) := by
  induction T with
  | term i => trivial
  | node o l r hl hr =>
    refine ⟨hl hT.1, hr hT.2.1, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨σ', hσ', rfl⟩ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ h1 h2
    exact (o.app_mono (l.eval_nonneg hT.1 hσ) (r.eval_nonneg hT.2.1 hτ) h1 h2
      fun h => ⟨(hT.2.2 h σ' hσ').1, (hT.2.2 h τ' hτ').2⟩).2
  | seats l i hl =>
    refine ⟨hl hT.1, trivial, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨σ', hσ', rfl⟩ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ h1 h2
    exact powV_mono (l.eval_nonneg hT.1 hσ) h1 (hT.2.1 σ' hσ') (hT.2.2 _ (hτ i)) h2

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
  induction l with
  | nil => rcases h with h | h
           · simp at h
           · exact h.le
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (ih (Or.inl h)).trans (le_max_right _ _)
    · exact (ih (Or.inr h)).trans (le_max_right _ _)

/-- (helper) -/
theorem lvl_fits {C : Circ} (h : Proper C) (i : Datum) (j : ℕ) : Fits (dig C i) (lvl C i j).2 := by
  have h1 : 1 ≤ dig C i := le_foldr_max (Or.inr rfl)
  rcases lvl_mem C i j with h2 | h2
  · rw [h2]; exact ⟨by positivity, Nat.one_lt_two_pow (by omega), one_pos⟩
  · have h3 : max (Nat.size (lvl C i j).2.1.n) (Nat.size (lvl C i j).2.2.n) ≤ dig C i :=
      le_foldr_max (Or.inl (List.mem_map.2 ⟨_, h2, rfl⟩))
    exact ⟨Nat.size_le.1 ((le_max_left _ _).trans h3), Nat.size_le.1 ((le_max_right _ _).trans h3), h.den_pos i j⟩

/-- (helper) -/
theorem lvl_count {C : Circ} (i : Datum) (j : ℕ) (h0 : 0 < value C i j) :
    0 < (lvl C i j).2.1.n ∧ (lvl C i j).2.2.n / (lvl C i j).2.1.n ≤ count C i := by
  have h1 : 0 < (lvl C i j).2.1.n := by
    rcases Nat.eq_zero_or_pos (lvl C i j).2.1.n with h | h
    · simp [value, rat, h] at h0
    · exact h
  refine ⟨h1, ?_⟩
  rcases lvl_mem C i j with h2 | h2
  · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · exact le_foldr_max (Or.inl (List.mem_map.2 ⟨_, h2, rfl⟩))

/-! ## 5. The tables -/

/-- (definition) An entry of a table: a value, and a configuration that has it. -/
abbrev Entry : Type := Val × Config

/-- (definition) An entry that stands in for one that is missing. -/
def noEntry : Entry := ((⟨0⟩, ⟨1⟩), [])

/-- (definition) The comparison of two entries. -/
def leE (p q : Entry) : Bool := leV p.1 q.1

/-- (helper) -/
@[fun_prop] theorem pt_leE : PT fun p : Entry × Entry => leE p.1 p.2 := by unfold leE; fun_prop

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
    PT fun x => steps (C x) (s x) (β x) (i x) (j x) := by unfold steps; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_leafE (hC : PT C) (hi : PT i) (hj : PT j) : PT fun x => leafE (C x) (i x) (j x) := by
  unfold leafE; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_leafT (hC : PT C) (hs : PT s) (hβ : PT β) (hi : PT i) :
    PT fun x => leafT (C x) (s x) (β x) (i x) := by unfold leafT; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_nodeE (hR : PT R) (ho : PT o) (hL : PT L) (hM : PT M) (hb : PT b) (hk : PT k) :
    PT fun x => nodeE (R x) (o x) (L x) (M x) (b x) (k x) := by unfold nodeE; fun_prop
/-- (helper) -/
@[fun_prop] theorem pt_nodeT (hR : PT R) (hβ : PT β) (ho : PT o) (hL : PT L) (hM : PT M) :
    PT fun x => nodeT (R x) (β x) (o x) (L x) (M x) := by unfold nodeT; fun_prop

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
  rcases choice_mem l i with h1 | h1
  · rw [h1]; exact Nat.zero_le _
  · exact h _ h1

/-- (helper) An entry of a table made budget by budget. -/
theorem getD_table {f : ℕ → Entry} {β b : ℕ} (hb : b ≤ β) : ((List.range (β + 1)).map f).getD b noEntry = f b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

/-- (helper) The table of one term is right. -/
theorem leafT_good {C : Circ} (hC : Proper C) {c : Datum → ℕ → ℕ} {s : Val} {β : ℕ} {i : Datum}
    (hc : ∀ j, c i j = steps C s β i j) (h0 : c i 0 = 0) {b : ℕ} (hb : b ≤ β) :
    Good C c [i] (dig C i) (.leaf i) b ((leafT C s β i).getD b noEntry) := by
  rw [leafT, getD_table hb]
  set l := ((List.range (top C i + 1)).filter fun j => decide (steps C s β i j ≤ b)).map fun j => leafE C i j with hl
  have hm : ∀ e ∈ leafE C i 0 :: l, ∃ j ≤ top C i, c i j ≤ b ∧ e = leafE C i j := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, Nat.zero_le _, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      rw [List.mem_filter, List.mem_range, decide_eq_true_iff] at hj
      exact ⟨j, by omega, by rw [hc]; exact hj.2, rfl⟩
  obtain ⟨j, hj, hjb, he⟩ := hm _ (best_mem leE (leafE C i 0) l)
  have hle := best_le leE (fun e => rat e.1) (leafE C i 0) l fun x hx y hy => by
    obtain ⟨j, -, -, rfl⟩ := hm x hx
    obtain ⟨k, -, -, rfl⟩ := hm y hy
    exact leV_iff (hC.den_pos i j) (hC.den_pos i k)
  rw [he] at hle ⊢
  refine ⟨lvl_fits hC i j, rfl, by simpa [leafE] using hj, choice_le_top (by simpa [leafE] using hj), ?_, ?_, fun σ hσ hcσ => ?_⟩
  · simp only [Route.cost, Route.terms, sum_singleton, leafE, choice_single]; exact hjb
  · simp only [Route.eval, leafE, choice_single]; rfl
  · simp only [Route.cost, Route.terms, sum_singleton] at hcσ
    refine hle (leafE C i (σ i)) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨σ i, ?_, rfl⟩))
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff, ← hc]
    exact ⟨by have := hσ i; omega, hcσ⟩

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
  rw [nodeT, getD_table hb]
  set l := (List.range (b + 1)).map fun k => nodeE R o L M b k with hl
  have hval : ∀ {N : List Entry} {ns v} {S : Route Datum ℚ}, (∀ b ≤ β, Good C c ns v S b (N.getD b noEntry)) → ∀ b ≤ β,
      rat (N.getD b noEntry).1 ∈ S.values (top C) (value C) := fun h b hb =>
    ⟨_, (h b hb).best.1, (h b hb).best.2.2.1.symm⟩
  have hspec : ∀ k ≤ b, rat (nodeE R o L M b k).1 = f (rat (L.getD k noEntry).1) (rat (M.getD (b - k) noEntry).1) ∧
      Fits u (nodeE R o L M b k).1 := fun k hk =>
    hop _ _ (hL k (by omega)).fits (hM (b - k) (by omega)).fits (hval hL k (by omega)) (hval hM (b - k) (by omega))
  have hm : ∀ e ∈ nodeE R o L M b 0 :: l, ∃ k ≤ b, e = nodeE R o L M b k := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      exact ⟨k, by have := List.mem_range.1 hk; omega, rfl⟩
  have hle := best_le leE (fun e => rat e.1) (nodeE R o L M b 0) l fun x hx y hy => by
    obtain ⟨j, hj, rfl⟩ := hm x hx
    obtain ⟨k, hk, rfl⟩ := hm y hy
    exact leV_iff (hspec j hj).2.2.2 (hspec k hk).2.2.2
  obtain ⟨k, hk, he⟩ := hm _ (best_mem leE (nodeE R o L M b 0) l)
  rw [he] at hle ⊢
  obtain ⟨lf, ln, ls, l1, l2, l3, l4⟩ := hL k (by omega)
  obtain ⟨rf, rn, rs, r1, r2, r3, r4⟩ := hM (b - k) (by omega)
  have hgl : ∀ i ∈ S.terms, choice (nodeE R o L M b k).2 i = choice (L.getD k noEntry).2 i := fun i hi =>
    choice_append_left (by rw [ln]; exact (hns i).1 hi)
  have hgr : ∀ i ∈ T.terms, choice (nodeE R o L M b k).2 i = choice (M.getD (b - k) noEntry).2 i := fun i hi =>
    choice_append_right (by rw [ln, ← hns]; exact disjoint_right.1 hd hi)
  have hcost : ∀ σ, (Route.node f S T).cost c σ = S.cost c σ + T.cost c σ := fun σ => by
    simp only [Route.cost, Route.terms]; exact sum_union hd
  have hsm : ∀ p ∈ (nodeE R o L M b k).2, p.2 ≤ top C p.1 := fun p hp =>
    (List.mem_append.1 hp).elim (ls p) (rs p)
  refine ⟨(hspec k hk).2, ?_, hsm, choice_le_top hsm, ?_, ?_, fun σ hσ hcσ => ?_⟩
  · simp only [nodeE, List.map_append, ln, rn]
  · rw [hcost]
    have h3 : S.cost c (choice (nodeE R o L M b k).2) = S.cost c (choice (L.getD k noEntry).2) :=
      sum_congr rfl fun i hi => by rw [hgl i hi]
    have h4 : T.cost c (choice (nodeE R o L M b k).2) = T.cost c (choice (M.getD (b - k) noEntry).2) :=
      sum_congr rfl fun i hi => by rw [hgr i hi]
    dsimp only at l2 r2 ⊢
    rw [h3, h4]; omega
  · dsimp only at l3 r3 ⊢
    rw [(hspec k hk).1, l3, r3, Route.eval, S.eval_congr (value C) hgl, T.eval_congr (value C) hgr]
  · rw [hcost] at hcσ
    have h3 : S.cost c σ ≤ b := by omega
    have h5 := hle (nodeE R o L M b (S.cost c σ))
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨S.cost c σ, List.mem_range.2 (by omega), rfl⟩))
    refine h5.trans ?_
    rw [(hspec _ h3).1]
    exact hf _ (hval hL _ (by omega)) _ ⟨σ, hσ, rfl⟩ _ (hval hM _ (by omega)) _ ⟨σ, hσ, rfl⟩
      ((hL _ (by omega)).best.2.2.2 σ hσ le_rfl) ((hM _ (by omega)).best.2.2.2 σ hσ (by omega))

/-- (definition) The tables of a bound, part by part. -/
def Form.table (C : Circ) (s : Val) (β R : ℕ) : Form → List Entry
  | .term i => leafT C s β i
  | .node o l r => nodeT R β o.code (l.table C s β R) (r.table C s β R)
  | .seats l i => nodeT R β 6 (l.table C s β R) (leafT C s β i)

/-- (helper) The digits that a part needs are no more than the whole. -/
theorem Form.count_le_need (C : Circ) (l : Form) (i : Datum) :
    l.need C ≤ (Form.seats l i).need C ∧ l.need C * count C i ≤ (Form.seats l i).need C ∧ count C i ≤ (Form.seats l i).need C ∧
      l.need C * count C i + 1 ≤ (Form.seats l i).need C := by
  have h : (Form.seats l i).need C = l.need C * count C i + l.need C + count C i + 1 + dig C i := by
    simp only [Form.need]; ring
  rw [h]; omega

/-- **The tables are right**: on a bound in which each term appears once, with room for its digits, each entry is a
configuration of least bound within its budget of steps. -/
theorem Form.table_good {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} (T : Form) (hT : T.Chances C)
    (hO : T.route.Once) (hR : T.need C ≤ R) {b : ℕ} (hb : b ≤ β) :
    Good C (steps C s β) T.names (T.need C) T.route b ((T.table C s β R).getD b noEntry) := by
  have h0 : ∀ i, steps C s β i 0 = 0 := fun i => by
    have := hC.cost_zero i
    unfold cost at this
    rw [steps, capDiv_eq _ _ _ hs, bigMul_n, this]; simp
  induction T generalizing b with
  | term i => exact leafT_good hC (fun _ => rfl) (h0 i) hb
  | node o l r hl hr =>
    have h1 : l.need C + r.need C + 1 ≤ R := hR
    have h2 := (Form.node o l r).rising hT
    refine nodeT_good (fun b hb => hl hT.1 hO.1 (by omega) hb) (fun b hb => hr hT.2.1 hO.2.1 (by omega) hb) l.mem_terms
      hO.2.2 (fun x y hx hy hxv _ => ?_) h2.2.2 hb
    refine opQ_spec R o hx hy fun h => ?_
    obtain ⟨σ, hσ, h3⟩ := hxv
    rw [← h3]; exact (hT.2.2 h σ hσ).1
  | seats l i hl =>
    have h1 := Form.count_le_need C l i
    have h2 := (Form.seats l i).rising hT
    refine nodeT_good (fun b hb => hl hT.1 hO.1 (h1.1.trans hR) hb)
      (fun b hb => leafT_good (i := i) hC (fun _ => rfl) (h0 i) hb) l.mem_terms hO.2.2
      (fun x y hx hy _ hyv => ?_) h2.2.2 hb
    obtain ⟨σ, hσ, h3⟩ := hyv
    have h4 : 0 < rat y := by rw [← h3]; exact hT.2.2 _ (hσ i)
    have h5 : 0 < y.1.n := by
      rcases Nat.eq_zero_or_pos y.1.n with h | h
      · simp [rat, h] at h4
      · exact h
    have h6 : y.2.n / y.1.n ≤ count C i := by
      obtain ⟨-, h7⟩ := lvl_count i (σ i) (hT.2.2 _ (hσ i))
      refine le_trans (le_of_eq ?_) h7
      have h8 : ⌊1 / rat y⌋₊ = ⌊1 / rat (lvl C i (σ i)).2⌋₊ := by rw [← h3]; rfl
      rw [rat, rat, one_div_div, one_div_div, Nat.floor_div_eq_div, Nat.floor_div_eq_div] at h8
      exact h8
    obtain ⟨h7, h8⟩ := opQ_pow hx h5 h6 (h1.2.1.trans hR) (h1.2.2.1.trans hR)
    exact ⟨h7, h8.mono h1.2.2.2⟩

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
  have h1 : PT fun x => foldG [] ((C x).2.length * (tableSize (C x) (β x) (R x) + 1) + 1)
      (turn (C x) (s x) (β x) (R x)) [] (C x).2 :=
    pt_foldG (g := fun x => turn (C x) (s x) (β x) (R x)) [] (by unfold tableSize; fun_prop) (by unfold turn; fun_prop)
      (by fun_prop) (by fun_prop)
  unfold tables
  fun_prop

/-- (helper) A name in the written bound. -/
theorem Form.mem_post {T : Form} {i : Datum} (h : i ∈ T.names) : (0, i) ∈ T.post := by
  induction T with
  | term k => simpa [Form.names, Form.post] using h
  | node o l r hl hr =>
    simp only [Form.names, List.mem_append] at h
    simp only [Form.post, List.mem_append]
    rcases h with h | h
    · exact Or.inl (hl h)
    · exact Or.inr (Or.inl (hr h))
  | seats l k hl =>
    simp only [Form.names, List.mem_append, List.mem_singleton] at h
    simp only [Form.post, List.mem_append]
    rcases h with h | rfl
    · exact Or.inl (hl h)
    · exact Or.inr (Or.inl List.mem_cons_self)

/-- (helper) -/
theorem Form.names_length (T : Form) : T.names.length ≤ T.post.length ∧ 1 ≤ T.post.length := by
  induction T with
  | term k => simp [Form.names, Form.post]
  | node o l r hl hr => simp only [Form.names, Form.post, List.length_append, List.length_singleton]; omega
  | seats l k hl => simp only [Form.names, Form.post, List.length_append, List.length_singleton]; omega

/-- (helper) -/
theorem top_lt_esize (C : Circ) (i : Datum) : top C i < esize C := by
  have h2 : esize C = esize C.1 + esize C.2 + 1 := rfl
  unfold top
  rcases lvls_mem C i with h | ⟨s, hs, -, h⟩
  · rw [h, h2]; simp
  · rw [h]
    have h1 := esize_mem hs
    have h3 : esize s = esize s.1 + esize s.2 + 1 := rfl
    have := length_lt_esize s.2
    omega

/-- (helper) The size of an entry. -/
theorem Good.esize_le {C : Circ} {c : Datum → ℕ → ℕ} {ns : List Datum} {w R b : ℕ} {T : Route Datum ℚ} {e : Entry}
    (h : Good C c ns w T b e) (hw : w ≤ R) (hns : ∀ i ∈ ns, (0, i) ∈ C.2) (hlen : ns.length ≤ C.2.length) :
    esize e ≤ 8 * R + C.2.length * (4 * esize C + 4) + 5 := by
  obtain ⟨⟨f1, f2, -⟩, hn, hs, -⟩ := h
  have e1 : esize e = esize e.1.1 + esize e.1.2 + 1 + esize e.2 + 1 := rfl
  have e2 := esize_big_le f1
  have e3 := esize_big_le f2
  have e4 : esize e.2 ≤ e.2.length * (4 * esize C + 4) + 1 := by
    refine esize_list_le (E := 4 * esize C + 3) fun p hp => ?_
    have h1 : p.1 ∈ ns := by rw [← hn]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    have h2 := esize_mem (hns _ h1)
    have h3 : esize ((0, p.1) : ℕ × Datum) = esize 0 + esize p.1 + 1 := rfl
    have h4 : esize C = esize C.1 + esize C.2 + 1 := rfl
    have h5 := top_lt_esize C p.1
    have h6 := hs p hp
    have h7 : esize p = esize p.1 + esize p.2 + 1 := rfl
    rw [h7, esize_nat]; omega
  have e5 : e.2.length ≤ C.2.length := by rw [← List.length_map (f := Prod.fst), hn]; exact hlen
  have e6 := Nat.mul_le_mul_right (4 * esize C + 4) e5
  omega

/-- (helper) The size of a table. -/
theorem table_esize {C : Circ} {c : Datum → ℕ → ℕ} {ns : List Datum} {w R β : ℕ} {T : Route Datum ℚ} {L : List Entry}
    (hL : L.length = β + 1) (h : ∀ b ≤ β, Good C c ns w T b (L.getD b noEntry)) (hw : w ≤ R)
    (hns : ∀ i ∈ ns, (0, i) ∈ C.2) (hlen : ns.length ≤ C.2.length) : esize L ≤ tableSize C β R := by
  have h1 := esize_list_le (l := L) (E := 8 * R + C.2.length * (4 * esize C + 4) + 5) fun e he => by
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 he
    have := (h b (by omega)).esize_le hw hns hlen
    rwa [List.getD_eq_getElem _ _ hb] at this
  rw [hL] at h1
  exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

/-- (helper) -/
theorem Form.table_length (C : Circ) (s : Val) (β R : ℕ) (T : Form) : (T.table C s β R).length = β + 1 := by
  cases T <;> simp [Form.table, leafT, nodeT]

/-- (helper) A pass along a part of the written bound puts its table on the stack. -/
theorem tables_run {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} (T : Form) (hT : T.Chances C)
    (hO : T.route.Once) (hR : T.need C ≤ R) (hsub : ∀ t ∈ T.post, t ∈ C.2) (st : List (List Entry))
    (hst : ∀ L ∈ st, esize L ≤ tableSize C β R) (hlen : st.length + T.post.length ≤ C.2.length) (rest : List (ℕ × Datum)) :
    foldG [] (C.2.length * (tableSize C β R + 1) + 1) (turn C s β R) st (T.post ++ rest) =
      foldG [] (C.2.length * (tableSize C β R + 1) + 1) (turn C s β R) (T.table C s β R :: st) rest := by
  have hsmall : ∀ st : List (List Entry), (∀ L ∈ st, esize L ≤ tableSize C β R) → st.length ≤ C.2.length →
      esize st ≤ C.2.length * (tableSize C β R + 1) + 1 := fun st h1 h2 =>
    (esize_list_le h1).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1)
  have htab : ∀ U : Form, U.Chances C → U.route.Once → U.need C ≤ R → (∀ t ∈ U.post, t ∈ C.2) → U.post.length ≤ C.2.length →
      esize (U.table C s β R) ≤ tableSize C β R := fun U h1 h2 h3 h4 h5 =>
    table_esize (U.table_length C s β R) (fun b hb => U.table_good hC hs h1 h2 h3 hb) h3 (fun i hi => h4 _ (U.mem_post hi))
      (U.names_length.1.trans h5)
  have hcode : ∀ o : Op, o.code ≠ 0 := fun o => by cases o <;> simp [Op.code]
  induction T generalizing st rest with
  | term i =>
    rw [Form.post, List.singleton_append, foldG_cons (hsmall st hst (by omega))]
    rfl
  | node o l r hl hr =>
    have hp : (Form.node o l r).post.length = l.post.length + r.post.length + 1 := by simp [Form.post]; omega
    have hneed : l.need C + r.need C + 1 ≤ R := hR
    have h1 := l.names_length.2
    have h2 := r.names_length.2
    have hsl : ∀ t ∈ l.post, t ∈ C.2 := fun t ht => hsub t (by simp [Form.post, ht])
    have hsr : ∀ t ∈ r.post, t ∈ C.2 := fun t ht => hsub t (by simp [Form.post, ht])
    have hLt := htab l hT.1 hO.1 (by omega) hsl (by omega)
    have hRt := htab r hT.2.1 hO.2.1 (by omega) hsr (by omega)
    have hst' : ∀ L ∈ l.table C s β R :: st, esize L ≤ tableSize C β R := fun L hL =>
      (List.mem_cons.1 hL).elim (fun h => h ▸ hLt) (hst L)
    have hst'' : ∀ L ∈ r.table C s β R :: l.table C s β R :: st, esize L ≤ tableSize C β R := fun L hL =>
      (List.mem_cons.1 hL).elim (fun h => h ▸ hRt) (hst' L)
    rw [Form.post, List.append_assoc, hl hT.1 hO.1 (by omega) hsl st hst (by omega), List.append_assoc,
      hr hT.2.1 hO.2.1 (by omega) hsr _ hst' (by rw [List.length_cons]; omega), List.singleton_append,
      foldG_cons (hsmall _ hst'' (by simp only [List.length_cons]; omega))]
    congr 1
    simp only [turn, hcode o, decide_false, Bool.false_eq_true, ite_false, List.tail_cons, List.headD_cons]
    rfl
  | seats l i hl =>
    have hp : (Form.seats l i).post.length = l.post.length + 2 := by simp [Form.post]
    have hneed := Form.count_le_need C l i
    have h1 := l.names_length.2
    have hdig : dig C i ≤ R := by
      have : (Form.seats l i).need C = (l.need C + 1) * (count C i + 1) + dig C i := rfl
      omega
    have hsl : ∀ t ∈ l.post, t ∈ C.2 := fun t ht => hsub t (by simp [Form.post, ht])
    have hsi : ∀ t ∈ (Form.term i).post, t ∈ C.2 := fun t ht => hsub t (by
      rw [Form.post, List.mem_singleton] at ht; simp [Form.post, ht])
    have hLt := htab l hT.1 hO.1 (hneed.1.trans hR) hsl (by omega)
    have hRt := htab (.term i) trivial trivial hdig hsi (by simp only [Form.post, List.length_singleton]; omega)
    have hst' : ∀ L ∈ l.table C s β R :: st, esize L ≤ tableSize C β R := fun L hL =>
      (List.mem_cons.1 hL).elim (fun h => h ▸ hLt) (hst L)
    have hst'' : ∀ L ∈ (Form.term i).table C s β R :: l.table C s β R :: st, esize L ≤ tableSize C β R := fun L hL =>
      (List.mem_cons.1 hL).elim (fun h => h ▸ hRt) (hst' L)
    rw [Form.post, List.append_assoc, hl hT.1 hO.1 (hneed.1.trans hR) hsl st hst (by omega), List.append_assoc,
      List.singleton_append, foldG_cons (hsmall _ hst' (by simp only [List.length_cons]; omega)), List.singleton_append]
    have h3 : turn C s β R (l.table C s β R :: st) (0, i) = (Form.term i).table C s β R :: l.table C s β R :: st := rfl
    rw [h3, foldG_cons (hsmall _ hst'' (by simp only [List.length_cons]; omega))]
    rfl

/-- **What the program returns.** On a circumstance whose bound, a tree in which each term appears once, is written out,
with room for its digits: a level for each term, whose cost is within the budget of `β` steps, each level's cost being
rounded down to steps, and whose bound is at most that of every configuration within it. -/
theorem tables_good {C : Circ} (hC : Proper C) {s : Val} (hs : 0 < s.2.n) {β R : ℕ} {T : Form} (hpost : C.2 = T.post)
    (hT : T.Chances C) (hO : T.route.Once) (hR : T.need C ≤ R) :
    (∀ i, choice (tables C s β R) i ≤ top C i) ∧ T.route.cost (steps C s β) (choice (tables C s β R)) ≤ β ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → T.route.cost (steps C s β) σ ≤ β → T.eval C (choice (tables C s β R)) ≤ T.eval C σ := by
  have h1 := tables_run hC hs (β := β) T hT hO hR (fun t ht => by rw [hpost]; exact ht) [] (by simp)
    (by rw [hpost]; simp) []
  have h2 := T.table_good hC hs (β := β) (R := R) hT hO hR le_rfl
  have h3 : esize [T.table C s β R] ≤ C.2.length * (tableSize C β R + 1) + 1 := by
    have h4 := table_esize (T.table_length C s β R) (fun b hb => T.table_good hC hs hT hO hR hb) hR
      (fun i hi => by rw [hpost]; exact T.mem_post hi) (by rw [hpost]; exact T.names_length.1)
    refine (esize_list_le (E := tableSize C β R) (by simpa using h4)).trans (Nat.add_le_add_right ?_ 1)
    refine Nat.mul_le_mul_right _ ?_
    rw [hpost]; exact T.names_length.2
  have h4 : tables C s β R = ((T.table C s β R).getD β noEntry).2 := by
    rw [List.append_nil, foldG_nil h3, ← hpost] at h1
    rw [tables, h1]; rfl
  rw [h4]
  obtain ⟨h5, h6, h7, h8⟩ := h2.best
  refine ⟨h5, h6, fun σ hσ hc => ?_⟩
  have h9 := h8 σ hσ hc
  rw [h7] at h9
  exact h9

/-- (definition) Whether a bound has a power in it. -/
def Form.NoPower : Form → Prop
  | .term _ => True
  | .node _ l r => l.NoPower ∧ r.NoPower
  | .seats _ _ => False

/-- (definition) Room for the digits of a bound with no power, computed from the circumstance. -/
def room (C : Circ) : ℕ := C.2.length * (esize C + 1)

/-- (helper) -/
@[fun_prop] theorem pt_room {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} (hC : PT C) : PT fun x => room (C x) := by
  unfold room; fun_prop

/-- (helper) -/
theorem dig_le (C : Circ) (i : Datum) : dig C i ≤ esize C := by
  have key : ∀ (l : List ℕ) (E : ℕ), 1 ≤ E → (∀ a ∈ l, a ≤ E) → l.foldr max 1 ≤ E := by
    intro l E h1 h
    induction l with
    | nil => exact h1
    | cons a l ih => exact max_le (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
  refine key _ _ (esize_pos _) fun a ha => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  rcases lvls_mem C i with h | ⟨s, hs, -, h⟩
  · rw [h] at hv; simp at hv
  · rw [h] at hv
    have h1 := esize_mem hv
    have h2 := esize_mem hs
    have h3 : esize s = esize s.1 + esize s.2 + 1 := rfl
    have h4 : esize C = esize C.1 + esize C.2 + 1 := rfl
    have h5 : esize v = esize v.1 + (esize v.2.1 + esize v.2.2 + 1) + 1 := rfl
    have h6 := size_lt_esize v.2.1
    have h7 := size_lt_esize v.2.2
    exact max_le (by omega) (by omega)

/-- **Where no power is used, the room for digits is computed from the circumstance.** -/
theorem Form.need_le_room {C : Circ} {T : Form} (hpost : C.2 = T.post) (hT : T.NoPower) : T.need C ≤ room C := by
  have key : ∀ T : Form, T.NoPower → T.need C ≤ T.post.length * (esize C + 1) := by
    intro T hT
    induction T with
    | term i => simp only [Form.need, Form.post, List.length_singleton]; have := dig_le C i; omega
    | node o l r hl hr =>
      have h1 := hl hT.1
      have h2 := hr hT.2
      have h3 : (Form.node o l r).post.length = l.post.length + r.post.length + 1 := by simp [Form.post]; omega
      rw [h3, add_mul, add_mul]; simp only [Form.need]; omega
    | seats l i _ => exact hT.elim
  rw [room, hpost]; exact key T hT

end Veil.AdviceCost
