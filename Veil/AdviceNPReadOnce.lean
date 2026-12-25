/-
veil: how hard the advice is, part 4: read-once routes in polynomial time, bit by bit (Proposition 10.32(e)). PROOFS,
24 December 2026.
The statements are those of statements/AdviceNPReadOnce_Statements.lean, word for word. Helper lemmas carry docstrings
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
theorem den_pos (v : Val) : 0 < den v := by unfold den; omega

/-- (helper) -/
theorem den_of_pos {n d : ℕ} (h : 0 < d) : den (⟨n⟩, ⟨d⟩) = d := by unfold den; dsimp only; omega

/-- (helper) -/
theorem toRat_nonneg (v : Val) : 0 ≤ toRat v := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- (helper) -/
theorem vle_iff (a b : Val) : vle a b = true ↔ toRat a ≤ toRat b := by
  have ha : (0 : ℚ) < den a := by exact_mod_cast den_pos a
  have hb : (0 : ℚ) < den b := by exact_mod_cast den_pos b
  rw [vle, decide_eq_true_iff, toRat, toRat, div_le_div_iff₀ ha hb, cross₁, cross₁]
  exact_mod_cast Iff.rfl

/-- **The computed operation is the operation**, `⊕` on chances. -/
theorem toRat_op (o : Op) (a b : Val) (h : o = .either → toRat a ≤ 1 ∧ toRat b ≤ 1) : toRat (o.val a b) = o.fn (toRat a) (toRat b) := by
  have ha : (0 : ℚ) < den a := by exact_mod_cast den_pos a
  have hb : (0 : ℚ) < den b := by exact_mod_cast den_pos b
  have hd := Nat.mul_pos (den_pos a) (den_pos b)
  cases o
  · simp only [Op.val, Op.fn, toRat, den_of_pos hd]; push_cast; field_simp
  · simp only [Op.val, Op.fn, toRat, den_of_pos hd, cross₁]; push_cast; field_simp
  · simp only [Op.val, Op.fn]
    split_ifs with h1
    · exact (min_eq_left ((vle_iff a b).1 h1)).symm
    · exact (min_eq_right (le_of_not_ge (mt (vle_iff a b).2 h1))).symm
  · simp only [Op.val, Op.fn]
    split_ifs with h1
    · exact (max_eq_right ((vle_iff a b).1 h1)).symm
    · exact (max_eq_left (le_of_not_ge (mt (vle_iff a b).2 h1))).symm
  · obtain ⟨h1, -⟩ := h rfl
    have h2 : a.1.val ≤ den a := by rw [toRat, div_le_one ha] at h1; exact_mod_cast h1
    have h3 : a.1.val * b.1.val ≤ cross₁ a b + cross₁ b a := by
      unfold cross₁; nlinarith [Nat.mul_le_mul_left b.1.val h2]
    simp only [Op.val, Op.fn, toRat, den_of_pos hd]
    rw [Nat.cast_sub h3]
    simp only [cross₁]; push_cast; field_simp

/-- (definition) The digits of a fraction: the more of the two numbers'. -/
def wid (v : Val) : ℕ := max (Nat.size v.1.val) (Nat.size v.2.val)

/-- (helper) -/
theorem size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- (helper) -/
theorem size_add {a b n : ℕ} (ha : Nat.size a ≤ n) (hb : Nat.size b ≤ n) : Nat.size (a + b) ≤ n + 1 := by
  rw [Nat.size_le] at *; rw [pow_succ]; omega

/-- (helper) -/
theorem size_den (v : Val) : Nat.size (den v) ≤ wid v + 1 := by
  unfold den wid
  have h1 : Nat.size (1 - v.2.val) ≤ 1 := by rw [Nat.size_le]; omega
  by_cases h : v.2.val = 0
  · rw [h]; simp
  · rw [show 1 - v.2.val = 0 by omega, add_zero]; omega

/-- **The digits add up**: an operation gives a fraction of at most the digits of the two together, and three more. -/
theorem wid_op (o : Op) (a b : Val) : wid (o.val a b) ≤ wid a + wid b + 3 := by
  have ha := size_den a
  have hb := size_den b
  have h1 : Nat.size a.1.val ≤ wid a := le_max_left _ _
  have h2 : Nat.size b.1.val ≤ wid b := le_max_left _ _
  have hd := size_mul (den a) (den b)
  have hp := size_mul a.1.val b.1.val
  have h3 : Nat.size (cross₁ a b) ≤ wid a + wid b + 1 := (size_mul _ _).trans (by omega)
  have h4 : Nat.size (cross₁ b a) ≤ wid a + wid b + 1 := (size_mul _ _).trans (by omega)
  have hs := size_add h3 h4
  cases o
  · exact max_le (hp.trans (by omega)) (hd.trans (by omega))
  · exact max_le (hs.trans (by omega)) (hd.trans (by omega))
  · simp only [Op.val]; split_ifs <;> omega
  · simp only [Op.val]; split_ifs <;> omega
  · exact max_le ((Nat.size_le_size (Nat.sub_le _ _)).trans (hs.trans (by omega))) (hd.trans (by omega))

section Programs
variable {α β : Type} [Rep α] [Rep β]

/-- (helper) -/
theorem fn_den {f : α → Val} (hf : Fn f) : Fn fun x => (⟨den (f x)⟩ : Bin) := by
  exact hf.snd.addBin ((Fn.const (⟨1⟩ : Bin)).subBin hf.snd)

/-- (helper) -/
theorem fn_cross₁ {f g : α → Val} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨cross₁ (f x) (g x)⟩ : Bin) := by
  exact hf.fst.mulBin (fn_den hg)

/-- (helper) -/
theorem fn_vle {f g : α → Val} (hf : Fn f) (hg : Fn g) : Fn fun x => vle (f x) (g x) := by
  exact (fn_cross₁ hf hg).leBin (fn_cross₁ hg hf)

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
  exact let ⟨F, hF, h⟩ := hf; ⟨F, hF, fun x => by beta_reduce; rw [← h x]; rfl⟩

/-- (helper) -/
theorem fn_left {f : α → Datum} (hf : Fn f) : Fn fun x => (f x).fst := by
  exact let ⟨_, hF, h⟩ := hf; ⟨_, InPolyTime.fst.comp hF, fun x => by beta_reduce; rw [← h x]; rfl⟩

/-- (helper) -/
theorem fn_right {f : α → Datum} (hf : Fn f) : Fn fun x => (f x).snd := by
  exact let ⟨_, hF, h⟩ := hf; ⟨_, InPolyTime.snd.comp hF, fun x => by beta_reduce; rw [← h x]; rfl⟩

/-- (helper) -/
theorem fn_op {o : α → Op} {f g : α → Val} (ho : Fn o) (hf : Fn f) (hg : Fn g) : Fn fun x => (o x).val (f x) (g x) := by
  obtain ⟨O, hO, h⟩ := ho
  obtain ⟨F, hF, h1⟩ := hf
  obtain ⟨G, hG, h2⟩ := hg
  have hl : Fn fun p : Datum × (Val × Val) => (read p.1 : List Datum).length := (fn_read Fn.id.fst).length
  have a := Fn.fst (Fn.snd (Fn.id (α := Datum × (Val × Val))))
  have b := Fn.snd (Fn.snd (Fn.id (α := Datum × (Val × Val))))
  have hd := (fn_den a).mulBin (fn_den b)
  have hc := (fn_cross₁ a b).addBin (fn_cross₁ b a)
  have hm := a.fst.mulBin b.fst
  have key : Fn fun p : Datum × (Val × Val) => (read p.1 : Op).val p.2.1 p.2.2 := by
    refine ((hl.eqNat (Fn.const 0)).ite (hm.pair hd) ((hl.eqNat (Fn.const 1)).ite (hc.pair hd) ((hl.eqNat (Fn.const 2)).ite ((fn_vle a b).ite a b)
      ((hl.eqNat (Fn.const 3)).ite ((fn_vle a b).ite b a) ((hc.subBin hm).pair hd))))).congr ?_
    rintro ⟨t, u, v⟩
    have e : (read t : List Datum).length = t.items.length := by rw [read_list, List.length_map]
    change _ = (match t.items.length with | 0 => Op.times | 1 => .plus | 2 => .least | 3 => .greatest | _ => .either).val u v
    simp only [e]
    rcases t.items.length with _ | _ | _ | _ | n <;> simp [Op.val]
  obtain ⟨K, hK, h3⟩ := key
  refine ⟨_, hK.comp (hO.pair (hF.pair hG)), fun x => ?_⟩
  beta_reduce
  rw [h3, ← h, ← h1, ← h2]; rfl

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
  have h1 := List.mem_of_mem_take h
  simp only [List.mem_filter, List.all_eq_true, decide_eq_true_iff, vle_iff] at h1
  exact ⟨h1.1.1, h1.1.2, fun e' h2 h3 => h1.2 e' ⟨h2, h3⟩⟩

/-- (helper) -/
theorem leastIn_some {b : ℕ} {cs : Table} (h : ∃ e ∈ cs, e.1 ≤ b) : ∃ e, leastIn b cs = [e] := by
  classical
  obtain ⟨e₀, h0, h1⟩ := h
  obtain ⟨e, h2, h3⟩ := Finset.exists_min_image (cs.filter fun e => decide (e.1 ≤ b)).toFinset (fun e => toRat e.2)
    ⟨e₀, List.mem_toFinset.2 (List.mem_filter.2 ⟨h0, decide_eq_true h1⟩)⟩
  have h4 : e ∈ (cs.filter fun e => decide (e.1 ≤ b)).filter fun e => (cs.filter fun e => decide (e.1 ≤ b)).all fun e' => vle e.2 e'.2 := by
    refine List.mem_filter.2 ⟨List.mem_toFinset.1 h2, List.all_eq_true.2 fun e' he' => (vle_iff _ _).2 ?_⟩
    exact h3 e' (List.mem_toFinset.2 he')
  unfold leastIn
  generalize (cs.filter fun e => decide (e.1 ≤ b)).filter _ = l at h4 ⊢
  cases l with
  | nil => exact absurd h4 List.not_mem_nil
  | cons a t => exact ⟨a, rfl⟩

/-- (helper) -/
theorem prune_sub {B : ℕ} {cs : Table} {e : ℕ × Val} (h : e ∈ prune B cs) : e ∈ cs ∧ e.1 ≤ B := by
  obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 h
  have h2 := mem_leastIn h1
  exact ⟨h2.1, h2.2.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hb))⟩

/-- (helper) -/
theorem prune_cover {B : ℕ} {cs : Table} {e : ℕ × Val} (h : e ∈ cs) (hB : e.1 ≤ B) : ∃ e' ∈ prune B cs, e'.1 ≤ e.1 ∧ toRat e'.2 ≤ toRat e.2 := by
  obtain ⟨e', h1⟩ := leastIn_some ⟨e, h, le_rfl⟩
  have h2 : e' ∈ leastIn e.1 cs := by rw [h1]; exact List.mem_singleton_self _
  have h3 := mem_leastIn h2
  exact ⟨e', List.mem_flatMap.2 ⟨e.1, List.mem_range.2 (Nat.lt_succ_of_le hB), h2⟩, h3.2.1, h3.2.2 e h le_rfl⟩

/-- (helper) -/
theorem prune_length (B : ℕ) (cs : Table) : (prune B cs).length ≤ B + 1 := by
  unfold prune
  suffices h : ∀ l : List ℕ, (l.flatMap fun b => leastIn b cs).length ≤ l.length by simpa using h (List.range (B + 1))
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 : (leastIn b cs).length ≤ 1 := List.length_take_le _ _
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- (helper) The first item of a list, as a list. -/
theorem fn_take_one {α β : Type} [Rep α] [Rep β] {l : α → List β} (hl : Fn l) : Fn fun x => (l x).take 1 := by
  obtain ⟨F, hF, h⟩ := hl
  refine ⟨_, hF.ite ((InPolyTime.fst.comp hF).pair InPolyTime.leaf) InPolyTime.leaf, fun x => ?_⟩
  beta_reduce
  rw [← h x]
  cases F x with
  | leaf => simp [read_list, items]
  | node a t => simp [read_list, items, Datum.fst]

/-- (helper) -/
theorem fn_leastIn {α : Type} [Rep α] {b : α → ℕ} {cs : α → Table} (hb : Fn b) (hc : Fn cs) : Fn fun x => leastIn (b x) (cs x) := by
  have h1 : Fn fun x => (cs x).filter fun e => decide (e.1 ≤ b x) :=
    Fn.filter (p := fun (e : ℕ × Val) x => decide (e.1 ≤ b x)) hc (Fn.id.fst.fst.le (hb.comp Fn.id.snd))
  refine fn_take_one (Fn.filter (p := fun (e : ℕ × Val) x => ((cs x).filter fun e => decide (e.1 ≤ b x)).all fun e' => vle e.2 e'.2) h1 ?_)
  exact Fn.all (p := fun (e' : ℕ × Val) (q : (ℕ × Val) × α) => vle q.1.2 e'.2) (h1.comp Fn.id.snd) (fn_vle Fn.id.snd.fst.snd Fn.id.fst.snd)

/-- (helper) -/
theorem fn_prune {α : Type} [Rep α] {B : α → ℕ} {cs : α → Table} (hB : Fn B) (hc : Fn cs) : Fn fun x => prune (B x) (cs x) := by
  exact Fn.flatMap (g := fun (b : ℕ) x => leastIn b (cs x)) (hB.add (Fn.const 1)).range (fn_leastIn Fn.id.fst (hc.comp Fn.id.snd))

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
  have hleaf : ∀ (d : Datum) (n : ℕ) (v : Val) (lv : Table), wid v ≤ n → (∀ e ∈ lv, wid e.2 ≤ n) → ∀ e ∈ leafTab B v lv, e.1 ≤ B ∧ wid e.2 ≤ n := by
    intro d n v lv h1 h2 e he
    obtain ⟨h3, h4⟩ := prune_sub he
    refine ⟨h4, ?_⟩
    rcases List.mem_cons.1 h3 with rfl | h3
    · exact h1
    · exact h2 e h3
  have hnode : ∀ (o : Op) (s t : Table) (m n : ℕ), (∀ e ∈ s, wid e.2 ≤ m) → (∀ e ∈ t, wid e.2 ≤ n) → ∀ e ∈ nodeTab B o s t, e.1 ≤ B ∧ wid e.2 ≤ m + n + 3 := by
    intro o s t m n h1 h2 e he
    obtain ⟨h3, h4⟩ := prune_sub he
    obtain ⟨a, ha, h5⟩ := List.mem_flatMap.1 h3
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h5
    exact ⟨h4, (wid_op _ _ _).trans (by have := h1 a ha; have := h2 b hb; omega)⟩
  have hval : ∀ d : Datum, wid (read d : Val) ≤ d.size := fun d =>
    max_le ((size_read_bin d.fst).trans d.size_fst_le) ((size_read_bin d.snd).trans d.size_snd_le)
  have hz : ∀ e ∈ leafTab B (read Datum.leaf) [], wid e.2 ≤ 0 := fun e he =>
    (hleaf Datum.leaf 0 _ [] (by simp [wid, read_prod, read_bin, read_list, Datum.fst, Datum.snd, items, ofBits]) (by simp) e he).2
  suffices h : (∀ e ∈ tab B (readRO T), e.1 ≤ B ∧ wid e.2 ≤ 4 * T.size) ∧ (∀ e ∈ tab B (readRO T.fst), e.1 ≤ B ∧ wid e.2 ≤ 4 * T.fst.size) ∧
      ∀ e ∈ tab B (readRO T.snd), e.1 ≤ B ∧ wid e.2 ≤ 4 * T.snd.size from h.1
  induction T with
  | leaf =>
    have h : ∀ e ∈ tab B (readRO Datum.leaf), e.1 ≤ B ∧ wid e.2 ≤ 4 * Datum.leaf.size := fun e he =>
      ⟨(prune_sub he).2, (hz e he).trans (Nat.zero_le _)⟩
    exact ⟨h, h, h⟩
  | node a b ha hb =>
    refine ⟨?_, ha.1, hb.1⟩
    cases a with
    | leaf =>
      have h1 := b.size_snd_le
      have h2 := b.snd.size_fst_le
      have h3 := b.snd.size_snd_le
      refine hleaf b _ _ _ ((hval _).trans (by simp only [Datum.size]; omega)) fun e he => ?_
      rw [read_list] at he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      have h4 := size_item_le hy
      have h5 := y.size_snd_le
      exact (hval y.snd).trans (by simp only [Datum.size]; omega)
    | node s t =>
      cases b with
      | leaf => exact fun e he => (hnode _ _ _ 0 0 hz hz e he).imp id fun h => h.trans (by simp only [Datum.size]; omega)
      | node l r =>
        exact fun e he => (hnode _ _ _ _ _ (fun e he => (hb.2.1 e he).2) (fun e he => (hb.2.2 e he).2) e he).imp id fun h =>
          h.trans (by simp only [Datum.size, Datum.fst, Datum.snd]; omega)

/-- (helper) -/
theorem tab_length (B : ℕ) (R : RO) : (tab B R).length ≤ B + 1 := by cases R <;> exact prune_length _ _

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
  refine fn_prune hB (Fn.flatMap (g := fun (a : ℕ × Val) x => (t x).map fun b => (a.1 + b.1, (o x).val a.2 b.2)) hs ?_)
  refine Fn.map (g := fun (b : ℕ × Val) (q : (ℕ × Val) × α) => (q.1.1 + b.1, (o q.2).val q.1.2 b.2)) (ht.comp Fn.id.snd) ?_
  exact (Fn.id.snd.fst.fst.add Fn.id.fst.fst).pair (fn_op (ho.comp Fn.id.snd.snd) Fn.id.snd.fst.snd Fn.id.fst.snd)

/-- (helper) -/
theorem fn_step : Fn step := by
  have hT := Fn.fst (Fn.id (α := Datum × ((Carried × Carried) × ℕ)))
  have h1 : Fn stepTab := by
    refine ((fn_left hT).eqTree (Fn.const _)).ite ?_ (fn_nodeTab Fn.id.snd.snd (fn_read (fn_right (fn_left hT))) Fn.id.snd.fst.snd.snd.fst Fn.id.snd.fst.snd.snd.snd)
    exact fn_prune Fn.id.snd.snd (((Fn.const 0).pair (fn_read (fn_left (fn_right (fn_right hT))))).cons (fn_read (fn_right (fn_right (fn_right hT)))))
  exact h1.pair ((hT.eqTree (Fn.const _)).ite (h1.pair h1) (Fn.id.snd.fst.fst.fst.pair Fn.id.snd.fst.snd.fst))

/-- (helper) The recursion carries what it should. -/
theorem trec_step (c T : Datum) : trec (fun y => enc (step (read y))) c T = enc (carry (read c) T) := by
  have key : ∀ (T : Datum) (u v : Datum), (T = Datum.leaf → u = Datum.leaf ∧ v = Datum.leaf) →
      (∀ a b, T = node a b → u = enc (carry (read c) a) ∧ v = enc (carry (read c) b)) →
        step (read (node T (node (node u v) c))) = carry (read c) T := by
    intro T u v h1 h2
    have e : (read (node T (node (node u v) c)) : Datum × ((Carried × Carried) × ℕ)) = (T, ((read u, read v), read c)) := rfl
    rw [e]
    cases T with
    | leaf => simp [step, stepTab, carry, Datum.fst, Datum.snd, readRO, tab, read_list, items]
    | node a b =>
      obtain ⟨rfl, rfl⟩ := h2 a b rfl
      rw [read_enc, read_enc]
      have h3 : stepTab (node a b, ((carry (read c) a, carry (read c) b), read c)) = tab (read c) (readRO (node a b)) := by
        cases a with
        | leaf => simp [stepTab, Datum.fst, Datum.snd, readRO, tab]
        | node s t => cases b <;> simp [stepTab, Datum.fst, Datum.snd, readRO, tab, carry]
      rw [step, h3]
      simp [carry, Datum.fst, Datum.snd]
  induction T with
  | leaf => rw [trec, key _ _ _ (fun _ => ⟨rfl, rfl⟩) (fun a b h => by cases h)]
  | node a b ha hb => rw [trec, ha, hb, key _ _ _ (fun h => by cases h) (fun a' b' h => by obtain ⟨rfl, rfl⟩ := Datum.node.inj h; exact ⟨rfl, rfl⟩)]

/-- **The options at a route are made in polynomial time.** -/
theorem fn_tab : Fn fun p : RO × ℕ => tab p.2 p.1 := by
  have hB : PolyBdd fun x => (read x.snd : ℕ) := nat_bdd (α := RO × ℕ) Fn.id.snd
  have hs : PolyBdd fun x => x.fst.size := InPolyTime.fst.size
  have h := InPolyTime.tree (raw fn_step) InPolyTime.fst InPolyTime.snd
    (N := fun x => 3 * (((read x.snd : ℕ) + 1) * ((2 * (read x.snd : ℕ) + 1) + (2 * (4 * (4 * x.fst.size) + 1) + 1) + 1 + 1) + 1) + 2)
    (((PolyBdd.const 3).mul (((hB.add (PolyBdd.const 1)).mul (((((((PolyBdd.const 2).mul hB).add (PolyBdd.const 1)).add
      (((PolyBdd.const 2).mul (((PolyBdd.const 4).mul ((PolyBdd.const 4).mul hs)).add (PolyBdd.const 1))).add (PolyBdd.const 1))).add
        (PolyBdd.const 1)).add (PolyBdd.const 1)))).add (PolyBdd.const 1))).add (PolyBdd.const 2)) fun x T hT => ?_
  · refine fn_of_raw (InPolyTime.fst.comp h) fun x => ?_
    rw [trec_step]
    exact read_enc (tab (read x.snd) (readRO x.fst))
  · rw [trec_step]
    have h1 : ∀ T : Datum, T.size ≤ x.fst.size → (enc (tab (read x.snd) (readRO T))).size ≤
        ((read x.snd : ℕ) + 1) * ((2 * (read x.snd : ℕ) + 1) + (2 * (4 * (4 * x.fst.size) + 1) + 1) + 1 + 1) + 1 := by
      intro T hT
      refine (size_enc_list _ ((2 * (read x.snd : ℕ) + 1) + (2 * (4 * (4 * x.fst.size) + 1) + 1) + 1) fun e he => ?_).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (tab_length _ _)) 1)
      obtain ⟨h2, h3⟩ := tab_small _ _ e he
      obtain ⟨k, u, v⟩ := e
      have h4 := size_enc_nat k
      have h5 := size_enc_bin u
      have h6 := size_enc_bin v
      have h7 : Nat.size u.val ≤ wid (u, v) := le_max_left _ _
      have h8 : Nat.size v.val ≤ wid (u, v) := le_max_right _ _
      simp only [enc_pair, Datum.size] at h2 h3 ⊢
      omega
    have h2 := h1 T hT
    have h3 := h1 T.fst (T.size_fst_le.trans hT)
    have h4 := h1 T.snd (T.size_snd_le.trans hT)
    simp only [carry, enc_pair, Datum.size]
    omega

/-- **The least values within every budget up to `B` are made in polynomial time.** -/
theorem fn_answer : Fn answer := by
  refine Fn.map (g := fun (b : ℕ) (p : RO × ℕ) => ((leastIn b (tab p.2 p.1)).headD (read Datum.leaf)).2) (Fn.id.snd.add (Fn.const 1)).range ?_
  exact (Fn.headRead (fn_leastIn Fn.id.fst (fn_tab.comp Fn.id.snd))).snd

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
  cases o
  · exact mul_nonneg hx hy
  · exact add_nonneg hx hy
  · exact le_min hx hy
  · exact le_max_of_le_left hx
  · have := h rfl; simp only [Op.fn]; nlinarith [mul_nonneg hx (sub_nonneg.2 this.2)]

/-- **Every operation of a node is nondecreasing in each argument**, on values at least `0`, and `⊕` on chances. -/
theorem fn_mono (o : Op) {x x' y y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ x') (h2 : y ≤ y') (h : o = .either → x' ≤ 1 ∧ y' ≤ 1) :
    o.fn x y ≤ o.fn x' y' := by
  cases o
  · exact mul_le_mul h1 h2 hy (hx.trans h1)
  · exact add_le_add h1 h2
  · exact min_le_min h1 h2
  · exact max_le_max h1 h2
  · obtain ⟨h3, h4⟩ := h rfl
    simp only [Op.fn]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h2.trans h4)), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

/-- (helper) -/
theorem reach_nonneg {R : RO} (hR : Proper R) {k : ℕ} {q : ℚ} (h : Reach R k q) : 0 ≤ q := by
  induction R generalizing k q with
  | leaf i v lv =>
    rcases h with ⟨-, rfl⟩ | ⟨e, -, -, rfl⟩ <;> exact toRat_nonneg _
  | node o l r hl hr =>
    obtain ⟨k₁, q₁, k₂, q₂, h1, h2, -, rfl⟩ := h
    exact fn_nonneg o (hl hR.1 h1) (hr hR.2.1 h2) fun h => ⟨(hR.2.2 h).1 _ _ h1, (hR.2.2 h).2 _ _ h2⟩

/-- **Every option kept is a choice of levels.** -/
theorem tab_sound (B : ℕ) {R : RO} (hR : Proper R) : ∀ e ∈ tab B R, Reach R e.1 (toRat e.2) := by
  induction R with
  | leaf i v lv =>
    intro e he
    rcases List.mem_cons.1 (prune_sub he).1 with rfl | h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨e, h, rfl, rfl⟩
  | node o l r hl hr =>
    intro e he
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 (prune_sub he).1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have h1 := hl hR.1 a ha
    have h2 := hr hR.2.1 b hb
    exact ⟨_, _, _, _, h1, h2, rfl, toRat_op o _ _ fun h => ⟨(hR.2.2 h).1 _ _ h1, (hR.2.2 h).2 _ _ h2⟩⟩

/-- **Every choice of levels within `B` is matched by an option kept**, no dearer and with no larger value. -/
theorem tab_complete (B : ℕ) {R : RO} (hR : Proper R) {k : ℕ} {q : ℚ} (h : Reach R k q) (hk : k ≤ B) :
    ∃ e ∈ tab B R, e.1 ≤ k ∧ toRat e.2 ≤ q := by
  induction R generalizing k q with
  | leaf i v lv =>
    have h1 : ∃ e ∈ (0, v) :: lv, k = e.1 ∧ q = toRat e.2 := by
      rcases h with ⟨h1, h2⟩ | ⟨e, he, h⟩
      · exact ⟨_, List.mem_cons_self, h1, h2⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    obtain ⟨e, he, rfl, rfl⟩ := h1
    exact prune_cover he hk
  | node o l r hl hr =>
    obtain ⟨k₁, q₁, k₂, q₂, h1, h2, rfl, rfl⟩ := h
    obtain ⟨a, ha, h3, h4⟩ := hl hR.1 h1 (by omega)
    obtain ⟨b, hb, h5, h6⟩ := hr hR.2.1 h2 (by omega)
    have ha' := tab_sound B hR.1 a ha
    have hb' := tab_sound B hR.2.1 b hb
    have h7 : (a.1 + b.1, o.val a.2 b.2) ∈ (tab B l).flatMap fun a => (tab B r).map fun b => (a.1 + b.1, o.val a.2 b.2) :=
      List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩
    obtain ⟨e, he, h8, h9⟩ := prune_cover (B := B) h7 (by dsimp only; omega)
    refine ⟨e, he, by dsimp only at h8; omega, h9.trans ?_⟩
    dsimp only
    rw [toRat_op o _ _ fun h => ⟨(hR.2.2 h).1 _ _ ha', (hR.2.2 h).2 _ _ hb'⟩]
    exact fn_mono o (toRat_nonneg _) (toRat_nonneg _) h4 h6 fun h => ⟨(hR.2.2 h).1 _ _ h1, (hR.2.2 h).2 _ _ h2⟩

/-- (helper) Every route has a value at cost `0`. -/
theorem reach_zero (R : RO) : ∃ q, Reach R 0 q := by
  induction R with
  | leaf i v lv => exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  | node o l r hl hr =>
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    exact ⟨_, _, _, _, _, ha, hb, rfl, rfl⟩

/-- **The answer is right**: `B + 1` values, the one at `b` the least that a choice of levels within `b` gives. -/
theorem answer_right {R : RO} (hR : Proper R) (B : ℕ) : (answer (R, B)).length = B + 1 ∧
    ∀ b ≤ B, ∃ v, (answer (R, B))[b]? = some v ∧ IsLeast {q | ∃ k ≤ b, Reach R k q} (toRat v) := by
  refine ⟨by simp [answer], fun b hb => ⟨((leastIn b (tab B R)).headD (read Datum.leaf)).2, ?_, ?_⟩⟩
  · simp [answer, List.getElem?_range (Nat.lt_succ_of_le hb)]
  · obtain ⟨q₀, h0⟩ := reach_zero R
    obtain ⟨e₀, h1, h2, -⟩ := tab_complete B hR h0 (Nat.zero_le _)
    obtain ⟨e, he⟩ := leastIn_some (b := b) ⟨e₀, h1, by omega⟩
    have h3 : e ∈ leastIn b (tab B R) := by rw [he]; exact List.mem_singleton_self _
    obtain ⟨h4, h5, h6⟩ := mem_leastIn h3
    rw [he, List.headD_cons]
    refine ⟨⟨e.1, h5, tab_sound B hR e h4⟩, ?_⟩
    rintro q ⟨k, hk, h⟩
    obtain ⟨e', h7, h8, h9⟩ := tab_complete B hR h (hk.trans hb)
    exact (h6 e' h7 (h8.trans hk)).trans h9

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
  induction R with
  | leaf j v lv => simp [RO.route, Route.terms, RO.leaves]
  | node o l r hl hr => simp [RO.route, Route.terms, RO.leaves, hl, hr, exists_or]

/-- (helper) Where each term appears once, what a route lists for a term is what its leaf has. -/
theorem own_eq {R : RO} (h : R.route.Once) {i : Datum} {p : Val × Table} (hi : (i, p) ∈ R.leaves) : R.own i = p := by
  have key : ∀ R : RO, R.route.Once → ∀ i p q, (i, p) ∈ R.leaves → (i, q) ∈ R.leaves → p = q := by
    intro R
    induction R with
    | leaf j v lv => intro _ i p q h1 h2; simp only [RO.leaves, List.mem_singleton, Prod.mk.injEq] at h1 h2; exact h1.2.trans h2.2.symm
    | node o l r hl hr =>
      intro h i p q h1 h2
      have hd := Finset.disjoint_left.1 h.2.2
      rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
      · exact hl h.1 i p q h1 h2
      · exact absurd ((mem_terms r i).2 ⟨_, h2⟩) (hd ((mem_terms l i).2 ⟨_, h1⟩))
      · exact absurd ((mem_terms r i).2 ⟨_, h1⟩) (hd ((mem_terms l i).2 ⟨_, h2⟩))
      · exact hr h.2.1 i p q h1 h2
  unfold RO.own
  cases h1 : R.leaves.find? fun a => decide (a.1 = i) with
  | none => exact absurd (List.find?_eq_none.1 h1 _ hi) (by simp)
  | some a =>
    have h2 := List.mem_of_find?_eq_some h1
    have h3 : a.1 = i := by simpa using List.find?_some h1
    obtain ⟨j, q⟩ := a
    obtain rfl : j = i := h3
    exact key R h _ _ _ h2 hi

/-- (helper) The choices of levels of `Veil.StepCounts` reach what `Reach` says. -/
theorem reach_iff_of {R : RO} (h : R.route.Once) {m : Datum → ℕ} {c : Datum → ℕ → ℕ} {x : Datum → ℕ → ℚ}
    (hag : ∀ i p, (i, p) ∈ R.leaves → m i = p.2.length ∧ ∀ j, c i j = (optAt p j).1 ∧ x i j = toRat (optAt p j).2) (k : ℕ) (q : ℚ) :
    Reach R k q ↔ ∃ σ : Datum → ℕ, (∀ i, σ i ≤ m i) ∧ R.route.cost c σ = k ∧ R.route.eval x σ = q := by
  induction R generalizing k q with
  | leaf i v lv =>
    obtain ⟨h1, h2⟩ := hag i (v, lv) (List.mem_singleton_self _)
    simp only [RO.route, Route.cost, Route.terms, Finset.sum_singleton, Route.eval]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
      · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, (h2 0).1, (h2 0).2⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
        refine ⟨Function.update (fun _ => 0) i (j + 1), fun i' => ?_, ?_, ?_⟩
        · by_cases hi : i' = i
          · subst hi; rw [Function.update_self, h1]; exact hj
          · rw [Function.update_of_ne hi]; exact Nat.zero_le _
        · rw [Function.update_self, (h2 _).1]; simp [optAt, hj]
        · rw [Function.update_self, (h2 _).2]; simp [optAt, hj]
    · rintro ⟨σ, hσ, rfl, rfl⟩
      rw [(h2 _).1, (h2 _).2]
      have h3 := hσ i
      rw [h1] at h3
      cases h4 : σ i with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ j =>
        have h5 : j < lv.length := by rw [h4] at h3; exact h3
        exact Or.inr ⟨lv[j], List.getElem_mem h5, by simp [optAt, h5], by simp [optAt, h5]⟩
  | node o l r hl hr =>
    obtain ⟨h1, h2, hd⟩ := h
    have hcost : ∀ σ, (RO.node o l r).route.cost c σ = l.route.cost c σ + r.route.cost c σ := fun σ => by
      simp only [Route.cost, RO.route, Route.terms]; exact sum_union hd
    have hl := hl h1 fun i p hi => hag i p (List.mem_append_left _ hi)
    have hr := hr h2 fun i p hi => hag i p (List.mem_append_right _ hi)
    constructor
    · rintro ⟨k₁, q₁, k₂, q₂, h3, h4, rfl, rfl⟩
      obtain ⟨σ, s1, rfl, rfl⟩ := (hl _ _).1 h3
      obtain ⟨τ, t1, rfl, rfl⟩ := (hr _ _).1 h4
      have e1 : ∀ i ∈ l.route.terms, (if i ∈ l.route.terms then σ i else τ i) = σ i := fun i hi => by simp [hi]
      have e2 : ∀ i ∈ r.route.terms, (if i ∈ l.route.terms then σ i else τ i) = τ i := fun i hi => by simp [disjoint_right.1 hd hi]
      refine ⟨fun i => if i ∈ l.route.terms then σ i else τ i, fun i => ?_, ?_, ?_⟩
      · dsimp only; split_ifs
        · exact s1 i
        · exact t1 i
      · rw [hcost]
        congr 1
        · exact sum_congr rfl fun i hi => by dsimp only; rw [e1 i hi]
        · exact sum_congr rfl fun i hi => by dsimp only; rw [e2 i hi]
      · simp only [RO.route, Route.eval]
        rw [l.route.eval_congr x e1, r.route.eval_congr x e2]
    · rintro ⟨σ, s1, rfl, rfl⟩
      exact ⟨_, _, _, _, (hl _ _).2 ⟨σ, s1, rfl, rfl⟩, (hr _ _).2 ⟨σ, s1, rfl, rfl⟩, hcost σ, rfl⟩

/-- **A route's choices of levels, as `Veil.StepCounts` counts and values them.** -/
theorem reach_iff {R : RO} (h : R.route.Once) (k : ℕ) (q : ℚ) :
    Reach R k q ↔ ∃ σ : Datum → ℕ, (∀ i, σ i ≤ R.levels i) ∧ R.route.cost R.price σ = k ∧ R.route.eval R.term σ = q := by
  exact reach_iff_of h (fun i p hi => by simp [RO.levels, RO.price, RO.term, own_eq h hi]) k q

/-- **Proposition 10.32(e), in polynomial time.** One map, computed in polynomial time in the size of its input, digits counted, gives
for each route in which each term appears once, with nodes `x y`, `x + y`, the least, the greatest, and `⊕` on chances, with a
safeguard of its own for each term, at levels of whole cost written in unary, and with values that are fractions in binary, and for
each budget `B` in unary: the least value of the route within each budget `b ≤ B`. -/
theorem readOnce_inPolyTime : ∃ f : RO × ℕ → List Val, Fn f ∧ ∀ (R : RO) (B : ℕ), R.route.Once → Proper R →
    (f (R, B)).length = B + 1 ∧ ∀ b ≤ B, ∃ v, (f (R, B))[b]? = some v ∧
      IsLeast (R.route.eval R.term '' {σ | (∀ i, σ i ≤ R.levels i) ∧ R.route.cost R.price σ ≤ b}) (toRat v) := by
  refine ⟨answer, fn_answer, fun R B h1 hR => ⟨(answer_right hR B).1, fun b hb => ?_⟩⟩
  obtain ⟨v, h2, h3⟩ := (answer_right hR B).2 b hb
  refine ⟨v, h2, ?_⟩
  convert h3 using 1
  ext q
  constructor
  · rintro ⟨σ, ⟨h4, h5⟩, rfl⟩; exact ⟨_, h5, (reach_iff h1 _ _).2 ⟨σ, h4, rfl, rfl⟩⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨σ, h4, rfl, rfl⟩ := (reach_iff h1 _ _).1 h
    exact ⟨σ, ⟨h4, hk⟩, rfl⟩

/-- (helper) -/
theorem rising_of {R : RO} (h : R.route.Once) (hR : Proper R) {m : Datum → ℕ} {c : Datum → ℕ → ℕ} {x : Datum → ℕ → ℚ}
    (hag : ∀ i p, (i, p) ∈ R.leaves → m i = p.2.length ∧ ∀ j, c i j = (optAt p j).1 ∧ x i j = toRat (optAt p j).2) : R.route.Rising m x := by
  induction R with
  | leaf i v lv => trivial
  | node o l r hl hr =>
    have gl := fun i p hi => hag i p (List.mem_append_left _ hi)
    have gr := fun i p hi => hag i p (List.mem_append_right _ hi)
    refine ⟨hl h.1 hR.1 gl, hr h.2.1 hR.2.1 gr, ?_⟩
    have kl : ∀ a ∈ l.route.values m x, ∃ k, Reach l k a := by
      rintro a ⟨σ, h1, h2⟩; exact ⟨_, (reach_iff_of h.1 gl _ _).2 ⟨σ, h1, rfl, h2⟩⟩
    have kr : ∀ a ∈ r.route.values m x, ∃ k, Reach r k a := by
      rintro a ⟨σ, h1, h2⟩; exact ⟨_, (reach_iff_of h.2.1 gr _ _).2 ⟨σ, h1, rfl, h2⟩⟩
    intro a ha a' ha' b hb b' hb' h1 h2
    obtain ⟨_, ha⟩ := kl a ha
    obtain ⟨_, ha'⟩ := kl a' ha'
    obtain ⟨_, hb⟩ := kr b hb
    obtain ⟨_, hb'⟩ := kr b' hb'
    exact fn_mono o (reach_nonneg hR.1 ha) (reach_nonneg hR.2.1 hb) h1 h2 fun h => ⟨(hR.2.2 h).1 _ _ ha', (hR.2.2 h).2 _ _ hb'⟩

/-- **These are the values that the program of `Veil.StepCounts` finds**, whose steps it counts there: `(answer (R, B))[b]` is the
value in the entry for `b` of `Route.table`. -/
theorem readOnce_table {R : RO} (h : R.route.Once) (hR : Proper R) (e q B : ℕ) : ∀ b ≤ B, ∃ v, (answer (R, B))[b]? = some v ∧
    toRat v = ((R.route.table e q R.levels R.price R.term B).val b).1 := by
  intro b hb
  obtain ⟨v, h1, h2⟩ := (answer_right hR B).2 b hb
  refine ⟨v, h1, h2.unique ?_⟩
  have h3 := (Route.table_least e q R.levels R.price R.term B (fun i => rfl)).1 R.route h (rising_of h hR (c := R.price) (fun i p hi => by
    simp [RO.levels, RO.price, RO.term, own_eq h hi])) b hb
  convert h3 using 1
  ext q
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨σ, h4, rfl, rfl⟩ := (reach_iff (by assumption) _ _).1 h
    exact ⟨σ, ⟨h4, hk⟩, rfl⟩
  · rintro ⟨σ, ⟨h4, h5⟩, rfl⟩; exact ⟨_, h5, (reach_iff (by assumption) _ _).2 ⟨σ, h4, rfl, rfl⟩⟩

/-! ## 7. Powers -/

/-- (helper) A polynomial falls below `2 ^ n`. -/
theorem poly_lt_two_pow (P : Polynomial ℕ) : ∃ n, P.eval (2 * n + 1) < 2 ^ n := by
  have h1 : ∃ C d : ℕ, ∀ m, P.eval m ≤ C * (m + 1) ^ d := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨C, d, h⟩ := hp
      obtain ⟨C', d', h'⟩ := hq
      refine ⟨C + C', d + d', fun m => ?_⟩
      rw [Polynomial.eval_add, add_mul]
      have e : ∀ {a b : ℕ}, a ≤ b → (m + 1) ^ a ≤ (m + 1) ^ b := fun h => Nat.pow_le_pow_right (Nat.succ_pos m) h
      exact Nat.add_le_add ((h m).trans (Nat.mul_le_mul_left _ (e (by omega)))) ((h' m).trans (Nat.mul_le_mul_left _ (e (by omega))))
    | monomial n a => exact ⟨a, n, fun m => by rw [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) n)⟩
  obtain ⟨C, d, h⟩ := h1
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (C * 2 ^ (d + 1) + 1) by positivity))
  obtain ⟨m, h4, h5⟩ := (h3.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨n, (h _).trans_lt ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h4
  have h6 : (((n + 1) ^ d * (C * 2 ^ (d + 1) + 1) : ℕ) : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by push_cast at h4 ⊢; linarith
  have h7 : (n + 1) ^ d * (C * 2 ^ (d + 1) + 1) < 2 ^ (n + 1) := by exact_mod_cast h6
  have h8 : (2 * n + 1 + 1) ^ d = 2 ^ d * (n + 1) ^ d := by rw [← mul_pow]; ring
  rw [h8]
  have h9 : 2 * (C * (2 ^ d * (n + 1) ^ d)) ≤ (n + 1) ^ d * (C * 2 ^ (d + 1) + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le ((n + 1) ^ d)]
  have h10 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- **With powers the values cannot be written down in polynomial time (a limit of Proposition 10.32(e)).** Square `1/2`, and square what
comes out, `n` times in all: a read-once route of `n` powers `ρ ^ 2`, one on top of the other, its counts terms at `2`. No
polynomial-time map gives its value as a fraction, for every `n` in unary: the number below the line has more than `2 ^ n`
digits. -/
theorem power_not_written : ¬ ∃ f : ℕ → Val, Fn f ∧ ∀ n, toRat (f n) = (fun ρ : ℚ => ρ ^ 2)^[n] (1 / 2) := by
  rintro ⟨f, hf, h⟩
  have h0 : ∀ n, (fun ρ : ℚ => ρ ^ 2)^[n] (1 / 2) = (1 / 2) ^ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]
  obtain ⟨P, hP⟩ := bin_bdd (fn_den hf)
  obtain ⟨n, hn⟩ := poly_lt_two_pow P
  have h1 := hP (enc n)
  beta_reduce at h1
  rw [read_enc, size_enc_nat] at h1
  change Nat.size (den (f n)) ≤ _ at h1
  have h2 := h n
  rw [h0, toRat, one_div, inv_pow, div_eq_iff (by exact_mod_cast (den_pos (f n)).ne'), eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h2
  have h3 : den (f n) = 2 ^ 2 ^ n * (f n).1.val := by exact_mod_cast h2
  have h4 : 0 < (f n).1.val := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h3; exact (den_pos _).ne' h3
  have h5 : 2 ^ 2 ^ n ≤ den (f n) := by rw [h3]; exact Nat.le_mul_of_pos_right _ h4
  have h6 : 2 ^ n < Nat.size (den (f n)) := Nat.lt_size.2 h5
  omega

end Veil.AdviceNPReadOnce
