/-
veil: how hard the advice is, part 1: passes along typed lists, a recursion over a tree, and whole numbers in binary, all
in polynomial time (for Proposition 10.32). PROOFS, 24 December 2026.
The statements are those of statements/AdviceNPTools_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime

/-!
# Veil.AdviceNPTools: more programs that run in polynomial time

`Veil.PolyTime` has whole numbers in unary. The advice's costs, budgets, and chances are numbers in binary, so this
module adds, over the same programs and the same count of steps:

1. `Canon`: a type whose values have one chosen tree each, which is found in polynomial time from any tree that reads
   as the value. So the size of what is carried along a loop depends on the value alone.
2. `Fn.foldl`: a pass along a list with a typed state whose chosen tree stays of polynomial size.
3. `InPolyTime.tree`: a recursion over a tree (`trec`), whose results at the subtrees stay of polynomial size.
4. `Bin`: whole numbers in binary, with their sum, difference, product, and comparison (`Fn.addBin`, `subBin`, `mulBin`,
   `leBin`), the sum of a list (`Fn.sumBin`), and the binary form of a number in unary (`Fn.toBin`).

Nothing is assumed: each is a program of `Veil.PolyTime`, and its steps are bounded there.
-/

open Veil.PolyTime Veil.PolyTime.Datum

namespace Veil.AdviceNPTools

/-! ## 1. One chosen tree for each value -/

/-- (helper) -/
theorem ofItems_items (x : Datum) : ofItems x.items = x := by
  induction x with
  | leaf => rfl
  | node h t _ ih => simp [items, ofItems, ih]

/-- (helper) A map made of each item of a list is made in polynomial time, the list being the very tree. -/
theorem mapItems {g : Datum → Datum} (hg : InPolyTime g) : InPolyTime fun x => ofItems (x.items.map g) := by
  obtain ⟨F, hF, h⟩ := InPolyTime.flatMap (a := fun x => x) (c := fun _ => Datum.leaf) (g := fun y => node (g y.fst) Datum.leaf)
    InPolyTime.id InPolyTime.leaf ((hg.comp InPolyTime.fst).pair InPolyTime.leaf)
  refine hF.congr fun x => ?_
  rw [← ofItems_items (F x), h]
  congr 1
  induction x.items with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, ih]; rfl

/-- (definition) **One chosen tree for each value**, found in polynomial time from any tree that reads as the value. -/
class Canon (α : Type) [Rep α] where
  /-- the tree chosen for a value -/
  enc : α → Datum
  /-- it reads as the value -/
  read_enc : ∀ a, read (enc a) = a
  /-- it is found in polynomial time -/
  poly : InPolyTime fun x => enc (read x : α)

export Canon (enc read_enc)

instance : Canon Datum := ⟨fun x => x, fun _ => rfl, InPolyTime.id⟩

instance : Canon Bool := ⟨fun b => if b = true then yes else Datum.leaf, fun b => by cases b <;> simp [read_bool, yes],
  (InPolyTime.id.ite (InPolyTime.const yes) InPolyTime.leaf).congr fun x => by
    by_cases h : x = Datum.leaf <;> simp [read_bool, h]⟩

instance : Canon ℕ := ⟨fun n => ofItems (List.replicate n Datum.leaf), fun n => by simp [read_nat],
  (mapItems InPolyTime.leaf).congr fun x => by simp [read_nat]⟩

instance {α β : Type} [Rep α] [Rep β] [Canon α] [Canon β] : Canon (α × β) :=
  ⟨fun p => node (enc p.1) (enc p.2), fun p => by simp [read_prod, Datum.fst, Datum.snd, read_enc],
    ((Canon.poly (α := α)).comp InPolyTime.fst).pair ((Canon.poly (α := β)).comp InPolyTime.snd)⟩

instance {α : Type} [Rep α] [Canon α] : Canon (List α) :=
  ⟨fun l => ofItems (l.map enc), fun l => by simp [read_list, Function.comp_def, read_enc],
    (mapItems (Canon.poly (α := α))).congr fun x => by simp [read_list, Function.comp_def]⟩

/-- (helper) -/
theorem enc_pair {α β : Type} [Rep α] [Rep β] [Canon α] [Canon β] (a : α) (b : β) : enc (a, b) = node (enc a) (enc b) := by
  exact rfl

/-- (helper) -/
theorem enc_list {α : Type} [Rep α] [Canon α] (l : List α) : enc l = ofItems (l.map enc) := by
  exact rfl

/-- (helper) -/
theorem size_enc_nat (n : ℕ) : (enc n).size = 2 * n + 1 := by
  change (ofItems (List.replicate n Datum.leaf)).size = _
  rw [size_eq_items, items_ofItems]
  simp [Datum.size]; omega

/-- (helper) -/
theorem size_enc_bool (b : Bool) : (enc b).size ≤ 3 := by
  change (if b = true then yes else Datum.leaf).size ≤ 3
  cases b <;> simp [yes, Datum.size]

/-- (helper) A list of `n` values of size at most `m` each. -/
theorem size_enc_list {α : Type} [Rep α] [Canon α] (l : List α) (m : ℕ) (h : ∀ a ∈ l, (enc a).size ≤ m) :
    (enc l).size ≤ l.length * (m + 1) + 1 := by
  rw [enc_list, size_eq_items, items_ofItems, List.map_map]
  refine Nat.add_le_add_right ?_ 1
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply, Nat.succ_mul] at h2 ⊢
    omega

variable {α β γ σ : Type} [Rep α] [Rep β] [Rep γ] [Rep σ]

/-- (helper) A map on values, giving the chosen tree of the result. -/
theorem raw [Canon β] {f : α → β} (hf : Fn f) : InPolyTime fun x => enc (f (read x)) := by
  exact let ⟨_, hF, h⟩ := hf; ((Canon.poly (α := β)).comp hF).congr fun x => by rw [h]

/-- (helper) -/
theorem fn_of_raw {f : α → β} {F : Datum → Datum} (hF : InPolyTime F) (h : ∀ x, read (F x) = f (read x)) : Fn f := by
  exact ⟨F, hF, h⟩

/-- (helper) The number of items of a list made in polynomial time. -/
theorem length_bdd {l : α → List β} (hl : Fn l) : PolyBdd fun x => (l (read x)).length := by
  obtain ⟨F, hF, h⟩ := hl
  refine hF.size.of_le fun x => ?_
  rw [← h, read_list, List.length_map]
  exact (length_items_lt _).le

/-- (helper) -/
theorem nat_bdd {n : α → ℕ} (hn : Fn n) : PolyBdd fun x => n (read x) := by
  obtain ⟨F, hF, h⟩ := hn
  refine hF.size.of_le fun x => ?_
  rw [← h, read_nat]
  exact (length_items_lt _).le

/-- **A pass along a list whose typed state stays of polynomial size runs in polynomial time.** -/
theorem fn_foldl [Canon σ] {l : γ → List α} {s : γ → σ} {g : σ → α → γ → σ} (hl : Fn l) (hs : Fn s)
    (hg : Fn fun p : σ × (α × γ) => g p.1 p.2.1 p.2.2) {M : Datum → ℕ} (hM : PolyBdd M)
    (h : ∀ x k, (enc (((l (read x)).take k).foldl (fun s a => g s a (read x)) (s (read x)))).size ≤ M x) :
    Fn fun x => (l x).foldl (fun s a => g s a x) (s x) := by
  obtain ⟨L, hL, h1⟩ := hl
  have key : ∀ (x : Datum) (t : List Datum) (s0 : σ),
      t.foldl (fun s h => (fun y => enc ((fun p : σ × (α × γ) => g p.1 p.2.1 p.2.2) (read y))) (node s (node h x))) (enc s0) =
        enc ((t.map read).foldl (fun s a => g s a (read x)) s0) := by
    intro x t
    induction t with
    | nil => intro s0; rfl
    | cons a t ih =>
      intro s0
      simp only [List.foldl_cons, List.map_cons]
      rw [← ih]
      congr 1
      simp [read_prod, Datum.fst, Datum.snd, read_enc]
  have h2 := InPolyTime.fold (raw hg) hL (raw hs) InPolyTime.id hM fun x k => by
    rw [key, List.map_take, ← read_list, h1]; exact h x k
  refine ⟨_, h2, fun x => ?_⟩
  beta_reduce
  rw [key, read_enc, ← read_list, h1]

alias _root_.Veil.PolyTime.Fn.foldl := fn_foldl

/-- (helper) The first item of a list, or the value that a leaf is read as. -/
theorem fn_headRead {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).headD (read Datum.leaf) := by
  exact let ⟨F, hF, h1⟩ := hl
    ⟨_, InPolyTime.fst.comp hF, fun x => by beta_reduce; rw [← h1]; cases F x <;> rfl⟩

alias _root_.Veil.PolyTime.Fn.headRead := fn_headRead

/-- (helper) A list back to front. -/
theorem fn_reverse [Canon α] {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).reverse := by
  have h1 := Fn.foldl (g := fun (s : List α) a (_ : γ) => a :: s) hl (Fn.const ([] : List α)) (Fn.id.snd.fst.cons Fn.id.fst)
    (raw hl).size fun x k => ?_
  · exact h1.congr fun x => by simp
  · rw [List.foldl_flip_cons_eq_append', List.append_nil, enc_list, enc_list, size_eq_items, size_eq_items, items_ofItems, items_ofItems,
      List.map_map, List.map_map]
    refine Nat.add_le_add_right ?_ 1
    rw [List.map_reverse, List.sum_reverse]
    exact ((List.take_sublist k _).map _).sum_le_sum fun _ _ => Nat.zero_le _

alias _root_.Veil.PolyTime.Fn.reverse := fn_reverse

/-- (helper) The numbers below `n`. -/
theorem fn_range {n : γ → ℕ} (hn : Fn n) : Fn fun x => List.range (n x) := by
  have key : ∀ (k : ℕ) (t : List Unit), t.length = k → t.foldl (fun (s : List ℕ) _ => s ++ [s.length]) [] = List.range k := by
    intro k
    induction k with
    | zero => intro t ht; rw [List.length_eq_zero_iff.1 ht]; rfl
    | succ k ih =>
      intro t ht
      obtain ⟨t', a, rfl⟩ := t.eq_nil_or_concat'.resolve_left (by rintro rfl; simp at ht)
      rw [List.foldl_append, ih t' (by simpa using ht)]
      simp [List.range_succ]
  refine (Fn.foldl (g := fun (s : List ℕ) (_ : Unit) (_ : γ) => s ++ [s.length]) hn.units (Fn.const []) (Fn.id.fst.append Fn.id.fst.length.single)
    (((nat_bdd hn).mul (((PolyBdd.const 2).mul (nat_bdd hn)).add (PolyBdd.const 2))).add (PolyBdd.const 1)) fun x k => ?_).congr
      fun x => key _ _ (by simp)
  rw [key _ _ rfl]
  have h1 : ((List.replicate (n (read x)) ()).take k).length ≤ n (read x) := by simp
  refine (size_enc_list _ (2 * n (read x) + 1) fun a ha => ?_).trans ?_
  · rw [size_enc_nat]; have := List.mem_range.1 ha; omega
  · rw [List.length_range]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1

alias _root_.Veil.PolyTime.Fn.range := fn_range

/-! ## 2. A recursion over a tree -/

/-- (definition) What `G` makes of a tree, from what it made of the two parts and a value `c` that stays fixed. -/
def trec (G : Datum → Datum) (c : Datum) : Datum → Datum
  | .leaf => G (node Datum.leaf (node (node Datum.leaf Datum.leaf) c))
  | .node l r => G (node (node l r) (node (node (trec G c l) (trec G c r)) c))

/-- (definition) One step of the recursion as a loop: a list of what is still to do, trees to visit (marked with a leaf)
or to combine; the results so far; and `c`. -/
def tstep (G : Datum → Datum) (s : Datum) : Datum :=
  if s.fst = Datum.leaf then s
  else if s.fst.fst.fst = Datum.leaf then
    if s.fst.fst.snd = Datum.leaf then
      node s.fst.snd (node (node (G (node Datum.leaf (node (node Datum.leaf Datum.leaf) s.snd.snd))) s.snd.fst) s.snd.snd)
    else node (node (node Datum.leaf s.fst.fst.snd.fst) (node (node Datum.leaf s.fst.fst.snd.snd)
      (node (node yes s.fst.fst.snd) s.fst.snd))) s.snd
  else node s.fst.snd (node (node (G (node s.fst.fst.snd (node (node s.snd.fst.snd.fst s.snd.fst.fst) s.snd.snd)))
    s.snd.fst.snd.snd) s.snd.snd)

/-- (helper) -/
theorem tstep_poly {G : Datum → Datum} (hG : InPolyTime G) : InPolyTime (tstep G) := by
  have i := InPolyTime.id
  have f := InPolyTime.fst
  have s := InPolyTime.snd
  have hrest := s.comp f
  have hst := f.comp s
  have hc := s.comp s
  have hT := s.comp (f.comp f)
  have h1 := InPolyTime.ite hT
    (((InPolyTime.leaf.pair (f.comp hT)).pair ((InPolyTime.leaf.pair (s.comp hT)).pair (((InPolyTime.const yes).pair hT).pair hrest))).pair s)
    (hrest.pair (((hG.comp (InPolyTime.leaf.pair ((InPolyTime.leaf.pair InPolyTime.leaf).pair hc))).pair hst).pair hc))
  have h2 := hrest.pair (((hG.comp (hT.pair (((f.comp (s.comp hst)).pair (f.comp hst)).pair hc))).pair (s.comp (s.comp hst))).pair hc)
  exact ((f.ite ((f.comp (f.comp f)).ite h2 h1) i)).congr fun x => by rfl

/-- (definition) The steps of the loop at a tree. -/
def tcount : Datum → ℕ
  | .leaf => 1
  | .node l r => tcount l + tcount r + 2

/-- (helper) -/
theorem tcount_le (T : Datum) : tcount T ≤ 2 * T.size := by
  induction T with
  | leaf => simp [tcount, Datum.size]
  | node l r hl hr => simp only [tcount, Datum.size]; omega

/-- (definition) A state of the loop: visit `T`, then do `a`; the results so far are `s`. -/
def tstart (c T a s : Datum) : Datum := node (node (node Datum.leaf T) a) (node s c)

/-- (helper) -/
theorem tstep_node (G : Datum → Datum) (c l r a s : Datum) : tstep G (tstart c (node l r) a s) =
    tstart c l (node (node Datum.leaf r) (node (node yes (node l r)) a)) s := by
  simp [tstep, tstart, Datum.fst, Datum.snd]

/-- (helper) -/
theorem tstep_done (G : Datum → Datum) (c l r a s : Datum) :
    tstep G (node (node (node yes (node l r)) a) (node (node (trec G c r) (node (trec G c l) s)) c)) =
      node a (node (node (trec G c (node l r)) s) c) := by
  simp [tstep, Datum.fst, Datum.snd, yes, trec]

/-- (helper) The loop visits a tree and leaves its result, and on the way its state stays small. -/
theorem trun (G : Datum → Datum) (c : Datum) (n N : ℕ) (h : ∀ T : Datum, T.size ≤ n → (trec G c T).size ≤ N) (T : Datum)
    (hT : T.size ≤ n) (a s : Datum) : (tstep G)^[tcount T] (tstart c T a s) = node a (node (node (trec G c T) s) c) ∧
      ∀ i ≤ tcount T, ((tstep G)^[i] (tstart c T a s)).size ≤ (a.size + s.size + c.size) + T.size * (3 * n + N + 20) := by
  induction T generalizing a s with
  | leaf =>
    have h0 : tstep G (tstart c Datum.leaf a s) = node a (node (node (trec G c Datum.leaf) s) c) := by
      simp [tstep, tstart, Datum.fst, Datum.snd, trec]
    refine ⟨h0, fun i hi => ?_⟩
    have h1 := h Datum.leaf hT
    simp only [tcount] at hi
    interval_cases i
    · simp only [Function.iterate_zero, id, tstart, Datum.size]; omega
    · rw [Function.iterate_one, h0]; simp only [Datum.size] at *; omega
  | node l r hl hr =>
    have hs : l.size + r.size + 1 ≤ n := hT
    obtain ⟨l1, l2⟩ := hl (by omega) (node (node Datum.leaf r) (node (node yes (node l r)) a)) s
    obtain ⟨r1, r2⟩ := hr (by omega) (node (node yes (node l r)) a) (node (trec G c l) s)
    have h0 : (tstep G)^[tcount l + 1] (tstart c (node l r) a s) = tstart c r (node (node yes (node l r)) a) (node (trec G c l) s) := by
      rw [Function.iterate_succ_apply, tstep_node, l1]; rfl
    have h1 : (tstep G)^[tcount r + (tcount l + 1)] (tstart c (node l r) a s) =
        node (node (node yes (node l r)) a) (node (node (trec G c r) (node (trec G c l) s)) c) := by
      rw [Function.iterate_add_apply, h0, r1]
    have h2 : (tstep G)^[tcount (node l r)] (tstart c (node l r) a s) = node a (node (node (trec G c (node l r)) s) c) := by
      rw [show tcount (node l r) = (tcount r + (tcount l + 1)) + 1 by simp only [tcount]; omega, Function.iterate_succ_apply', h1, tstep_done]
    refine ⟨h2, fun i hi => ?_⟩
    have hN := h l (by omega)
    have hN' := h (node l r) hT
    have hlp := l.size_pos
    have hrp := r.size_pos
    have hc := c.size_pos
    set K := 3 * n + N + 20 with hK
    have e1 : (node l r).size * K = l.size * K + r.size * K + K := by simp only [Datum.size]; ring
    have e2 : K ≤ l.size * K := Nat.le_mul_of_pos_left _ hlp
    have e3 : K ≤ r.size * K := Nat.le_mul_of_pos_left _ hrp
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Function.iterate_zero, id, tstart]; rw [e1]; simp only [Datum.size]; omega
    rcases Nat.lt_or_ge i (tcount l + 2) with h3 | h3
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply, tstep_node, e1]
      refine (l2 j (by omega)).trans ?_
      simp only [Datum.size, yes]; omega
    rcases Nat.lt_or_ge i (tcount l + tcount r + 2) with h4 | h4
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (tcount l + 1) := ⟨i - (tcount l + 1), by omega⟩
      rw [Function.iterate_add_apply, h0, e1]
      refine (r2 j (by omega)).trans ?_
      simp only [Datum.size, yes]; omega
    · rw [show i = tcount (node l r) by simp only [tcount] at hi ⊢; omega, h2, e1]
      simp only [Datum.size] at hN' ⊢; omega

/-- (helper) -/
theorem tstep_fixed (G : Datum → Datum) (i : ℕ) (y : Datum) : (tstep G)^[i] (node Datum.leaf y) = node Datum.leaf y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [tstep, Datum.fst]

/-- **A recursion over a tree whose results stay of polynomial size runs in polynomial time.** -/
theorem inPolyTime_tree {G a c : Datum → Datum} (hG : InPolyTime G) (ha : InPolyTime a) (hc : InPolyTime c)
    {N : Datum → ℕ} (hN : PolyBdd N) (h : ∀ x T, T.size ≤ (a x).size → (trec G (c x) T).size ≤ N x) :
    InPolyTime fun x => trec G (c x) (a x) := by
  have h1 := InPolyTime.loop (M := fun x => (2 + (c x).size) + (a x).size * (3 * (a x).size + N x + 20)) (tstep_poly hG) (ha.pair ha)
    (((InPolyTime.leaf.pair ha).pair InPolyTime.leaf).pair (InPolyTime.leaf.pair hc))
    (((PolyBdd.const 2).add hc.size).add (ha.size.mul ((((PolyBdd.const 3).mul ha.size).add hN).add (PolyBdd.const 20))))
    fun x i _ => ?_
  · refine ((InPolyTime.fst.comp (InPolyTime.fst.comp InPolyTime.snd)).comp h1).congr fun x => ?_
    have h2 := (trun G (c x) _ _ (h x) (a x) le_rfl Datum.leaf Datum.leaf).1
    have h3 := tcount_le (a x)
    rw [show (node (a x) (a x)).size = (2 * (a x).size + 1 - tcount (a x)) + tcount (a x) by simp only [Datum.size]; omega,
      Function.iterate_add_apply]
    change (((tstep G)^[_] ((tstep G)^[_] (tstart (c x) (a x) Datum.leaf Datum.leaf))).snd).fst.fst = _
    rw [h2, tstep_fixed]; rfl
  · obtain ⟨h2, h3⟩ := trun G (c x) _ _ (h x) (a x) le_rfl Datum.leaf Datum.leaf
    change ((tstep G)^[i] (tstart (c x) (a x) Datum.leaf Datum.leaf)).size ≤ _
    rcases le_total i (tcount (a x)) with h4 | h4
    · exact (h3 i h4).trans (by simp only [Datum.size]; omega)
    · have h5 := h3 _ le_rfl
      rw [h2] at h5
      rw [show i = (i - tcount (a x)) + tcount (a x) by omega, Function.iterate_add_apply, h2, tstep_fixed]
      exact h5.trans (by simp only [Datum.size]; omega)

alias _root_.Veil.PolyTime.InPolyTime.tree := inPolyTime_tree

/-! ## 3. Whole numbers in binary -/

/-- (definition) The number with these binary digits, the lowest first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

/-- (definition) **A whole number written in binary.** -/
@[ext] structure Bin where
  /-- the number -/
  val : ℕ

/-- (helper) -/
theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBits]
  | bit b n h ih => rw [Nat.bits_append_bit n b h, ofBits, ih]

/-- A list of digits. -/
instance : Rep Bin := ⟨fun x => ⟨ofBits (read x)⟩, fun n => by
  obtain ⟨x, hx⟩ := Rep.onto (α := List Bool) n.val.bits
  exact ⟨x, by beta_reduce; rw [hx, ofBits_bits]⟩⟩

/-- (helper) -/
theorem read_bin (x : Datum) : (read x : Bin) = ⟨ofBits (read x)⟩ := by
  exact rfl

/-- (helper) The digits without the zeros in front. -/
theorem bits_ofBits (l : List Bool) : (ofBits l).bits = l.foldr (fun b s => if (!b && s.isEmpty) = true then [] else b :: s) [] := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    rw [List.foldr_cons, ← ih, ofBits]
    have h0 : (ofBits l).bits = [] ↔ ofBits l = 0 := ⟨fun h => by rw [← ofBits_bits (ofBits l), h]; rfl, fun h => by rw [h]; simp⟩
    cases b
    · by_cases h : ofBits l = 0
      · simp [h]
      · rw [Nat.bits_append_bit _ _ (fun h' => absurd h' h)]
        have := mt h0.1 h
        simp [this]
    · rw [Nat.bits_append_bit _ _ (fun _ => rfl)]; simp

/-- (helper) -/
theorem size_enc_bools (l : List Bool) : (enc l).size ≤ 4 * l.length + 1 := by
  have := size_enc_list l 3 fun b _ => size_enc_bool b; omega

/-- (helper) -/
theorem fn_norm : Fn fun l : List Bool => (ofBits l).bits := by
  have key : ∀ l : List Bool, l.foldl (fun s b => if (!b && s.isEmpty) = true then [] else b :: s) [] = (ofBits l.reverse).bits := by
    intro l; rw [bits_ofBits, List.foldr_reverse]
  refine (Fn.foldl (g := fun (s : List Bool) b (_ : List Bool) => if (!b && s.isEmpty) = true then [] else b :: s) (Fn.reverse Fn.id) (Fn.const ([] : List Bool))
    ((Fn.id.snd.fst.not.and Fn.id.fst.isNil).ite (Fn.const []) (Fn.id.snd.fst.cons Fn.id.fst))
    (((PolyBdd.const 4).mul (length_bdd (Fn.reverse (Fn.id (α := List Bool))))).add (PolyBdd.const 1)) fun x k => ?_).congr fun l => by
      rw [key, List.reverse_reverse]
  refine (size_enc_bools _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
  refine le_trans ?_ (List.length_take_le' k _)
  generalize List.take k _ = t
  suffices h : ∀ (t s : List Bool), (t.foldl (fun s b => if (!b && s.isEmpty) = true then [] else b :: s) s).length ≤ t.length + s.length from
    (h t []).trans (by simp)
  intro t
  induction t with
  | nil => intro s; simp
  | cons b t ih =>
    intro s
    refine (ih _).trans ?_
    beta_reduce
    split_ifs <;> simp <;> omega

instance : Canon Bin := ⟨fun n => enc n.val.bits, fun n => by rw [read_bin, read_enc, ofBits_bits], raw fn_norm⟩

/-- (helper) -/
theorem size_enc_bin (n : Bin) : (enc n).size ≤ 4 * Nat.size n.val + 1 := by
  rw [← Nat.size_eq_bits_len n.val]; exact size_enc_bools _

/-- (helper) -/
theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => rw [ofBits, Nat.bit_val, List.length_cons, pow_succ]; cases b <;> simp <;> omega

/-- (helper) -/
theorem size_read_bin (x : Datum) : Nat.size (read x : Bin).val ≤ x.size := by
  rw [Nat.size_le, read_bin]
  refine (ofBits_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [read_list, List.length_map]; exact (length_items_lt x).le

/-- (helper) The digits of a number made in polynomial time. -/
theorem bin_bdd {f : α → Bin} (hf : Fn f) : PolyBdd fun x => Nat.size (f (read x)).val := by
  exact let ⟨F, hF, h⟩ := hf; hF.size.of_le fun x => by rw [← h]; exact size_read_bin (F x)

/-- (helper) -/
theorem fn_bits {f : α → Bin} (hf : Fn f) : Fn fun x => (f x).val.bits := by
  exact ⟨_, raw hf, fun x => read_enc (f (read x)).val.bits⟩

/-- (helper) -/
theorem fn_ofBits {l : α → List Bool} (hl : Fn l) : Fn fun x => (⟨ofBits (l x)⟩ : Bin) := by
  exact let ⟨F, hF, h⟩ := hl; ⟨F, hF, fun x => by rw [read_bin, h]⟩

/-! ### Digit by digit -/

/-- (definition) Two lists of digits taken together from the lowest digit up, with a carry: `f` gives a digit and the next
carry. The second list is read as going on with zeros. -/
def rip (f : Bool → Bool → Bool → Bool × Bool) : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([], c)
  | a :: l, m, c => ((f a (m.headD false) c).1 :: (rip f l m.tail (f a (m.headD false) c).2).1, (rip f l m.tail (f a (m.headD false) c).2).2)

/-- (helper) `rip` as a pass along the first list. -/
theorem rip_fold (f : Bool → Bool → Bool → Bool × Bool) (l m : List Bool) (c : Bool) (o : List Bool) :
    l.foldl (fun (s : List Bool × (Bool × List Bool)) a => (s.1.tail, ((f a (s.1.headD false) s.2.1).2, (f a (s.1.headD false) s.2.1).1 :: s.2.2))) (m, (c, o)) =
      (m.drop l.length, ((rip f l m c).2, (rip f l m c).1.reverse ++ o)) := by
  induction l generalizing m c o with
  | nil => simp [rip]
  | cons a l ih => rw [List.foldl_cons, ih]; simp [rip]

/-- (helper) -/
theorem rip_length (f : Bool → Bool → Bool → Bool × Bool) (l m : List Bool) (c : Bool) : (rip f l m c).1.length = l.length := by
  induction l generalizing m c with
  | nil => rfl
  | cons a l ih => simp [rip, ih]

/-- (helper) A function of three digits, whatever it is. -/
theorem fn_digits (f : Bool → Bool → Bool → β) {a b c : α → Bool} (ha : Fn a) (hb : Fn b) (hc : Fn c) : Fn fun x => f (a x) (b x) (c x) := by
  exact (ha.ite (hb.ite (hc.ite (Fn.const (f true true true)) (Fn.const (f true true false))) (hc.ite (Fn.const (f true false true)) (Fn.const (f true false false))))
      (hb.ite (hc.ite (Fn.const (f false true true)) (Fn.const (f false true false))) (hc.ite (Fn.const (f false false true)) (Fn.const (f false false false))))).congr
      fun x => by cases a x <;> cases b x <;> cases c x <;> rfl

/-- (helper) -/
theorem fn_rip (f : Bool → Bool → Bool → Bool × Bool) {l m : α → List Bool} (hl : Fn l) (hm : Fn m) : Fn fun x => rip f (l x) (m x) false := by
  have hh : Fn fun p : (List Bool × (Bool × List Bool)) × (Bool × α) => p.1.1.headD false := Fn.headRead (α := Bool) Fn.id.fst.fst
  have hd := fn_digits f Fn.id.snd.fst hh Fn.id.fst.snd.fst
  have h1 := Fn.foldl (g := fun (s : List Bool × (Bool × List Bool)) a (_ : α) =>
      (s.1.tail, ((f a (s.1.headD false) s.2.1).2, (f a (s.1.headD false) s.2.1).1 :: s.2.2))) hl (hm.pair ((Fn.const false).pair (Fn.const [])))
    (Fn.id.fst.fst.tail.pair (hd.snd.pair (hd.fst.cons Fn.id.fst.snd.snd)))
    (M := fun x => (4 * (m (read x)).length + 1) + (4 * (l (read x)).length + 1) + 5)
    (((((PolyBdd.const 4).mul (length_bdd hm)).add (PolyBdd.const 1)).add (((PolyBdd.const 4).mul (length_bdd hl)).add (PolyBdd.const 1))).add (PolyBdd.const 5))
    fun x k => by
      rw [rip_fold, enc_pair, enc_pair]
      have e1 := size_enc_bools ((m (read x)).drop ((l (read x)).take k).length)
      have e2 := size_enc_bool (rip f ((l (read x)).take k) (m (read x)) false).2
      have e3 := size_enc_bools ((rip f ((l (read x)).take k) (m (read x)) false).1.reverse ++ [])
      rw [List.append_nil, List.length_reverse, rip_length] at e3
      rw [List.length_drop] at e1
      have e4 := List.length_take_le' k (l (read x))
      simp only [Datum.size, List.append_nil]
      omega
  exact (((Fn.reverse h1.snd.snd).pair h1.snd.fst)).congr fun x => by rw [rip_fold]; simp

/-- (definition) The digit and the carry of a sum. -/
def sumDigit (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (a && b) || (c && (a || b)))

/-- (definition) The digit and the borrow of a difference. -/
def subDigit (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (!a && (b || c)) || (b && c))

/-- (helper) -/
theorem ofBits_headD (m : List Bool) : ofBits m = Nat.bit (m.headD false) (ofBits m.tail) := by cases m <;> simp [ofBits]

/-- (helper) -/
theorem rip_sum (l m : List Bool) (c : Bool) (h : m.length ≤ l.length) :
    ofBits (rip sumDigit l m c).1 + 2 ^ l.length * (rip sumDigit l m c).2.toNat = ofBits l + ofBits m + c.toNat := by
  induction l generalizing m c with
  | nil => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp [rip, ofBits]
  | cons a l ih =>
    have h1 := ih m.tail (sumDigit a (m.headD false) c).2 (by rw [List.length_tail]; simp only [List.length_cons] at h; omega)
    rw [ofBits_headD m]
    simp only [rip, ofBits, List.length_cons, pow_succ, Nat.bit_val]
    generalize (rip sumDigit l m.tail (sumDigit a (m.headD false) c).2).2.toNat = t at h1 ⊢
    rw [show 2 ^ l.length * 2 * t = 2 * (2 ^ l.length * t) by ring]
    generalize 2 ^ l.length * t = T at h1 ⊢
    generalize ofBits (rip sumDigit l m.tail (sumDigit a (m.headD false) c).2).1 = r at h1 ⊢
    generalize m.headD false = b at h1 ⊢
    cases a <;> cases b <;> cases c <;> simp [sumDigit] at h1 ⊢ <;> omega

/-- (helper) -/
theorem rip_sub (l m : List Bool) (c : Bool) (h : m.length ≤ l.length) :
    ofBits (rip subDigit l m c).1 + ofBits m + c.toNat = ofBits l + 2 ^ l.length * (rip subDigit l m c).2.toNat := by
  induction l generalizing m c with
  | nil => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp [rip, ofBits]
  | cons a l ih =>
    have h1 := ih m.tail (subDigit a (m.headD false) c).2 (by rw [List.length_tail]; simp only [List.length_cons] at h; omega)
    rw [ofBits_headD m]
    simp only [rip, ofBits, List.length_cons, pow_succ, Nat.bit_val]
    generalize (rip subDigit l m.tail (subDigit a (m.headD false) c).2).2.toNat = t at h1 ⊢
    rw [show 2 ^ l.length * 2 * t = 2 * (2 ^ l.length * t) by ring]
    generalize 2 ^ l.length * t = T at h1 ⊢
    generalize ofBits (rip subDigit l m.tail (subDigit a (m.headD false) c).2).1 = r at h1 ⊢
    generalize m.headD false = b at h1 ⊢
    cases a <;> cases b <;> cases c <;> simp [subDigit] at h1 ⊢ <;> omega

/-- (definition) The digits of a number with zeros in front, one more than the digits of another. -/
def pad (a b : ℕ) : List Bool := a.bits ++ false :: b.bits.map fun _ => false

/-- (helper) -/
theorem ofBits_append (l m : List Bool) : ofBits (l ++ m) = ofBits l + 2 ^ l.length * ofBits m := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => simp only [List.cons_append, ofBits, ih, List.length_cons, Nat.bit_val, pow_succ]; ring

/-- (helper) -/
theorem ofBits_zeros (l : List Bool) : ofBits (l.map fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, ofBits, ih]; rfl

/-- (helper) -/
theorem ofBits_pad (a b : ℕ) : ofBits (pad a b) = a := by
  rw [pad, ofBits_append, ofBits, ofBits_zeros, ofBits_bits]; simp

/-- (helper) -/
theorem length_pad (a b : ℕ) : (pad a b).length = Nat.size a + Nat.size b + 1 := by
  simp [pad, Nat.size_eq_bits_len]; omega

/-- (helper) -/
theorem fn_pad {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => pad (f x).val (g x).val := by
  exact (fn_bits hf).append ((Fn.const false).cons (Fn.map (g := fun _ _ => false) (fn_bits hg) (Fn.const false)))

/-- **The sum of two numbers in binary.** -/
theorem fn_addBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val + (g x).val⟩ : Bin) := by
  refine (fn_ofBits (fn_rip sumDigit (fn_pad hf hg) (fn_bits hg)).fst).congr fun x => ?_
  generalize (f x).val = a
  generalize (g x).val = b
  have h1 := rip_sum (pad a b) b.bits false (by rw [length_pad, ← Nat.size_eq_bits_len b]; omega)
  rw [ofBits_pad, ofBits_bits, length_pad] at h1
  have h2 := Nat.lt_size_self a
  have h3 := Nat.lt_size_self b
  have h4 : a + b < 2 ^ (Nat.size a + Nat.size b + 1) := by
    have e1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  ext
  cases h5 : (rip sumDigit (pad a b) b.bits false).2
  · rw [h5] at h1; simpa using h1
  · rw [h5] at h1; simp only [Bool.toNat_true, Bool.toNat_false, mul_one, add_zero] at h1; omega

alias _root_.Veil.PolyTime.Fn.addBin := fn_addBin

/-- (helper) -/
theorem sub_spec (a b : ℕ) : ((rip subDigit (pad a b) b.bits false).2 = true ↔ a < b) ∧
    ((rip subDigit (pad a b) b.bits false).2 = false → ofBits (rip subDigit (pad a b) b.bits false).1 = a - b) := by
  have h1 := rip_sub (pad a b) b.bits false (by rw [length_pad, ← Nat.size_eq_bits_len b]; omega)
  have h2 := ofBits_lt (rip subDigit (pad a b) b.bits false).1
  rw [rip_length] at h2
  rw [ofBits_pad, ofBits_bits] at h1
  cases h5 : (rip subDigit (pad a b) b.bits false).2 <;> rw [h5] at h1 <;> simp at h1 ⊢ <;> omega

/-- **The difference of two numbers in binary, or zero.** -/
theorem fn_subBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val - (g x).val⟩ : Bin) := by
  have h := fn_rip subDigit (fn_pad hf hg) (fn_bits hg)
  refine (h.snd.ite (Fn.const ⟨0⟩) (fn_ofBits h.fst)).congr fun x => ?_
  obtain ⟨h1, h2⟩ := sub_spec (f x).val (g x).val
  cases h3 : (rip subDigit (pad (f x).val (g x).val) (g x).val.bits false).2
  · simp [h2 h3]
  · have := h1.1 h3; ext; simp; omega

alias _root_.Veil.PolyTime.Fn.subBin := fn_subBin

/-- **The comparison of two numbers in binary.** -/
theorem fn_leBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => decide ((f x).val ≤ (g x).val) := by
  refine (fn_rip subDigit (fn_pad hg hf) (fn_bits hf)).snd.not.congr fun x => ?_
  have h1 := (sub_spec (g x).val (f x).val).1
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_iff, ← not_lt, ← h1, Bool.not_eq_true]

alias _root_.Veil.PolyTime.Fn.leBin := fn_leBin

/-- (helper) -/
theorem size_shift (b k : ℕ) : Nat.size (b * 2 ^ k) ≤ Nat.size b + k := by
  rw [Nat.size_le, pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self b) (by positivity)

/-- **The product of two numbers in binary.** -/
theorem fn_mulBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val * (g x).val⟩ : Bin) := by
  have key : ∀ (l : List Bool) (s t : ℕ), l.foldl (fun (p : Bin × Bin) b => ((if b = true then ⟨p.1.val + p.2.val⟩ else p.1 : Bin), (⟨p.2.val + p.2.val⟩ : Bin)))
      ((⟨s⟩ : Bin), (⟨t⟩ : Bin)) = (⟨s + ofBits l * t⟩, ⟨t * 2 ^ l.length⟩) := by
    intro l
    induction l with
    | nil => intro s t; simp [ofBits]
    | cons b l ih =>
      intro s t
      rw [List.foldl_cons]
      have h0 : (if b = true then (⟨s + t⟩ : Bin) else ⟨s⟩) = ⟨s + b.toNat * t⟩ := by cases b <;> simp
      rw [h0, ih, ofBits, Nat.bit_val, List.length_cons, pow_succ]
      refine Prod.ext (Bin.ext ?_) (Bin.ext ?_) <;> simp only <;> ring
  have h1 := Fn.foldl (g := fun (p : Bin × Bin) b (_ : α) => ((if b = true then ⟨p.1.val + p.2.val⟩ else p.1 : Bin), (⟨p.2.val + p.2.val⟩ : Bin)))
    (fn_bits hf) ((Fn.const (⟨0⟩ : Bin)).pair hg)
    ((Fn.id.snd.fst.ite (Fn.id.fst.fst.addBin Fn.id.fst.snd) Fn.id.fst.fst).pair (Fn.id.fst.snd.addBin Fn.id.fst.snd))
    (M := fun x => 8 * (Nat.size (g (read x)).val + ((f (read x)).val.bits).length) + 3)
    (((PolyBdd.const 8).mul ((bin_bdd hg).add (length_bdd (fn_bits hf)))).add (PolyBdd.const 3)) fun x k => by
      rw [key, enc_pair]
      set l := ((f (read x)).val.bits).take k with hl
      have h2 : l.length ≤ ((f (read x)).val.bits).length := List.length_take_le' _ _
      have h3 := size_shift (g (read x)).val l.length
      have h4 : Nat.size (0 + ofBits l * (g (read x)).val) ≤ Nat.size ((g (read x)).val * 2 ^ l.length) := by
        refine Nat.size_le_size ?_
        rw [zero_add, mul_comm]; exact Nat.mul_le_mul_left _ (ofBits_lt l).le
      have h5 := size_enc_bin ⟨0 + ofBits l * (g (read x)).val⟩
      have h6 := size_enc_bin ⟨(g (read x)).val * 2 ^ l.length⟩
      simp only [Datum.size] at h5 h6 ⊢
      omega
  exact h1.fst.congr fun x => by rw [key]; simp [ofBits_bits]

alias _root_.Veil.PolyTime.Fn.mulBin := fn_mulBin

/-- **The sum of a list of numbers in binary.** -/
theorem fn_sumBin {l : α → List Bin} (hl : Fn l) : Fn fun x => (⟨((l x).map Bin.val).sum⟩ : Bin) := by
  obtain ⟨F, hF, h⟩ := id hl
  have key : ∀ (t : List Bin) (s : ℕ), t.foldl (fun (s : Bin) a => (⟨s.val + a.val⟩ : Bin)) ⟨s⟩ = ⟨s + (t.map Bin.val).sum⟩ := by
    intro t
    induction t with
    | nil => intro s; simp
    | cons a t ih => intro s; rw [List.foldl_cons, ih]; simp [add_assoc]
  have h1 := Fn.foldl (g := fun (s : Bin) a (_ : α) => (⟨s.val + a.val⟩ : Bin)) hl (Fn.const ⟨0⟩) (Fn.id.fst.addBin Fn.id.snd.fst)
    (M := fun x => 4 * ((l (read x)).length + (F x).size) + 1) (((PolyBdd.const 4).mul ((length_bdd hl).add hF.size)).add (PolyBdd.const 1)) fun x k => by
      rw [key]
      refine (size_enc_bin _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
      have h2 : ∀ a ∈ (l (read x)).take k, a.val ≤ 2 ^ (F x).size := by
        intro a ha
        have h3 := List.mem_of_mem_take ha
        rw [← h, read_list] at h3
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h3
        exact ((Nat.size_le.1 (size_read_bin y)).trans_le (Nat.pow_le_pow_right (by norm_num) (size_item_le hy))).le
      have h4 : (((l (read x)).take k).map Bin.val).sum ≤ ((l (read x)).take k).length * 2 ^ (F x).size := by
        rw [← smul_eq_mul, ← List.length_map (f := Bin.val)]
        refine List.sum_le_length_nsmul _ _ fun n hn => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
        exact h2 a ha
      have h5 := List.length_take_le' k (l (read x))
      rw [Nat.size_le, pow_add, zero_add]
      refine h4.trans_lt ?_
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h5 Nat.lt_two_pow_self) (by positivity)
  exact h1.congr fun x => by rw [key]; simp

alias _root_.Veil.PolyTime.Fn.sumBin := fn_sumBin

/-- **A number in unary, written in binary.** -/
theorem fn_toBin {n : α → ℕ} (hn : Fn n) : Fn fun x => (⟨n x⟩ : Bin) := by
  refine (Fn.sumBin (Fn.map (g := fun (_ : Unit) (_ : α) => (⟨1⟩ : Bin)) hn.units (Fn.const _))).congr fun x => ?_
  ext; simp

alias _root_.Veil.PolyTime.Fn.toBin := fn_toBin

end Veil.AdviceNPTools
