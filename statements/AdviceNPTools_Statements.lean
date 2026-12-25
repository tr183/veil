/-
veil: how hard the advice is, part 1: passes along typed lists, a recursion over a tree, and whole numbers in binary, all
in polynomial time (for Proposition 10.32). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceNPTools.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- (helper) A map made of each item of a list is made in polynomial time, the list being the very tree. -/
theorem mapItems {g : Datum → Datum} (hg : InPolyTime g) : InPolyTime fun x => ofItems (x.items.map g) := by
  sorry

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
  sorry

/-- (helper) -/
theorem enc_list {α : Type} [Rep α] [Canon α] (l : List α) : enc l = ofItems (l.map enc) := by
  sorry

/-- (helper) -/
theorem size_enc_nat (n : ℕ) : (enc n).size = 2 * n + 1 := by
  sorry

/-- (helper) -/
theorem size_enc_bool (b : Bool) : (enc b).size ≤ 3 := by
  sorry

/-- (helper) A list of `n` values of size at most `m` each. -/
theorem size_enc_list {α : Type} [Rep α] [Canon α] (l : List α) (m : ℕ) (h : ∀ a ∈ l, (enc a).size ≤ m) :
    (enc l).size ≤ l.length * (m + 1) + 1 := by
  sorry

variable {α β γ σ : Type} [Rep α] [Rep β] [Rep γ] [Rep σ]

/-- (helper) A map on values, giving the chosen tree of the result. -/
theorem raw [Canon β] {f : α → β} (hf : Fn f) : InPolyTime fun x => enc (f (read x)) := by
  sorry

/-- (helper) -/
theorem fn_of_raw {f : α → β} {F : Datum → Datum} (hF : InPolyTime F) (h : ∀ x, read (F x) = f (read x)) : Fn f := by
  sorry

/-- (helper) The number of items of a list made in polynomial time. -/
theorem length_bdd {l : α → List β} (hl : Fn l) : PolyBdd fun x => (l (read x)).length := by
  sorry

/-- (helper) -/
theorem nat_bdd {n : α → ℕ} (hn : Fn n) : PolyBdd fun x => n (read x) := by
  sorry

/-- **A pass along a list whose typed state stays of polynomial size runs in polynomial time.** -/
theorem fn_foldl [Canon σ] {l : γ → List α} {s : γ → σ} {g : σ → α → γ → σ} (hl : Fn l) (hs : Fn s)
    (hg : Fn fun p : σ × (α × γ) => g p.1 p.2.1 p.2.2) {M : Datum → ℕ} (hM : PolyBdd M)
    (h : ∀ x k, (enc (((l (read x)).take k).foldl (fun s a => g s a (read x)) (s (read x)))).size ≤ M x) :
    Fn fun x => (l x).foldl (fun s a => g s a x) (s x) := by
  sorry

alias _root_.Veil.PolyTime.Fn.foldl := fn_foldl

/-- (helper) The first item of a list, or the value that a leaf is read as. -/
theorem fn_headRead {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).headD (read Datum.leaf) := by
  sorry

alias _root_.Veil.PolyTime.Fn.headRead := fn_headRead

/-- (helper) A list back to front. -/
theorem fn_reverse [Canon α] {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).reverse := by
  sorry

alias _root_.Veil.PolyTime.Fn.reverse := fn_reverse

/-- (helper) The numbers below `n`. -/
theorem fn_range {n : γ → ℕ} (hn : Fn n) : Fn fun x => List.range (n x) := by
  sorry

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
  sorry

/-- (definition) The steps of the loop at a tree. -/
def tcount : Datum → ℕ
  | .leaf => 1
  | .node l r => tcount l + tcount r + 2

/-- (helper) -/
theorem tcount_le (T : Datum) : tcount T ≤ 2 * T.size := by
  sorry

/-- (definition) A state of the loop: visit `T`, then do `a`; the results so far are `s`. -/
def tstart (c T a s : Datum) : Datum := node (node (node Datum.leaf T) a) (node s c)

/-- (helper) -/
theorem tstep_node (G : Datum → Datum) (c l r a s : Datum) : tstep G (tstart c (node l r) a s) =
    tstart c l (node (node Datum.leaf r) (node (node yes (node l r)) a)) s := by
  sorry

/-- (helper) -/
theorem tstep_done (G : Datum → Datum) (c l r a s : Datum) :
    tstep G (node (node (node yes (node l r)) a) (node (node (trec G c r) (node (trec G c l) s)) c)) =
      node a (node (node (trec G c (node l r)) s) c) := by
  sorry

/-- (helper) The loop visits a tree and leaves its result, and on the way its state stays small. -/
theorem trun (G : Datum → Datum) (c : Datum) (n N : ℕ) (h : ∀ T : Datum, T.size ≤ n → (trec G c T).size ≤ N) (T : Datum)
    (hT : T.size ≤ n) (a s : Datum) : (tstep G)^[tcount T] (tstart c T a s) = node a (node (node (trec G c T) s) c) ∧
      ∀ i ≤ tcount T, ((tstep G)^[i] (tstart c T a s)).size ≤ (a.size + s.size + c.size) + T.size * (3 * n + N + 20) := by
  sorry

/-- (helper) -/
theorem tstep_fixed (G : Datum → Datum) (i : ℕ) (y : Datum) : (tstep G)^[i] (node Datum.leaf y) = node Datum.leaf y := by
  sorry

/-- **A recursion over a tree whose results stay of polynomial size runs in polynomial time.** -/
theorem inPolyTime_tree {G a c : Datum → Datum} (hG : InPolyTime G) (ha : InPolyTime a) (hc : InPolyTime c)
    {N : Datum → ℕ} (hN : PolyBdd N) (h : ∀ x T, T.size ≤ (a x).size → (trec G (c x) T).size ≤ N x) :
    InPolyTime fun x => trec G (c x) (a x) := by
  sorry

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
  sorry

/-- A list of digits. -/
instance : Rep Bin := ⟨fun x => ⟨ofBits (read x)⟩, fun n => by
  obtain ⟨x, hx⟩ := Rep.onto (α := List Bool) n.val.bits
  exact ⟨x, by beta_reduce; rw [hx, ofBits_bits]⟩⟩

/-- (helper) -/
theorem read_bin (x : Datum) : (read x : Bin) = ⟨ofBits (read x)⟩ := by
  sorry

/-- (helper) The digits without the zeros in front. -/
theorem bits_ofBits (l : List Bool) : (ofBits l).bits = l.foldr (fun b s => if (!b && s.isEmpty) = true then [] else b :: s) [] := by
  sorry

/-- (helper) -/
theorem size_enc_bools (l : List Bool) : (enc l).size ≤ 4 * l.length + 1 := by
  sorry

/-- (helper) -/
theorem fn_norm : Fn fun l : List Bool => (ofBits l).bits := by
  sorry

instance : Canon Bin := ⟨fun n => enc n.val.bits, fun n => by rw [read_bin, read_enc, ofBits_bits], raw fn_norm⟩

/-- (helper) -/
theorem size_enc_bin (n : Bin) : (enc n).size ≤ 4 * Nat.size n.val + 1 := by
  sorry

/-- (helper) -/
theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  sorry

/-- (helper) -/
theorem size_read_bin (x : Datum) : Nat.size (read x : Bin).val ≤ x.size := by
  sorry

/-- (helper) The digits of a number made in polynomial time. -/
theorem bin_bdd {f : α → Bin} (hf : Fn f) : PolyBdd fun x => Nat.size (f (read x)).val := by
  sorry

/-- (helper) -/
theorem fn_bits {f : α → Bin} (hf : Fn f) : Fn fun x => (f x).val.bits := by
  sorry

/-- (helper) -/
theorem fn_ofBits {l : α → List Bool} (hl : Fn l) : Fn fun x => (⟨ofBits (l x)⟩ : Bin) := by
  sorry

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
  sorry

/-- (helper) -/
theorem rip_length (f : Bool → Bool → Bool → Bool × Bool) (l m : List Bool) (c : Bool) : (rip f l m c).1.length = l.length := by
  sorry

/-- (helper) A function of three digits, whatever it is. -/
theorem fn_digits (f : Bool → Bool → Bool → β) {a b c : α → Bool} (ha : Fn a) (hb : Fn b) (hc : Fn c) : Fn fun x => f (a x) (b x) (c x) := by
  sorry

/-- (helper) -/
theorem fn_rip (f : Bool → Bool → Bool → Bool × Bool) {l m : α → List Bool} (hl : Fn l) (hm : Fn m) : Fn fun x => rip f (l x) (m x) false := by
  sorry

/-- (definition) The digit and the carry of a sum. -/
def sumDigit (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (a && b) || (c && (a || b)))

/-- (definition) The digit and the borrow of a difference. -/
def subDigit (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (!a && (b || c)) || (b && c))

/-- (helper) -/
theorem ofBits_headD (m : List Bool) : ofBits m = Nat.bit (m.headD false) (ofBits m.tail) := by
  sorry

/-- (helper) -/
theorem rip_sum (l m : List Bool) (c : Bool) (h : m.length ≤ l.length) :
    ofBits (rip sumDigit l m c).1 + 2 ^ l.length * (rip sumDigit l m c).2.toNat = ofBits l + ofBits m + c.toNat := by
  sorry

/-- (helper) -/
theorem rip_sub (l m : List Bool) (c : Bool) (h : m.length ≤ l.length) :
    ofBits (rip subDigit l m c).1 + ofBits m + c.toNat = ofBits l + 2 ^ l.length * (rip subDigit l m c).2.toNat := by
  sorry

/-- (definition) The digits of a number with zeros in front, one more than the digits of another. -/
def pad (a b : ℕ) : List Bool := a.bits ++ false :: b.bits.map fun _ => false

/-- (helper) -/
theorem ofBits_append (l m : List Bool) : ofBits (l ++ m) = ofBits l + 2 ^ l.length * ofBits m := by
  sorry

/-- (helper) -/
theorem ofBits_zeros (l : List Bool) : ofBits (l.map fun _ => false) = 0 := by
  sorry

/-- (helper) -/
theorem ofBits_pad (a b : ℕ) : ofBits (pad a b) = a := by
  sorry

/-- (helper) -/
theorem length_pad (a b : ℕ) : (pad a b).length = Nat.size a + Nat.size b + 1 := by
  sorry

/-- (helper) -/
theorem fn_pad {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => pad (f x).val (g x).val := by
  sorry

/-- **The sum of two numbers in binary.** -/
theorem fn_addBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val + (g x).val⟩ : Bin) := by
  sorry

alias _root_.Veil.PolyTime.Fn.addBin := fn_addBin

/-- (helper) -/
theorem sub_spec (a b : ℕ) : ((rip subDigit (pad a b) b.bits false).2 = true ↔ a < b) ∧
    ((rip subDigit (pad a b) b.bits false).2 = false → ofBits (rip subDigit (pad a b) b.bits false).1 = a - b) := by
  sorry

/-- **The difference of two numbers in binary, or zero.** -/
theorem fn_subBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val - (g x).val⟩ : Bin) := by
  sorry

alias _root_.Veil.PolyTime.Fn.subBin := fn_subBin

/-- **The comparison of two numbers in binary.** -/
theorem fn_leBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => decide ((f x).val ≤ (g x).val) := by
  sorry

alias _root_.Veil.PolyTime.Fn.leBin := fn_leBin

/-- (helper) -/
theorem size_shift (b k : ℕ) : Nat.size (b * 2 ^ k) ≤ Nat.size b + k := by
  sorry

/-- **The product of two numbers in binary.** -/
theorem fn_mulBin {f g : α → Bin} (hf : Fn f) (hg : Fn g) : Fn fun x => (⟨(f x).val * (g x).val⟩ : Bin) := by
  sorry

alias _root_.Veil.PolyTime.Fn.mulBin := fn_mulBin

/-- **The sum of a list of numbers in binary.** -/
theorem fn_sumBin {l : α → List Bin} (hl : Fn l) : Fn fun x => (⟨((l x).map Bin.val).sum⟩ : Bin) := by
  sorry

alias _root_.Veil.PolyTime.Fn.sumBin := fn_sumBin

/-- **A number in unary, written in binary.** -/
theorem fn_toBin {n : α → ℕ} (hn : Fn n) : Fn fun x => (⟨n x⟩ : Bin) := by
  sorry

alias _root_.Veil.PolyTime.Fn.toBin := fn_toBin

end Veil.AdviceNPTools
