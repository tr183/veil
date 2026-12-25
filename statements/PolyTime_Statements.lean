/-
veil: how hard a computation is, part 1: a model of computation whose steps are counted from the program's text, and
the classes P and NP over it (for Propositions 4.4, 10.32, and 10.33). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/PolyTime.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.PolyTime: programs, their steps, polynomial time, and NP

**Data.** `Datum`: a leaf, or a node with two trees below it. Its size is its number of leaves and nodes. A list is a
node whose left part is the first item and whose right part is the rest; a whole number is a list read by its length,
so it is written in unary, and hardness for numbers written so is *strong* hardness. Every tree can be read as a value
of each type used (`Rep`), so there are no malformed inputs, and names (of observations, vertices, terms) are
themselves trees.

**Programs.** `Prog` is a language of nine constructs: give back the input; a leaf; the left part; the right part; a
pair; one program after another; a branch; a test whether the two parts of the input are equal; and a loop that runs a
program as many times as the size of the left part of its input. `Prog.eval` is what a program returns and `Prog.time`
the steps it takes. Both are computed from the program's text: nothing can be declared to take fewer steps than it
does. Each construct is charged at least the size of what it is given, so a program that makes large data pays for it
(`size_eval_le_time`). A function is `InPolyTime` when some program computes it within a polynomial number of steps in the
size of its input.

**Classes.** `InP`, `InNP` (a certificate of polynomial size, checked in P), `NPHard` (every problem in NP reduces to
it by a map of the class), and `NPComplete` take the class `C` of maps as an argument, so that the same words state them
for `InPolyTime` and for Turing machines (`Veil.TuringLink`).

**What is proved here.** The rules by which `InPolyTime` is closed: composition, pairs, branches, loops whose state stays
polynomial (`InPolyTime.loop`, `InPolyTime.fold`), and, on typed values, `Fn` with lists (`Fn.flatMap`, `map`, `filter`, `any`,
`all`), counts, products, and comparisons. That a map or a check in the later modules runs in polynomial time is
proved with these rules and assumed nowhere.

**What is not proved here.** That these programs compute in polynomial time what Turing machines do. It is standard:
each construct is one pass over its data, and a machine with a polynomial clock is run by nested loops. No proof about
`InPolyTime` uses it. But the textbook theorems of `Veil.HardProblems` were proved for Turing machines, so to cite them
for `InPolyTime` rests on this link, or on redoing their proofs for these programs. `Veil.TuringLink` states the theorems
about Turing machines, with the link as a named premise.
-/

namespace Veil.PolyTime

/-! ## 1. Data -/

/-- (definition) Finite binary trees, the data of the programs. -/
inductive Datum where
  | leaf : Datum
  | node (l r : Datum) : Datum
  deriving DecidableEq

section DatumRules

/-- (definition) The number of leaves and nodes. -/
def Datum.size : Datum → ℕ
  | leaf => 1
  | node l r => l.size + r.size + 1

/-- (definition) The left part; a leaf's is a leaf. -/
def Datum.fst : Datum → Datum
  | leaf => leaf
  | node l _ => l

/-- (definition) The right part; a leaf's is a leaf. -/
def Datum.snd : Datum → Datum
  | leaf => leaf
  | node _ r => r

/-- (definition) The answer yes. -/
def Datum.yes : Datum := node leaf leaf

/-- (definition) The items of a list written as a tree. -/
def Datum.items : Datum → List Datum
  | leaf => []
  | node h t => h :: t.items

/-- (definition) A list of trees written as a tree. -/
def Datum.ofItems : List Datum → Datum
  | [] => leaf
  | h :: t => node h (ofItems t)

/-- (helper) -/
theorem Datum.size_pos (x : Datum) : 1 ≤ x.size := by
  sorry

/-- (helper) -/
theorem Datum.size_fst_le (x : Datum) : x.fst.size ≤ x.size := by
  sorry

/-- (helper) -/
theorem Datum.size_snd_le (x : Datum) : x.snd.size ≤ x.size := by
  sorry

/-- (helper) -/
@[simp] theorem Datum.items_ofItems (l : List Datum) : (ofItems l).items = l := by
  sorry

/-- (helper) The size of a list is the sizes of its items, one more for each, and one. -/
theorem Datum.size_eq_items (x : Datum) : x.size = (x.items.map fun h => h.size + 1).sum + 1 := by
  sorry

/-- (helper) -/
theorem Datum.length_items_lt (x : Datum) : x.items.length < x.size := by
  sorry

/-- (helper) -/
theorem Datum.size_item_le {x h : Datum} (hh : h ∈ x.items) : h.size ≤ x.size := by
  sorry

end DatumRules

open Datum

/-! ## 2. Programs and their steps -/

/-- (definition) The programs. -/
inductive Prog where
  /-- the input itself -/
  | id : Prog
  /-- a leaf, whatever the input -/
  | leaf : Prog
  /-- the left part of the input -/
  | fst : Prog
  /-- the right part of the input -/
  | snd : Prog
  /-- the pair of what two programs return on the input -/
  | pair (p q : Prog) : Prog
  /-- `p` on what `q` returns -/
  | comp (p q : Prog) : Prog
  /-- `p` if `c` returns a node, `q` if it returns a leaf -/
  | ite (c p q : Prog) : Prog
  /-- whether the two parts of the input are equal -/
  | eq : Prog
  /-- `p`, run on the right part of the input as many times as the size of the left part -/
  | loop (p : Prog) : Prog

/-- (definition) The steps of running `n` times a program that returns `f` and takes `t`, from the state `s`. -/
def loopTime (f : Datum → Datum) (t : Datum → ℕ) : ℕ → Datum → ℕ
  | 0, _ => 0
  | n + 1, s => t s + loopTime f t n (f s)

/-- (definition) What a program returns. -/
def Prog.eval : Prog → Datum → Datum
  | .id, x => x
  | .leaf, _ => Datum.leaf
  | .fst, x => x.fst
  | .snd, x => x.snd
  | .pair p q, x => node (p.eval x) (q.eval x)
  | .comp p q, x => p.eval (q.eval x)
  | .ite c p q, x => if c.eval x = Datum.leaf then q.eval x else p.eval x
  | .eq, x => if x.fst = x.snd then yes else Datum.leaf
  | .loop p, x => p.eval^[x.fst.size] x.snd

/-- (definition) **The steps a program takes.** Every construct is charged the size of its input, a comparison three
times that, and the steps of the programs it runs, each on what it is given. -/
def Prog.time : Prog → Datum → ℕ
  | .id, x => x.size
  | .leaf, x => x.size
  | .fst, x => x.size
  | .snd, x => x.size
  | .pair p q, x => x.size + p.time x + q.time x
  | .comp p q, x => x.size + q.time x + p.time (q.eval x)
  | .ite c p q, x => x.size + c.time x + if c.eval x = Datum.leaf then q.time x else p.time x
  | .eq, x => 3 * x.size
  | .loop p, x => x.size + loopTime p.eval p.time x.fst.size x.snd

/-- (helper) -/
theorem size_le_loopTime {f : Datum → Datum} {t : Datum → ℕ} (h : ∀ x, (f x).size ≤ t x) (n : ℕ) (s : Datum) :
    (f^[n] s).size ≤ s.size + loopTime f t n s := by
  sorry

/-- **What a program returns is no larger than the steps it took.** So no program makes large data for free. -/
theorem size_eval_le_time (p : Prog) (x : Datum) : (p.eval x).size ≤ p.time x := by
  sorry

/-! ## 3. Polynomial bounds -/

/-- (definition) A count is bounded by a polynomial in the size of the input. -/
def PolyBdd (t : Datum → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ x, t x ≤ P.eval x.size

/-- (helper) A polynomial with whole coefficients rises. -/
theorem peval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  sorry

section PolyBddRules

/-- (helper) -/
theorem PolyBdd.of_le {s t : Datum → ℕ} (ht : PolyBdd t) (h : ∀ x, s x ≤ t x) : PolyBdd s := by
  sorry

/-- (helper) -/
theorem PolyBdd.size : PolyBdd Datum.size := by
  sorry

/-- (helper) -/
theorem PolyBdd.const (n : ℕ) : PolyBdd fun _ => n := by
  sorry

/-- (helper) -/
theorem PolyBdd.add {s t : Datum → ℕ} (hs : PolyBdd s) (ht : PolyBdd t) : PolyBdd fun x => s x + t x := by
  sorry

/-- (helper) -/
theorem PolyBdd.mul {s t : Datum → ℕ} (hs : PolyBdd s) (ht : PolyBdd t) : PolyBdd fun x => s x * t x := by
  sorry

/-- (helper) A polynomial of a bounded count is bounded. -/
theorem PolyBdd.peval {s : Datum → ℕ} (hs : PolyBdd s) (Q : Polynomial ℕ) : PolyBdd fun x => Q.eval (s x) := by
  sorry

end PolyBddRules

/-- (definition) **Polynomial time.** Some program computes `f`, in a number of steps bounded by a polynomial in the
size of the input. -/
def InPolyTime (f : Datum → Datum) : Prop := ∃ p : Prog, (∀ x, p.eval x = f x) ∧ PolyBdd p.time

section InPolyTimeRules

/-- (helper) -/
theorem InPolyTime.congr {f g : Datum → Datum} (hf : InPolyTime f) (h : ∀ x, f x = g x) : InPolyTime g := by
  sorry

/-- (helper) What a polynomial-time map returns is of polynomial size. -/
theorem InPolyTime.size {f : Datum → Datum} (hf : InPolyTime f) : PolyBdd fun x => (f x).size := by
  sorry

/-- (helper) -/
theorem InPolyTime.id : InPolyTime fun x => x := by
  sorry

/-- (helper) -/
theorem InPolyTime.leaf : InPolyTime fun _ => Datum.leaf := by
  sorry

/-- (helper) -/
theorem InPolyTime.fst : InPolyTime Datum.fst := by
  sorry

/-- (helper) -/
theorem InPolyTime.snd : InPolyTime Datum.snd := by
  sorry

/-- (helper) -/
theorem InPolyTime.eq : InPolyTime fun x => if x.fst = x.snd then yes else Datum.leaf := by
  sorry

/-- (helper) -/
theorem InPolyTime.pair {f g : Datum → Datum} (hf : InPolyTime f) (hg : InPolyTime g) : InPolyTime fun x => node (f x) (g x) := by
  sorry

/-- **One polynomial-time map after another is one.** -/
theorem InPolyTime.comp {f g : Datum → Datum} (hf : InPolyTime f) (hg : InPolyTime g) : InPolyTime fun x => f (g x) := by
  sorry

/-- (helper) -/
theorem InPolyTime.ite {c f g : Datum → Datum} (hc : InPolyTime c) (hf : InPolyTime f) (hg : InPolyTime g) :
    InPolyTime fun x => if c x = Datum.leaf then g x else f x := by
  sorry

/-- (helper) -/
theorem InPolyTime.const (c : Datum) : InPolyTime fun _ => c := by
  sorry

/-- (helper) -/
theorem InPolyTime.loopTime_le {f : Datum → Datum} {t : Datum → ℕ} {M : ℕ} (n : ℕ) (s : Datum)
    (h : ∀ i ≤ n, t (f^[i] s) ≤ M) : loopTime f t n s ≤ n * M := by
  sorry

/-- **A loop whose state stays of polynomial size runs in polynomial time.** -/
theorem InPolyTime.loop {S n s : Datum → Datum} (hS : InPolyTime S) (hn : InPolyTime n) (hs : InPolyTime s) {M : Datum → ℕ} (hM : PolyBdd M)
    (h : ∀ x, ∀ i ≤ (n x).size, (S^[i] (s x)).size ≤ M x) : InPolyTime fun x => S^[(n x).size] (s x) := by
  sorry

/-- (definition) One step along a list: `x` is the rest of the list, then the state and what stays fixed. -/
def InPolyTime.walk (G : Datum → Datum) (x : Datum) : Datum :=
  if x.fst = Datum.leaf then x
  else node x.fst.snd (node (G (node x.snd.fst (node x.fst.fst x.snd.snd))) x.snd.snd)

/-- (helper) -/
theorem InPolyTime.walk_iterate (G : Datum → Datum) (c : Datum) (n : ℕ) (l s : Datum) :
    (walk G)^[n] (node l (node s c)) =
      node (Datum.snd^[n] l) (node ((l.items.take n).foldl (fun s h => G (node s (node h c))) s) c) := by
  sorry

/-- (helper) -/
theorem InPolyTime.size_iterate_snd (n : ℕ) (l : Datum) : (Datum.snd^[n] l).size ≤ l.size := by
  sorry

/-- **A pass along a list whose state stays of polynomial size runs in polynomial time.** -/
theorem InPolyTime.fold {G l s c : Datum → Datum} (hG : InPolyTime G) (hl : InPolyTime l) (hs : InPolyTime s) (hc : InPolyTime c) {M : Datum → ℕ}
    (hM : PolyBdd M)
    (h : ∀ x k, (((l x).items.take k).foldl (fun s h => G (node s (node h (c x)))) (s x)).size ≤ M x) :
    InPolyTime fun x => (l x).items.foldl (fun s h => G (node s (node h (c x)))) (s x) := by
  sorry

/-- (helper) -/
theorem InPolyTime.items_revOnto (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => node h s) s).items = l.reverse ++ s.items := by
  sorry

/-- (helper) -/
theorem InPolyTime.size_revOnto (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => node h s) s).size = (l.map fun h => h.size + 1).sum + s.size := by
  sorry

/-- (helper) -/
theorem InPolyTime.size_revOnto_take (a s : Datum) (k : ℕ) :
    ((a.items.take k).foldl (fun s h => node h s) s).size ≤ a.size + s.size := by
  sorry

/-- (helper) A list put back to front before another. -/
theorem InPolyTime.revOnto {a b : Datum → Datum} (ha : InPolyTime a) (hb : InPolyTime b) :
    InPolyTime fun x => (a x).items.foldl (fun s h => node h s) (b x) := by
  sorry

/-- (helper) The size of a pass that puts what `g` makes of each item before the state. -/
theorem InPolyTime.size_flat {g : Datum → Datum} {B : ℕ} (c : Datum) (l : List Datum) (s : Datum)
    (hB : ∀ h ∈ l, (g (node h c)).size ≤ B) :
    (l.foldl (fun s h => (g (node h c)).items.foldl (fun s h => node h s) s) s).size ≤ l.length * B + s.size := by
  sorry

/-- (helper) -/
theorem InPolyTime.items_flat (g : Datum → Datum) (c : Datum) (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => (g (node h c)).items.foldl (fun s h => node h s) s) s).items =
      (l.flatMap fun h => (g (node h c)).items).reverse ++ s.items := by
  sorry

/-- **What a map makes of each item of a list, joined, is made in polynomial time.** -/
theorem InPolyTime.flatMap {a c g : Datum → Datum} (ha : InPolyTime a) (hc : InPolyTime c) (hg : InPolyTime g) :
    ∃ F, InPolyTime F ∧ ∀ x, (F x).items = (a x).items.flatMap fun h => (g (node h (c x))).items := by
  sorry

end InPolyTimeRules

/-! ## 4. Classes of problems -/

/-- (definition) **P over a class of maps `C`.** A problem, a set of inputs, is in it when a map of the class answers
yes on the problem's inputs and no on the others. -/
def InP (C : (Datum → Datum) → Prop) (L : Set Datum) : Prop :=
  ∃ f, C f ∧ ∀ x, (x ∈ L → f x = yes) ∧ (x ∉ L → f x = Datum.leaf)

/-- (definition) **NP over a class of maps `C`.** An input is in the problem exactly when it has a certificate of
polynomial size that a check in P accepts. -/
def InNP (C : (Datum → Datum) → Prop) (L : Set Datum) : Prop :=
  ∃ V, InP C V ∧ ∃ q : Polynomial ℕ, ∀ x, x ∈ L ↔ ∃ c, c.size ≤ q.eval x.size ∧ node x c ∈ V

/-- (definition) `L` reduces to `L'` by a map of the class. -/
def Reduces (C : (Datum → Datum) → Prop) (L L' : Set Datum) : Prop := ∃ f, C f ∧ ∀ x, x ∈ L ↔ f x ∈ L'

/-- (definition) Every problem in NP reduces to `L`. -/
def NPHard (C : (Datum → Datum) → Prop) (L : Set Datum) : Prop := ∀ L', InNP C L' → Reduces C L' L

/-- (definition) In NP, and NP-hard. -/
def NPComplete (C : (Datum → Datum) → Prop) (L : Set Datum) : Prop := InNP C L ∧ NPHard C L

/-- (definition) P = NP: every problem in NP is in P. (That P is within NP is `inNP_of_inP`.) -/
def PEqNP (C : (Datum → Datum) → Prop) : Prop := ∀ L, InNP C L → InP C L

/-- **Hardness passes along a reduction.** -/
theorem NPHard.of_reduces {L L' : Set Datum} (h : NPHard InPolyTime L) (hr : Reduces InPolyTime L L') : NPHard InPolyTime L' := by
  sorry

/-- (helper) -/
theorem InP.of_reduces {L L' : Set Datum} (h : InP InPolyTime L') (hr : Reduces InPolyTime L L') : InP InPolyTime L := by
  sorry

/-- **An NP-hard problem in P gives P = NP.** -/
theorem PEqNP.of_hard {L : Set Datum} (h : NPHard InPolyTime L) (hP : InP InPolyTime L) : PEqNP InPolyTime := by
  sorry

/-- **P is within NP.** -/
theorem inNP_of_inP {L : Set Datum} (h : InP InPolyTime L) : InNP InPolyTime L := by
  sorry

/-! ## 5. Typed values -/

/-- (definition) A way to read every tree as a value of `α`, every value being read from some tree. -/
class Rep (α : Type) where
  /-- the value a tree is read as -/
  read : Datum → α
  /-- every value has a tree -/
  onto : Function.Surjective read

export Rep (read)

instance : Rep Datum := ⟨fun x => x, fun x => ⟨x, rfl⟩⟩
/-- A yes or no: a node or a leaf. -/
instance : Rep Bool := ⟨fun x => decide (x ≠ Datum.leaf), fun b => by
  cases b
  · exact ⟨Datum.leaf, by simp⟩
  · exact ⟨yes, by simp [yes]⟩⟩
instance : Rep Unit := ⟨fun _ => (), fun _ => ⟨Datum.leaf, rfl⟩⟩
/-- A whole number, in unary: the length of a list. -/
instance : Rep ℕ := ⟨fun x => x.items.length, fun n => ⟨ofItems (List.replicate n Datum.leaf), by simp⟩⟩
instance {α β : Type} [Rep α] [Rep β] : Rep (α × β) := ⟨fun x => (read x.fst, read x.snd), fun ⟨a, b⟩ => by
  obtain ⟨x, rfl⟩ := Rep.onto a
  obtain ⟨y, rfl⟩ := Rep.onto b
  exact ⟨node x y, rfl⟩⟩
instance {α : Type} [Rep α] : Rep (List α) := ⟨fun x => x.items.map read, fun l => by
  induction l with
  | nil => exact ⟨Datum.leaf, rfl⟩
  | cons a t ih =>
    obtain ⟨x, rfl⟩ := Rep.onto a
    obtain ⟨y, rfl⟩ := ih
    exact ⟨node x y, rfl⟩⟩

/-- (helper) -/
theorem read_tree (x : Datum) : (read x : Datum) = x := by
  sorry
/-- (helper) -/
theorem read_bool (x : Datum) : (read x : Bool) = decide (x ≠ Datum.leaf) := by
  sorry
/-- (helper) -/
theorem read_nat (x : Datum) : (read x : ℕ) = x.items.length := by
  sorry
/-- (helper) -/
theorem read_prod {α β : Type} [Rep α] [Rep β] (x : Datum) : (read x : α × β) = (read x.fst, read x.snd) := by
  sorry
/-- (helper) -/
theorem read_list {α : Type} [Rep α] (x : Datum) : (read x : List α) = x.items.map read := by
  sorry

/-- (definition) The set of inputs that a property of values holds of. -/
def lang {α : Type} [Rep α] (Q : α → Prop) : Set Datum := {x | Q (read x)}

/-- (definition) **A map on values computed by a map of the class `C`** on the trees that are read as them. -/
def FnC (C : (Datum → Datum) → Prop) {α β : Type} [Rep α] [Rep β] (f : α → β) : Prop :=
  ∃ F, C F ∧ ∀ x, read (F x) = f (read x)

/-- (definition) A map on values computed in polynomial time. -/
abbrev Fn {α β : Type} [Rep α] [Rep β] (f : α → β) : Prop := FnC InPolyTime f

section FnRules

variable {α β γ δ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ]

/-- (helper) -/
theorem Fn.congr {f g : α → β} (hf : Fn f) (h : ∀ x, f x = g x) : Fn g := by
  sorry

/-- (helper) -/
theorem Fn.id : Fn fun x : α => x := by
  sorry

/-- (helper) -/
theorem Fn.const (b : β) : Fn fun _ : α => b := by
  sorry

/-- (helper) -/
theorem Fn.comp {f : β → γ} {g : α → β} (hf : Fn f) (hg : Fn g) : Fn fun x => f (g x) := by
  sorry

/-- (helper) -/
theorem Fn.pair {f : α → β} {g : α → γ} (hf : Fn f) (hg : Fn g) : Fn fun x => (f x, g x) := by
  sorry

/-- (helper) -/
theorem Fn.fst {f : α → β × γ} (hf : Fn f) : Fn fun x => (f x).1 := by
  sorry

/-- (helper) -/
theorem Fn.snd {f : α → β × γ} (hf : Fn f) : Fn fun x => (f x).2 := by
  sorry

/-- (helper) A pair of trees as one tree, a name made of two names. -/
theorem Fn.join {f g : α → Datum} (hf : Fn f) (hg : Fn g) : Fn fun x => node (f x) (g x) := by
  sorry

/-- (helper) -/
theorem Fn.ite {c : α → Bool} {f g : α → β} (hc : Fn c) (hf : Fn f) (hg : Fn g) :
    Fn fun x => if c x = true then f x else g x := by
  sorry

/-- (helper) -/
theorem Fn.not {c : α → Bool} (hc : Fn c) : Fn fun x => !c x := by
  sorry

/-- (helper) -/
theorem Fn.and {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => c x && d x := by
  sorry

/-- (helper) -/
theorem Fn.or {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => c x || d x := by
  sorry

/-- (helper) Two names are compared. -/
theorem Fn.eqTree {f g : α → Datum} (hf : Fn f) (hg : Fn g) : Fn fun x => decide (f x = g x) := by
  sorry

/-- (helper) -/
theorem Fn.eqBool {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => decide (c x = d x) := by
  sorry

/-- **Lists: each item gives a list, and these are joined.** -/
theorem Fn.flatMap {l : γ → List α} {g : α → γ → List β} (hl : Fn l) (hg : Fn fun p : α × γ => g p.1 p.2) :
    Fn fun x => (l x).flatMap fun a => g a x := by
  sorry

/-- (helper) -/
theorem Fn.single {f : α → β} (hf : Fn f) : Fn fun x => [f x] := by
  sorry

/-- (helper) -/
theorem Fn.cons {f : α → β} {l : α → List β} (hf : Fn f) (hl : Fn l) : Fn fun x => f x :: l x := by
  sorry

/-- (helper) -/
theorem Fn.map {l : γ → List α} {g : α → γ → β} (hl : Fn l) (hg : Fn fun p : α × γ => g p.1 p.2) :
    Fn fun x => (l x).map fun a => g a x := by
  sorry

/-- (helper) -/
theorem Fn.append {l m : α → List β} (hl : Fn l) (hm : Fn m) : Fn fun x => l x ++ m x := by
  sorry

/-- (helper) -/
theorem Fn.filter {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).filter fun a => p a x := by
  sorry

/-- (helper) -/
theorem Fn.isNil {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).isEmpty := by
  sorry

/-- **Some item of a list passes a test.** -/
theorem Fn.any {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).any fun a => p a x := by
  sorry

/-- **Every item of a list passes a test.** -/
theorem Fn.all {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).all fun a => p a x := by
  sorry

/-- (helper) A name is on a list. -/
theorem Fn.mem {f : α → Datum} {l : α → List Datum} (hf : Fn f) (hl : Fn l) : Fn fun x => decide (f x ∈ l x) := by
  sorry

/-- **The number of items of a list.** -/
theorem Fn.length {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).length := by
  sorry

/-- (helper) -/
theorem Fn.units {n : α → ℕ} (hn : Fn n) : Fn fun x => List.replicate (n x) () := by
  sorry

/-- (helper) -/
theorem Fn.add {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x + n x := by
  sorry

/-- (helper) -/
theorem Fn.mul {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x * n x := by
  sorry

/-- (helper) One number less another, by a pass along one that shortens the other. -/
theorem Fn.sub {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x - n x := by
  sorry

/-- (helper) -/
theorem Fn.le {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => decide (m x ≤ n x) := by
  sorry

/-- (helper) -/
theorem Fn.eqNat {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => decide (m x = n x) := by
  sorry

/-- (definition) A list with each item kept once. -/
def Fn.once (l : List Datum) (s : Datum) : Datum := l.foldl (fun s h => if h ∈ s.items then s else node h s) s

/-- (helper) -/
theorem Fn.once_spec (l : List Datum) (s : Datum) (hs : s.items.Nodup) :
    (once l s).items.Nodup ∧ (∀ a, a ∈ (once l s).items ↔ a ∈ s.items ∨ a ∈ l) ∧
      (once l s).size ≤ (l.map fun h => h.size + 1).sum + s.size := by
  sorry

/-- **A list of names with each kept once is made in polynomial time.** -/
theorem Fn.onceList {l : γ → List Datum} (hl : Fn l) : Fn fun x => (once (l x) Datum.leaf).items := by
  sorry

/-- (helper) -/
theorem Fn.mem_onceList {l : List Datum} {a : Datum} : a ∈ (once l Datum.leaf).items ↔ a ∈ l := by
  sorry

/-- (helper) -/
theorem Fn.length_onceList (l : List Datum) : (once l Datum.leaf).items.length = l.toFinset.card := by
  sorry

/-- **The number of different names on a list.** -/
theorem Fn.card {l : γ → List Datum} (hl : Fn l) : Fn fun x => (l x).toFinset.card := by
  sorry

/-- (helper) The first of a list of lists, none if there is none. -/
theorem Fn.headList {l : γ → List (List α)} (hl : Fn l) : Fn fun x => (l x).headD [] := by
  sorry

/-- (helper) A list without its first item. -/
theorem Fn.tail {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).tail := by
  sorry

end FnRules

/-! ## 6. Problems on typed values -/

section Typed
variable {α β : Type} [Rep α] [Rep β]

/-- **A property that a polynomial-time check decides is in P.** -/
theorem inP_of {Q : α → Prop} {c : α → Bool} (hc : Fn c) (h : ∀ a, Q a ↔ c a = true) : InP InPolyTime (lang Q) := by
  sorry

/-- **A problem in P is decided by a polynomial-time check of its values.** -/
theorem check_of_inP {Q : α → Prop} (h : InP InPolyTime (lang Q)) :
    ∃ f, InPolyTime f ∧ ∀ x : Datum, Q (read x) ↔ (read (f x) : Bool) = true := by
  sorry

/-- **A reduction between properties of values.** -/
theorem reduces_of {Q : α → Prop} {Q' : β → Prop} {m : α → β} (hm : Fn m) (h : ∀ a, Q a ↔ Q' (m a)) :
    Reduces InPolyTime (lang Q) (lang Q') := by
  sorry

/-- **Membership in NP, with a list of names as the certificate.** Let `cand` make in polynomial time a list of names
for each value, and `ver` check a value with a list of names in polynomial time. If `ver` accepts only values with the
property, and accepts for each of them some part of its list, the property is in NP: the part is no larger than the
list, so of polynomial size. -/
theorem inNP_of {Q : α → Prop} {cand : α → List Datum} {ver : α × List Datum → Bool} (hc : Fn cand) (hv : Fn ver)
    (sound : ∀ a S, ver (a, S) = true → Q a)
    (complete : ∀ a, Q a → ∃ S, S.Sublist (cand a) ∧ ver (a, S) = true) : InNP InPolyTime (lang Q) := by
  sorry

end Typed

end Veil.PolyTime
