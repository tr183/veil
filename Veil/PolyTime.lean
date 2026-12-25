/-
veil: how hard a computation is, part 1: a model of computation whose steps are counted from the program's text, and
the classes P and NP over it (for Propositions 4.4, 10.32, and 10.33). PROOFS, 24 December 2026.
The statements are those of statements/PolyTime_Statements.lean, word for word. Helper lemmas carry docstrings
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
theorem Datum.size_pos (x : Datum) : 1 ≤ x.size := by cases x <;> simp [size]

/-- (helper) -/
theorem Datum.size_fst_le (x : Datum) : x.fst.size ≤ x.size := by cases x <;> simp [size, fst]; omega

/-- (helper) -/
theorem Datum.size_snd_le (x : Datum) : x.snd.size ≤ x.size := by cases x <;> simp [size, snd]; omega

/-- (helper) -/
@[simp] theorem Datum.items_ofItems (l : List Datum) : (ofItems l).items = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [ofItems, items, ih]

/-- (helper) The size of a list is the sizes of its items, one more for each, and one. -/
theorem Datum.size_eq_items (x : Datum) : x.size = (x.items.map fun h => h.size + 1).sum + 1 := by
  induction x with
  | leaf => rfl
  | node h t _ ih => simp only [size, items, List.map_cons, List.sum_cons]; omega

/-- (helper) -/
theorem Datum.length_items_lt (x : Datum) : x.items.length < x.size := by
  induction x with
  | leaf => simp [items, size]
  | node h t _ ih => simp only [size, items, List.length_cons]; have := h.size_pos; omega

/-- (helper) -/
theorem Datum.size_item_le {x h : Datum} (hh : h ∈ x.items) : h.size ≤ x.size := by
  induction x with
  | leaf => simp [items] at hh
  | node a t _ ih =>
    simp only [items, List.mem_cons] at hh
    rcases hh with rfl | hh
    · simp only [size]; omega
    · have := ih hh; simp only [size]; omega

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
  induction n generalizing s with
  | zero => simp [loopTime]
  | succ n ih =>
    rw [Function.iterate_succ_apply, loopTime]
    have := ih (f s); have := h s; omega

/-- **What a program returns is no larger than the steps it took.** So no program makes large data for free. -/
theorem size_eval_le_time (p : Prog) (x : Datum) : (p.eval x).size ≤ p.time x := by
  induction p generalizing x with
  | id => exact le_rfl
  | leaf => exact x.size_pos
  | fst => exact x.size_fst_le
  | snd => exact x.size_snd_le
  | pair p q hp hq => have := hp x; have := hq x; have := x.size_pos; simp only [Prog.eval, Prog.time, size]; omega
  | comp p q hp hq => have := hp (q.eval x); simp only [Prog.eval, Prog.time]; omega
  | ite c p q hc hp hq =>
    have := hp x; have := hq x
    simp only [Prog.eval, Prog.time]; split_ifs <;> omega
  | eq => have := x.size_pos; simp only [Prog.eval, Prog.time]; split_ifs <;> simp [yes, size] <;> omega
  | loop p hp =>
    have h1 := size_le_loopTime hp x.fst.size x.snd
    have h2 := x.size_snd_le
    simp only [Prog.eval, Prog.time]
    omega

/-! ## 3. Polynomial bounds -/

/-- (definition) A count is bounded by a polynomial in the size of the input. -/
def PolyBdd (t : Datum → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ x, t x ≤ P.eval x.size

/-- (helper) A polynomial with whole coefficients rises. -/
theorem peval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

section PolyBddRules

/-- (helper) -/
theorem PolyBdd.of_le {s t : Datum → ℕ} (ht : PolyBdd t) (h : ∀ x, s x ≤ t x) : PolyBdd s := by
  exact let ⟨P, hP⟩ := ht; ⟨P, fun x => (h x).trans (hP x)⟩

/-- (helper) -/
theorem PolyBdd.size : PolyBdd Datum.size := by
  exact ⟨Polynomial.X, fun x => by simp⟩

/-- (helper) -/
theorem PolyBdd.const (n : ℕ) : PolyBdd fun _ => n := by
  exact ⟨Polynomial.C n, fun x => by simp⟩

/-- (helper) -/
theorem PolyBdd.add {s t : Datum → ℕ} (hs : PolyBdd s) (ht : PolyBdd t) : PolyBdd fun x => s x + t x := by
  exact let ⟨P, hP⟩ := hs; let ⟨Q, hQ⟩ := ht
    ⟨P + Q, fun x => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hP x) (hQ x)⟩

/-- (helper) -/
theorem PolyBdd.mul {s t : Datum → ℕ} (hs : PolyBdd s) (ht : PolyBdd t) : PolyBdd fun x => s x * t x := by
  exact let ⟨P, hP⟩ := hs; let ⟨Q, hQ⟩ := ht
    ⟨P * Q, fun x => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hP x) (hQ x)⟩

/-- (helper) A polynomial of a bounded count is bounded. -/
theorem PolyBdd.peval {s : Datum → ℕ} (hs : PolyBdd s) (Q : Polynomial ℕ) : PolyBdd fun x => Q.eval (s x) := by
  exact let ⟨P, hP⟩ := hs
    ⟨Q.comp P, fun x => by rw [Polynomial.eval_comp]; exact peval_mono Q (hP x)⟩

end PolyBddRules

/-- (definition) **Polynomial time.** Some program computes `f`, in a number of steps bounded by a polynomial in the
size of the input. -/
def InPolyTime (f : Datum → Datum) : Prop := ∃ p : Prog, (∀ x, p.eval x = f x) ∧ PolyBdd p.time

section InPolyTimeRules

/-- (helper) -/
theorem InPolyTime.congr {f g : Datum → Datum} (hf : InPolyTime f) (h : ∀ x, f x = g x) : InPolyTime g := by
  exact (funext h : f = g) ▸ hf

/-- (helper) What a polynomial-time map returns is of polynomial size. -/
theorem InPolyTime.size {f : Datum → Datum} (hf : InPolyTime f) : PolyBdd fun x => (f x).size := by
  exact let ⟨p, h, ht⟩ := hf; ht.of_le fun x => h x ▸ size_eval_le_time p x

/-- (helper) -/
theorem InPolyTime.id : InPolyTime fun x => x := by
  exact ⟨.id, fun _ => rfl, PolyBdd.size⟩

/-- (helper) -/
theorem InPolyTime.leaf : InPolyTime fun _ => Datum.leaf := by
  exact ⟨.leaf, fun _ => rfl, PolyBdd.size⟩

/-- (helper) -/
theorem InPolyTime.fst : InPolyTime Datum.fst := by
  exact ⟨.fst, fun _ => rfl, PolyBdd.size⟩

/-- (helper) -/
theorem InPolyTime.snd : InPolyTime Datum.snd := by
  exact ⟨.snd, fun _ => rfl, PolyBdd.size⟩

/-- (helper) -/
theorem InPolyTime.eq : InPolyTime fun x => if x.fst = x.snd then yes else Datum.leaf := by
  exact ⟨.eq, fun _ => rfl, (PolyBdd.const 3).mul PolyBdd.size⟩

/-- (helper) -/
theorem InPolyTime.pair {f g : Datum → Datum} (hf : InPolyTime f) (hg : InPolyTime g) : InPolyTime fun x => node (f x) (g x) := by
  exact let ⟨p, hp, tp⟩ := hf; let ⟨q, hq, tq⟩ := hg
    ⟨.pair p q, fun x => by simp only [Prog.eval, hp, hq], (PolyBdd.size.add tp).add tq⟩

/-- **One polynomial-time map after another is one.** -/
theorem InPolyTime.comp {f g : Datum → Datum} (hf : InPolyTime f) (hg : InPolyTime g) : InPolyTime fun x => f (g x) := by
  obtain ⟨p, hp, P, tp⟩ := hf
  obtain ⟨q, hq, tq⟩ := _root_.id hg
  refine ⟨.comp p q, fun x => by simp only [Prog.eval, hp, hq], ?_⟩
  refine ((PolyBdd.size.add tq).add (hg.size.peval P)).of_le fun x => ?_
  have := tp (q.eval x)
  rw [hq x] at this
  simp only [Prog.time, hq]
  omega

/-- (helper) -/
theorem InPolyTime.ite {c f g : Datum → Datum} (hc : InPolyTime c) (hf : InPolyTime f) (hg : InPolyTime g) :
    InPolyTime fun x => if c x = Datum.leaf then g x else f x := by
  obtain ⟨r, hr, tr⟩ := hc
  obtain ⟨p, hp, tp⟩ := hf
  obtain ⟨q, hq, tq⟩ := hg
  refine ⟨.ite r p q, fun x => by simp only [Prog.eval, hr, hp, hq], ?_⟩
  refine (((PolyBdd.size.add tr).add tp).add tq).of_le fun x => ?_
  simp only [Prog.time]
  split_ifs <;> omega

/-- (helper) -/
theorem InPolyTime.const (c : Datum) : InPolyTime fun _ => c := by
  induction c with
  | leaf => exact leaf
  | node l r hl hr => exact hl.pair hr

/-- (helper) -/
theorem InPolyTime.loopTime_le {f : Datum → Datum} {t : Datum → ℕ} {M : ℕ} (n : ℕ) (s : Datum)
    (h : ∀ i ≤ n, t (f^[i] s) ≤ M) : loopTime f t n s ≤ n * M := by
  induction n generalizing s with
  | zero => simp [loopTime]
  | succ n ih =>
    have h0 := h 0 (Nat.zero_le _)
    have := ih (f s) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    rw [loopTime, Nat.succ_mul]
    simp only [Function.iterate_zero, _root_.id] at h0
    omega

/-- **A loop whose state stays of polynomial size runs in polynomial time.** -/
theorem InPolyTime.loop {S n s : Datum → Datum} (hS : InPolyTime S) (hn : InPolyTime n) (hs : InPolyTime s) {M : Datum → ℕ} (hM : PolyBdd M)
    (h : ∀ x, ∀ i ≤ (n x).size, (S^[i] (s x)).size ≤ M x) : InPolyTime fun x => S^[(n x).size] (s x) := by
  obtain ⟨p, hp, P, tp⟩ := hS
  obtain ⟨q, hq, tq⟩ := hn.pair hs
  have hpe : p.eval = S := funext hp
  refine ⟨.comp (.loop p) q, fun x => by simp only [Prog.eval, hq, hpe, Datum.fst, Datum.snd], ?_⟩
  refine (((PolyBdd.size.add tq).add (hn.pair hs).size).add (hn.size.mul (hM.peval P))).of_le fun x => ?_
  have h1 : loopTime p.eval p.time (n x).size (s x) ≤ (n x).size * P.eval (M x) :=
    loopTime_le _ _ fun i hi => (tp _).trans (peval_mono P (by rw [hpe]; exact h x i hi))
  simp only [Prog.time, hq, Datum.fst, Datum.snd]
  omega

/-- (definition) One step along a list: `x` is the rest of the list, then the state and what stays fixed. -/
def InPolyTime.walk (G : Datum → Datum) (x : Datum) : Datum :=
  if x.fst = Datum.leaf then x
  else node x.fst.snd (node (G (node x.snd.fst (node x.fst.fst x.snd.snd))) x.snd.snd)

/-- (helper) -/
theorem InPolyTime.walk_iterate (G : Datum → Datum) (c : Datum) (n : ℕ) (l s : Datum) :
    (walk G)^[n] (node l (node s c)) =
      node (Datum.snd^[n] l) (node ((l.items.take n).foldl (fun s h => G (node s (node h c))) s) c) := by
  induction n generalizing l s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases l with
    | leaf =>
      have h1 : walk G (node Datum.leaf (node s c)) = node Datum.leaf (node s c) := by simp [walk, Datum.fst]
      rw [h1, ih]; simp [Datum.snd, items]
    | node h t =>
      have h1 : walk G (node (node h t) (node s c)) = node t (node (G (node s (node h c))) c) := by
        simp [walk, Datum.fst, Datum.snd]
      rw [h1, ih]; simp [Datum.snd, items]

/-- (helper) -/
theorem InPolyTime.size_iterate_snd (n : ℕ) (l : Datum) : (Datum.snd^[n] l).size ≤ l.size := by
  induction n generalizing l with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (ih _).trans l.size_snd_le

/-- **A pass along a list whose state stays of polynomial size runs in polynomial time.** -/
theorem InPolyTime.fold {G l s c : Datum → Datum} (hG : InPolyTime G) (hl : InPolyTime l) (hs : InPolyTime s) (hc : InPolyTime c) {M : Datum → ℕ}
    (hM : PolyBdd M)
    (h : ∀ x k, (((l x).items.take k).foldl (fun s h => G (node s (node h (c x)))) (s x)).size ≤ M x) :
    InPolyTime fun x => (l x).items.foldl (fun s h => G (node s (node h (c x)))) (s x) := by
  have hw : InPolyTime (walk G) := by
    have hff := fst.comp fst
    have hfs := snd.comp fst
    have hsf := fst.comp snd
    have hss := snd.comp snd
    exact ite fst (hfs.pair ((hG.comp (hsf.pair (hff.pair hss))).pair hss)) id |>.congr fun x => by rfl
  have h1 := loop hw hl (hl.pair (hs.pair hc)) (M := fun x => (l x).size + M x + (c x).size + 2)
    (((hl.size.add hM).add hc.size).add (PolyBdd.const 2)) fun x i _ => by
      rw [walk_iterate]
      have h2 := h x i
      have h3 := size_iterate_snd i (l x)
      simp only [Datum.size]
      omega
  refine (fst.comp (snd.comp h1)).congr fun x => ?_
  rw [walk_iterate, List.take_of_length_le (length_items_lt _).le]
  rfl

/-- (helper) -/
theorem InPolyTime.items_revOnto (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => node h s) s).items = l.reverse ++ s.items := by
  induction l generalizing s with
  | nil => rfl
  | cons h t ih => simp [ih, items]

/-- (helper) -/
theorem InPolyTime.size_revOnto (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => node h s) s).size = (l.map fun h => h.size + 1).sum + s.size := by
  induction l generalizing s with
  | nil => simp
  | cons h t ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Datum.size]; omega

/-- (helper) -/
theorem InPolyTime.size_revOnto_take (a s : Datum) (k : ℕ) :
    ((a.items.take k).foldl (fun s h => node h s) s).size ≤ a.size + s.size := by
  rw [size_revOnto, a.size_eq_items]
  have : ((a.items.take k).map fun h => h.size + 1).sum ≤ (a.items.map fun h => h.size + 1).sum :=
    ((List.take_sublist k a.items).map _).sum_le_sum fun _ _ => Nat.zero_le _
  omega

/-- (helper) A list put back to front before another. -/
theorem InPolyTime.revOnto {a b : Datum → Datum} (ha : InPolyTime a) (hb : InPolyTime b) :
    InPolyTime fun x => (a x).items.foldl (fun s h => node h s) (b x) := by
  have hG : InPolyTime fun y => node y.snd.fst y.fst := (fst.comp snd).pair fst
  exact (fold hG ha hb leaf (ha.size.add hb.size) fun x k => size_revOnto_take _ _ k)

/-- (helper) The size of a pass that puts what `g` makes of each item before the state. -/
theorem InPolyTime.size_flat {g : Datum → Datum} {B : ℕ} (c : Datum) (l : List Datum) (s : Datum)
    (hB : ∀ h ∈ l, (g (node h c)).size ≤ B) :
    (l.foldl (fun s h => (g (node h c)).items.foldl (fun s h => node h s) s) s).size ≤ l.length * B + s.size := by
  induction l generalizing s with
  | nil => simp
  | cons h t ih =>
    have h1 := ih ((g (node h c)).items.foldl (fun s h => node h s) s) fun h' hh => hB h' (List.mem_cons_of_mem _ hh)
    have h2 := size_revOnto_take (g (node h c)) s (g (node h c)).items.length
    rw [List.take_length] at h2
    have h3 := hB h List.mem_cons_self
    simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

/-- (helper) -/
theorem InPolyTime.items_flat (g : Datum → Datum) (c : Datum) (l : List Datum) (s : Datum) :
    (l.foldl (fun s h => (g (node h c)).items.foldl (fun s h => node h s) s) s).items =
      (l.flatMap fun h => (g (node h c)).items).reverse ++ s.items := by
  induction l generalizing s with
  | nil => simp
  | cons h t ih => simp [ih, items_revOnto]

/-- **What a map makes of each item of a list, joined, is made in polynomial time.** -/
theorem InPolyTime.flatMap {a c g : Datum → Datum} (ha : InPolyTime a) (hc : InPolyTime c) (hg : InPolyTime g) :
    ∃ F, InPolyTime F ∧ ∀ x, (F x).items = (a x).items.flatMap fun h => (g (node h (c x))).items := by
  obtain ⟨P, hP⟩ := _root_.id hg.size
  have hG : InPolyTime fun y => (g y.snd).items.foldl (fun s h => node h s) y.fst := revOnto (hg.comp snd) fst
  have h1 : InPolyTime fun x => (a x).items.foldl
      (fun s h => (g (node h (c x))).items.foldl (fun s h => node h s) s) Datum.leaf := by
    refine fold (M := fun x => (a x).size * P.eval ((a x).size + (c x).size + 1) + 1) hG ha leaf hc
      ((ha.size.mul (((ha.size.add hc.size).add (PolyBdd.const 1)).peval P)).add (PolyBdd.const 1)) fun x k => ?_
    refine (size_flat (B := P.eval ((a x).size + (c x).size + 1)) (c x) _ _ fun h hh => ?_).trans ?_
    · refine (hP _).trans (peval_mono P ?_)
      have := size_item_le (List.mem_of_mem_take hh)
      simp only [Datum.size]; omega
    · have h2 : ((a x).items.take k).length ≤ (a x).size :=
        (List.length_take_le' _ _).trans (length_items_lt _).le
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _
  refine ⟨_, revOnto h1 leaf, fun x => ?_⟩
  rw [items_revOnto, items_flat]
  simp [items]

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
  intro K hK
  obtain ⟨f, hf, h1⟩ := h K hK
  obtain ⟨g, hg, h2⟩ := hr
  exact ⟨fun x => g (f x), hg.comp hf, fun x => (h1 x).trans (h2 _)⟩

/-- (helper) -/
theorem InP.of_reduces {L L' : Set Datum} (h : InP InPolyTime L') (hr : Reduces InPolyTime L L') : InP InPolyTime L := by
  obtain ⟨f, hf, h1⟩ := h
  obtain ⟨g, hg, h2⟩ := hr
  exact ⟨fun x => f (g x), hf.comp hg, fun x => ⟨fun hx => (h1 _).1 ((h2 x).1 hx),
    fun hx => (h1 _).2 fun h => hx ((h2 x).2 h)⟩⟩

/-- **An NP-hard problem in P gives P = NP.** -/
theorem PEqNP.of_hard {L : Set Datum} (h : NPHard InPolyTime L) (hP : InP InPolyTime L) : PEqNP InPolyTime := by
  exact fun K hK => hP.of_reduces (h K hK)

/-- **P is within NP.** -/
theorem inNP_of_inP {L : Set Datum} (h : InP InPolyTime L) : InNP InPolyTime L := by
  refine ⟨{y | y.fst ∈ L}, h.of_reduces ⟨Datum.fst, InPolyTime.fst, fun _ => Iff.rfl⟩, 1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact ⟨Datum.leaf, by simp [Datum.size], hx⟩
  · rintro ⟨c, -, hc⟩; exact hc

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
  exact rfl
/-- (helper) -/
theorem read_bool (x : Datum) : (read x : Bool) = decide (x ≠ Datum.leaf) := by
  exact rfl
/-- (helper) -/
theorem read_nat (x : Datum) : (read x : ℕ) = x.items.length := by
  exact rfl
/-- (helper) -/
theorem read_prod {α β : Type} [Rep α] [Rep β] (x : Datum) : (read x : α × β) = (read x.fst, read x.snd) := by
  exact rfl
/-- (helper) -/
theorem read_list {α : Type} [Rep α] (x : Datum) : (read x : List α) = x.items.map read := by
  exact rfl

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
  exact (funext h : f = g) ▸ hf

/-- (helper) -/
theorem Fn.id : Fn fun x : α => x := by
  exact ⟨_, InPolyTime.id, fun _ => rfl⟩

/-- (helper) -/
theorem Fn.const (b : β) : Fn fun _ : α => b := by
  exact let ⟨c, hc⟩ := Rep.onto b; ⟨_, InPolyTime.const c, fun _ => hc⟩

/-- (helper) -/
theorem Fn.comp {f : β → γ} {g : α → β} (hf : Fn f) (hg : Fn g) : Fn fun x => f (g x) := by
  exact let ⟨F, hF, h1⟩ := hf; let ⟨G, hG, h2⟩ := hg
    ⟨_, hF.comp hG, fun x => by rw [h1, h2]⟩

/-- (helper) -/
theorem Fn.pair {f : α → β} {g : α → γ} (hf : Fn f) (hg : Fn g) : Fn fun x => (f x, g x) := by
  exact let ⟨_, hF, h1⟩ := hf; let ⟨_, hG, h2⟩ := hg
    ⟨_, hF.pair hG, fun x => by rw [read_prod]; simp only [Datum.fst, Datum.snd, h1, h2]⟩

/-- (helper) -/
theorem Fn.fst {f : α → β × γ} (hf : Fn f) : Fn fun x => (f x).1 := by
  exact let ⟨_, hF, h1⟩ := hf; ⟨_, InPolyTime.fst.comp hF, fun x => by beta_reduce; rw [← h1, read_prod]⟩

/-- (helper) -/
theorem Fn.snd {f : α → β × γ} (hf : Fn f) : Fn fun x => (f x).2 := by
  exact let ⟨_, hF, h1⟩ := hf; ⟨_, InPolyTime.snd.comp hF, fun x => by beta_reduce; rw [← h1, read_prod]⟩

/-- (helper) A pair of trees as one tree, a name made of two names. -/
theorem Fn.join {f g : α → Datum} (hf : Fn f) (hg : Fn g) : Fn fun x => node (f x) (g x) := by
  exact let ⟨_, hF, h1⟩ := hf; let ⟨_, hG, h2⟩ := hg
    ⟨_, hF.pair hG, fun x => by beta_reduce; rw [← h1, ← h2]; rfl⟩

/-- (helper) -/
theorem Fn.ite {c : α → Bool} {f g : α → β} (hc : Fn c) (hf : Fn f) (hg : Fn g) :
    Fn fun x => if c x = true then f x else g x := by
  obtain ⟨D, hD, h0⟩ := hc
  obtain ⟨F, hF, h1⟩ := hf
  obtain ⟨G, hG, h2⟩ := hg
  refine ⟨_, hD.ite hF hG, fun x => ?_⟩
  have h3 := h0 x
  rw [read_bool] at h3
  beta_reduce
  rw [← h3, ← h1, ← h2]
  by_cases h : D x = Datum.leaf <;> simp [h]

/-- (helper) -/
theorem Fn.not {c : α → Bool} (hc : Fn c) : Fn fun x => !c x := by
  exact (hc.ite (const false) (const true)).congr fun x => by cases c x <;> rfl

/-- (helper) -/
theorem Fn.and {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => c x && d x := by
  exact (hc.ite hd (const false)).congr fun x => by cases c x <;> simp

/-- (helper) -/
theorem Fn.or {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => c x || d x := by
  exact (hc.ite (const true) hd).congr fun x => by cases c x <;> simp

/-- (helper) Two names are compared. -/
theorem Fn.eqTree {f g : α → Datum} (hf : Fn f) (hg : Fn g) : Fn fun x => decide (f x = g x) := by
  obtain ⟨F, hF, h1⟩ := hf
  obtain ⟨G, hG, h2⟩ := hg
  refine ⟨_, InPolyTime.eq.comp (hF.pair hG), fun x => ?_⟩
  beta_reduce
  rw [← h1, ← h2, read_bool, read_tree, read_tree]
  simp only [Datum.fst, Datum.snd]
  by_cases h : F x = G x <;> simp [h, yes]

/-- (helper) -/
theorem Fn.eqBool {c d : α → Bool} (hc : Fn c) (hd : Fn d) : Fn fun x => decide (c x = d x) := by
  exact ((hc.and hd).or (hc.not.and hd.not)).congr fun x => by cases c x <;> cases d x <;> rfl

/-- **Lists: each item gives a list, and these are joined.** -/
theorem Fn.flatMap {l : γ → List α} {g : α → γ → List β} (hl : Fn l) (hg : Fn fun p : α × γ => g p.1 p.2) :
    Fn fun x => (l x).flatMap fun a => g a x := by
  obtain ⟨A, hA, h1⟩ := hl
  obtain ⟨G, hG, h2⟩ := hg
  obtain ⟨F, hF, h3⟩ := InPolyTime.flatMap hA InPolyTime.id hG
  refine ⟨F, hF, fun x => ?_⟩
  beta_reduce
  rw [read_list, h3, List.map_flatMap, ← h1, read_list, List.flatMap_map]
  refine List.flatMap_congr fun h _ => ?_
  exact (read_list _).symm.trans (h2 (node h x))

/-- (helper) -/
theorem Fn.single {f : α → β} (hf : Fn f) : Fn fun x => [f x] := by
  exact let ⟨_, hF, h1⟩ := hf
    ⟨_, hF.pair InPolyTime.leaf, fun x => by rw [read_list]; simp [items, h1]⟩

/-- (helper) -/
theorem Fn.cons {f : α → β} {l : α → List β} (hf : Fn f) (hl : Fn l) : Fn fun x => f x :: l x := by
  exact let ⟨_, hF, h1⟩ := hf; let ⟨_, hG, h2⟩ := hl
    ⟨_, hF.pair hG, fun x => by beta_reduce; rw [← h1, ← h2, read_list, read_list]; rfl⟩

/-- (helper) -/
theorem Fn.map {l : γ → List α} {g : α → γ → β} (hl : Fn l) (hg : Fn fun p : α × γ => g p.1 p.2) :
    Fn fun x => (l x).map fun a => g a x := by
  exact (flatMap (g := fun a x => [g a x]) hl hg.single).congr fun x => by
      induction l x with
      | nil => rfl
      | cons a t ih => simp_all

/-- (helper) -/
theorem Fn.append {l m : α → List β} (hl : Fn l) (hm : Fn m) : Fn fun x => l x ++ m x := by
  exact (flatMap (l := fun x => [l x, m x]) (g := fun a _ => a) (hl.cons hm.single) (fst id)).congr fun x => by simp

/-- (helper) -/
theorem Fn.filter {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).filter fun a => p a x := by
  exact (flatMap (g := fun a x => if p a x = true then [a] else []) hl
      (hp.ite (fst id).single (const []))).congr fun x => by
      induction l x with
      | nil => rfl
      | cons a t ih => cases h : p a x <;> simp_all

/-- (helper) -/
theorem Fn.isNil {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).isEmpty := by
  obtain ⟨F, hF, h1⟩ := hl
  refine ⟨_, hF.ite InPolyTime.leaf (InPolyTime.const yes), fun x => ?_⟩
  beta_reduce
  rw [← h1, read_list, read_bool]
  cases h : F x <;> simp [items, yes]

/-- **Some item of a list passes a test.** -/
theorem Fn.any {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).any fun a => p a x := by
  exact (filter hl hp).isNil.not.congr fun x => by
      induction l x with
      | nil => rfl
      | cons a t ih => cases h : p a x <;> simp_all

/-- **Every item of a list passes a test.** -/
theorem Fn.all {l : γ → List α} {p : α → γ → Bool} (hl : Fn l) (hp : Fn fun q : α × γ => p q.1 q.2) :
    Fn fun x => (l x).all fun a => p a x := by
  exact (any (p := fun a x => !p a x) hl hp.not).not.congr fun x => by simp [List.not_any_eq_all_not]

/-- (helper) A name is on a list. -/
theorem Fn.mem {f : α → Datum} {l : α → List Datum} (hf : Fn f) (hl : Fn l) : Fn fun x => decide (f x ∈ l x) := by
  exact (any (p := fun a x => decide (a = f x)) hl (eqTree (fst id) (hf.comp (snd id)))).congr fun x => by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]; simp

/-- **The number of items of a list.** -/
theorem Fn.length {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).length := by
  obtain ⟨F, hF, h1⟩ := hl
  exact ⟨F, hF, fun x => by beta_reduce; rw [← h1, read_list, read_nat, List.length_map]⟩

/-- (helper) -/
theorem Fn.units {n : α → ℕ} (hn : Fn n) : Fn fun x => List.replicate (n x) () := by
  obtain ⟨F, hF, h1⟩ := hn
  refine ⟨F, hF, fun x => ?_⟩
  beta_reduce
  rw [← h1, read_list, read_nat]
  exact List.eq_replicate_of_mem (fun _ _ => rfl) |>.trans (by rw [List.length_map])

/-- (helper) -/
theorem Fn.add {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x + n x := by
  exact (hm.units.append hn.units).length.congr fun x => by simp

/-- (helper) -/
theorem Fn.mul {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x * n x := by
  exact (flatMap (g := fun _ x => List.replicate (n x) ()) hm.units (hn.comp (snd id)).units).length.congr fun x => by simp

/-- (helper) One number less another, by a pass along one that shortens the other. -/
theorem Fn.sub {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => m x - n x := by
  obtain ⟨F, hF, h1⟩ := hm
  obtain ⟨G, hG, h2⟩ := hn
  have key : ∀ (l : List Datum) (s : Datum), (l.foldl (fun s _ => s.snd) s).size ≤ s.size ∧
      (l.foldl (fun s _ => s.snd) s).items = s.items.drop l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons h t ih =>
      intro s
      refine ⟨(ih s.snd).1.trans s.size_snd_le, ?_⟩
      rw [List.foldl_cons, (ih s.snd).2]
      cases s <;> simp [Datum.snd, items]
  refine ⟨_, InPolyTime.fold (G := fun y => y.fst.snd) (InPolyTime.snd.comp InPolyTime.fst) hG hF InPolyTime.leaf hF.size
    fun x k => (key _ _).1, fun x => ?_⟩
  beta_reduce
  rw [← h1, ← h2, read_nat, read_nat, read_nat]
  exact (congrArg List.length (key _ _).2).trans List.length_drop

/-- (helper) -/
theorem Fn.le {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => decide (m x ≤ n x) := by
  exact (hm.sub hn).units.isNil.congr fun x => by
      rw [List.isEmpty_replicate]; exact decide_eq_decide.2 Nat.sub_eq_zero_iff_le

/-- (helper) -/
theorem Fn.eqNat {m n : α → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun x => decide (m x = n x) := by
  exact ((hm.le hn).and (hn.le hm)).congr fun x => by
      rw [← Bool.decide_and]; exact decide_eq_decide.2 le_antisymm_iff.symm

/-- (definition) A list with each item kept once. -/
def Fn.once (l : List Datum) (s : Datum) : Datum := l.foldl (fun s h => if h ∈ s.items then s else node h s) s

/-- (helper) -/
theorem Fn.once_spec (l : List Datum) (s : Datum) (hs : s.items.Nodup) :
    (once l s).items.Nodup ∧ (∀ a, a ∈ (once l s).items ↔ a ∈ s.items ∨ a ∈ l) ∧
      (once l s).size ≤ (l.map fun h => h.size + 1).sum + s.size := by
  induction l generalizing s with
  | nil => simp [once, hs]
  | cons h t ih =>
    by_cases hh : h ∈ s.items
    · obtain ⟨h1, h2, h3⟩ := ih s hs
      have h4 : once (h :: t) s = once t s := by simp [once, hh]
      rw [h4]
      refine ⟨h1, fun a => ?_, ?_⟩
      · rw [h2, List.mem_cons]
        constructor
        · rintro (h | h) <;> simp [h]
        · rintro (h | rfl | h) <;> simp [*]
      · simp only [List.map_cons, List.sum_cons]; omega
    · obtain ⟨h1, h2, h3⟩ := ih (node h s) (by simp [items, hh, hs])
      have h4 : once (h :: t) s = once t (node h s) := by simp [once, hh]
      rw [h4]
      refine ⟨h1, fun a => ?_, ?_⟩
      · rw [h2, List.mem_cons]; simp only [items, List.mem_cons]; tauto
      · simp only [List.map_cons, List.sum_cons]; simp only [Datum.size] at h3; omega

/-- **A list of names with each kept once is made in polynomial time.** -/
theorem Fn.onceList {l : γ → List Datum} (hl : Fn l) : Fn fun x => (once (l x) Datum.leaf).items := by
  obtain ⟨F, hF, h1⟩ := hl
  have hmem : Fn fun p : Datum × (Datum × Datum) => decide (p.2.1 ∈ (read p.1 : List Datum)) :=
    mem (fst (snd id)) ⟨_, InPolyTime.fst, fun _ => rfl⟩
  obtain ⟨T, hT, h2⟩ := hmem
  have h2' : ∀ x : Datum, (T x = Datum.leaf) ↔ ¬ x.snd.fst ∈ x.fst.items := fun x => by
    have := h2 x
    rw [read_bool] at this
    have h3 : (read (read x : Datum × (Datum × Datum)).1 : List Datum) = x.fst.items := by
      rw [read_list]; exact List.map_id _
    beta_reduce at this
    rw [h3] at this
    have h4 := decide_eq_decide.1 this
    exact not_iff_not.1 (by rw [not_not]; exact h4)
  have hG : InPolyTime fun y => if T y = Datum.leaf then node y.snd.fst y.fst else y.fst :=
    hT.ite InPolyTime.fst ((InPolyTime.fst.comp InPolyTime.snd).pair InPolyTime.fst)
  have h5 : ∀ (l : List Datum) (s c : Datum), l.foldl (fun s h => (fun y => if T y = Datum.leaf then node y.snd.fst y.fst
      else y.fst) (node s (node h c))) s = once l s := by
    intro l s c
    refine List.foldl_ext _ _ _ fun s h _ => ?_
    by_cases hh : h ∈ s.items
    · have : ¬ T (node s (node h c)) = Datum.leaf := fun h' => (h2' _).1 h' hh
      simp only [this, hh, ite_true, ite_false]; rfl
    · have : T (node s (node h c)) = Datum.leaf := (h2' _).2 hh
      simp only [this, hh, ite_true, ite_false]; rfl
  refine ⟨_, InPolyTime.fold hG hF InPolyTime.leaf InPolyTime.leaf (M := fun x => (F x).size) hF.size fun x k => ?_, fun x => ?_⟩
  · rw [h5]
    refine (once_spec _ _ (by simp [items])).2.2.trans ?_
    rw [(F x).size_eq_items]
    exact Nat.add_le_add_right (((List.take_sublist k (F x).items).map _).sum_le_sum fun _ _ => Nat.zero_le _) 1
  · beta_reduce
    rw [h5, ← h1, read_list, read_list]
    exact (List.map_id _).trans (congrArg (fun l => (once l Datum.leaf).items) (List.map_id _).symm)

/-- (helper) -/
theorem Fn.mem_onceList {l : List Datum} {a : Datum} : a ∈ (once l Datum.leaf).items ↔ a ∈ l := by
  rw [(once_spec l Datum.leaf (by simp [items])).2.1]; simp [items]

/-- (helper) -/
theorem Fn.length_onceList (l : List Datum) : (once l Datum.leaf).items.length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (once_spec l Datum.leaf (by simp [items])).1]
  congr 1
  ext a
  rw [List.mem_toFinset, List.mem_toFinset, mem_onceList]

/-- **The number of different names on a list.** -/
theorem Fn.card {l : γ → List Datum} (hl : Fn l) : Fn fun x => (l x).toFinset.card := by
  exact hl.onceList.length.congr fun _ => length_onceList _

/-- (helper) The first of a list of lists, none if there is none. -/
theorem Fn.headList {l : γ → List (List α)} (hl : Fn l) : Fn fun x => (l x).headD [] := by
  exact let ⟨F, hF, h1⟩ := hl
    ⟨_, InPolyTime.fst.comp hF, fun x => by beta_reduce; rw [← h1]; cases F x <;> rfl⟩

/-- (helper) A list without its first item. -/
theorem Fn.tail {l : γ → List α} (hl : Fn l) : Fn fun x => (l x).tail := by
  exact let ⟨F, hF, h1⟩ := hl
    ⟨_, InPolyTime.snd.comp hF, fun x => by beta_reduce; rw [← h1]; cases F x <;> rfl⟩

end FnRules

/-! ## 6. Problems on typed values -/

section Typed
variable {α β : Type} [Rep α] [Rep β]

/-- **A property that a polynomial-time check decides is in P.** -/
theorem inP_of {Q : α → Prop} {c : α → Bool} (hc : Fn c) (h : ∀ a, Q a ↔ c a = true) : InP InPolyTime (lang Q) := by
  obtain ⟨F, hF, h1⟩ := hc
  refine ⟨_, hF.ite (InPolyTime.const yes) InPolyTime.leaf, fun x => ?_⟩
  have h2 : (x ∈ lang Q) ↔ F x ≠ Datum.leaf := by
    change Q (read x) ↔ _
    rw [h, ← h1, read_bool, decide_eq_true_iff]
  rw [h2]
  constructor
  · intro h3; simp [h3]
  · intro h3; simp [not_not.1 h3]

/-- **A problem in P is decided by a polynomial-time check of its values.** -/
theorem check_of_inP {Q : α → Prop} (h : InP InPolyTime (lang Q)) :
    ∃ f, InPolyTime f ∧ ∀ x : Datum, Q (read x) ↔ (read (f x) : Bool) = true := by
  obtain ⟨f, hf, h1⟩ := h
  refine ⟨f, hf, fun x => ?_⟩
  rw [read_bool, decide_eq_true_iff]
  by_cases hx : x ∈ lang Q
  · rw [(h1 x).1 hx]; exact ⟨fun _ => by simp [yes], fun _ => hx⟩
  · rw [(h1 x).2 hx]; exact ⟨fun h => absurd h hx, fun h => absurd rfl h⟩

/-- **A reduction between properties of values.** -/
theorem reduces_of {Q : α → Prop} {Q' : β → Prop} {m : α → β} (hm : Fn m) (h : ∀ a, Q a ↔ Q' (m a)) :
    Reduces InPolyTime (lang Q) (lang Q') := by
  obtain ⟨F, hF, h1⟩ := hm
  exact ⟨F, hF, fun x => by change Q (read x) ↔ Q' (read (F x)); rw [h1, h]⟩

/-- **Membership in NP, with a list of names as the certificate.** Let `cand` make in polynomial time a list of names
for each value, and `ver` check a value with a list of names in polynomial time. If `ver` accepts only values with the
property, and accepts for each of them some part of its list, the property is in NP: the part is no larger than the
list, so of polynomial size. -/
theorem inNP_of {Q : α → Prop} {cand : α → List Datum} {ver : α × List Datum → Bool} (hc : Fn cand) (hv : Fn ver)
    (sound : ∀ a S, ver (a, S) = true → Q a)
    (complete : ∀ a, Q a → ∃ S, S.Sublist (cand a) ∧ ver (a, S) = true) : InNP InPolyTime (lang Q) := by
  obtain ⟨F, hF, h1⟩ := hc
  obtain ⟨P, hP⟩ := hF.size
  refine ⟨lang fun p : α × List Datum => ver p = true, inP_of hv fun _ => Iff.rfl, P, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨S, hS, h2⟩ := complete _ hx
    have h3 : (F x).items = cand (read x) := by rw [← h1, read_list]; exact (List.map_id _).symm
    refine ⟨ofItems S, le_trans ?_ (hP x), ?_⟩
    · beta_reduce
      rw [size_eq_items, size_eq_items (F x), items_ofItems, h3]
      exact Nat.add_le_add_right ((hS.map _).sum_le_sum fun _ _ => Nat.zero_le _) 1
    · change ver (read x, (ofItems S).items.map read) = true
      rw [items_ofItems]
      exact (congrArg (fun S => ver (read x, S)) (List.map_id S)).trans h2
  · rintro ⟨c, -, hc⟩
    exact sound _ _ hc

end Typed

end Veil.PolyTime
