/-
veil: what the hardness of the advice costs, part 1: loops along lists, in polynomial time (for Proposition 10.33). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostTools_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime

/-!
# Veil.AdviceCostTools: loops with a limit on their state, in polynomial time

Rules by which later modules show that a program is polynomial, in the model of `Veil.PolyTime` and from the text of
programs: nothing here is declared to take fewer steps than it does.

* `PT` is `Veil.PolyTime.Fn` under a name that the tactic `fun_prop` can use, with the rules of `Veil.PolyTime`.
* `Can`: each type used has one tree for each value (`Can.enc`), and a tree is brought to that form in polynomial time.
  `esize` is the size of that tree, as a number that a program can compute.
* `foldG`: a loop along a list whose state is thrown away when its size passes a limit `M`. It runs in polynomial time
  whatever its step does (`pt_foldG`), as the limit is itself computed in unary; and it is the plain loop wherever the
  states stay within the limit, which each use proves.
-/

open Veil.PolyTime Veil.PolyTime.Datum

namespace Veil.AdviceCost

/-! ## 1. The rules, for `fun_prop` -/

/-- (definition) **Computed in polynomial time**: `Veil.PolyTime.Fn`, under a name that the tactic `fun_prop` can use. -/
@[fun_prop] def PT {α β : Type} [Rep α] [Rep β] (f : α → β) : Prop := Fn f

section PTRules

variable {α β γ δ σ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ] [Rep σ]

/-- (helper) -/
@[fun_prop] theorem PT.id : PT fun x : α => x := by
  exact Fn.id
/-- (helper) -/
@[fun_prop] theorem PT.const (b : β) : PT fun _ : α => b := by
  exact Fn.const (α := α) b
/-- (helper) -/
@[fun_prop] theorem PT.comp {f : β → γ} {g : α → β} (hf : PT f) (hg : PT g) : PT fun x => f (g x) := by
  exact Fn.comp hf hg
/-- (helper) -/
@[fun_prop] theorem PT.pair {f : α → β} {g : α → γ} (hf : PT f) (hg : PT g) : PT fun x => (f x, g x) := by
  exact Fn.pair hf hg
/-- (helper) -/
@[fun_prop] theorem PT.fst {f : α → β × γ} (hf : PT f) : PT fun x => (f x).1 := by
  exact Fn.fst hf
/-- (helper) -/
@[fun_prop] theorem PT.snd {f : α → β × γ} (hf : PT f) : PT fun x => (f x).2 := by
  exact Fn.snd hf
/-- (helper) -/
theorem PT.congr {f g : α → β} (hf : PT f) (h : ∀ x, f x = g x) : PT g := by
  exact (funext h : f = g) ▸ hf
/-- (helper) -/
@[fun_prop] theorem PT.ite {c : α → Bool} {f g : α → β} (hc : PT c) (hf : PT f) (hg : PT g) :
    PT fun x => if c x = true then f x else g x := by
  exact Fn.ite hc hf hg
/-- (helper) -/
@[fun_prop] theorem PT.not {c : α → Bool} (hc : PT c) : PT fun x => !c x := by
  exact Fn.not hc
/-- (helper) -/
@[fun_prop] theorem PT.and {c d : α → Bool} (hc : PT c) (hd : PT d) : PT fun x => c x && d x := by
  exact Fn.and hc hd
/-- (helper) -/
@[fun_prop] theorem PT.or {c d : α → Bool} (hc : PT c) (hd : PT d) : PT fun x => c x || d x := by
  exact Fn.or hc hd
/-- (helper) -/
@[fun_prop] theorem PT.eqTree {f g : α → Datum} (hf : PT f) (hg : PT g) : PT fun x => decide (f x = g x) := by
  exact Fn.eqTree hf hg
/-- (helper) -/
@[fun_prop] theorem PT.eqBool {f g : α → Bool} (hf : PT f) (hg : PT g) : PT fun x => decide (f x = g x) := by
  exact Fn.eqBool hf hg
/-- (helper) -/
@[fun_prop] theorem PT.add {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x + n x := by
  exact Fn.add hm hn
/-- (helper) -/
@[fun_prop] theorem PT.mul {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x * n x := by
  exact Fn.mul hm hn
/-- (helper) -/
@[fun_prop] theorem PT.sub {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x - n x := by
  exact Fn.sub hm hn
/-- (helper) -/
@[fun_prop] theorem PT.le {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => decide (m x ≤ n x) := by
  exact Fn.le hm hn
/-- (helper) -/
@[fun_prop] theorem PT.eqNat {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => decide (m x = n x) := by
  exact Fn.eqNat hm hn

/-- (helper) -/
theorem PT.swap {g : γ → α → β} (hg : PT fun p : γ × α => g p.1 p.2) : Fn fun p : α × γ => g p.2 p.1 := by
  exact hg.comp (pair (snd id) (fst id))

/-- (helper) -/
@[fun_prop] theorem PT.flatMap {l : γ → List α} {g : γ → α → List β} (hl : PT l) (hg : PT fun p : γ × α => g p.1 p.2) :
    PT fun x => (l x).flatMap (g x) := by
  exact Fn.flatMap (g := fun a x => g x a) hl (swap hg)
/-- (helper) -/
@[fun_prop] theorem PT.map {l : γ → List α} {g : γ → α → β} (hl : PT l) (hg : PT fun p : γ × α => g p.1 p.2) :
    PT fun x => (l x).map (g x) := by
  exact Fn.map (g := fun a x => g x a) hl (swap hg)
/-- (helper) -/
@[fun_prop] theorem PT.filter {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).filter (p x) := by
  exact Fn.filter (p := fun a x => p x a) hl (swap hp)
/-- (helper) -/
@[fun_prop] theorem PT.any {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).any (p x) := by
  exact Fn.any (p := fun a x => p x a) hl (swap hp)
/-- (helper) -/
@[fun_prop] theorem PT.all {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).all (p x) := by
  exact Fn.all (p := fun a x => p x a) hl (swap hp)
/-- (helper) -/
@[fun_prop] theorem PT.cons {f : α → β} {l : α → List β} (hf : PT f) (hl : PT l) : PT fun x => f x :: l x := by
  exact Fn.cons hf hl
/-- (helper) -/
@[fun_prop] theorem PT.append {l m : α → List β} (hl : PT l) (hm : PT m) : PT fun x => l x ++ m x := by
  exact Fn.append hl hm
/-- (helper) -/
@[fun_prop] theorem PT.isNil {l : γ → List α} (hl : PT l) : PT fun x => (l x).isEmpty := by
  exact Fn.isNil hl
/-- (helper) -/
@[fun_prop] theorem PT.length {l : γ → List α} (hl : PT l) : PT fun x => (l x).length := by
  exact Fn.length hl
/-- (helper) -/
@[fun_prop] theorem PT.tail {l : γ → List α} (hl : PT l) : PT fun x => (l x).tail := by
  exact Fn.tail hl
/-- (helper) -/
@[fun_prop] theorem PT.mem {f : α → Datum} {l : α → List Datum} (hf : PT f) (hl : PT l) : PT fun x => decide (f x ∈ l x) := by
  exact Fn.mem hf hl
/-- (helper) -/
@[fun_prop] theorem PT.join {f g : α → Datum} (hf : PT f) (hg : PT g) : PT fun x => node (f x) (g x) := by
  exact Fn.join hf hg

/-- (helper) The same item, as often as a number in unary says. -/
@[fun_prop] theorem PT.replicate {n : γ → ℕ} {f : γ → α} (hn : PT n) (hf : PT f) : PT fun x => List.replicate (n x) (f x) := by
  exact (map (l := fun x => List.replicate (n x) ()) (g := fun x (_ : Unit) => f x) (Fn.units hn) (by fun_prop)).congr fun x => by simp

/-- (helper) A list back to front. -/
@[fun_prop] theorem PT.reverse {l : γ → List α} (hl : PT l) : PT fun x => (l x).reverse := by
  obtain ⟨F, hF, h1⟩ := hl
  refine ⟨_, InPolyTime.revOnto hF InPolyTime.leaf, fun x => ?_⟩
  beta_reduce
  rw [← h1, read_list, InPolyTime.items_revOnto, read_list]
  simp [items]

/-- (helper) The first item, or `d` if there is none. -/
@[fun_prop] theorem PT.headD {l : γ → List α} (d : α) (hl : PT l) : PT fun x => (l x).headD d := by
  obtain ⟨F, hF, h1⟩ := hl
  obtain ⟨t, ht⟩ := Rep.onto d
  refine ⟨_, hF.ite (InPolyTime.fst.comp hF) (InPolyTime.const t), fun x => ?_⟩
  beta_reduce
  rw [← h1, read_list]
  cases h : F x with
  | leaf => simp [items, ht]
  | node a b => simp [items, Datum.fst]

/-- (helper) A list without its first items, as many as a number in unary says. -/
@[fun_prop] theorem PT.drop {l : γ → List α} {n : γ → ℕ} (hl : PT l) (hn : PT n) : PT fun x => (l x).drop (n x) := by
  obtain ⟨F, hF, h1⟩ := hl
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
  rw [← h1, ← h2, read_list, read_list, read_nat, ← List.map_drop]
  exact congrArg _ (key _ _).2

/-- (helper) The item at a place, or `d` past the end. -/
@[fun_prop] theorem PT.getD {l : γ → List α} {n : γ → ℕ} (d : α) (hl : PT l) (hn : PT n) : PT fun x => (l x).getD (n x) d := by
  exact (headD d (drop hl hn)).congr fun x => by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

end PTRules

/-! ## 2. One tree for each value -/

/-- (helper) -/
theorem ofItems_items (x : Datum) : ofItems x.items = x := by
  induction x with
  | leaf => rfl
  | node h t _ ih => simp [items, ofItems, ih]

/-- (helper) A map applied to every item of a list. -/
theorem inPolyTime_mapItems {g : Datum → Datum} (hg : InPolyTime g) : InPolyTime fun x => ofItems (x.items.map g) := by
  obtain ⟨F, hF, h⟩ := InPolyTime.flatMap InPolyTime.id InPolyTime.leaf
    (g := fun y => node (g y.fst) Datum.leaf) ((hg.comp InPolyTime.fst).pair InPolyTime.leaf)
  refine hF.congr fun x => ?_
  rw [← ofItems_items (F x), h]
  congr 1
  simp only [items, Datum.fst]
  induction x.items with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- (definition) **One tree for each value**, and every tree brought to that form in polynomial time. -/
class Can (α : Type) [Rep α] where
  /-- the tree of a value -/
  enc : α → Datum
  /-- it is read as the value -/
  read_enc : ∀ a, read (enc a) = a
  /-- polynomial time -/
  norm : InPolyTime fun x => enc (read x : α)

export Can (enc read_enc)

instance : Can Datum := ⟨fun x => x, fun _ => rfl, InPolyTime.id⟩
instance : Can Bool := ⟨fun b => if b then yes else Datum.leaf, fun b => by cases b <;> simp [read_bool, yes],
  (InPolyTime.ite InPolyTime.id (InPolyTime.const yes) InPolyTime.leaf).congr fun x => by
    rw [read_bool]; by_cases h : x = Datum.leaf <;> simp [h]⟩
instance : Can Unit := ⟨fun _ => Datum.leaf, fun _ => rfl, InPolyTime.leaf⟩
instance : Can ℕ := ⟨fun n => ofItems (List.replicate n Datum.leaf), fun n => by simp [read_nat],
  (inPolyTime_mapItems InPolyTime.leaf).congr fun x => by rw [read_nat, List.map_const']⟩
instance {α β : Type} [Rep α] [Rep β] [Can α] [Can β] : Can (α × β) := ⟨fun p => node (enc p.1) (enc p.2),
  fun p => by rw [read_prod]; simp only [Datum.fst, Datum.snd, read_enc],
  ((Can.norm (α := α)).comp InPolyTime.fst).pair ((Can.norm (α := β)).comp InPolyTime.snd)⟩
instance {α : Type} [Rep α] [Can α] : Can (List α) := ⟨fun l => ofItems (l.map enc),
  fun l => by rw [read_list, items_ofItems, List.map_map]; simp [Function.comp_def, read_enc],
  (inPolyTime_mapItems (Can.norm (α := α))).congr fun x => by rw [read_list, List.map_map]; rfl⟩

section Canon

variable {α β γ σ : Type} [Rep α] [Rep β] [Rep γ] [Rep σ] [Can α] [Can β] [Can σ]

/-- (definition) The size of the tree of a value. -/
def esize (a : α) : ℕ := (enc a).size

/-- (helper) A map on values, as a map of trees in the one form. -/
theorem pt_canon {f : γ → β} (hf : PT f) : InPolyTime fun x => enc (f (read x)) := by
  exact let ⟨_, hF, h⟩ := hf; ((Can.norm (α := β)).comp hF).congr fun x => by rw [h]

/-- (helper) A size, written in unary. -/
theorem inPolyTime_size : InPolyTime fun x => ofItems (List.replicate x.size Datum.leaf) := by
  have h1 : ∀ n : ℕ, (fun y => node Datum.leaf y)^[n] Datum.leaf = ofItems (List.replicate n Datum.leaf) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]; rfl
  have h2 : ∀ n : ℕ, (ofItems (List.replicate n Datum.leaf)).size = 2 * n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp only [ofItems, Datum.size, ih]; ring
  refine (InPolyTime.loop (S := fun y => node Datum.leaf y) (n := fun x => x) (s := fun _ => Datum.leaf)
    (InPolyTime.leaf.pair InPolyTime.id) InPolyTime.id InPolyTime.leaf (M := fun x => 2 * x.size + 1)
    (((PolyBdd.const 2).mul PolyBdd.size).add (PolyBdd.const 1)) fun x i hi => ?_).congr fun x => h1 _
  rw [h1, h2]; omega

/-- **The size of a value is computed in polynomial time.** -/
@[fun_prop] theorem pt_esize {f : γ → α} (hf : PT f) : PT fun x => esize (f x) := by
  exact ⟨_, inPolyTime_size.comp (pt_canon hf), fun x => by rw [read_nat, items_ofItems, List.length_replicate]; rfl⟩

omit [Can α] in
/-- (helper) -/
theorem esize_pos [Can α] (a : α) : 1 ≤ esize a := by
  exact Datum.size_pos _

/-- (helper) -/
theorem esize_pair (a : α) (b : β) : esize (a, b) = esize a + esize b + 1 := by
  exact rfl

/-- (helper) -/
theorem esize_nil : esize ([] : List α) = 1 := by
  exact rfl

/-- (helper) -/
theorem esize_cons (a : α) (l : List α) : esize (a :: l) = esize a + esize l + 1 := by
  exact rfl

/-- (helper) -/
theorem esize_append (l m : List α) : esize (l ++ m) + 1 = esize l + esize m := by
  induction l with
  | nil => simp only [List.nil_append, esize_nil]; omega
  | cons a l ih => simp only [List.cons_append, esize_cons]; omega

/-- (helper) -/
theorem esize_mem {a : α} {l : List α} (h : a ∈ l) : esize a < esize l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    have h1 := esize_pos b
    have h2 := esize_pos l
    rw [esize_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- (helper) A list of items of bounded size. -/
theorem esize_list_le {l : List α} {E : ℕ} (h : ∀ a ∈ l, esize a ≤ E) : esize l ≤ l.length * (E + 1) + 1 := by
  induction l with
  | nil => simp [esize_nil]
  | cons a l ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    rw [esize_cons, List.length_cons, Nat.succ_mul]; omega

/-- (helper) -/
theorem length_lt_esize (l : List α) : l.length < esize l := by
  induction l with
  | nil => simp [esize_nil]
  | cons a l ih => rw [esize_cons, List.length_cons]; have := esize_pos a; omega

/-- (helper) -/
theorem esize_nat (n : ℕ) : esize n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : esize (n + 1) = esize n + 2 := by
      simp only [esize, enc, List.replicate_succ, ofItems, Datum.size]; omega
    omega

/-- (helper) -/
theorem esize_bool (b : Bool) : esize b ≤ 3 := by cases b <;> decide

/-! ## 3. Loops -/

/-- (definition) A state, or `d` in its place when its size passes `M`. -/
def cap (d : σ) (M : ℕ) (s : σ) : σ := if decide (esize s ≤ M) = true then s else d

/-- (helper) -/
theorem cap_eq {d : σ} {M : ℕ} {s : σ} (h : esize s ≤ M) : cap d M s = s := by simp [cap, h]

/-- (helper) -/
theorem esize_cap (d : σ) (M : ℕ) (s : σ) : esize (cap d M s) ≤ M + esize d := by
  unfold cap; split_ifs with h
  · have := of_decide_eq_true h; omega
  · omega

/-- (helper) -/
@[fun_prop] theorem pt_cap {M : γ → ℕ} {s : γ → σ} (d : σ) (hM : PT M) (hs : PT s) : PT fun x => cap d (M x) (s x) := by
  unfold cap; fun_prop

omit [PolyTime.Rep α] [Can α] in
/-- (definition) **A loop along a list whose state is thrown away when its size passes `M`.** -/
def foldG (d : σ) (M : ℕ) (g : σ → α → σ) (s : σ) (l : List α) : σ :=
  l.foldl (fun s a => cap d M (g s a)) (cap d M s)

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem foldG_nil {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} (h : esize s ≤ M) : foldG d M g s [] = s := by
  exact cap_eq h

omit [PolyTime.Rep α] [Can α] in
/-- (helper) One turn of the loop, from a state within the limit. -/
theorem foldG_cons {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} {a : α} {l : List α} (h : esize s ≤ M) :
    foldG d M g s (a :: l) = foldG d M g (g s a) l := by
  unfold foldG; rw [List.foldl_cons, cap_eq h]

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem foldG_append {d : σ} {M : ℕ} {g : σ → α → σ} {s s' : σ} {l m : List α} (h : foldG d M g s l = s')
    (hs : esize s' ≤ M) : foldG d M g s (l ++ m) = foldG d M g s' m := by
  unfold foldG at *; rw [List.foldl_append, h, cap_eq hs]

omit [PolyTime.Rep α] [Can α] in
/-- (helper) Where every state stays within the limit, this is the plain loop. -/
theorem foldG_eq {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} {l : List α}
    (h : ∀ k, esize ((l.take k).foldl g s) ≤ M) : foldG d M g s l = l.foldl g s := by
  induction l generalizing s with
  | nil => exact foldG_nil (h 0)
  | cons a l ih =>
    have h0 : esize s ≤ M := h 0
    rw [foldG_cons h0]; exact ih fun k => h (k + 1)

omit [Can α] in
/-- **A capped loop runs in polynomial time, whatever its step does**, when its step, its list, and its limit are
computed in polynomial time. -/
@[fun_prop] theorem pt_foldG {l : γ → List α} {s : γ → σ} {g : γ → σ → α → σ} {M : γ → ℕ} (d : σ) (hM : PT M)
    (hg : PT fun p : γ × σ × α => g p.1 p.2.1 p.2.2) (hs : PT s) (hl : PT l) :
    PT fun x => foldG d (M x) (g x) (s x) (l x) := by
  have h1 : PT fun p : σ × α × γ => cap d (M p.2.2) (g p.2.2 p.1 p.2.1) := by
    have h2 : PT fun p : σ × α × γ => g p.2.2 p.1 p.2.1 :=
      hg.comp (f := fun p : γ × σ × α => g p.1 p.2.1 p.2.2) (g := fun p : σ × α × γ => (p.2.2, p.1, p.2.1)) (by fun_prop)
    fun_prop
  have h3 : PT fun x => cap d (M x) (s x) := by fun_prop
  obtain ⟨L, hL, h4⟩ := hl
  obtain ⟨N, hN, h5⟩ := hM
  have key : ∀ (x : Datum) (l' : List Datum) (t : σ), l'.foldl (fun s h => (fun y => enc
      ((fun p : σ × α × γ => cap d (M p.2.2) (g p.2.2 p.1 p.2.1)) (read y))) (node s (node h x))) (enc t) =
      enc ((l'.map read).foldl (fun s a => cap d (M (read x)) (g (read x) s a)) t) := by
    intro x l'
    induction l' with
    | nil => intro t; rfl
    | cons h l' ih =>
      intro t
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, ← ih]
      beta_reduce
      rw [read_prod, read_prod]
      simp only [Datum.fst, Datum.snd, read_enc]
  have hsz : ∀ (x : γ) (l' : List α) (t : σ), esize t ≤ M x + esize d →
      esize (l'.foldl (fun s a => cap d (M x) (g x s a)) t) ≤ M x + esize d := by
    intro x l'
    induction l' with
    | nil => intro t h; exact h
    | cons a l' ih => intro t _; exact ih _ (esize_cap _ _ _)
  refine ⟨_, InPolyTime.fold (pt_canon h1) hL (pt_canon h3) InPolyTime.id (M := fun x => (N x).size + esize d)
    (hN.size.add (PolyBdd.const _)) fun x k => ?_, fun x => ?_⟩
  · rw [key]
    refine (hsz _ _ _ (esize_cap _ _ _)).trans (Nat.add_le_add_right ?_ _)
    rw [← h5, read_nat]; exact (length_items_lt _).le
  · beta_reduce
    rw [key, read_enc, ← h4, read_list]; rfl

omit [Can α] in
/-- (helper) A plain loop whose states always stay within a limit. -/
theorem pt_foldl {l : γ → List α} {s : γ → σ} {g : γ → σ → α → σ} (M : γ → ℕ) (hM : PT M)
    (hg : PT fun p : γ × σ × α => g p.1 p.2.1 p.2.2) (hs : PT s) (hl : PT l)
    (h : ∀ x k, esize (((l x).take k).foldl (g x) (s x)) ≤ M x) (d : σ) :
    PT fun x => (l x).foldl (g x) (s x) := by
  exact (pt_foldG d hM hg hs hl).congr fun x => foldG_eq (h x)

/-- **The numbers `0, …, n - 1`, for `n` in unary.** -/
@[fun_prop] theorem pt_range {n : γ → ℕ} (hn : PT n) : PT fun x => List.range (n x) := by
  have h1 : ∀ k : ℕ, (List.replicate k ()).foldl (fun s _ => s ++ [s.length]) [] = List.range k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; simp [List.range_succ]
  refine (pt_foldl (l := fun x => List.replicate (n x) ()) (s := fun _ => ([] : List ℕ))
    (g := fun _ s _ => s ++ [s.length]) (fun x => n x * (2 * n x + 2) + 1) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun x k => ?_) []).congr fun x => h1 _
  rw [List.take_replicate, h1]
  refine (esize_list_le (E := 2 * n x + 1) fun a ha => ?_).trans ?_
  · rw [esize_nat]; have := List.mem_range.1 ha; omega
  · rw [List.length_range]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (min_le_right _ _)) _

/-- (definition) The first of the items that no later one beats, `le` the comparison: `a`, then the list. -/
def best (le : α → α → Bool) (a : α) (l : List α) : α := l.foldl (fun s b => if le s b = true then s else b) a

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem best_mem (le : α → α → Bool) (a : α) (l : List α) : best le a l ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [best]
  | cons b l ih =>
    have h := ih (if le a b = true then a else b)
    have h2 : best le a (b :: l) = best le (if le a b = true then a else b) l := rfl
    rw [h2]
    rcases List.mem_cons.1 h with h | h
    · rw [h]; split_ifs <;> simp
    · simp [h]

omit [PolyTime.Rep α] [Can α] in
/-- (helper) What it returns is least, when the comparison is that of a value. -/
theorem best_le {β : Type} [LinearOrder β] (le : α → α → Bool) (v : α → β) (a : α) (l : List α)
    (h : ∀ x ∈ a :: l, ∀ y ∈ a :: l, le x y = true ↔ v x ≤ v y) : ∀ y ∈ a :: l, v (best le a l) ≤ v y := by
  induction l generalizing a with
  | nil => simp [best]
  | cons b l ih =>
    have h2 : best le a (b :: l) = best le (if le a b = true then a else b) l := rfl
    have hab := h a (by simp) b (by simp)
    have h3 := ih (if le a b = true then a else b) fun x hx y hy => h x (by
      rcases List.mem_cons.1 hx with rfl | hx
      · split_ifs <;> simp
      · simp [hx]) y (by
      rcases List.mem_cons.1 hy with rfl | hy
      · split_ifs <;> simp
      · simp [hy])
    have h4 := h3 _ List.mem_cons_self
    have h5 : v (if le a b = true then a else b) ≤ v a ∧ v (if le a b = true then a else b) ≤ v b := by
      split_ifs with hc
      · exact ⟨le_rfl, hab.1 hc⟩
      · exact ⟨(not_le.1 fun h => hc (hab.2 h)).le, le_rfl⟩
    intro y hy
    rw [h2]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h4.trans h5.1
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact h4.trans h5.2
      · exact h3 y (List.mem_cons_of_mem _ hy)

/-- **The least of a list, for a comparison made in polynomial time.** -/
@[fun_prop] theorem pt_best {le : α → α → Bool} {a : γ → α} {l : γ → List α} (hle : PT fun p : α × α => le p.1 p.2)
    (ha : PT a) (hl : PT l) : PT fun x => best le (a x) (l x) := by
  have hle' : PT fun p : γ × α × α => le p.2.1 p.2.2 :=
    hle.comp (f := fun p : α × α => le p.1 p.2) (g := fun p : γ × α × α => (p.2.1, p.2.2)) (by fun_prop)
  refine pt_foldl (g := fun _ s b => if le s b = true then s else b) (fun x => esize (a x :: l x))
    (by fun_prop) (by fun_prop) ha hl (fun x k => ?_) (Classical.choice ⟨PolyTime.read Datum.leaf⟩)
  have h1 := best_mem le (a x) ((l x).take k)
  refine (esize_mem (l := a x :: l x) ?_).le
  rcases List.mem_cons.1 h1 with h | h
  · exact List.mem_cons.2 (Or.inl h)
  · exact List.mem_cons.2 (Or.inr (List.mem_of_mem_take h))

end Canon

end Veil.AdviceCost
