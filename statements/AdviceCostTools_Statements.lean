/-
veil: what the hardness of the advice costs, part 1: loops along lists, in polynomial time (for Proposition 10.33). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostTools.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.const (b : β) : PT fun _ : α => b := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.comp {f : β → γ} {g : α → β} (hf : PT f) (hg : PT g) : PT fun x => f (g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.pair {f : α → β} {g : α → γ} (hf : PT f) (hg : PT g) : PT fun x => (f x, g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.fst {f : α → β × γ} (hf : PT f) : PT fun x => (f x).1 := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.snd {f : α → β × γ} (hf : PT f) : PT fun x => (f x).2 := by
  sorry
/-- (helper) -/
theorem PT.congr {f g : α → β} (hf : PT f) (h : ∀ x, f x = g x) : PT g := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.ite {c : α → Bool} {f g : α → β} (hc : PT c) (hf : PT f) (hg : PT g) :
    PT fun x => if c x = true then f x else g x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.not {c : α → Bool} (hc : PT c) : PT fun x => !c x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.and {c d : α → Bool} (hc : PT c) (hd : PT d) : PT fun x => c x && d x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.or {c d : α → Bool} (hc : PT c) (hd : PT d) : PT fun x => c x || d x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.eqTree {f g : α → Datum} (hf : PT f) (hg : PT g) : PT fun x => decide (f x = g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.eqBool {f g : α → Bool} (hf : PT f) (hg : PT g) : PT fun x => decide (f x = g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.add {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x + n x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.mul {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x * n x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.sub {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => m x - n x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.le {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => decide (m x ≤ n x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.eqNat {m n : α → ℕ} (hm : PT m) (hn : PT n) : PT fun x => decide (m x = n x) := by
  sorry

/-- (helper) -/
theorem PT.swap {g : γ → α → β} (hg : PT fun p : γ × α => g p.1 p.2) : Fn fun p : α × γ => g p.2 p.1 := by
  sorry

/-- (helper) -/
@[fun_prop] theorem PT.flatMap {l : γ → List α} {g : γ → α → List β} (hl : PT l) (hg : PT fun p : γ × α => g p.1 p.2) :
    PT fun x => (l x).flatMap (g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.map {l : γ → List α} {g : γ → α → β} (hl : PT l) (hg : PT fun p : γ × α => g p.1 p.2) :
    PT fun x => (l x).map (g x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.filter {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).filter (p x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.any {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).any (p x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.all {l : γ → List α} {p : γ → α → Bool} (hl : PT l) (hp : PT fun q : γ × α => p q.1 q.2) :
    PT fun x => (l x).all (p x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.cons {f : α → β} {l : α → List β} (hf : PT f) (hl : PT l) : PT fun x => f x :: l x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.append {l m : α → List β} (hl : PT l) (hm : PT m) : PT fun x => l x ++ m x := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.isNil {l : γ → List α} (hl : PT l) : PT fun x => (l x).isEmpty := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.length {l : γ → List α} (hl : PT l) : PT fun x => (l x).length := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.tail {l : γ → List α} (hl : PT l) : PT fun x => (l x).tail := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.mem {f : α → Datum} {l : α → List Datum} (hf : PT f) (hl : PT l) : PT fun x => decide (f x ∈ l x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem PT.join {f g : α → Datum} (hf : PT f) (hg : PT g) : PT fun x => node (f x) (g x) := by
  sorry

/-- (helper) The same item, as often as a number in unary says. -/
@[fun_prop] theorem PT.replicate {n : γ → ℕ} {f : γ → α} (hn : PT n) (hf : PT f) : PT fun x => List.replicate (n x) (f x) := by
  sorry

/-- (helper) A list back to front. -/
@[fun_prop] theorem PT.reverse {l : γ → List α} (hl : PT l) : PT fun x => (l x).reverse := by
  sorry

/-- (helper) The first item, or `d` if there is none. -/
@[fun_prop] theorem PT.headD {l : γ → List α} (d : α) (hl : PT l) : PT fun x => (l x).headD d := by
  sorry

/-- (helper) A list without its first items, as many as a number in unary says. -/
@[fun_prop] theorem PT.drop {l : γ → List α} {n : γ → ℕ} (hl : PT l) (hn : PT n) : PT fun x => (l x).drop (n x) := by
  sorry

/-- (helper) The item at a place, or `d` past the end. -/
@[fun_prop] theorem PT.getD {l : γ → List α} {n : γ → ℕ} (d : α) (hl : PT l) (hn : PT n) : PT fun x => (l x).getD (n x) d := by
  sorry

end PTRules

/-! ## 2. One tree for each value -/

/-- (helper) -/
theorem ofItems_items (x : Datum) : ofItems x.items = x := by
  sorry

/-- (helper) A map applied to every item of a list. -/
theorem inPolyTime_mapItems {g : Datum → Datum} (hg : InPolyTime g) : InPolyTime fun x => ofItems (x.items.map g) := by
  sorry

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
  sorry

/-- (helper) A size, written in unary. -/
theorem inPolyTime_size : InPolyTime fun x => ofItems (List.replicate x.size Datum.leaf) := by
  sorry

/-- **The size of a value is computed in polynomial time.** -/
@[fun_prop] theorem pt_esize {f : γ → α} (hf : PT f) : PT fun x => esize (f x) := by
  sorry

omit [Can α] in
/-- (helper) -/
theorem esize_pos [Can α] (a : α) : 1 ≤ esize a := by
  sorry

/-- (helper) -/
theorem esize_pair (a : α) (b : β) : esize (a, b) = esize a + esize b + 1 := by
  sorry

/-- (helper) -/
theorem esize_nil : esize ([] : List α) = 1 := by
  sorry

/-- (helper) -/
theorem esize_cons (a : α) (l : List α) : esize (a :: l) = esize a + esize l + 1 := by
  sorry

/-- (helper) -/
theorem esize_append (l m : List α) : esize (l ++ m) + 1 = esize l + esize m := by
  sorry

/-- (helper) -/
theorem esize_mem {a : α} {l : List α} (h : a ∈ l) : esize a < esize l := by
  sorry

/-- (helper) A list of items of bounded size. -/
theorem esize_list_le {l : List α} {E : ℕ} (h : ∀ a ∈ l, esize a ≤ E) : esize l ≤ l.length * (E + 1) + 1 := by
  sorry

/-- (helper) -/
theorem length_lt_esize (l : List α) : l.length < esize l := by
  sorry

/-- (helper) -/
theorem esize_nat (n : ℕ) : esize n = 2 * n + 1 := by
  sorry

/-- (helper) -/
theorem esize_bool (b : Bool) : esize b ≤ 3 := by
  sorry

/-! ## 3. Loops -/

/-- (definition) A state, or `d` in its place when its size passes `M`. -/
def cap (d : σ) (M : ℕ) (s : σ) : σ := if decide (esize s ≤ M) = true then s else d

/-- (helper) -/
theorem cap_eq {d : σ} {M : ℕ} {s : σ} (h : esize s ≤ M) : cap d M s = s := by
  sorry

/-- (helper) -/
theorem esize_cap (d : σ) (M : ℕ) (s : σ) : esize (cap d M s) ≤ M + esize d := by
  sorry

/-- (helper) -/
@[fun_prop] theorem pt_cap {M : γ → ℕ} {s : γ → σ} (d : σ) (hM : PT M) (hs : PT s) : PT fun x => cap d (M x) (s x) := by
  sorry

omit [PolyTime.Rep α] [Can α] in
/-- (definition) **A loop along a list whose state is thrown away when its size passes `M`.** -/
def foldG (d : σ) (M : ℕ) (g : σ → α → σ) (s : σ) (l : List α) : σ :=
  l.foldl (fun s a => cap d M (g s a)) (cap d M s)

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem foldG_nil {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} (h : esize s ≤ M) : foldG d M g s [] = s := by
  sorry

omit [PolyTime.Rep α] [Can α] in
/-- (helper) One turn of the loop, from a state within the limit. -/
theorem foldG_cons {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} {a : α} {l : List α} (h : esize s ≤ M) :
    foldG d M g s (a :: l) = foldG d M g (g s a) l := by
  sorry

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem foldG_append {d : σ} {M : ℕ} {g : σ → α → σ} {s s' : σ} {l m : List α} (h : foldG d M g s l = s')
    (hs : esize s' ≤ M) : foldG d M g s (l ++ m) = foldG d M g s' m := by
  sorry

omit [PolyTime.Rep α] [Can α] in
/-- (helper) Where every state stays within the limit, this is the plain loop. -/
theorem foldG_eq {d : σ} {M : ℕ} {g : σ → α → σ} {s : σ} {l : List α}
    (h : ∀ k, esize ((l.take k).foldl g s) ≤ M) : foldG d M g s l = l.foldl g s := by
  sorry

omit [Can α] in
/-- **A capped loop runs in polynomial time, whatever its step does**, when its step, its list, and its limit are
computed in polynomial time. -/
@[fun_prop] theorem pt_foldG {l : γ → List α} {s : γ → σ} {g : γ → σ → α → σ} {M : γ → ℕ} (d : σ) (hM : PT M)
    (hg : PT fun p : γ × σ × α => g p.1 p.2.1 p.2.2) (hs : PT s) (hl : PT l) :
    PT fun x => foldG d (M x) (g x) (s x) (l x) := by
  sorry

omit [Can α] in
/-- (helper) A plain loop whose states always stay within a limit. -/
theorem pt_foldl {l : γ → List α} {s : γ → σ} {g : γ → σ → α → σ} (M : γ → ℕ) (hM : PT M)
    (hg : PT fun p : γ × σ × α => g p.1 p.2.1 p.2.2) (hs : PT s) (hl : PT l)
    (h : ∀ x k, esize (((l x).take k).foldl (g x) (s x)) ≤ M x) (d : σ) :
    PT fun x => (l x).foldl (g x) (s x) := by
  sorry

/-- **The numbers `0, …, n - 1`, for `n` in unary.** -/
@[fun_prop] theorem pt_range {n : γ → ℕ} (hn : PT n) : PT fun x => List.range (n x) := by
  sorry

/-- (definition) The first of the items that no later one beats, `le` the comparison: `a`, then the list. -/
def best (le : α → α → Bool) (a : α) (l : List α) : α := l.foldl (fun s b => if le s b = true then s else b) a

omit [PolyTime.Rep α] [Can α] in
/-- (helper) -/
theorem best_mem (le : α → α → Bool) (a : α) (l : List α) : best le a l ∈ a :: l := by
  sorry

omit [PolyTime.Rep α] [Can α] in
/-- (helper) What it returns is least, when the comparison is that of a value. -/
theorem best_le {β : Type} [LinearOrder β] (le : α → α → Bool) (v : α → β) (a : α) (l : List α)
    (h : ∀ x ∈ a :: l, ∀ y ∈ a :: l, le x y = true ↔ v x ≤ v y) : ∀ y ∈ a :: l, v (best le a l) ≤ v y := by
  sorry

/-- **The least of a list, for a comparison made in polynomial time.** -/
@[fun_prop] theorem pt_best {le : α → α → Bool} {a : γ → α} {l : γ → List α} (hle : PT fun p : α × α => le p.1 p.2)
    (ha : PT a) (hl : PT l) : PT fun x => best le (a x) (l x) := by
  sorry

end Canon

end Veil.AdviceCost
