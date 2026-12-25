/-
veil: what the hardness of the advice costs, part 2: arithmetic on numbers written in binary, in polynomial time (for
Proposition 10.33). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostBinary_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.AdviceCostTools

/-!
# Veil.AdviceCostBinary: arithmetic on binary numbers in polynomial time

`Veil.PolyTime` writes whole numbers in unary. Costs and certified values need binary: a product of `n` chances has
about `n` times as many digits as one of them, and can be `2 ^ n` times as small. `Big` is a whole number written in
binary, least digit first. Proved to run in polynomial time, in the model of `Veil.PolyTime` and from the text of
programs: the sum (`pt_bigAdd`), the product (`pt_bigMul`), a comparison (`pt_bigLe`), the difference, `0` when it would
be negative (`pt_bigSub`), a quotient up to a limit in unary (`pt_capDiv`), a number in unary written in binary
(`pt_ofNat`), and a power whose exponent is in unary, with a limit on its digits (`pt_bigPow`).
-/

open Veil.PolyTime Veil.PolyTime.Datum

namespace Veil.AdviceCost

/-! ## 1. Digits -/

/-- (definition) The number that a list of digits writes, least digit first. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

/-- (helper) -/
theorem bval_append (l m : List Bool) : bval (l ++ m) = bval l + 2 ^ l.length * bval m := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => simp only [List.cons_append, bval, ih, List.length_cons, pow_succ]; ring

/-- (helper) -/
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => have := b.toNat_le; simp only [bval, List.length_cons, pow_succ]; omega

/-- (helper) -/
theorem bits_cons (b : Bool) (n : ℕ) (h : n = 0 → b = true) : Nat.bits (b.toNat + 2 * n) = b :: Nat.bits n := by
  rw [← Nat.bits_append_bit n b h, Nat.bit_val]; congr 1; ring

/-- (helper) -/
@[simp] theorem bval_bits (n : ℕ) : bval (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bval]
  | bit b n h ih => rw [Nat.bits_append_bit n b h, bval, ih, Nat.bit_val]; ring

/-- (definition) A list of digits without its leading zeros, which come last. -/
def trim (l : List Bool) : List Bool := l.reverse.foldl (fun s b => if (!b && s.isEmpty) = true then [] else b :: s) []

/-- (helper) -/
theorem trim_eq (l : List Bool) : trim l = Nat.bits (bval l) := by
  unfold trim
  rw [List.foldl_reverse]
  induction l with
  | nil => simp [bval]
  | cons b l ih =>
    rw [List.foldr_cons, ih, bval]
    by_cases h0 : bval l = 0
    · cases b
      · simp [h0]
      · rw [bits_cons true _ fun _ => rfl]; simp
    · have h1 : Nat.bits (bval l) ≠ [] := fun h => h0 (by rw [← bval_bits (bval l), h]; rfl)
      rw [bits_cons b _ fun h => absurd h h0]
      simp [h1]

/-- (helper) -/
theorem pt_trim : PT trim := by
  have key : ∀ (l : List Bool) (s : List Bool),
      esize (l.foldl (fun s b => if (!b && s.isEmpty) = true then [] else b :: s) s) + 1 ≤ esize l + esize s := by
    intro l
    induction l with
    | nil => intro s; simp only [List.foldl_nil, esize_nil]; omega
    | cons b l ih =>
      intro s
      have h1 := ih (if (!b && s.isEmpty) = true then [] else b :: s)
      have h2 : esize (if (!b && s.isEmpty) = true then [] else b :: s) ≤ esize b + esize s + 1 := by
        split_ifs
        · rw [esize_nil]; omega
        · rw [esize_cons]
      rw [List.foldl_cons, esize_cons]; omega
  refine pt_foldl (s := fun _ => ([] : List Bool)) (g := fun _ s b => if (!b && s.isEmpty) = true then [] else b :: s)
    (fun l : List Bool => esize l) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun l k => ?_) []
  have h1 := key (l.reverse.take k) []
  have h2 := esize_append (l.reverse.take k) (l.reverse.drop k)
  rw [List.take_append_drop] at h2
  have h3 : ∀ l : List Bool, esize l.reverse = esize l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      have := esize_append l.reverse [b]
      rw [List.reverse_cons, esize_cons]
      rw [esize_cons, esize_nil] at this; omega
  have h4 := esize_pos (l.reverse.drop k)
  rw [esize_nil] at h1
  rw [h3] at h2
  omega

/-! ## 2. Numbers in binary -/

/-- (definition) **A whole number written in binary.** -/
structure Big where
  /-- the number -/
  n : ℕ
  deriving DecidableEq

instance : PolyTime.Rep Big := ⟨fun x => ⟨bval (read x)⟩, fun ⟨n⟩ => by
  obtain ⟨x, hx⟩ := Rep.onto (Nat.bits n); exact ⟨x, by beta_reduce; rw [hx, bval_bits]⟩⟩

/-- (helper) -/
theorem read_big (x : Datum) : (read x : Big) = ⟨bval (read x)⟩ := by
  exact rfl

instance : Can Big := ⟨fun b => enc (Nat.bits b.n), fun b => by rw [read_big, read_enc, bval_bits],
  (pt_canon pt_trim).congr fun x => by rw [trim_eq, read_big]⟩

/-- (definition) The digits of a number. -/
def digits (b : Big) : List Bool := Nat.bits b.n

/-- (definition) The number that digits write. -/
def ofDigits (l : List Bool) : Big := ⟨bval l⟩

/-- (helper) -/
@[fun_prop] theorem pt_digits : PT digits := by
  exact ⟨_, Can.norm (α := Big), fun _ => read_enc (Nat.bits _)⟩

/-- (helper) -/
@[fun_prop] theorem pt_ofDigits : PT ofDigits := by
  exact ⟨_, InPolyTime.id, fun _ => rfl⟩

/-- (helper) -/
theorem esize_big (b : Big) : esize b ≤ 4 * Nat.size b.n + 1 := by
  have h := esize_list_le (l := Nat.bits b.n) (E := 3) fun b _ => esize_bool b
  rw [← Nat.size_eq_bits_len, mul_comm]; exact h

/-- (helper) -/
theorem esize_big_le {b : Big} {k : ℕ} (h : b.n < 2 ^ k) : esize b ≤ 4 * k + 1 := by
  exact (esize_big b).trans (by have := Nat.size_le.2 h; omega)

/-- (helper) -/
theorem size_lt_esize (b : Big) : Nat.size b.n < esize b := by
  rw [← Nat.size_eq_bits_len]; exact length_lt_esize _

/-! ## 3. Two numbers digit by digit -/

/-- (definition) The digits of two numbers in pairs, with zeros past the end of the shorter. -/
def pairs (a b : List Bool) : List (Bool × Bool) :=
  (List.range (a.length + b.length)).map fun i => (a.getD i false, b.getD i false)

/-- (helper) -/
@[fun_prop] theorem pt_pairs {γ : Type} [PolyTime.Rep γ] {a b : γ → List Bool} (ha : PT a) (hb : PT b) :
    PT fun x => pairs (a x) (b x) := by unfold pairs; fun_prop

/-- (helper) -/
theorem bval_pad (a : List Bool) (N : ℕ) (h : a.length ≤ N) :
    bval ((List.range N).map fun i => a.getD i false) = bval a := by
  induction a generalizing N with
  | nil =>
    have : ∀ m : List ℕ, bval (m.map fun i => ([] : List Bool).getD i false) = 0 := by
      intro m; induction m with
      | nil => rfl
      | cons i m ih => simp only [List.map_cons, bval, ih]; simp
    exact this _
  | cons b a ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bval, bval]
    have := ih N (by simpa using h)
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    rw [this]

/-- (helper) -/
theorem pairs_fst (a b : List Bool) : bval ((pairs a b).map Prod.fst) = bval a := by
  rw [pairs, List.map_map]; exact bval_pad a _ (Nat.le_add_right _ _)

/-- (helper) -/
theorem pairs_snd (a b : List Bool) : bval ((pairs a b).map Prod.snd) = bval b := by
  rw [pairs, List.map_map]; exact bval_pad b _ (Nat.le_add_left _ _)

/-- (definition) The digit that a sum writes. -/
def xor3 (x y c : Bool) : Bool := if x = y then c else !c

/-- (definition) The digit that it carries. -/
def carry (x y c : Bool) : Bool := if x = y then x else c

/-- (definition) One digit of a sum: what is carried, and the digits written, the last first. -/
def addStep (s : Bool × List Bool) (p : Bool × Bool) : Bool × List Bool :=
  (if decide (p.1 = p.2) = true then p.1 else s.1, (if decide (p.1 = p.2) = true then s.1 else !s.1) :: s.2)

/-- (helper) -/
theorem addStep_spec (l : List (Bool × Bool)) (s : Bool × List Bool) :
    bval ((l.foldl addStep s).2.reverse ++ [(l.foldl addStep s).1]) =
      bval s.2.reverse + 2 ^ s.2.length * (s.1.toNat + bval (l.map Prod.fst) + bval (l.map Prod.snd)) := by
  induction l generalizing s with
  | nil => simp [bval_append, bval]
  | cons p l ih =>
    obtain ⟨c, s⟩ := s
    obtain ⟨x, y⟩ := p
    rw [List.foldl_cons, ih]
    simp only [addStep, List.reverse_cons, bval_append, List.length_reverse, List.length_cons, pow_succ, List.map_cons,
      bval]
    cases x <;> cases y <;> cases c <;> simp <;> ring

/-- (definition) The sum. -/
def bigAdd (a b : Big) : Big :=
  ofDigits ((fun s : Bool × List Bool => s.2.reverse ++ [s.1]) ((pairs (digits a) (digits b)).foldl addStep (false, [])))

/-- (helper) -/
@[simp] theorem bigAdd_n (a b : Big) : (bigAdd a b).n = a.n + b.n := by
  simp only [bigAdd, digits, ofDigits]
  rw [addStep_spec, pairs_fst, pairs_snd]
  simp [bval]

/-- **The sum of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigAdd {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigAdd (a x) (b x) := by
  have key : ∀ (l : List (Bool × Bool)) (s : Bool × List Bool), (l.foldl addStep s).2.length = l.length + s.2.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro s; rw [List.foldl_cons, ih]; simp [addStep]; omega
  have h1 : PT fun l : List (Bool × Bool) => l.foldl addStep (false, []) := by
    refine pt_foldl (l := fun l : List (Bool × Bool) => l) (s := fun _ => (false, ([] : List Bool)))
      (g := fun _ s p => addStep s p) (fun l => l.length * 4 + 5) (by fun_prop) (by unfold addStep; fun_prop)
      (by fun_prop) (by fun_prop) (fun l k => ?_) (false, [])
    have h2 := key (l.take k) (false, [])
    generalize (l.take k).foldl addStep (false, []) = t at h2 ⊢
    obtain ⟨c, t⟩ := t
    have h3 := esize_list_le (l := t) (E := 3) fun b _ => esize_bool b
    have h4 := esize_bool c
    have h5 := List.length_take_le' k l
    rw [esize_pair]; simp only [List.length_nil, add_zero] at h2; omega
  have h2 := h1.comp (g := fun x => pairs (digits (a x)) (digits (b x))) (by fun_prop)
  unfold bigAdd
  fun_prop

/-- (definition) One digit of a comparison, the least digit first: a later digit decides. -/
def leStep (r : Bool) (p : Bool × Bool) : Bool := if decide (p.1 = p.2) = true then r else p.2

/-- (definition) Whether one number is at most another. -/
def bigLe (a b : Big) : Bool := (pairs (digits a) (digits b)).foldl leStep true

/-- (helper) -/
theorem leStep_spec (l : List (Bool × Bool)) :
    l.foldl leStep true = decide (bval (l.map Prod.fst) ≤ bval (l.map Prod.snd)) := by
  induction l using List.reverseRecOn with
  | nil => simp [bval]
  | append_singleton l p ih =>
    obtain ⟨x, y⟩ := p
    have h1 := bval_lt (l.map Prod.fst)
    have h2 := bval_lt (l.map Prod.snd)
    rw [List.length_map] at h1 h2
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.map_append, List.map_append, bval_append, bval_append,
      List.length_map, List.length_map]
    rw [Bool.eq_iff_iff]
    cases x <;> cases y <;> simp [leStep, bval] <;> omega

/-- (helper) -/
@[simp] theorem bigLe_iff (a b : Big) : bigLe a b = true ↔ a.n ≤ b.n := by
  rw [bigLe, leStep_spec, pairs_fst, pairs_snd, digits, digits, bval_bits, bval_bits, decide_eq_true_iff]

/-- **The comparison of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigLe {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigLe (a x) (b x) := by
  have h1 : PT fun l : List (Bool × Bool) => l.foldl leStep true :=
    pt_foldl (l := fun l : List (Bool × Bool) => l) (s := fun _ => true) (g := fun _ s p => leStep s p) (fun _ => 3)
      (by fun_prop) (by unfold leStep; fun_prop) (by fun_prop) (by fun_prop) (fun l k => esize_bool _) true
  exact h1.comp (g := fun x => pairs (digits (a x)) (digits (b x))) (by fun_prop)

/-! ## 4. Products, differences, quotients, powers -/

/-- (definition) The product, digit by digit from the greatest. -/
def bigMul (a b : Big) : Big :=
  foldG ⟨0⟩ (4 * ((digits a).length + (digits b).length) + 1)
    (fun r d => bigAdd (bigAdd r r) (if d = true then b else ⟨0⟩)) ⟨0⟩ (digits a).reverse

/-- (helper) -/
@[simp] theorem bigMul_n (a b : Big) : (bigMul a b).n = a.n * b.n := by
  have hb : ∀ h, h ≤ a.n → h * b.n < 2 ^ ((Nat.bits a.n).length + (Nat.bits b.n).length) := by
    intro h hh
    have h1 := bval_lt (Nat.bits a.n)
    have h2 := bval_lt (Nat.bits b.n)
    rw [bval_bits] at h1 h2
    rw [pow_add]
    exact Nat.mul_lt_mul'' (hh.trans_lt h1) h2
  have key : ∀ (l : List Bool) (h : ℕ), 2 ^ l.length * h + bval l = a.n →
      (foldG ⟨0⟩ (4 * ((Nat.bits a.n).length + (Nat.bits b.n).length) + 1)
        (fun r d => bigAdd (bigAdd r r) (if d = true then b else ⟨0⟩)) (⟨h * b.n⟩ : Big) l.reverse).n = a.n * b.n := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro h hh
      have hh : h = a.n := by simpa [bval] using hh
      rw [List.reverse_nil, foldG_nil (esize_big_le (hb h hh.le)), hh]
    | append_singleton l d ih =>
      intro h hh
      have h1 : 2 ^ l.length * (2 * h + d.toNat) + bval l = a.n := by
        rw [← hh, bval_append, List.length_append]; simp only [bval, List.length_singleton, pow_succ]; ring
      have h2 : h ≤ a.n := by
        rw [← hh]; exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_right _ _)
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        foldG_cons (esize_big_le (hb h h2)), ← ih _ h1]
      congr 2
      have : ∀ x y : Big, x.n = y.n → x = y := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
      apply this
      cases d <;> simp <;> ring
  have h1 := key (Nat.bits a.n) 0 (by simp)
  rw [Nat.zero_mul] at h1
  exact h1

/-- **The product of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigMul {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigMul (a x) (b x) := by
  exact pt_foldG (g := fun x r d => bigAdd (bigAdd r r) (if d = true then b x else ⟨0⟩)) ⟨0⟩ (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)

/-- (definition) `2 ^ i`, `i` in unary. -/
def pow2 (i : ℕ) : Big := ofDigits (List.replicate i false ++ [true])

/-- (helper) -/
@[simp] theorem pow2_n (i : ℕ) : (pow2 i).n = 2 ^ i := by
  have : ∀ i, bval (List.replicate i false) = 0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ]; simp [bval, ih]
  simp [pow2, ofDigits, bval_append, this, bval]

/-- (helper) -/
@[fun_prop] theorem pt_pow2 {γ : Type} [PolyTime.Rep γ] {i : γ → ℕ} (hi : PT i) : PT fun x => pow2 (i x) := by
  unfold pow2; fun_prop

/-- (definition) The difference, `0` when it would be negative: its digits are found one by one, from the greatest. -/
def bigSub (a b : Big) : Big :=
  foldG ⟨0⟩ (4 * (digits a).length + 1)
    (fun r i => if bigLe (bigAdd (bigAdd r (pow2 i)) b) a = true then bigAdd r (pow2 i) else r) ⟨0⟩
    (List.range (digits a).length).reverse

/-- (helper) -/
@[simp] theorem bigSub_n (a b : Big) : (bigSub a b).n = a.n - b.n := by
  have ext : ∀ x y : Big, x.n = y.n → x = y := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
  set N := (Nat.bits a.n).length with hN
  have ha : a.n < 2 ^ N := by have := bval_lt (Nat.bits a.n); rwa [bval_bits] at this
  have key : ∀ (i : ℕ) (r : Big), r.n + 2 ^ i ≤ 2 ^ N → r.n ≤ a.n - b.n → a.n - b.n < r.n + 2 ^ i →
      (foldG ⟨0⟩ (4 * N + 1) (fun r i => if bigLe (bigAdd (bigAdd r (pow2 i)) b) a = true then bigAdd r (pow2 i) else r)
        r (List.range i).reverse).n = a.n - b.n := by
    intro i
    induction i with
    | zero =>
      intro r h1 h2 h3
      rw [List.range_zero, List.reverse_nil, foldG_nil (esize_big_le (by omega))]; omega
    | succ i ih =>
      intro r h1 h2 h3
      have h4 : 0 < 2 ^ i := by positivity
      rw [pow_succ] at h1 h3
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        foldG_cons (esize_big_le (by omega))]
      split_ifs with h
      · rw [bigLe_iff] at h; simp only [bigAdd_n, pow2_n] at h
        exact ih _ (by simp only [bigAdd_n, pow2_n]; omega) (by simp only [bigAdd_n, pow2_n]; omega)
          (by simp only [bigAdd_n, pow2_n]; omega)
      · rw [bigLe_iff] at h; simp only [bigAdd_n, pow2_n] at h
        exact ih _ (by omega) h2 (by omega)
  exact key N ⟨0⟩ (by simp) (Nat.zero_le _) (by simp; omega)

/-- **The difference of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigSub {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigSub (a x) (b x) := by
  exact pt_foldG (g := fun x r i => if bigLe (bigAdd (bigAdd r (pow2 i)) (b x)) (a x) = true then bigAdd r (pow2 i) else r) ⟨0⟩
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- (definition) A number in unary, written in binary. -/
def ofNat (n : ℕ) : Big := foldG ⟨0⟩ (4 * n + 1) (fun r _ => bigAdd r ⟨1⟩) ⟨0⟩ (List.replicate n ())

/-- (helper) -/
@[simp] theorem ofNat_n (n : ℕ) : (ofNat n).n = n := by
  have ext : ∀ x y : Big, x.n = y.n → x = y := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
  have key : ∀ k r : ℕ, r + k = n →
      (foldG ⟨0⟩ (4 * n + 1) (fun r _ => bigAdd r ⟨1⟩) (⟨r⟩ : Big) (List.replicate k ())).n = n := by
    intro k
    induction k with
    | zero =>
      intro r h
      rw [List.replicate_zero, foldG_nil (esize_big_le (show r < 2 ^ n from Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))))]
      exact h
    | succ k ih =>
      intro r h
      rw [List.replicate_succ, foldG_cons (esize_big_le (show r < 2 ^ n from Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))),
        ext (bigAdd ⟨r⟩ ⟨1⟩) ⟨r + 1⟩ (bigAdd_n _ _)]
      exact ih _ (by omega)
  exact key n 0 (Nat.zero_add _)

/-- **A number in unary is written in binary in polynomial time.** -/
@[fun_prop] theorem pt_ofNat {γ : Type} [PolyTime.Rep γ] {n : γ → ℕ} (hn : PT n) : PT fun x => ofNat (n x) := by
  unfold ofNat; fun_prop

/-- (definition) The whole part of `a / b`, or `m` if it is more: how many `i < m` have `(i + 1) b ≤ a`. -/
def capDiv (m : ℕ) (a b : Big) : ℕ := ((List.range m).filter fun i => bigLe (bigMul (ofNat (i + 1)) b) a).length

/-- (helper) -/
theorem capDiv_eq (m : ℕ) (a b : Big) (hb : 0 < b.n) : capDiv m a b = min m (a.n / b.n) := by
  unfold capDiv
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton]
    have h : bigLe (bigMul (ofNat (m + 1)) b) a = true ↔ m + 1 ≤ a.n / b.n := by
      rw [bigLe_iff, bigMul_n, ofNat_n, Nat.le_div_iff_mul_le hb]
    by_cases h1 : m + 1 ≤ a.n / b.n
    · rw [h.2 h1]; simp; omega
    · rw [Bool.eq_false_iff.2 fun h2 => h1 (h.1 h2)]; simp; omega

/-- **A quotient, up to a limit in unary, runs in polynomial time.** -/
@[fun_prop] theorem pt_capDiv {γ : Type} [PolyTime.Rep γ] {m : γ → ℕ} {a b : γ → Big} (hm : PT m) (ha : PT a) (hb : PT b) :
    PT fun x => capDiv (m x) (a x) (b x) := by unfold capDiv; fun_prop

/-- (definition) The power `a ^ k`, `k` in unary, given up when it passes `M` digits. -/
def bigPow (M : ℕ) (a : Big) (k : ℕ) : Big := foldG ⟨0⟩ (4 * M + 1) (fun r _ => bigMul r a) ⟨1⟩ (List.replicate k ())

/-- (helper) -/
theorem bigPow_n {M : ℕ} {a : Big} {k w : ℕ} (h : a.n < 2 ^ w) (hM : w * k < M) : (bigPow M a k).n = a.n ^ k := by
  have ext : ∀ x y : Big, x.n = y.n → x = y := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
  have hp : ∀ i, i ≤ k → a.n ^ i < 2 ^ M := by
    intro i hi
    calc a.n ^ i ≤ (2 ^ w) ^ i := Nat.pow_le_pow_left h.le i
      _ = 2 ^ (w * i) := by rw [pow_mul]
      _ < 2 ^ M := Nat.pow_lt_pow_right one_lt_two (lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) hM)
  have key : ∀ j i : ℕ, i + j = k →
      (foldG ⟨0⟩ (4 * M + 1) (fun r _ => bigMul r a) (⟨a.n ^ i⟩ : Big) (List.replicate j ())).n = a.n ^ k := by
    intro j
    induction j with
    | zero => intro i h; rw [List.replicate_zero, foldG_nil (esize_big_le (hp i (by omega)))]; simp [← h]
    | succ j ih =>
      intro i h
      rw [List.replicate_succ, foldG_cons (esize_big_le (hp i (by omega))),
        ext (bigMul ⟨a.n ^ i⟩ a) ⟨a.n ^ (i + 1)⟩ (by rw [bigMul_n, pow_succ])]
      exact ih _ (by omega)
  have := key k 0 (Nat.zero_add _)
  rw [pow_zero] at this
  exact this

/-- **A power, its exponent in unary and with a limit on its digits, runs in polynomial time.** -/
@[fun_prop] theorem pt_bigPow {γ : Type} [PolyTime.Rep γ] {M k : γ → ℕ} {a : γ → Big} (hM : PT M) (ha : PT a) (hk : PT k) :
    PT fun x => bigPow (M x) (a x) (k x) := by unfold bigPow; fun_prop

end Veil.AdviceCost
