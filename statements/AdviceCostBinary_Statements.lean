/-
veil: what the hardness of the advice costs, part 2: arithmetic on numbers written in binary, in polynomial time (for
Proposition 10.33). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostBinary.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- (helper) -/
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  sorry

/-- (helper) -/
theorem bits_cons (b : Bool) (n : ℕ) (h : n = 0 → b = true) : Nat.bits (b.toNat + 2 * n) = b :: Nat.bits n := by
  sorry

/-- (helper) -/
@[simp] theorem bval_bits (n : ℕ) : bval (Nat.bits n) = n := by
  sorry

/-- (definition) A list of digits without its leading zeros, which come last. -/
def trim (l : List Bool) : List Bool := l.reverse.foldl (fun s b => if (!b && s.isEmpty) = true then [] else b :: s) []

/-- (helper) -/
theorem trim_eq (l : List Bool) : trim l = Nat.bits (bval l) := by
  sorry

/-- (helper) -/
theorem pt_trim : PT trim := by
  sorry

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
  sorry

instance : Can Big := ⟨fun b => enc (Nat.bits b.n), fun b => by rw [read_big, read_enc, bval_bits],
  (pt_canon pt_trim).congr fun x => by rw [trim_eq, read_big]⟩

/-- (definition) The digits of a number. -/
def digits (b : Big) : List Bool := Nat.bits b.n

/-- (definition) The number that digits write. -/
def ofDigits (l : List Bool) : Big := ⟨bval l⟩

/-- (helper) -/
@[fun_prop] theorem pt_digits : PT digits := by
  sorry

/-- (helper) -/
@[fun_prop] theorem pt_ofDigits : PT ofDigits := by
  sorry

/-- (helper) -/
theorem esize_big (b : Big) : esize b ≤ 4 * Nat.size b.n + 1 := by
  sorry

/-- (helper) -/
theorem esize_big_le {b : Big} {k : ℕ} (h : b.n < 2 ^ k) : esize b ≤ 4 * k + 1 := by
  sorry

/-- (helper) -/
theorem size_lt_esize (b : Big) : Nat.size b.n < esize b := by
  sorry

/-! ## 3. Two numbers digit by digit -/

/-- (definition) The digits of two numbers in pairs, with zeros past the end of the shorter. -/
def pairs (a b : List Bool) : List (Bool × Bool) :=
  (List.range (a.length + b.length)).map fun i => (a.getD i false, b.getD i false)

/-- (helper) -/
@[fun_prop] theorem pt_pairs {γ : Type} [PolyTime.Rep γ] {a b : γ → List Bool} (ha : PT a) (hb : PT b) :
    PT fun x => pairs (a x) (b x) := by
  sorry

/-- (helper) -/
theorem bval_pad (a : List Bool) (N : ℕ) (h : a.length ≤ N) :
    bval ((List.range N).map fun i => a.getD i false) = bval a := by
  sorry

/-- (helper) -/
theorem pairs_fst (a b : List Bool) : bval ((pairs a b).map Prod.fst) = bval a := by
  sorry

/-- (helper) -/
theorem pairs_snd (a b : List Bool) : bval ((pairs a b).map Prod.snd) = bval b := by
  sorry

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
  sorry

/-- (definition) The sum. -/
def bigAdd (a b : Big) : Big :=
  ofDigits ((fun s : Bool × List Bool => s.2.reverse ++ [s.1]) ((pairs (digits a) (digits b)).foldl addStep (false, [])))

/-- (helper) -/
@[simp] theorem bigAdd_n (a b : Big) : (bigAdd a b).n = a.n + b.n := by
  sorry

/-- **The sum of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigAdd {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigAdd (a x) (b x) := by
  sorry

/-- (definition) One digit of a comparison, the least digit first: a later digit decides. -/
def leStep (r : Bool) (p : Bool × Bool) : Bool := if decide (p.1 = p.2) = true then r else p.2

/-- (definition) Whether one number is at most another. -/
def bigLe (a b : Big) : Bool := (pairs (digits a) (digits b)).foldl leStep true

/-- (helper) -/
theorem leStep_spec (l : List (Bool × Bool)) :
    l.foldl leStep true = decide (bval (l.map Prod.fst) ≤ bval (l.map Prod.snd)) := by
  sorry

/-- (helper) -/
@[simp] theorem bigLe_iff (a b : Big) : bigLe a b = true ↔ a.n ≤ b.n := by
  sorry

/-- **The comparison of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigLe {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigLe (a x) (b x) := by
  sorry

/-! ## 4. Products, differences, quotients, powers -/

/-- (definition) The product, digit by digit from the greatest. -/
def bigMul (a b : Big) : Big :=
  foldG ⟨0⟩ (4 * ((digits a).length + (digits b).length) + 1)
    (fun r d => bigAdd (bigAdd r r) (if d = true then b else ⟨0⟩)) ⟨0⟩ (digits a).reverse

/-- (helper) -/
@[simp] theorem bigMul_n (a b : Big) : (bigMul a b).n = a.n * b.n := by
  sorry

/-- **The product of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigMul {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigMul (a x) (b x) := by
  sorry

/-- (definition) `2 ^ i`, `i` in unary. -/
def pow2 (i : ℕ) : Big := ofDigits (List.replicate i false ++ [true])

/-- (helper) -/
@[simp] theorem pow2_n (i : ℕ) : (pow2 i).n = 2 ^ i := by
  sorry

/-- (helper) -/
@[fun_prop] theorem pt_pow2 {γ : Type} [PolyTime.Rep γ] {i : γ → ℕ} (hi : PT i) : PT fun x => pow2 (i x) := by
  sorry

/-- (definition) The difference, `0` when it would be negative: its digits are found one by one, from the greatest. -/
def bigSub (a b : Big) : Big :=
  foldG ⟨0⟩ (4 * (digits a).length + 1)
    (fun r i => if bigLe (bigAdd (bigAdd r (pow2 i)) b) a = true then bigAdd r (pow2 i) else r) ⟨0⟩
    (List.range (digits a).length).reverse

/-- (helper) -/
@[simp] theorem bigSub_n (a b : Big) : (bigSub a b).n = a.n - b.n := by
  sorry

/-- **The difference of two numbers in binary runs in polynomial time.** -/
@[fun_prop] theorem pt_bigSub {γ : Type} [PolyTime.Rep γ] {a b : γ → Big} (ha : PT a) (hb : PT b) :
    PT fun x => bigSub (a x) (b x) := by
  sorry

/-- (definition) A number in unary, written in binary. -/
def ofNat (n : ℕ) : Big := foldG ⟨0⟩ (4 * n + 1) (fun r _ => bigAdd r ⟨1⟩) ⟨0⟩ (List.replicate n ())

/-- (helper) -/
@[simp] theorem ofNat_n (n : ℕ) : (ofNat n).n = n := by
  sorry

/-- **A number in unary is written in binary in polynomial time.** -/
@[fun_prop] theorem pt_ofNat {γ : Type} [PolyTime.Rep γ] {n : γ → ℕ} (hn : PT n) : PT fun x => ofNat (n x) := by
  sorry

/-- (definition) The whole part of `a / b`, or `m` if it is more: how many `i < m` have `(i + 1) b ≤ a`. -/
def capDiv (m : ℕ) (a b : Big) : ℕ := ((List.range m).filter fun i => bigLe (bigMul (ofNat (i + 1)) b) a).length

/-- (helper) -/
theorem capDiv_eq (m : ℕ) (a b : Big) (hb : 0 < b.n) : capDiv m a b = min m (a.n / b.n) := by
  sorry

/-- **A quotient, up to a limit in unary, runs in polynomial time.** -/
@[fun_prop] theorem pt_capDiv {γ : Type} [PolyTime.Rep γ] {m : γ → ℕ} {a b : γ → Big} (hm : PT m) (ha : PT a) (hb : PT b) :
    PT fun x => capDiv (m x) (a x) (b x) := by
  sorry

/-- (definition) The power `a ^ k`, `k` in unary, given up when it passes `M` digits. -/
def bigPow (M : ℕ) (a : Big) (k : ℕ) : Big := foldG ⟨0⟩ (4 * M + 1) (fun r _ => bigMul r a) ⟨1⟩ (List.replicate k ())

/-- (helper) -/
theorem bigPow_n {M : ℕ} {a : Big} {k w : ℕ} (h : a.n < 2 ^ w) (hM : w * k < M) : (bigPow M a k).n = a.n ^ k := by
  sorry

/-- **A power, its exponent in unary and with a limit on its digits, runs in polynomial time.** -/
@[fun_prop] theorem pt_bigPow {γ : Type} [PolyTime.Rep γ] {M k : γ → ℕ} {a : γ → Big} (hM : PT M) (ha : PT a) (hk : PT k) :
    PT fun x => bigPow (M x) (a x) (k x) := by
  sorry

end Veil.AdviceCost
