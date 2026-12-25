/-
veil: the test of Proposition 4.4(3) with its number of comparisons. STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/GateSort.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Gate

/-!
# Veil.GateSort: with one route per task, a gate is found in `O(ℓ log ℓ)` comparisons

**The counting model.** `Ask O α` is a program that may put questions "is `a` at most `b`?" about observations and act
on the answers, and in the end returns a value of `α`. The program is written for every type `O` of observations, with
no order and no test of equality given to it, so a question is the only way it can learn how two observations compare,
and `Ask.count` counts all of them. Nothing else is counted, as in the text ("comparisons of observations").

`sepTest` is the program of the text: sort the observations at the veto-capable visits of the required routes, and look
up each veto-capable observation of each prohibited route by halving. `sepTest_right`: for any linear order on the
observations it answers whether some public gate passes every required route and stops every prohibited one.
`sepTest_count`: it asks at most `2 ℓ (log₂ ℓ + 1)` questions on routes of total length `ℓ`. `Veil.EntryII.separable_poly`
has the check without sorting, in `(ℓ + 1) ^ 2` steps.
-/

namespace Veil.GateSort

/-! ## 1. Programs that compare -/

/-- (definition) A program that compares observations. -/
inductive Ask (O α : Type) : Type
  /-- return a value -/
  | ret (a : α) : Ask O α
  /-- ask whether `a` is at most `b`, and go on with the answer -/
  | le (a b : O) (next : Bool → Ask O α) : Ask O α

variable {O α β : Type}

/-- (definition) One program after another. -/
def Ask.bind : Ask O α → (α → Ask O β) → Ask O β
  | .ret a, f => f a
  | .le a b k, f => .le a b fun r => (k r).bind f

/-- (definition) What a program returns when questions are answered by `R`. -/
def Ask.run (R : O → O → Bool) : Ask O α → α
  | .ret a => a
  | .le a b k => (k (R a b)).run R

/-- (definition) The number of questions it puts. -/
def Ask.count (R : O → O → Bool) : Ask O α → ℕ
  | .ret _ => 0
  | .le a b k => (k (R a b)).count R + 1

/-- (helper) -/
@[simp] theorem run_bind (R : O → O → Bool) (p : Ask O α) (f : α → Ask O β) :
    (p.bind f).run R = (f (p.run R)).run R := by
  sorry

/-- (helper) -/
@[simp] theorem count_bind (R : O → O → Bool) (p : Ask O α) (f : α → Ask O β) :
    (p.bind f).count R = p.count R + (f (p.run R)).count R := by
  sorry

/-! ## 2. The program -/

/-- (definition) Merge two sorted lists. -/
def merge : List O → List O → Ask O (List O)
  | [], m => .ret m
  | a :: l, [] => .ret (a :: l)
  | a :: l, b :: m => .le a b fun r =>
      if r = true then (merge l (b :: m)).bind fun t => .ret (a :: t)
      else (merge (a :: l) m).bind fun t => .ret (b :: t)
termination_by l m => l.length + m.length

/-- (definition) Sort a list of at most `2 ^ n` items by halving and merging. -/
def sort : ℕ → List O → Ask O (List O)
  | 0, l => .ret l
  | n + 1, l => if l.length ≤ 1 then .ret l else
      (sort n (l.take (l.length / 2))).bind fun a => (sort n (l.drop (l.length / 2))).bind fun b => merge a b

/-- (definition) Look an observation up in a sorted list of fewer than `2 ^ n` items, by halving. -/
def look (x : O) : ℕ → List O → Ask O Bool
  | 0, _ => .ret false
  | n + 1, l => match l.drop (l.length / 2) with
    | [] => .ret false
    | m :: r => .le m x fun p => .le x m fun q =>
        if p = true then (if q = true then .ret true else look x n r) else look x n (l.take (l.length / 2))

/-- (definition) The observations at the veto-capable visits of a route. -/
def veto (r : List (Visit O)) : List O := (r.filter fun v => v.veto).map fun v => v.obs

/-- (definition) Whether one of the observations `l` is not on the sorted list `s`; every one is looked up. -/
def misses (n : ℕ) (s : List O) : List O → Ask O Bool
  | [] => .ret false
  | x :: l => (look x n s).bind fun f => (misses n s l).bind fun g => .ret (!f || g)

/-- (definition) Whether each of the prohibited routes has an observation not on the sorted list `s`. -/
def allMiss (n : ℕ) (s : List O) : List (List (Visit O)) → Ask O Bool
  | [] => .ret true
  | P :: bad => (misses n s (veto P)).bind fun f => (allMiss n s bad).bind fun g => .ret (f && g)

/-- (definition) The total length of the routes. -/
def total (good bad : List (List (Visit O))) : ℕ := (good.map List.length).sum + (bad.map List.length).sum

/-- (definition) **The test of Proposition 4.4(3)**: sort what the required routes show, and look up what the prohibited
routes show. -/
def sepTest (good bad : List (List (Visit O))) : Ask O Bool :=
  (sort (Nat.log 2 (total good bad) + 1) (good.flatMap veto)).bind fun s =>
    allMiss (Nat.log 2 (total good bad) + 1) s bad

/-! ## 3. What it returns, and how many questions it puts -/

section Order
variable [LinearOrder O]

/-- (definition) Questions answered by the order. -/
def byOrder (a b : O) : Bool := decide (a ≤ b)

/-- (helper) -/
theorem merge_spec (l m : List O) :
    ((merge l m).run byOrder).Perm (l ++ m) ∧ (merge l m).count byOrder ≤ l.length + m.length ∧
      (l.Pairwise (· ≤ ·) → m.Pairwise (· ≤ ·) → ((merge l m).run byOrder).Pairwise (· ≤ ·)) := by
  sorry

/-- **Sorting by halving and merging sorts, with at most `n` questions an item for at most `2 ^ n` items.** -/
theorem sort_spec (n : ℕ) (l : List O) (hl : l.length ≤ 2 ^ n) :
    ((sort n l).run byOrder).Perm l ∧ (sort n l).count byOrder ≤ n * l.length ∧
      ((sort n l).run byOrder).Pairwise (· ≤ ·) := by
  sorry

/-- **Looking up by halving finds what a sorted list has, with at most `2 n` questions for fewer than `2 ^ n`
items.** -/
theorem look_spec (x : O) (n : ℕ) (l : List O) (hl : l.length < 2 ^ n) (hs : l.Pairwise (· ≤ ·)) :
    ((look x n l).run byOrder = true ↔ x ∈ l) ∧ (look x n l).count byOrder ≤ 2 * n := by
  sorry

/-- (helper) -/
theorem misses_spec (n : ℕ) (s : List O) (hl : s.length < 2 ^ n) (hs : s.Pairwise (· ≤ ·)) (l : List O) :
    ((misses n s l).run byOrder = true ↔ ∃ x ∈ l, x ∉ s) ∧ (misses n s l).count byOrder ≤ 2 * n * l.length := by
  sorry

/-- (helper) -/
theorem allMiss_spec (n : ℕ) (s : List O) (hl : s.length < 2 ^ n) (hs : s.Pairwise (· ≤ ·))
    (bad : List (List (Visit O))) :
    ((allMiss n s bad).run byOrder = true ↔ ∀ P ∈ bad, ∃ x ∈ veto P, x ∉ s) ∧
      (allMiss n s bad).count byOrder ≤ 2 * n * (bad.map List.length).sum := by
  sorry

omit [LinearOrder O] in
/-- (helper) -/
theorem shown_length (good : List (List (Visit O))) : (good.flatMap veto).length ≤ (good.map List.length).sum := by
  sorry

/-- **Proposition 4.4(3), the test is right.** With every required route kept, the program answers whether some public
gate passes every required route and stops every prohibited one. -/
theorem sepTest_right (good bad : List (List (Visit O))) : (sepTest good bad).run byOrder = true ↔
    ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ ∀ P ∈ bad, passes g P = false := by
  sorry

/-- **Proposition 4.4(3), the number of comparisons.** On routes of total length `ℓ` the test puts at most
`2 ℓ (log₂ ℓ + 1)` questions, so `O(ℓ log ℓ)`. -/
theorem sepTest_count (good bad : List (List (Visit O))) :
    (sepTest good bad).count byOrder ≤ 2 * total good bad * (Nat.log 2 (total good bad) + 1) := by
  sorry

end Order

end Veil.GateSort
