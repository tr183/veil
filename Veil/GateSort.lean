/-
veil: the test of Proposition 4.4(3) with its number of comparisons. PROOFS, 24 December 2026.
The statements are those of statements/GateSort_Statements.lean, word for word. Helper lemmas carry docstrings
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
  induction p with
  | ret a => rfl
  | le a b k ih => exact ih _

/-- (helper) -/
@[simp] theorem count_bind (R : O → O → Bool) (p : Ask O α) (f : α → Ask O β) :
    (p.bind f).count R = p.count R + (f (p.run R)).count R := by
  induction p with
  | ret a => simp [Ask.bind, Ask.count, Ask.run]
  | le a b k ih => simp only [Ask.bind, Ask.count, Ask.run, ih]; omega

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
  induction l, m using merge.induct with
  | case1 m => rw [merge]; exact ⟨List.Perm.refl _, Nat.zero_le _, fun _ h => h⟩
  | case2 a l => rw [merge]; exact ⟨by simp [Ask.run], Nat.zero_le _, fun h _ => h⟩
  | case3 a l b m ih1 ih2 =>
    rw [merge]
    by_cases h : a ≤ b
    · obtain ⟨h1, h2, h3⟩ := ih1
      have hr : (Ask.le a b fun r => if r = true then (merge l (b :: m)).bind fun t => .ret (a :: t)
          else (merge (a :: l) m).bind fun t => .ret (b :: t)).run byOrder = a :: (merge l (b :: m)).run byOrder := by
        simp [Ask.run, byOrder, h]
      have hc : (Ask.le a b fun r => if r = true then (merge l (b :: m)).bind fun t => .ret (a :: t)
          else (merge (a :: l) m).bind fun t => .ret (b :: t)).count byOrder = (merge l (b :: m)).count byOrder + 1 := by
        simp [Ask.count, byOrder, h]
      rw [hr, hc]
      refine ⟨h1.cons a, by simp only [List.length_cons] at *; omega, fun h4 h5 => ?_⟩
      rw [List.pairwise_cons] at h4 ⊢
      refine ⟨fun x hx => ?_, h3 h4.2 h5⟩
      rcases List.mem_append.1 (h1.mem_iff.1 hx) with hx | hx
      · exact h4.1 x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact h.trans ((List.pairwise_cons.1 h5).1 x hx)
    · obtain ⟨h1, h2, h3⟩ := ih2
      have hr : (Ask.le a b fun r => if r = true then (merge l (b :: m)).bind fun t => .ret (a :: t)
          else (merge (a :: l) m).bind fun t => .ret (b :: t)).run byOrder = b :: (merge (a :: l) m).run byOrder := by
        simp [Ask.run, byOrder, h]
      have hc : (Ask.le a b fun r => if r = true then (merge l (b :: m)).bind fun t => .ret (a :: t)
          else (merge (a :: l) m).bind fun t => .ret (b :: t)).count byOrder = (merge (a :: l) m).count byOrder + 1 := by
        simp [Ask.count, byOrder, h]
      rw [hr, hc]
      refine ⟨(h1.cons b).trans List.perm_middle.symm, by simp only [List.length_cons] at *; omega, fun h4 h5 => ?_⟩
      have h6 := List.pairwise_cons.1 h5
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, h3 h4 h6.2⟩
      have h7 : b ≤ a := (not_le.1 h).le
      rcases List.mem_append.1 (h1.mem_iff.1 hx) with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h7
        · exact h7.trans ((List.pairwise_cons.1 h4).1 x hx)
      · exact h6.1 x hx

/-- **Sorting by halving and merging sorts, with at most `n` questions an item for at most `2 ^ n` items.** -/
theorem sort_spec (n : ℕ) (l : List O) (hl : l.length ≤ 2 ^ n) :
    ((sort n l).run byOrder).Perm l ∧ (sort n l).count byOrder ≤ n * l.length ∧
      ((sort n l).run byOrder).Pairwise (· ≤ ·) := by
  induction n generalizing l with
  | zero =>
    refine ⟨List.Perm.refl _, Nat.zero_le _, ?_⟩
    match l, hl with
    | [], _ => exact List.Pairwise.nil
    | [a], _ => exact List.pairwise_singleton _ _
    | _ :: _ :: _, h => simp at h
  | succ n ih =>
    rw [sort]
    split_ifs with h
    · refine ⟨List.Perm.refl _, Nat.zero_le _, ?_⟩
      match l, h with
      | [], _ => exact List.Pairwise.nil
      | [a], _ => exact List.pairwise_singleton _ _
    · have h1 : (l.take (l.length / 2)).length = l.length / 2 := by rw [List.length_take]; omega
      have h2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := List.length_drop
      rw [pow_succ] at hl
      obtain ⟨p1, c1, s1⟩ := ih (l.take (l.length / 2)) (by omega)
      obtain ⟨p2, c2, s2⟩ := ih (l.drop (l.length / 2)) (by omega)
      obtain ⟨p3, c3, s3⟩ := merge_spec ((sort n (l.take (l.length / 2))).run byOrder)
        ((sort n (l.drop (l.length / 2))).run byOrder)
      simp only [run_bind, count_bind]
      refine ⟨p3.trans ((p1.append p2).trans (by rw [List.take_append_drop])), ?_, s3 s1 s2⟩
      rw [p1.length_eq, p2.length_eq] at c3
      rw [h1, h2] at c3
      rw [h2] at c2
      have h3 : n * (l.length / 2) + n * (l.length - l.length / 2) = n * l.length := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [h1] at c1
      rw [Nat.succ_mul]; omega

/-- **Looking up by halving finds what a sorted list has, with at most `2 n` questions for fewer than `2 ^ n`
items.** -/
theorem look_spec (x : O) (n : ℕ) (l : List O) (hl : l.length < 2 ^ n) (hs : l.Pairwise (· ≤ ·)) :
    ((look x n l).run byOrder = true ↔ x ∈ l) ∧ (look x n l).count byOrder ≤ 2 * n := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; simp [look, Ask.run, Ask.count]
  | succ n ih =>
    have h0 : l = l.take (l.length / 2) ++ l.drop (l.length / 2) := (List.take_append_drop _ _).symm
    have h2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := List.length_drop
    have h1 : (l.take (l.length / 2)).length = l.length / 2 := by rw [List.length_take]; omega
    rw [pow_succ] at hl
    rw [look]
    cases hd : l.drop (l.length / 2) with
    | nil =>
      rw [hd, List.length_nil] at h2
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [Ask.run, Ask.count]
    | cons m r =>
      rw [hd] at h0 h2
      rw [List.length_cons] at h2
      have hs' := hs
      rw [h0, List.pairwise_append, List.pairwise_cons] at hs'
      obtain ⟨sa, ⟨hm, sr⟩, hab⟩ := hs'
      obtain ⟨i1, c1⟩ := ih r (by omega) sr
      obtain ⟨i2, c2⟩ := ih (l.take (l.length / 2)) (by omega) sa
      have hmem : x ∈ l ↔ x ∈ l.take (l.length / 2) ∨ x = m ∨ x ∈ r := by
        conv_lhs => rw [h0]
        simp
      by_cases h3 : m ≤ x
      · by_cases h4 : x ≤ m
        · have : x = m := le_antisymm h4 h3
          simp only [Ask.run, Ask.count, byOrder, h3, h4, decide_true, ite_true]
          exact ⟨by rw [hmem]; exact iff_of_true trivial (Or.inr (Or.inl this)), by omega⟩
        · simp only [Ask.run, Ask.count, byOrder, h3, h4, decide_true, decide_false, ite_true, Bool.false_eq_true,
            ite_false]
          refine ⟨i1.trans ?_, by omega⟩
          rw [hmem]
          refine ⟨fun h => Or.inr (Or.inr h), ?_⟩
          rintro (h | rfl | h)
          · exact absurd (hab x h m List.mem_cons_self) h4
          · exact absurd le_rfl h4
          · exact h
      · simp only [Ask.run, Ask.count, byOrder, h3, decide_false, Bool.false_eq_true, ite_false]
        refine ⟨i2.trans ?_, by omega⟩
        rw [hmem]
        refine ⟨Or.inl, ?_⟩
        rintro (h | rfl | h)
        · exact h
        · exact absurd le_rfl h3
        · exact absurd (hm x h) h3

/-- (helper) -/
theorem misses_spec (n : ℕ) (s : List O) (hl : s.length < 2 ^ n) (hs : s.Pairwise (· ≤ ·)) (l : List O) :
    ((misses n s l).run byOrder = true ↔ ∃ x ∈ l, x ∉ s) ∧ (misses n s l).count byOrder ≤ 2 * n * l.length := by
  induction l with
  | nil => simp [misses, Ask.run, Ask.count]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := look_spec x n s hl hs
    simp only [misses, run_bind, count_bind, Ask.run, Ask.count, Bool.or_eq_true, Bool.not_eq_true', ih.1,
      List.length_cons]
    refine ⟨?_, by rw [Nat.mul_succ]; have := ih.2; omega⟩
    rw [← Bool.not_eq_true, h1]; simp

/-- (helper) -/
theorem allMiss_spec (n : ℕ) (s : List O) (hl : s.length < 2 ^ n) (hs : s.Pairwise (· ≤ ·))
    (bad : List (List (Visit O))) :
    ((allMiss n s bad).run byOrder = true ↔ ∀ P ∈ bad, ∃ x ∈ veto P, x ∉ s) ∧
      (allMiss n s bad).count byOrder ≤ 2 * n * (bad.map List.length).sum := by
  induction bad with
  | nil => simp [allMiss, Ask.run, Ask.count]
  | cons P bad ih =>
    obtain ⟨h1, h2⟩ := misses_spec n s hl hs (veto P)
    have h3 : (veto P).length ≤ P.length := by rw [veto, List.length_map]; exact List.length_filter_le _ _
    simp only [allMiss, run_bind, count_bind, Ask.run, Ask.count, Bool.and_eq_true, h1, ih.1, List.map_cons,
      List.sum_cons]
    refine ⟨by simp, ?_⟩
    have := ih.2
    have h4 := Nat.mul_le_mul_left (2 * n) h3
    rw [Nat.mul_add]; omega

omit [LinearOrder O] in
/-- (helper) -/
theorem shown_length (good : List (List (Visit O))) : (good.flatMap veto).length ≤ (good.map List.length).sum := by
  induction good with
  | nil => simp
  | cons r good ih =>
    have h3 : (veto r).length ≤ r.length := by rw [veto, List.length_map]; exact List.length_filter_le _ _
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

/-- **Proposition 4.4(3), the test is right.** With every required route kept, the program answers whether some public
gate passes every required route and stops every prohibited one. -/
theorem sepTest_right (good bad : List (List (Visit O))) : (sepTest good bad).run byOrder = true ↔
    ∃ g : O → Bool, (∀ r ∈ good, passes g r = true) ∧ ∀ P ∈ bad, passes g P = false := by
  have hl : (good.flatMap veto).length < 2 ^ (Nat.log 2 (total good bad) + 1) :=
    ((shown_length good).trans (Nat.le_add_right _ _)).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨h1, -, h3⟩ := sort_spec _ _ hl.le
  rw [sepTest, run_bind, (allMiss_spec _ _ (by rw [h1.length_eq]; exact hl) h3 bad).1]
  have h4 := gate_iff good.toFinset bad.toFinset
  simp only [List.mem_toFinset] at h4
  rw [h4]
  refine forall₂_congr fun P _ => ?_
  simp only [veto, List.mem_map, List.mem_filter, h1.mem_iff, List.mem_flatMap]
  constructor
  · rintro ⟨x, ⟨v, ⟨hv, h5⟩, rfl⟩, h6⟩
    exact ⟨v, hv, h5, fun ⟨r, hr, v', hv', h7, h8⟩ => h6 ⟨r, hr, v', ⟨hv', h7⟩, h8⟩⟩
  · rintro ⟨v, hv, h5, h6⟩
    exact ⟨_, ⟨v, ⟨hv, h5⟩, rfl⟩, fun ⟨r, hr, v', ⟨hv', h7⟩, h8⟩ => h6 ⟨r, hr, v', hv', h7, h8⟩⟩

/-- **Proposition 4.4(3), the number of comparisons.** On routes of total length `ℓ` the test puts at most
`2 ℓ (log₂ ℓ + 1)` questions, so `O(ℓ log ℓ)`. -/
theorem sepTest_count (good bad : List (List (Visit O))) :
    (sepTest good bad).count byOrder ≤ 2 * total good bad * (Nat.log 2 (total good bad) + 1) := by
  have hl : (good.flatMap veto).length < 2 ^ (Nat.log 2 (total good bad) + 1) :=
    ((shown_length good).trans (Nat.le_add_right _ _)).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨h1, h2, h3⟩ := sort_spec _ _ hl.le
  have h4 := (allMiss_spec _ _ (by rw [h1.length_eq]; exact hl) h3 bad).2
  rw [sepTest, count_bind]
  generalize hn : Nat.log 2 (total good bad) + 1 = n at *
  have h5 := Nat.mul_le_mul_left n (shown_length good)
  have h6 : 2 * total good bad * n = 2 * (n * (good.map List.length).sum) + 2 * n * (bad.map List.length).sum := by
    unfold total; ring
  omega

end Order

end Veil.GateSort
