/-
veil: what the hardness of the advice costs, part 5: the search over one level or none for each term, in polynomial time
for a fixed number of terms (Proposition 10.33(d)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostSearch_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables

/-!
# Veil.AdviceCostSearch: the search of Proposition 10.33(d) in polynomial time

* `valueOf`: the bound of a written configuration, computed in polynomial time (`pt_valueOf`) with no premise on how often
  a term appears (`valueOf_right`); `priceOf`: its cost.
* `search_polynomial`: **for each whole number `m` there is a map in polynomial time that returns, on every circumstance of
  at most `m` terms, a configuration of least bound among those within the budget and the thresholds, or that there is
  none.** A threshold is a bound of its own with a limit. `choices_length`: it tries at most `L ^ m` choices, for at
  most `L` levels to a term, off included.

The case of the text, in which a configuration is any set of levels and the certificates on a term combine by the best of
them, is in `Veil.AdviceCostTerms`.

The polynomial depends on `m`, as the text says: it is polynomial in the number of levels for a fixed number of terms.
Without that premise see `Veil.AdviceCost.no_scheme`: the circumstances of graphs have one level to a term.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. The bound and the cost of a written configuration -/

/-- (definition) One item of a written bound, on a stack of values. -/
def turnV (C : Circ) (R : ℕ) (l : Config) (st : List Val) (t : ℕ × Datum) : List Val :=
  if decide (t.1 = 0) = true then (lvl C t.2 (choice l t.2)).2 :: st
  else opQ R t.1 (st.tail.headD (⟨0⟩, ⟨1⟩)) (st.headD (⟨0⟩, ⟨1⟩)) :: st.tail.tail

/-- (definition) **The bound of a written configuration**: one pass along the written bound `U`. -/
def valueOf (C : Circ) (U : List (ℕ × Datum)) (R : ℕ) (l : Config) : Val :=
  (foldG [] (U.length * (8 * R + 4) + 1) (turnV C R l) [] U).headD (⟨0⟩, ⟨1⟩)

/-- **The bound of a configuration is computed in polynomial time.** -/
@[fun_prop] theorem pt_valueOf {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {U : γ → List (ℕ × Datum)} {R : γ → ℕ}
    {l : γ → Config} (hC : PT C) (hU : PT U) (hR : PT R) (hl : PT l) : PT fun x => valueOf (C x) (U x) (R x) (l x) := by
  have h1 : PT fun x => foldG [] ((U x).length * (8 * R x + 4) + 1) (turnV (C x) (R x) (l x)) [] (U x) :=
    pt_foldG (g := fun x => turnV (C x) (R x) (l x)) [] (by fun_prop) (by unfold turnV; fun_prop) (by fun_prop) hU
  unfold valueOf
  fun_prop

/-- (definition) The written value of a bound, part by part. -/
def Form.written (C : Circ) (R : ℕ) (l : Config) : Form → Val
  | .term i => (lvl C i (choice l i)).2
  | .node o S T => opQ R o.code (S.written C R l) (T.written C R l)
  | .seats S i => opQ R 6 (S.written C R l) (lvl C i (choice l i)).2

/-- (helper) -/
theorem Form.written_right {C : Circ} (hC : Proper C) {R : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) (T : Form)
    (hT : T.Chances C) (hR : T.need C ≤ R) :
    rat (T.written C R l) = T.eval C (choice l) ∧ Fits (T.need C) (T.written C R l) := by
  induction T with
  | term i => exact ⟨rfl, lvl_fits hC i _⟩
  | node o S T hS hT' =>
    have h1 : S.need C + T.need C + 1 ≤ R := hR
    obtain ⟨h2, h3⟩ := hS hT.1 (by omega)
    obtain ⟨h4, h5⟩ := hT' hT.2.1 (by omega)
    obtain ⟨h6, h7⟩ := opQ_spec R o h3 h5 fun h => by rw [h2]; exact (hT.2.2 h _ hl).1
    exact ⟨by rw [Form.written, h6, h2, h4]; rfl, h7⟩
  | seats S i hS =>
    have h1 := Form.count_le_need C S i
    obtain ⟨h2, h3⟩ := hS hT.1 (h1.1.trans hR)
    obtain ⟨h4, h5⟩ := lvl_count i _ (hT.2.2 _ (hl i))
    obtain ⟨h6, h7⟩ := opQ_pow h3 h4 h5 (h1.2.1.trans hR) (h1.2.2.1.trans hR)
    exact ⟨by rw [Form.written, h6, h2]; rfl, h7.mono h1.2.2.2⟩

/-- (helper) A pass along a part of the written bound puts its value on the stack. -/
theorem valueOf_run {C : Circ} (hC : Proper C) {R N : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) (T : Form)
    (hT : T.Chances C) (hR : T.need C ≤ R) (st : List Val) (hst : ∀ v ∈ st, esize v ≤ 8 * R + 3)
    (hlen : st.length + T.post.length ≤ N) (rest : List (ℕ × Datum)) :
    foldG [] (N * (8 * R + 4) + 1) (turnV C R l) st (T.post ++ rest) =
      foldG [] (N * (8 * R + 4) + 1) (turnV C R l) (T.written C R l :: st) rest := by
  have hsmall : ∀ st : List Val, (∀ v ∈ st, esize v ≤ 8 * R + 3) → st.length ≤ N → esize st ≤ N * (8 * R + 4) + 1 :=
    fun st h1 h2 => (esize_list_le h1).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1)
  have hfit : ∀ v : Val, Fits R v → esize v ≤ 8 * R + 3 := fun v h => by
    have h1 := esize_big_le h.1
    have h2 := esize_big_le h.2.1
    have h3 : esize v = esize v.1 + esize v.2 + 1 := rfl
    omega
  have hcode : ∀ o : Op, o.code ≠ 0 := fun o => by cases o <;> simp [Op.code]
  have hcons : ∀ {st : List Val} {v : Val}, (∀ v ∈ st, esize v ≤ 8 * R + 3) → Fits R v →
      ∀ w ∈ v :: st, esize w ≤ 8 * R + 3 := fun h1 h2 w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ hfit _ h2) (h1 w)
  induction T generalizing st rest with
  | term i => rw [Form.post, List.singleton_append, foldG_cons (hsmall st hst (by omega))]; rfl
  | node o S T hS hT' =>
    have hp : (Form.node o S T).post.length = S.post.length + T.post.length + 1 := by simp [Form.post]; omega
    have hneed : S.need C + T.need C + 1 ≤ R := hR
    have h1 := S.names_length.2
    have h2 := T.names_length.2
    have hs1 := hcons hst ((S.written_right (R := R) hC hl hT.1 (by omega)).2.mono (by omega : S.need C ≤ R))
    have hs2 := hcons hs1 ((T.written_right (R := R) hC hl hT.2.1 (by omega)).2.mono (by omega : T.need C ≤ R))
    rw [Form.post, List.append_assoc, hS hT.1 (by omega) st hst (by omega), List.append_assoc,
      hT' hT.2.1 (by omega) _ hs1 (by rw [List.length_cons]; omega), List.singleton_append,
      foldG_cons (hsmall _ hs2 (by simp only [List.length_cons]; omega))]
    congr 1
    simp only [turnV, hcode o, decide_false, Bool.false_eq_true, ite_false, List.tail_cons, List.headD_cons]
    rfl
  | seats S i hS =>
    have hp : (Form.seats S i).post.length = S.post.length + 2 := by simp [Form.post]
    have hneed := Form.count_le_need C S i
    have h1 := S.names_length.2
    have hdig : dig C i ≤ R := by
      have : (Form.seats S i).need C = (S.need C + 1) * (count C i + 1) + dig C i := rfl
      omega
    have hs1 := hcons hst ((S.written_right hC hl hT.1 (hneed.1.trans hR)).2.mono (hneed.1.trans hR))
    have hs2 := hcons hs1 ((lvl_fits hC i (choice l i)).mono hdig)
    rw [Form.post, List.append_assoc, hS hT.1 (hneed.1.trans hR) st hst (by omega), List.append_assoc,
      List.singleton_append, foldG_cons (hsmall _ hs1 (by simp only [List.length_cons]; omega)), List.singleton_append]
    have h3 : turnV C R l (S.written C R l :: st) (0, i) = (lvl C i (choice l i)).2 :: S.written C R l :: st := rfl
    rw [h3, foldG_cons (hsmall _ hs2 (by simp only [List.length_cons]; omega))]
    rfl

/-- **The program returns the bound of the configuration**, whatever the terms that the bound repeats. -/
theorem valueOf_right {C : Circ} (hC : Proper C) {R : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) {T : Form}
    (hT : T.Chances C) (hR : T.need C ≤ R) :
    rat (valueOf C T.post R l) = T.eval C (choice l) ∧ 0 < (valueOf C T.post R l).2.n := by
  obtain ⟨h1, h2⟩ := T.written_right hC hl hT hR
  have h3 := valueOf_run hC hl (N := T.post.length) T hT hR [] (by simp) (by simp) []
  have h4 : esize [T.written C R l] ≤ T.post.length * (8 * R + 4) + 1 := by
    have h5 := h2.mono hR
    have h6 := esize_big_le h5.1
    have h7 := esize_big_le h5.2.1
    have h8 : esize [T.written C R l] = esize (T.written C R l).1 + esize (T.written C R l).2 + 1 + 1 + 1 := rfl
    have h9 := Nat.mul_le_mul_right (8 * R + 4) T.names_length.2
    omega
  rw [List.append_nil, foldG_nil h4] at h3
  have h5 : valueOf C T.post R l = T.written C R l := by rw [valueOf, h3]; rfl
  rw [h5]; exact ⟨h1, h2.2.2⟩

/-- (definition) The cost of a configuration, the levels that it names. -/
def priceOf (C : Circ) (l : Config) : Big :=
  foldG ⟨0⟩ (4 * (l.length + esize C) + 1) (fun s p => bigAdd s (lvl C p.1 p.2).1) ⟨0⟩ l

/-- (helper) -/
@[fun_prop] theorem pt_priceOf {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {l : γ → Config} (hC : PT C) (hl : PT l) :
    PT fun x => priceOf (C x) (l x) := by
  exact pt_foldG (g := fun x s (p : Datum × ℕ) => bigAdd s (lvl (C x) p.1 p.2).1) ⟨0⟩ (by fun_prop) (by fun_prop) (by fun_prop) hl

/-- (helper) -/
theorem cost_lt (C : Circ) (i : Datum) (j : ℕ) : cost C i j < 2 ^ esize C := by
  unfold cost
  rcases lvl_mem C i j with h | h
  · rw [h]; positivity
  · rcases lvls_mem C i with h2 | ⟨s, hs, -, h2⟩
    · rw [h2] at h; simp at h
    · rw [h2] at h
      have h3 := esize_mem h
      have h4 := esize_mem hs
      have h5 : esize s = esize s.1 + esize s.2 + 1 := rfl
      have h6 : esize C = esize C.1 + esize C.2 + 1 := rfl
      have h7 : esize (lvl C i j) = esize (lvl C i j).1 + esize (lvl C i j).2 + 1 := rfl
      have h8 := size_lt_esize (lvl C i j).1
      exact Nat.size_le.1 (by omega)

/-- (helper) -/
theorem priceOf_n (C : Circ) (l : Config) : (priceOf C l).n = (l.map fun p => cost C p.1 p.2).sum := by
  have ext : ∀ x y : Big, x.n = y.n → x = y := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h
  have key : ∀ (m k : Config) (a : ℕ), k ++ m = l → a = (k.map fun p => cost C p.1 p.2).sum →
      (foldG ⟨0⟩ (4 * (l.length + esize C) + 1) (fun s p => bigAdd s (lvl C p.1 p.2).1) (⟨a⟩ : Big) m).n =
        (l.map fun p => cost C p.1 p.2).sum := by
    intro m
    induction m with
    | nil =>
      intro k a h1 h2
      rw [foldG_nil (esize_big_le ?_), h2, ← h1, List.append_nil]
      rw [h2]
      have h3 := List.sum_le_length_nsmul (k.map fun p => cost C p.1 p.2) (2 ^ esize C) fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact (cost_lt C _ _).le
      rw [List.length_map, smul_eq_mul] at h3
      have h4 : k.length = l.length := by rw [← h1]; simp
      rw [h4] at h3
      refine h3.trans_lt ?_
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    | cons p m ih =>
      intro k a h1 h2
      have h3 := List.sum_le_length_nsmul (k.map fun p => cost C p.1 p.2) (2 ^ esize C) fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact (cost_lt C _ _).le
      rw [List.length_map, smul_eq_mul, ← h2] at h3
      have h4 : k.length ≤ l.length := by rw [← h1]; simp
      have h5 : a < 2 ^ (l.length + esize C) := by
        refine (h3.trans (Nat.mul_le_mul_right _ h4)).trans_lt ?_
        rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      rw [foldG_cons (esize_big_le h5), ext (bigAdd ⟨a⟩ (lvl C p.1 p.2).1) ⟨a + cost C p.1 p.2⟩ (bigAdd_n _ _)]
      exact ih (k ++ [p]) _ (by rw [← h1]; simp) (by rw [h2]; simp)
  exact key l [] 0 rfl rfl

/-! ## 2. Every choice of a level for each term -/

/-- (definition) Every choice of a level for each of the first `m` terms. -/
def choices : ℕ → List (Datum × List Level) → List Config
  | 0, _ => [[]]
  | m + 1, M => if M.isEmpty = true then [[]] else
      (choices m M.tail).flatMap fun l => (List.range (M.headD (Datum.leaf, [])).2.length).map fun j =>
        ((M.headD (Datum.leaf, [])).1, j) :: l

/-- **For a fixed number of terms, every choice is listed in polynomial time.** -/
theorem pt_choices (m : ℕ) : PT (choices m) := by
  induction m with
  | zero => exact PT.const _
  | succ m ih =>
    have h1 : PT fun M : List (Datum × List Level) => choices m M.tail := ih.comp (g := List.tail) (by fun_prop)
    refine PT.congr (f := fun M : List (Datum × List Level) => if M.isEmpty = true then [[]] else
      (choices m M.tail).flatMap fun l => (List.range (M.headD (Datum.leaf, [])).2.length).map fun j =>
        ((M.headD (Datum.leaf, [])).1, j) :: l) (by fun_prop) fun M => rfl

/-- **How many choices**: at most `L ^ m`, for `m` terms with at most `L ≥ 1` levels each, off included. -/
theorem choices_length (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (M : List (Datum × List Level)) (h : ∀ s ∈ M, s.2.length ≤ L) :
    (choices m M).length ≤ L ^ m := by
  induction m generalizing M with
  | zero => simp [choices]
  | succ m ih =>
    cases M with
    | nil => simpa [choices] using Nat.one_le_pow _ _ hL
    | cons s M =>
      have h1 := ih M fun t ht => h t (List.mem_cons_of_mem _ ht)
      have h2 := h s List.mem_cons_self
      simp only [choices, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, List.headD_cons,
        List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      rw [pow_succ]; exact Nat.mul_le_mul h1 h2

/-- (helper) A choice names each term once, at one of its levels. -/
theorem mem_choices {m : ℕ} {M : List (Datum × List Level)} (hm : M.length ≤ m) {l : Config} :
    l ∈ choices m M ↔ List.Forall₂ (fun p s => p.1 = s.1 ∧ p.2 < s.2.length) l M := by
  induction m generalizing M l with
  | zero =>
    have : M = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hm)
    subst this; simp [choices]
  | succ m ih =>
    cases M with
    | nil => simp [choices]
    | cons s M =>
      have h1 := @ih M
      simp only [choices, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, List.headD_cons,
        List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨l', hl', j, hj, rfl⟩
        exact List.Forall₂.cons ⟨rfl, hj⟩ ((h1 (by simpa using hm)).1 hl')
      · intro h
        cases h with
        | @cons p _ l' _ hp hl' =>
          obtain ⟨a, j⟩ := p
          obtain ⟨rfl, hj⟩ := hp
          exact ⟨l', (h1 (by simpa using hm)).2 hl', j, hj, rfl⟩

/-- (helper) What a configuration costs, over the terms of the circumstance. -/
def menuPrice (C : Circ) (σ : Datum → ℕ) : ℕ := (C.1.map fun s => cost C s.1 (σ s.1)).sum

/-- (definition) A circumstance whose terms are each listed once, with levels. -/
def Listed (C : Circ) : Prop := (C.1.map Prod.fst).Nodup ∧ ∀ s ∈ C.1, s.2 ≠ []

/-- (helper) -/
theorem Listed.lvls {C : Circ} (h : Listed C) {s : Datum × List Level} (hs : s ∈ C.1) : lvls C s.1 = s.2 := by
  have h1 : (C.1.filter fun t => decide (t.1 = s.1)) = [s] := by
    obtain ⟨h1, -⟩ := h
    generalize C.1 = M at h1 hs
    induction M with
    | nil => simp at hs
    | cons t M ih =>
      rw [List.map_cons, List.nodup_cons] at h1
      rcases List.mem_cons.1 hs with rfl | hs
      · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun t ht h2 =>
          h1.1 (List.mem_map.2 ⟨t, ht, by simpa using h2⟩)]
      · rw [List.filter_cons_of_neg fun h2 => h1.1 (List.mem_map.2 ⟨s, hs, (by simpa using h2 : t.1 = s.1).symm⟩)]
        exact ih h1.2 hs
  rw [AdviceCost.lvls, h1]; rfl

/-- (helper) A configuration written out. -/
def writeOut (C : Circ) (σ : Datum → ℕ) : Config := C.1.map fun s => (s.1, σ s.1)

/-- (helper) -/
theorem choice_writeOut (C : Circ) (σ : Datum → ℕ) {i : Datum} (hi : i ∈ C.1.map Prod.fst) :
    choice (writeOut C σ) i = σ i := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
  have h1 : ∀ p ∈ (writeOut C σ).filter (fun p => decide (p.1 = s.1)), p.2 = σ s.1 := by
    intro p hp
    rw [List.mem_filter, decide_eq_true_iff] at hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp.1
    have := hp.2; dsimp only at this ⊢; rw [this]
  have h2 : (s.1, σ s.1) ∈ (writeOut C σ).filter fun p => decide (p.1 = s.1) :=
    List.mem_filter.2 ⟨List.mem_map.2 ⟨s, hs, rfl⟩, by simp⟩
  unfold choice
  cases h : (writeOut C σ).filter fun p => decide (p.1 = s.1) with
  | nil => rw [h] at h2; simp at h2
  | cons p l => rw [h] at h1; exact h1 p List.mem_cons_self

/-- (helper) The choices, as configurations. -/
theorem choices_spec {C : Circ} (hL : Listed C) {m : ℕ} (hm : C.1.length ≤ m) :
    (∀ l ∈ choices m C.1, (∀ i, choice l i ≤ top C i) ∧ (l.map fun p => cost C p.1 p.2).sum = menuPrice C (choice l)) ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → writeOut C σ ∈ choices m C.1 := by
  constructor
  · intro l hl
    rw [mem_choices hm] at hl
    have h1 : l.map Prod.fst = C.1.map Prod.fst := by
      generalize C.1 = M at hl
      induction hl with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
    have hnd : (l.map Prod.fst).Nodup := h1 ▸ hL.1
    have h2 : ∀ p ∈ l, choice l p.1 = p.2 := by
      intro p hp
      have h3 : ∀ q ∈ l, q.1 = p.1 → q = p := fun q hq h => List.inj_on_of_nodup_map hnd hq hp h
      rcases choice_mem l p.1 with h4 | h4
      · unfold choice at h4 ⊢
        cases h5 : l.filter fun q => decide (q.1 = p.1) with
        | nil =>
          have h6 : p ∈ l.filter fun q => decide (q.1 = p.1) := List.mem_filter.2 ⟨hp, by simp⟩
          rw [h5] at h6; simp at h6
        | cons q m =>
          have h6 : q ∈ l.filter fun q => decide (q.1 = p.1) := by rw [h5]; exact List.mem_cons_self
          rw [List.mem_filter, decide_eq_true_iff] at h6
          rw [h3 q h6.1 h6.2]; rfl
      · exact congrArg Prod.snd (h3 _ h4 rfl)
    have h3 : ∀ p ∈ l, p.2 ≤ top C p.1 := by
      intro p hp
      have : ∃ s ∈ C.1, p.1 = s.1 ∧ p.2 < s.2.length := by
        clear h1 hnd h2
        generalize C.1 = M at hl
        induction hl with
        | nil => simp at hp
        | cons h _ ih =>
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨_, List.mem_cons_self, h⟩
          · obtain ⟨s, hs, h⟩ := ih hp
            exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
      obtain ⟨s, hs, h4, h5⟩ := this
      rw [top, h4, hL.lvls hs]; omega
    refine ⟨choice_le_top h3, ?_⟩
    have h4 : (l.map fun p => cost C p.1 p.2) = (l.map Prod.fst).map fun i => cost C i (choice l i) := by
      rw [List.map_map]; exact List.map_congr_left fun p hp => by simp only [Function.comp, h2 p hp]
    rw [h4, h1, List.map_map]; rfl
  · intro σ hσ
    rw [mem_choices hm, writeOut, List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun s hs => ⟨rfl, ?_⟩
    have h1 := hσ s.1
    rw [top, hL.lvls hs] at h1
    have := List.length_pos_iff.2 (hL.2 s hs)
    omega

/-! ## 3. The search -/

/-- (definition) What a search is given: the circumstance; the thresholds, each a bound written out and its limit; the
budget; and the room for digits in unary. -/
abbrev Quest : Type := (Circ × List (List (ℕ × Datum) × Val)) × (Val × ℕ)

/-- (definition) Whether a written configuration is within the budget and the thresholds. -/
def within (x : Quest) (l : Config) : Bool :=
  leV (priceOf x.1.1 l, ⟨1⟩) x.2.1 && x.1.2.all fun h => leV (valueOf x.1.1 h.1 x.2.2 l) h.2

/-- (definition) A choice with its bound. -/
def tried (x : Quest) (l : Config) : Entry := (valueOf x.1.1 x.1.1.2 x.2.2 l, l)

/-- (definition) **The search**: every choice of a level for each term, each checked against the budget and the
thresholds and evaluated; the least is kept. It returns a list of one configuration, or none. -/
def search (m : ℕ) (x : Quest) : List Config :=
  if ((choices m x.1.1.1).filter fun l => within x l).isEmpty = true then [] else
    [(best leE (tried x (((choices m x.1.1.1).filter fun l => within x l).headD []))
      (((choices m x.1.1.1).filter fun l => within x l).map fun l => tried x l)).2]

/-- **For a fixed number of terms the search runs in polynomial time.** -/
theorem pt_search (m : ℕ) : PT (search m) := by
  have h1 : PT fun x : Quest => choices m x.1.1.1 := (pt_choices m).comp (g := fun x : Quest => x.1.1.1) (by fun_prop)
  unfold search within tried
  fun_prop

/-- (definition) The premises on what a search is given: the bound is the tree `T`, and the thresholds are the trees `Us`,
written out, with chances where they need them and room for their digits; each term is listed once; ratios have
denominators. -/
structure Asks (x : Quest) (T : Form) (Us : List Form) : Prop where
  /-- the bound is written out -/
  post : x.1.1.2 = T.post
  /-- the thresholds are written out -/
  posts : x.1.2.map (fun h => h.1) = Us.map Form.post
  /-- off costs nothing, and no denominator is `0` -/
  proper : Proper x.1.1
  /-- each term is listed once, with levels -/
  listed : Listed x.1.1
  /-- the budget has a denominator -/
  budget : 0 < x.2.1.2.n
  /-- so has each limit -/
  limits : ∀ h ∈ x.1.2, 0 < h.2.2.n
  /-- chances where a `⊕` or a power needs them, and room for digits -/
  fine : ∀ U ∈ T :: Us, U.Chances x.1.1 ∧ U.need x.1.1 ≤ x.2.2

/-- (definition) **Feasible**: one of its levels for each term, within the budget, and within each threshold. -/
def Feasible (x : Quest) (Us : List Form) (σ : Datum → ℕ) : Prop :=
  (∀ i, σ i ≤ top x.1.1 i) ∧ (menuPrice x.1.1 σ : ℚ) ≤ rat x.2.1 ∧
    ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), p.1.eval x.1.1 σ ≤ rat p.2

/-- (helper) A bound reads the levels of listed terms, and of others at one value only. -/
theorem eval_writeOut (C : Circ) (T : Form) (σ : Datum → ℕ) :
    T.eval C (choice (writeOut C σ)) = T.eval C σ := by
  have h1 : ∀ i, value C i (choice (writeOut C σ) i) = value C i (σ i) := by
    intro i
    by_cases h : i ∈ C.1.map Prod.fst
    · rw [choice_writeOut C σ h]
    · have h2 : lvls C i = [] := by
        rcases lvls_mem C i with h2 | ⟨s, hs, h3, -⟩
        · exact h2
        · exact absurd (List.mem_map.2 ⟨s, hs, h3⟩) h
      simp [value, lvl, h2]
  have key : ∀ (S : Route Datum ℚ), S.eval (value C) (choice (writeOut C σ)) = S.eval (value C) σ := by
    intro S
    induction S with
    | leaf i => exact h1 i
    | node op l r hl hr => simp only [Route.eval, hl, hr]
  exact key _

/-- (helper) -/
theorem within_iff {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {l : Config}
    (hl : ∀ i, choice l i ≤ top x.1.1 i) (hp : (l.map fun p => cost x.1.1 p.1 p.2).sum = menuPrice x.1.1 (choice l)) :
    within x l = true ↔ Feasible x Us (choice l) := by
  have h1 : leV (priceOf x.1.1 l, ⟨1⟩) x.2.1 = true ↔ (menuPrice x.1.1 (choice l) : ℚ) ≤ rat x.2.1 := by
    rw [leV_iff one_pos h.budget, rat, priceOf_n, hp]; simp
  have h2 : (x.1.2.all fun h => leV (valueOf x.1.1 h.1 x.2.2 l) h.2) = true ↔
      ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), p.1.eval x.1.1 (choice l) ≤ rat p.2 := by
    have h3 := h.posts
    have h4 := h.limits
    have h5 : ∀ U ∈ Us, U.Chances x.1.1 ∧ U.need x.1.1 ≤ x.2.2 := fun U hU => h.fine U (List.mem_cons_of_mem _ hU)
    have h9 := h.proper
    clear h h1 hp
    generalize x.1.2 = H at h3 h4 ⊢
    induction H generalizing Us with
    | nil => simp
    | cons a H ih =>
      cases Us with
      | nil => simp at h3
      | cons U Us =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h3
        have h6 := h5 U List.mem_cons_self
        have h7 := valueOf_right h9 hl h6.1 h6.2
        have h8 := ih (Us := Us) (fun V hV => h5 V (List.mem_cons_of_mem _ hV)) h3.2
          (fun b hb => h4 b (List.mem_cons_of_mem _ hb))
        rw [List.all_cons, Bool.and_eq_true, h3.1, leV_iff h7.2 (h4 a List.mem_cons_self), h7.1]
        refine (and_congr_right fun _ => h8).trans ?_
        simp
  rw [within, Bool.and_eq_true, h1, h2]
  exact ⟨fun h => ⟨hl, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- **What the search returns**: with at most `m` terms, nothing exactly when no configuration is feasible, and otherwise a
feasible one whose bound is at most that of every other. -/
theorem search_right {m : ℕ} {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) (hm : x.1.1.1.length ≤ m) :
    (search m x = [] ↔ ¬ ∃ σ, Feasible x Us σ) ∧ ∀ l ∈ search m x, Feasible x Us (choice l) ∧ l ∈ choices m x.1.1.1 ∧
      ∀ σ, Feasible x Us σ → T.eval x.1.1 (choice l) ≤ T.eval x.1.1 σ := by
  obtain ⟨c1, c2⟩ := choices_spec h.listed hm
  set F := (choices m x.1.1.1).filter fun l => within x l with hF
  have hmem : ∀ l, l ∈ F ↔ l ∈ choices m x.1.1.1 ∧ Feasible x Us (choice l) := fun l => by
    rw [hF, List.mem_filter]
    exact and_congr_right fun hl => within_iff h (c1 l hl).1 (c1 l hl).2
  have hout : ∀ σ, Feasible x Us σ → writeOut x.1.1 σ ∈ F := by
    intro σ hσ
    refine (hmem _).2 ⟨c2 σ hσ.1, (c1 _ (c2 σ hσ.1)).1, ?_, fun p hp => ?_⟩
    · have : menuPrice x.1.1 (choice (writeOut x.1.1 σ)) = menuPrice x.1.1 σ := by
        unfold menuPrice
        congr 1
        exact List.map_congr_left fun s hs => by rw [choice_writeOut _ _ (List.mem_map.2 ⟨s, hs, rfl⟩)]
      rw [this]; exact hσ.2.1
    · rw [eval_writeOut]; exact hσ.2.2 p hp
  have hT := h.fine T List.mem_cons_self
  have hval : ∀ l ∈ F, rat (tried x l).1 = T.eval x.1.1 (choice l) ∧ 0 < (tried x l).1.2.n := fun l hl => by
    have := valueOf_right h.proper ((hmem l).1 hl).2.1 hT.1 hT.2
    rwa [← h.post] at this
  by_cases hE : F = []
  · have h1 : search m x = [] := by unfold search; rw [← hF, hE]; rfl
    refine ⟨⟨fun _ => ?_, fun _ => h1⟩, fun l hl => by rw [h1] at hl; simp at hl⟩
    rintro ⟨σ, hσ⟩
    have := hout σ hσ
    rw [hE] at this; simp at this
  · have h1 : search m x = [(best leE (tried x (F.headD [])) (F.map fun l => tried x l)).2] := by
      unfold search; rw [← hF]
      have : F.isEmpty = false := by simpa using hE
      simp [this]
    have hhead : F.headD [] ∈ F := by cases h2 : F with
      | nil => exact absurd h2 hE
      | cons a l => exact List.mem_cons_self
    have hin : ∀ e ∈ tried x (F.headD []) :: F.map (fun l => tried x l), ∃ l ∈ F, e = tried x l := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, hhead, rfl⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he; exact ⟨l, hl, rfl⟩
    have hle := best_le leE (fun e => rat e.1) (tried x (F.headD [])) (F.map fun l => tried x l) fun a ha b hb => by
      obtain ⟨l, hl, rfl⟩ := hin a ha
      obtain ⟨k, hk, rfl⟩ := hin b hb
      exact leV_iff (hval l hl).2 (hval k hk).2
    obtain ⟨l, hl, he⟩ := hin _ (best_mem leE (tried x (F.headD [])) (F.map fun l => tried x l))
    rw [he] at hle h1
    rw [h1]
    refine ⟨⟨fun h => by simp at h, fun h => absurd ⟨_, ((hmem l).1 hl).2⟩ h⟩, fun k hk => ?_⟩
    obtain rfl : k = l := List.mem_singleton.1 hk
    refine ⟨((hmem k).1 hl).2, ((hmem k).1 hl).1, fun σ hσ => ?_⟩
    have h2 := hle _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hout σ hσ, rfl⟩))
    rw [(hval k hl).1, (hval _ (hout σ hσ)).1, eval_writeOut] at h2
    exact h2

/-- **Proposition 10.33(d), the search for a fixed number of terms.** For each `m` there is a map in polynomial time that
returns, on every circumstance of at most `m` terms, a configuration of least bound among those within the budget and
the thresholds, or none when there is none. -/
theorem search_polynomial (m : ℕ) : ∃ A : Quest → List Config, PT A ∧ ∀ x T Us, Asks x T Us → x.1.1.1.length ≤ m →
    (A x = [] ↔ ¬ ∃ σ, Feasible x Us σ) ∧ ∀ l ∈ A x, Feasible x Us (choice l) ∧
      ∀ σ, Feasible x Us σ → T.eval x.1.1 (choice l) ≤ T.eval x.1.1 σ := by
  exact ⟨search m, pt_search m, fun _ _ _ h hm => ⟨(search_right h hm).1, fun l hl =>
      ⟨((search_right h hm).2 l hl).1, ((search_right h hm).2 l hl).2.2⟩⟩⟩

end Veil.AdviceCost
