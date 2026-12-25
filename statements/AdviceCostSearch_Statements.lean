/-
veil: what the hardness of the advice costs, part 5: the search over one level or none for each term, in polynomial time
for a fixed number of terms (Proposition 10.33(d)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostSearch.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- (definition) The written value of a bound, part by part. -/
def Form.written (C : Circ) (R : ℕ) (l : Config) : Form → Val
  | .term i => (lvl C i (choice l i)).2
  | .node o S T => opQ R o.code (S.written C R l) (T.written C R l)
  | .seats S i => opQ R 6 (S.written C R l) (lvl C i (choice l i)).2

/-- (helper) -/
theorem Form.written_right {C : Circ} (hC : Proper C) {R : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) (T : Form)
    (hT : T.Chances C) (hR : T.need C ≤ R) :
    rat (T.written C R l) = T.eval C (choice l) ∧ Fits (T.need C) (T.written C R l) := by
  sorry

/-- (helper) A pass along a part of the written bound puts its value on the stack. -/
theorem valueOf_run {C : Circ} (hC : Proper C) {R N : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) (T : Form)
    (hT : T.Chances C) (hR : T.need C ≤ R) (st : List Val) (hst : ∀ v ∈ st, esize v ≤ 8 * R + 3)
    (hlen : st.length + T.post.length ≤ N) (rest : List (ℕ × Datum)) :
    foldG [] (N * (8 * R + 4) + 1) (turnV C R l) st (T.post ++ rest) =
      foldG [] (N * (8 * R + 4) + 1) (turnV C R l) (T.written C R l :: st) rest := by
  sorry

/-- **The program returns the bound of the configuration**, whatever the terms that the bound repeats. -/
theorem valueOf_right {C : Circ} (hC : Proper C) {R : ℕ} {l : Config} (hl : ∀ i, choice l i ≤ top C i) {T : Form}
    (hT : T.Chances C) (hR : T.need C ≤ R) :
    rat (valueOf C T.post R l) = T.eval C (choice l) ∧ 0 < (valueOf C T.post R l).2.n := by
  sorry

/-- (definition) The cost of a configuration, the levels that it names. -/
def priceOf (C : Circ) (l : Config) : Big :=
  foldG ⟨0⟩ (4 * (l.length + esize C) + 1) (fun s p => bigAdd s (lvl C p.1 p.2).1) ⟨0⟩ l

/-- (helper) -/
@[fun_prop] theorem pt_priceOf {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {l : γ → Config} (hC : PT C) (hl : PT l) :
    PT fun x => priceOf (C x) (l x) := by
  sorry

/-- (helper) -/
theorem cost_lt (C : Circ) (i : Datum) (j : ℕ) : cost C i j < 2 ^ esize C := by
  sorry

/-- (helper) -/
theorem priceOf_n (C : Circ) (l : Config) : (priceOf C l).n = (l.map fun p => cost C p.1 p.2).sum := by
  sorry

/-! ## 2. Every choice of a level for each term -/

/-- (definition) Every choice of a level for each of the first `m` terms. -/
def choices : ℕ → List (Datum × List Level) → List Config
  | 0, _ => [[]]
  | m + 1, M => if M.isEmpty = true then [[]] else
      (choices m M.tail).flatMap fun l => (List.range (M.headD (Datum.leaf, [])).2.length).map fun j =>
        ((M.headD (Datum.leaf, [])).1, j) :: l

/-- **For a fixed number of terms, every choice is listed in polynomial time.** -/
theorem pt_choices (m : ℕ) : PT (choices m) := by
  sorry

/-- **How many choices**: at most `L ^ m`, for `m` terms with at most `L ≥ 1` levels each, off included. -/
theorem choices_length (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (M : List (Datum × List Level)) (h : ∀ s ∈ M, s.2.length ≤ L) :
    (choices m M).length ≤ L ^ m := by
  sorry

/-- (helper) A choice names each term once, at one of its levels. -/
theorem mem_choices {m : ℕ} {M : List (Datum × List Level)} (hm : M.length ≤ m) {l : Config} :
    l ∈ choices m M ↔ List.Forall₂ (fun p s => p.1 = s.1 ∧ p.2 < s.2.length) l M := by
  sorry

/-- (helper) What a configuration costs, over the terms of the circumstance. -/
def menuPrice (C : Circ) (σ : Datum → ℕ) : ℕ := (C.1.map fun s => cost C s.1 (σ s.1)).sum

/-- (definition) A circumstance whose terms are each listed once, with levels. -/
def Listed (C : Circ) : Prop := (C.1.map Prod.fst).Nodup ∧ ∀ s ∈ C.1, s.2 ≠ []

/-- (helper) -/
theorem Listed.lvls {C : Circ} (h : Listed C) {s : Datum × List Level} (hs : s ∈ C.1) : lvls C s.1 = s.2 := by
  sorry

/-- (helper) A configuration written out. -/
def writeOut (C : Circ) (σ : Datum → ℕ) : Config := C.1.map fun s => (s.1, σ s.1)

/-- (helper) -/
theorem choice_writeOut (C : Circ) (σ : Datum → ℕ) {i : Datum} (hi : i ∈ C.1.map Prod.fst) :
    choice (writeOut C σ) i = σ i := by
  sorry

/-- (helper) The choices, as configurations. -/
theorem choices_spec {C : Circ} (hL : Listed C) {m : ℕ} (hm : C.1.length ≤ m) :
    (∀ l ∈ choices m C.1, (∀ i, choice l i ≤ top C i) ∧ (l.map fun p => cost C p.1 p.2).sum = menuPrice C (choice l)) ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → writeOut C σ ∈ choices m C.1 := by
  sorry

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
  sorry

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
  sorry

/-- (helper) -/
theorem within_iff {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {l : Config}
    (hl : ∀ i, choice l i ≤ top x.1.1 i) (hp : (l.map fun p => cost x.1.1 p.1 p.2).sum = menuPrice x.1.1 (choice l)) :
    within x l = true ↔ Feasible x Us (choice l) := by
  sorry

/-- **What the search returns**: with at most `m` terms, nothing exactly when no configuration is feasible, and otherwise a
feasible one whose bound is at most that of every other. -/
theorem search_right {m : ℕ} {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) (hm : x.1.1.1.length ≤ m) :
    (search m x = [] ↔ ¬ ∃ σ, Feasible x Us σ) ∧ ∀ l ∈ search m x, Feasible x Us (choice l) ∧ l ∈ choices m x.1.1.1 ∧
      ∀ σ, Feasible x Us σ → T.eval x.1.1 (choice l) ≤ T.eval x.1.1 σ := by
  sorry

/-- **Proposition 10.33(d), the search for a fixed number of terms.** For each `m` there is a map in polynomial time that
returns, on every circumstance of at most `m` terms, a configuration of least bound among those within the budget and
the thresholds, or none when there is none. -/
theorem search_polynomial (m : ℕ) : ∃ A : Quest → List Config, PT A ∧ ∀ x T Us, Asks x T Us → x.1.1.1.length ≤ m →
    (A x = [] ↔ ¬ ∃ σ, Feasible x Us σ) ∧ ∀ l ∈ A x, Feasible x Us (choice l) ∧
      ∀ σ, Feasible x Us σ → T.eval x.1.1 (choice l) ≤ T.eval x.1.1 σ := by
  sorry

end Veil.AdviceCost
