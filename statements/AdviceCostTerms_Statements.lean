/-
veil: what the hardness of the advice costs, part 6: sets of levels, each moving one term, with the best certificate on
each term, searched in polynomial time for a fixed number of moved terms (Proposition 10.33(d)). STATEMENTS, 24 December
2026.
Every proof here is `sorry`; `Veil/AdviceCostTerms.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables
import Veil.AdviceCostSearch

/-!
# Veil.AdviceCostTerms: the search of Proposition 10.33(d), on sets of levels

The case of the text. Each level moves one term; a configuration is any set of the levels on offer, several on one term
if one likes; and a term takes the least of its value with none and of the values of the levels installed on it
(`moved`). `one_term_search`: for each `m` there is a map in polynomial time that returns, for at most `m` moved terms,
a set of least bound among all the sets within the budget and the thresholds, with at most one level on each term, or
that there is none. `one_term_choices`: with `𝓛` the levels, it tries at most `(|𝓛| + 1) ^ m` choices.

The step from sets to one level for each term is that of `Veil.AdviceRest.one_per_term`, proved again here for written
values: the best of the levels installed on a term gives the term the same value at no more cost.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. Levels on offer, and sets of them -/

/-- (definition) What is on offer: the terms, each with its value when nothing is installed on it; and the levels, each
with the term that it moves, its cost, and the certified value that it gives. -/
abbrev Offer : Type := List (Datum × Val) × List (Datum × Level)

/-- (definition) The level at a place on the list. -/
def level (S : Offer) (j : ℕ) : Datum × Level := S.2.getD j (Datum.leaf, (⟨0⟩, (⟨0⟩, ⟨1⟩)))

/-- (definition) The value of a term with nothing installed on it; `0` for a term not on the list. -/
def base (S : Offer) (i : Datum) : Val := ((S.1.filter fun t => decide (t.1 = i)).map fun t => t.2).headD (⟨0⟩, ⟨1⟩)

/-- (definition) **The value of a term when the set `σ` of levels is installed**: the best of the certificates on it, and
of its value with none. -/
def moved (S : Offer) (σ : Finset ℕ) (i : Datum) : ℚ :=
  (σ.filter fun j => (level S j).1 = i).fold min (rat (base S i)) fun j => rat (level S j).2.2

/-- (definition) What a set of levels costs. -/
def spent (S : Offer) (σ : Finset ℕ) : ℕ := ∑ j ∈ σ, (level S j).2.1.n

/-- (definition) The bound of a set of levels. -/
def setBound (S : Offer) (T : Form) (σ : Finset ℕ) : ℚ := T.route.eval (fun i _ => moved S σ i) fun _ => 0

/-- (definition) The places of the levels that move a term. -/
def places (S : Offer) (i : Datum) : List ℕ := (List.range S.2.length).filter fun j => decide ((level S j).1 = i)

/-- (definition) A level as it acts on a term whose value with nothing installed is `b`. -/
def effect (b : Val) (v : Level) : Level := (v.1, if leV v.2 b = true then v.2 else b)

/-- (definition) The circumstance in which each term has one safeguard of its own: off, or one of the levels that move
the term. -/
def asCirc (S : Offer) (U : List (ℕ × Datum)) : Circ :=
  (S.1.map fun t => (t.1, (⟨0⟩, t.2) :: (places S t.1).map fun j => effect t.2 (level S j).2), U)

/-- (definition) The set of levels that a choice for each term installs. -/
def installed (S : Offer) (l : Config) : List ℕ :=
  l.flatMap fun p => if decide (p.2 = 0) = true then [] else [(places S p.1).getD (p.2 - 1) 0]

section PTs
variable {γ : Type} [PolyTime.Rep γ] {S : γ → Offer} {i : γ → Datum} {j : γ → ℕ}

/-- (helper) -/
@[fun_prop] theorem pt_level (hS : PT S) (hj : PT j) : PT fun x => level (S x) (j x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_places (hS : PT S) (hi : PT i) : PT fun x => places (S x) (i x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_asCirc {U : γ → List (ℕ × Datum)} (hS : PT S) (hU : PT U) : PT fun x => asCirc (S x) (U x) := by
  sorry
/-- (helper) -/
@[fun_prop] theorem pt_installed {l : γ → Config} (hS : PT S) (hl : PT l) : PT fun x => installed (S x) (l x) := by
  sorry

end PTs

/-- (definition) The premises on what is on offer: each term listed once, and no denominator `0`. -/
def Sound (S : Offer) : Prop :=
  (S.1.map Prod.fst).Nodup ∧ (∀ t ∈ S.1, 0 < t.2.2.n) ∧ ∀ v ∈ S.2, 0 < v.2.2.2.n

/-- (helper) -/
theorem mem_places {S : Offer} {i : Datum} {j : ℕ} : j ∈ places S i ↔ j < S.2.length ∧ (level S j).1 = i := by
  sorry

/-- (helper) -/
theorem level_den {S : Offer} (h : Sound S) (j : ℕ) : 0 < (level S j).2.2.2.n := by
  sorry

/-- (helper) -/
theorem base_eq {S : Offer} (h : Sound S) {t : Datum × Val} (ht : t ∈ S.1) : base S t.1 = t.2 := by
  sorry

/-- (helper) -/
theorem base_none {S : Offer} {i : Datum} (h : i ∉ S.1.map Prod.fst) : base S i = (⟨0⟩, ⟨1⟩) := by
  sorry

/-- (helper) -/
theorem effect_val {b : Val} {v : Level} (hb : 0 < b.2.n) (hv : 0 < v.2.2.n) :
    rat (effect b v).2 = min (rat v.2) (rat b) ∧ 0 < (effect b v).2.2.n := by
  sorry

/-- (helper) -/
theorem asCirc_listed {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) : Listed (asCirc S U) := by
  sorry

/-- (helper) -/
theorem asCirc_proper {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) : Proper (asCirc S U) := by
  sorry

/-- (helper) -/
theorem asCirc_lvls {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {i : Datum} (hi : i ∈ S.1.map Prod.fst) :
    lvls (asCirc S U) i = (⟨0⟩, base S i) :: (places S i).map fun j => effect (base S i) (level S j).2 := by
  sorry

/-- (helper) -/
theorem asCirc_none {S : Offer} (U : List (ℕ × Datum)) {i : Datum} (hi : i ∉ S.1.map Prod.fst) :
    lvls (asCirc S U) i = [] := by
  sorry

/-! ## 2. A choice for each term is a set of levels -/

/-- (definition) The levels that the choice `k` for the term `i` installs: none, or one. -/
def place (S : Offer) (i : Datum) (k : ℕ) : Finset ℕ := if k = 0 then ∅ else {(places S i).getD (k - 1) 0}

/-- (helper) What a choice for one term does: its levels move that term, and have its cost and its value. -/
theorem place_spec {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {i : Datum} (hi : i ∈ S.1.map Prod.fst) {k : ℕ}
    (hk : k ≤ top (asCirc S U) i) : (∀ j ∈ place S i k, j < S.2.length ∧ (level S j).1 = i) ∧
      ∑ j ∈ place S i k, (level S j).2.1.n = cost (asCirc S U) i k ∧
      (place S i k).fold min (rat (base S i)) (fun j => rat (level S j).2.2) = value (asCirc S U) i k := by
  sorry

/-- (helper) A choice for each term, as a set of levels. -/
theorem set_of_choice {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {σ : Datum → ℕ}
    (hσ : ∀ i, σ i ≤ top (asCirc S U) i) :
    let P := (S.1.map Prod.fst).toFinset.biUnion fun i => place S i (σ i)
    (∀ j ∈ P, j < S.2.length) ∧ spent S P = menuPrice (asCirc S U) σ ∧
      (∀ i, moved S P i = value (asCirc S U) i (σ i)) ∧ ∀ j ∈ P, ∀ k ∈ P, (level S j).1 = (level S k).1 → j = k := by
  sorry

/-- (helper) **A set of levels is no better than one level or none for each term**: the best on each term gives the term
the same value, at no more cost. -/
theorem choice_of_set {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {P : Finset ℕ} (hP : ∀ j ∈ P, j < S.2.length) :
    ∃ σ : Datum → ℕ, (∀ i, σ i ≤ top (asCirc S U) i) ∧ menuPrice (asCirc S U) σ ≤ spent S P ∧
      ∀ i, value (asCirc S U) i (σ i) = moved S P i := by
  sorry

/-- (helper) A bound reads the values of terms only. -/
theorem eval_of_values {S : Offer} {U : List (ℕ × Datum)} {σ : Datum → ℕ} {P : Finset ℕ}
    (h : ∀ i, value (asCirc S U) i (σ i) = moved S P i) (T : Form) : T.eval (asCirc S U) σ = setBound S T P := by
  sorry

/-! ## 3. The search -/

/-- (definition) What the search is given: what is on offer, the bound written out, the thresholds, each a bound written
out and its limit, the budget, and the room for digits in unary. -/
abbrev OfferQuest : Type := ((Offer × List (ℕ × Datum)) × List (List (ℕ × Datum) × Val)) × (Val × ℕ)

/-- (definition) The same with one safeguard for each term. -/
def asQuest (x : OfferQuest) : Quest := ((asCirc x.1.1.1 x.1.1.2, x.1.2), x.2)

/-- (definition) **A set of levels on offer within the budget and within each threshold.** -/
def SetFeasible (x : OfferQuest) (Us : List Form) (P : Finset ℕ) : Prop :=
  (∀ j ∈ P, j < x.1.1.1.2.length) ∧ (spent x.1.1.1 P : ℚ) ≤ rat x.2.1 ∧
    ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), setBound x.1.1.1 p.1 P ≤ rat p.2

/-- (definition) The premises: the bound is the tree `T` and the thresholds are the trees `Us`, written out; each term is
listed once and no denominator is `0`; and, with one safeguard for each term, chances where a `⊕` or a power needs them
and room for digits. -/
structure OfferAsks (x : OfferQuest) (T : Form) (Us : List Form) : Prop where
  /-- the bound is written out -/
  post : x.1.1.2 = T.post
  /-- the thresholds are written out -/
  posts : x.1.2.map (fun h => h.1) = Us.map Form.post
  /-- each term is listed once, and no denominator is `0` -/
  sound : Sound x.1.1.1
  /-- the budget has a denominator -/
  budget : 0 < x.2.1.2.n
  /-- so has each limit -/
  limits : ∀ h ∈ x.1.2, 0 < h.2.2.n
  /-- chances where a `⊕` or a power needs them, and room for digits -/
  fine : ∀ U ∈ T :: Us, U.Chances (asCirc x.1.1.1 x.1.1.2) ∧ U.need (asCirc x.1.1.1 x.1.1.2) ≤ x.2.2

/-- (helper) The levels that a choice installs, as a list and as a set. -/
theorem installed_eq {S : Offer} (h : Sound S) (U : List (ℕ × Datum)) {m : ℕ} (hm : S.1.length ≤ m) {l : Config}
    (hl : l ∈ choices m (asCirc S U).1) :
    (installed S l).toFinset = (S.1.map Prod.fst).toFinset.biUnion fun i => place S i (choice l i) := by
  sorry

/-- **How many choices are tried**: at most `(|𝓛| + 1) ^ m`, for `𝓛` the levels on offer and `m` moved terms. -/
theorem one_term_choices (S : Offer) (U : List (ℕ × Datum)) (m : ℕ) :
    (choices m (asCirc S U).1).length ≤ (S.2.length + 1) ^ m := by
  sorry

/-- **Proposition 10.33(d), the search over one level or none for each moved term.** For each `m` there is a map in
polynomial time such that, for at most `m` moved terms, where each level moves one term and the certificates on a term
combine by the best of them: it returns nothing exactly when no set of levels is within the budget and the thresholds;
and otherwise such a set, with at most one level on each term, whose bound is at most that of every such set. -/
theorem one_term_search (m : ℕ) : ∃ A : OfferQuest → List (List ℕ), PT A ∧ ∀ x T Us, OfferAsks x T Us →
    x.1.1.1.1.length ≤ m → (A x = [] ↔ ¬ ∃ P, SetFeasible x Us P) ∧ ∀ l ∈ A x, SetFeasible x Us l.toFinset ∧
      (∀ j ∈ l, ∀ k ∈ l, (level x.1.1.1 j).1 = (level x.1.1.1 k).1 → j = k) ∧
        ∀ P, SetFeasible x Us P → setBound x.1.1.1 T l.toFinset ≤ setBound x.1.1.1 T P := by
  sorry

end Veil.AdviceCost
