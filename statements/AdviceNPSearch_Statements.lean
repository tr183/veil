/-
veil: how hard the advice is, part 3: numbers in binary, and finding a configuration rather than deciding whether one
exists (Proposition 10.32(a) to (d)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceNPSearch.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceNPTools
import Veil.AdviceNP

/-!
# Veil.AdviceNPSearch: the advice is strongly NP-hard, and so is coming within a factor of it

`Veil.AdviceNP` decides questions, on safeguards of cost `1` and budgets in unary. Here a circumstance (`WCirc`) gives each safeguard
a cost of its own; costs, the budget, and the two whole numbers of `ε = p / q` are written in binary; and the advice is to be
*found*.

**Hardness of finding** (`SearchHard`). Every problem in NP is answered by one polynomial-time map that writes a circumstance, one
configuration that is right for it, whichever it is and however it was found, and one polynomial-time check. The definition asks
too that a right answer exist, so it cannot hold for want of answers. `SearchHard.pEqNP`: a polynomial-time map that gives a right
answer on every circumstance then gives P = NP. The map may answer differently for two ways of writing one circumstance.

* **(a).** `wzero_npComplete`: deciding whether the least bound within the budget is `0` is NP-complete, at any costs in binary;
  `wzero_strong`: it stays so where every cost is `1`, the budget is at most the number of safeguards, each safeguard sets one
  term, its own, and each route has two (*strong* NP-completeness: no number is larger than the input is long).
  `advice_searchHard`: to find the advice is NP-hard on the same circumstances.
* **(b).** `ratio_searchHard`: to come within a factor `K ≥ 1` is NP-hard for every fixed `K`, on the same circumstances with
  `ε = 1 / q` for a whole `q` of at most `⌈K⌉` times the number of routes and one; `finite_searchHard`: at `ε = 0`, to come within any
  finite factor. `no_ratio_algorithm`: so unless P = NP no polynomial-time map does it.
* **(c).** `densest_searchHard`: to find the safeguards that remove the most is NP-hard.
* **(d).** `wleastCost_npComplete`, `wleastCost_strong`, `leastCost_searchHard`: the same for a least-cost configuration of least bound,
  also with one term to a route, each set by exactly two safeguards, at cost `1`.

The premises are `NPHard InPolyTime (lang HasCover)` (Karp 1972; Garey, Johnson, and Stockmeyer 1976) and, for (c),
`NPHard InPolyTime (lang HasClique)` (Karp 1972).
-/

open Veil.PolyTime Veil.HardProblems Veil.AdviceNPTools Veil.AdviceNP Finset

namespace Veil.AdviceNPSearch

/-! ## 1. Hardness of finding -/

/-- (definition) **To find an answer is NP-hard.** `D` holds the inputs on which an answer is asked for, and `R x y` says that `y`
is a right answer on `x`. For every problem in NP, some polynomial-time map `g` writes inputs of `D` that have a right answer, and
some polynomial-time map `h` tells, from the problem's input and *any* right answer, whether the problem's answer is yes. -/
def SearchHard (D : Set Datum) (R : Datum → Datum → Prop) : Prop :=
  ∀ L, InNP InPolyTime L → ∃ g h, InPolyTime g ∧ InPolyTime h ∧ ∀ x, g x ∈ D ∧ (∃ y, R (g x) y) ∧
    ∀ y, R (g x) y → (x ∈ L ↔ h (Datum.node x y) ≠ Datum.leaf)

/-- **A polynomial-time map that finds answers to an NP-hard search gives P = NP.** -/
theorem SearchHard.pEqNP {D : Set Datum} {R : Datum → Datum → Prop} (hard : SearchHard D R) {F : Datum → Datum} (hF : InPolyTime F)
    (hR : ∀ x ∈ D, R x (F x)) : PEqNP InPolyTime := by
  sorry

section Typed
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

/-- (helper) Hardness of finding, from an NP-hard property of values. -/
theorem searchHard_of {Q : α → Prop} (hard : NPHard InPolyTime (lang Q)) {D : β → Prop} {R : β → γ → Prop} {m : α → β} (hm : Fn m)
    {k : α × γ → Bool} (hk : Fn k) (h : ∀ a, D (m a) ∧ (∃ S, R (m a) S) ∧ ∀ S, R (m a) S → (Q a ↔ k (a, S) = true)) :
    SearchHard (lang D) fun x y => R (read x) (read y) := by
  sorry

end Typed

/-! ## 2. Circumstances with costs, in binary -/

/-- (definition) The safeguards, each a name, the terms it sets, and its cost; the routes, each the terms it multiplies; the
budget; and the two whole numbers of `ε = p / q`. Numbers are in binary. -/
abbrev WCirc : Type := (List (Datum × (List Datum × Bin)) × List (List Datum)) × (Bin × (Bin × Bin))

/-- (definition) The circumstance without its numbers. -/
def plain (c : WCirc) : Circ := ((c.1.1.map fun s => (s.1, s.2.1), c.1.2), 0)

/-- (definition) What a term is at when a safeguard sets it. -/
noncomputable def eps (c : WCirc) : ℝ := (c.2.2.1.val : ℝ) / c.2.2.2.val

/-- (definition) The cost of a configuration: the costs of its safeguards, added. -/
def cost (c : WCirc) (S : Finset Datum) : ℕ :=
  (((c.1.1.filter fun s => decide (s.1 ∈ S)).map fun s => s.2.2).map Bin.val).sum

/-- (definition) A configuration within the budget. -/
def Within (c : WCirc) (S : Finset Datum) : Prop := S ⊆ (names (plain c)).toFinset ∧ cost c S ≤ c.2.1.val

/-- (definition) **No number is larger than the input is long**: every cost is `1`, and the budget is at most the number of
safeguards. -/
def Small (c : WCirc) : Prop := (∀ s ∈ c.1.1, s.2.2.val = 1) ∧ c.2.1.val ≤ c.1.1.length

/-- (helper) -/
theorem bound_congr (ε : ℝ) {c c' : Circ} (h : c.1 = c'.1) (S : Finset Datum) : bound ε c S = bound ε c' S := by
  sorry

/-- (definition) A circumstance of `Veil.AdviceNP` with its costs of `1`, its budget cut to the number of safeguards, and `ε = p / q`. -/
def lift (c : Circ) (p q : ℕ) : WCirc :=
  ((c.1.1.map fun s => (s.1, (s.2, ⟨1⟩)), c.1.2), (⟨min c.2 c.1.1.length⟩, (⟨p⟩, ⟨q⟩)))

/-- (helper) -/
theorem plain_lift (c : Circ) (p q : ℕ) : (plain (lift c p q)).1 = c.1 := by
  sorry

/-- (helper) -/
theorem names_lift (c : Circ) (p q : ℕ) : names (plain (lift c p q)) = names c := by
  sorry

/-- (helper) -/
theorem small_lift (c : Circ) (p q : ℕ) : Small (lift c p q) := by
  sorry

/-- (helper) At cost `1` each, the cost of a configuration is its number of safeguards. -/
theorem cost_lift {c : Circ} (hn : (names c).Nodup) (p q : ℕ) {S : Finset Datum} (hS : S ⊆ (names c).toFinset) :
    cost (lift c p q) S = S.card := by
  sorry

/-- (helper) -/
theorem within_lift {c : Circ} (hn : (names c).Nodup) (p q : ℕ) (S : Finset Datum) : Within (lift c p q) S ↔ Feasible c S := by
  sorry

section Checks
variable {α : Type} [Rep α]

/-- (helper) -/
theorem fn_plain {f : α → WCirc} (hf : Fn f) : Fn fun x => plain (f x) := by
  sorry

/-- (helper) -/
theorem fn_lift {f : α → Circ} {p q : α → ℕ} (hf : Fn f) (hp : Fn p) (hq : Fn q) : Fn fun x => lift (f x) (p x) (q x) := by
  sorry

/-- (definition) The check that a list of names is a configuration within the budget. -/
def within (c : WCirc) (S : List Datum) : Bool :=
  (S.all fun v => decide (v ∈ names (plain c))) && decide (cost c S.toFinset ≤ c.2.1.val)

/-- (helper) -/
theorem within_iff (c : WCirc) (S : List Datum) : within c S = true ↔ Within c S.toFinset := by
  sorry

/-- (helper) -/
theorem fn_within {f : α → WCirc} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => within (f x) (S x) := by
  sorry

/-- (definition) The check of `Small`. -/
def small (c : WCirc) : Bool :=
  (c.1.1.all fun s => decide (s.2.2.val ≤ (⟨1⟩ : Bin).val) && decide ((⟨1⟩ : Bin).val ≤ s.2.2.val)) &&
    decide (c.2.1.val ≤ (⟨c.1.1.length⟩ : Bin).val)

/-- (helper) -/
theorem small_iff (c : WCirc) : Small c ↔ small c = true := by
  sorry

/-- (helper) -/
theorem fn_small : Fn small := by
  sorry

end Checks

/-! ## 3. Whether the least bound is zero (Proposition 10.32(a)) -/

/-- (definition) **Some configuration within the budget has bound `0`**, a safeguard that is on setting its terms to `0`. -/
def WLeastZero (c : WCirc) : Prop := ∃ S, Within c S ∧ bound 0 (plain c) S = 0

/-- (helper) -/
theorem wzero_inNP_of {R : WCirc → Prop} {k : WCirc → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ WLeastZero c) := by
  sorry

/-- **Whether the least bound is `0` is in NP, with numbers in binary.** No premise. -/
theorem wzero_inNP : InNP InPolyTime (lang WLeastZero) := by
  sorry

/-- (helper) -/
theorem nodup_of_oneTwo {c : Circ} (h : OneTwo c) : (names c).Nodup := by
  sorry

/-- (helper) -/
theorem oneTwo_lift {c : Circ} (p q : ℕ) (h : OneTwo c) : OneTwo (plain (lift c p q)) := by
  sorry

/-- (helper) -/
theorem hasCover_iff_lift (p : Graph × ℕ) (a b : ℕ) :
    HasCover p ↔ ∃ S, Within (lift (ofCover p) a b) S ∧ Covered (plain (lift (ofCover p) a b)) S := by
  sorry

/-- (helper) -/
theorem fn_liftCover {m n : Graph × ℕ → ℕ} (hm : Fn m) (hn : Fn n) : Fn fun p => lift (ofCover p) (m p) (n p) := by
  sorry

/-- **Proposition 10.32(a), numbers in binary.** If vertex cover is NP-hard, then deciding whether some configuration within the
budget has bound `0` is NP-complete, at any costs and any budget, written in binary. -/
theorem wzero_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang WLeastZero) := by
  sorry

/-- **Proposition 10.32(a): strong NP-completeness.** The same question stays NP-complete where every cost is `1`, the budget is at
most the number of safeguards, each safeguard sets one term, its own, and each route has two terms. -/
theorem wzero_strong (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => (OneTwo (plain c) ∧ Small c) ∧ WLeastZero c) := by
  sorry

/-! ## 4. To find the advice, or to come within a factor of it (Proposition 10.32(a) and (b)) -/

/-- (helper) Among the sets of names with a property one is least in a value. -/
theorem exists_best {δ : Type} [LinearOrder δ] (N : Finset Datum) {P : Finset Datum → Prop} (hP : ∀ S, P S → S ⊆ N) (f : Finset Datum → δ)
    (h : ∃ S, P S) : ∃ S, P S ∧ ∀ S', P S' → f S ≤ f S' := by
  sorry

/-- (helper) A configuration that is off everywhere is within every budget. -/
theorem within_empty (c : WCirc) : Within c ∅ := by
  sorry

/-- (definition) **The advice**: within the budget, of least bound, and of least cost among those. -/
def IsAdvice (c : WCirc) (S : Finset Datum) : Prop :=
  (Within c S ∧ ∀ S', Within c S' → bound (eps c) (plain c) S ≤ bound (eps c) (plain c) S') ∧
    ∀ S', Within c S' → bound (eps c) (plain c) S' ≤ bound (eps c) (plain c) S → cost c S ≤ cost c S'

/-- (definition) Within the budget, and within the factor `K` of the least bound there. -/
def WithinFactor (K : ℝ) (c : WCirc) (S : Finset Datum) : Prop :=
  Within c S ∧ ∀ S', Within c S' → bound (eps c) (plain c) S ≤ K * bound (eps c) (plain c) S'

/-- **There always is advice.** -/
theorem exists_advice (c : WCirc) : ∃ S, IsAdvice c S := by
  sorry

/-- (helper) -/
theorem eps_mem {c : WCirc} (h : c.2.2.1.val ≤ c.2.2.2.val) : 0 ≤ eps c ∧ eps c ≤ 1 := by
  sorry

/-- (helper) A configuration within a factor of the least covers every route if any does, once `K |R| ε < 1`. -/
theorem covered_of_factor {K : ℝ} (hK : 0 ≤ K) {c : WCirc} (hc : c.2.2.1.val ≤ c.2.2.2.val) (hs : K * (c.1.2.length * eps c) < 1)
    {S : Finset Datum} (hS : WithinFactor K c S) : (∃ S', Within c S' ∧ Covered (plain c) S') ↔ Covered (plain c) S := by
  sorry

/-- **Proposition 10.32(b): to come within a fixed factor is NP-hard.** Let `K ≥ 1` be any factor. If vertex cover is NP-hard, then so
is finding a configuration within the budget whose bound is within the factor `K` of the least there, on circumstances with one
term to a safeguard, its own, two terms to a route, every cost `1`, a budget of at most the number of safeguards, and `ε = 1 / q`
above `0`, for a whole number `q` of at most `⌈K⌉` times the number of routes and one. -/
theorem ratio_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) {K : ℝ} (hK : 1 ≤ K) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 1 ∧ 1 ≤ c.2.2.2.val ∧
        c.2.2.2.val ≤ ⌈K⌉₊ * c.1.2.length + 1)
      fun x y => WithinFactor K (read x) (read y : List Datum).toFinset := by
  sorry

/-- **Proposition 10.32(b): unless P = NP, no polynomial-time algorithm comes within a fixed factor.** `F` is any map on inputs as they
are written; it need not answer alike for two ways of writing one circumstance. -/
theorem no_ratio_algorithm (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) {K : ℝ} (hK : 1 ≤ K) :
    ¬ ∃ F, InPolyTime F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      WithinFactor K (read x) (read (F x) : List Datum).toFinset := by
  sorry

/-- **Proposition 10.32(b) at `ε = 0`: to come within any finite factor is NP-hard.** The factor may be any real number, and another
for each circumstance and each configuration. -/
theorem finite_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 0)
      fun x y => ∃ K, WithinFactor K (read x) (read y : List Datum).toFinset := by
  sorry

/-- **Proposition 10.32(a): the advice is strongly NP-hard.** To find it is NP-hard with one term to a safeguard, its own, two terms to
a route, every cost `1`, a budget of at most the number of safeguards, and terms set to `0`. -/
theorem advice_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => (OneTwo (plain c) ∧ Small c) ∧ c.2.2.1.val = 0)
      fun x y => IsAdvice (read x) (read y : List Datum).toFinset := by
  sorry

/-- **Unless P = NP, no polynomial-time algorithm gives the advice (Proposition 10.32(a)).** -/
theorem no_advice_algorithm (cover_hard : NPHard InPolyTime (lang HasCover)) (hne : ¬ PEqNP InPolyTime) :
    ¬ ∃ F, InPolyTime F ∧ ∀ x, (read x : WCirc).2.2.1.val ≤ (read x : WCirc).2.2.2.val →
      IsAdvice (read x) (read (F x) : List Datum).toFinset := by
  sorry

/-! ## 5. The densest subgraph (Proposition 10.32(c)) -/

/-- **Proposition 10.32(c): to find the safeguards that remove the most is NP-hard**, if clique is, with a route `x_a ⊕ x_b` for each
edge of a graph, and `B` safeguards at cost `1` each. -/
theorem densest_searchHard (clique_hard : NPHard InPolyTime (lang HasClique)) :
    SearchHard (lang fun p : Graph × ℕ => IsGraph p.1) fun x y =>
      ((read y : List Datum).toFinset ⊆ (read x : Graph × ℕ).1.1.toFinset ∧ (read y : List Datum).toFinset.card ≤ (read x : Graph × ℕ).2) ∧
        ∀ S ⊆ (read x : Graph × ℕ).1.1.toFinset, S.card ≤ (read x : Graph × ℕ).2 →
          removed (read x : Graph × ℕ).1 S ≤ removed (read x : Graph × ℕ).1 (read y : List Datum).toFinset := by
  sorry

/-! ## 6. Set cover (Proposition 10.32(d)) -/

/-- (helper) -/
theorem least_congr {c c' : Circ} (h : c.1 = c'.1) (S : Finset Datum) : Least c S ↔ Least c' S := by
  sorry

/-- (definition) **Some configuration of least bound costs at most the budget named**: the question of a least-cost one. -/
def WLeastCost (c : WCirc) : Prop := ∃ S, Least (plain c) S ∧ cost c S ≤ c.2.1.val

/-- **With one term to a route, and every term within reach of some safeguard, a configuration of least bound is a set cover**: the
sets that its safeguards set hold every term that a route reads. -/
theorem least_iff_setCover {c : Circ} (h1 : ∀ r ∈ c.1.2, r.length = 1) (h2 : ∀ r ∈ c.1.2, ∀ t ∈ r, ∃ s ∈ c.1.1, t ∈ s.2) (S : Finset Datum) :
    Least c S ↔ S ⊆ (names c).toFinset ∧ ∀ r ∈ c.1.2, ∀ t ∈ r, ∃ s ∈ c.1.1, s.1 ∈ S ∧ t ∈ s.2 := by
  sorry

/-- (definition) The check that a list of names is a configuration of least bound within the cost named. -/
def wleastCost (c : WCirc) (S : List Datum) : Bool := within c S && leastCost ((plain c).1, S.length) S

/-- (helper) -/
theorem wleastCost_iff (c : WCirc) (S : List Datum) :
    wleastCost c S = true ↔ Least (plain c) S.toFinset ∧ cost c S.toFinset ≤ c.2.1.val := by
  sorry

/-- (helper) -/
theorem fn_wleastCost {α : Type} [Rep α] {f : α → WCirc} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => wleastCost (f x) (S x) := by
  sorry

/-- (helper) -/
theorem wleastCost_inNP_of {R : WCirc → Prop} {k : WCirc → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ WLeastCost c) := by
  sorry

/-- (helper) -/
theorem ofCoverEdges_nodup (p : Graph × ℕ) : (names (ofCoverEdges p)).Nodup := by
  sorry

/-- (helper) -/
theorem hasCover_iff_edges (p : Graph × ℕ) : HasCover p ↔ WLeastCost (lift (ofCoverEdges p) 0 1) := by
  sorry

/-- (helper) -/
theorem oneByTwo_lift (p : Graph × ℕ) : OneByTwo (plain (lift (ofCoverEdges p) 0 1)) := by
  sorry

/-- **Proposition 10.32(d), numbers in binary.** If vertex cover is NP-hard, then deciding whether some configuration of least bound costs at
most a number named is NP-complete, at any costs. -/
theorem wleastCost_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang WLeastCost) := by
  sorry

/-- (definition) The check of `OneByTwo`. -/
def oneByTwo (c : Circ) : Bool := (c.1.2.all fun r => decide (r.length = 1)) && c.1.2.all fun r => r.all fun t =>
  decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2)

/-- **Proposition 10.32(d): strong NP-completeness.** The same with one term to a route, each such term set by exactly two safeguards,
every cost `1`, and a number named of at most the number of safeguards. -/
theorem wleastCost_strong (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => (OneByTwo (plain c) ∧ Small c) ∧ WLeastCost c) := by
  sorry

/-- **Proposition 10.32(d): to find a least-cost configuration of least bound is NP-hard**, on the same circumstances. -/
theorem leastCost_searchHard (cover_hard : NPHard InPolyTime (lang HasCover)) :
    SearchHard (lang fun c : WCirc => OneByTwo (plain c) ∧ Small c) fun x y => Least (plain (read x)) (read y : List Datum).toFinset ∧
      ∀ S, Least (plain (read x)) S → cost (read x) (read y : List Datum).toFinset ≤ cost (read x) S := by
  sorry

end Veil.AdviceNPSearch
