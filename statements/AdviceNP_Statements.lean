/-
veil: how hard the advice is, part 2: the questions, and their hardness (Proposition 10.32(a) to (d)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceNP.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AdviseScale
import Veil.AdviceHardness
import Veil.PolyTime
import Veil.HardProblems

/-!
# Veil.AdviceNP: the advice is NP-hard, and so is any fixed ratio

A circumstance (`Circ`) lists its safeguards, each a name and the terms it sets, its routes, each a list of terms that
it multiplies, and a budget. A safeguard is off, or on at cost `1`; a term that some safeguard on sets is at `ε`, and
any other at `1`; the bound (`bound`) is the sum of the routes. A configuration is a set of names of safeguards, and
its cost is their number. Budgets, and the two whole numbers of `ε = p / q`, are in unary, so that hardness is strong
hardness.

* **Proposition 10.32(a).** `zero_npComplete`: if vertex cover is NP-hard, deciding whether some configuration within the
  budget has bound `0` is NP-complete; `zero_oneTwo_npComplete`: also with one term to a safeguard and two terms to a
  route. `ofCover_bound`: on the circumstance of a graph the bound is that of `Veil.AdviceHardness.edgeBound`.
* **(b).** `no_fixed_ratio`: if vertex cover is NP-hard and a polynomial-time map returns, on every circumstance, a
  configuration within the budget whose bound is within a fixed factor `K` of every other's, then P = NP;
  `no_finite_ratio`: with `ε = 0`, also where the factor may depend on the circumstance in any way; `no_exact`: so for
  the advice itself.
* **(c).** `dense_npComplete`: if clique is NP-hard, deciding whether `B` safeguards remove `B (B - 1) / 2` is
  NP-complete; `spans_iff_clique`; `most_removed`; `no_densest`.
* **(d).** `leastCost_npComplete`: if vertex cover is NP-hard, deciding whether some configuration of least bound costs at
  most `B` is NP-complete, also with one term to a route and each term set by two safeguards
  (`leastCost_two_npComplete`); `no_least_cost`: so for finding a least-cost configuration of least bound.

The premises are the textbook theorems named in `Veil.HardProblems`. A premise on an algorithm is asked only of the
circumstances with one term to a safeguard and two terms to a route, so an algorithm that is right on all of them, or
on more, falls under the theorem.
-/

open Veil.PolyTime Veil.HardProblems Finset

namespace Veil.AdviceNP

/-! ## 1. Circumstances and bounds -/

/-- (definition) The safeguards, each a name and the terms it sets; the routes, each the terms it multiplies; and the
budget. -/
abbrev Circ : Type := (List (Datum × List Datum) × List (List Datum)) × ℕ

/-- (definition) The names of the safeguards. -/
def names (c : Circ) : List Datum := c.1.1.map fun s => s.1

/-- (definition) Some safeguard on, its name in `S`, sets the term `t`. -/
def Sets (c : Circ) (S : Finset Datum) (t : Datum) : Prop := ∃ s ∈ c.1.1, s.1 ∈ S ∧ t ∈ s.2

open Classical in
/-- (definition) A term: `ε` when a safeguard on sets it, `1` otherwise. -/
noncomputable def term (ε : ℝ) (c : Circ) (S : Finset Datum) (t : Datum) : ℝ := if Sets c S t then ε else 1

/-- (definition) A route: the product of its terms. -/
noncomputable def routeVal (ε : ℝ) (c : Circ) (S : Finset Datum) (r : List Datum) : ℝ := (r.map (term ε c S)).prod

/-- (definition) **The bound of a configuration**: the sum of the routes. -/
noncomputable def bound (ε : ℝ) (c : Circ) (S : Finset Datum) : ℝ := (c.1.2.map (routeVal ε c S)).sum

/-- (definition) A configuration within the budget. -/
def Feasible (c : Circ) (S : Finset Datum) : Prop := S ⊆ (names c).toFinset ∧ S.card ≤ c.2

/-- (definition) Every route has a term that is set. -/
def Covered (c : Circ) (S : Finset Datum) : Prop := ∀ r ∈ c.1.2, ∃ t ∈ r, Sets c S t

/-- (helper) -/
theorem term_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) (t : Datum) :
    0 ≤ term ε c S t ∧ term ε c S t ≤ 1 := by
  sorry

/-- (helper) -/
theorem routeVal_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) (r : List Datum) :
    0 ≤ routeVal ε c S r ∧ routeVal ε c S r ≤ 1 := by
  sorry

/-- (helper) A route with a term that is set is at most `ε`. -/
theorem routeVal_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) (r : List Datum)
    (h : ∃ t ∈ r, Sets c S t) : routeVal ε c S r ≤ ε := by
  sorry

/-- (helper) A route with no term set is at `1`. -/
theorem routeVal_one (ε : ℝ) (c : Circ) (S : Finset Datum) (r : List Datum) (h : ¬ ∃ t ∈ r, Sets c S t) :
    routeVal ε c S r = 1 := by
  sorry

/-- **When every route has a term set, the bound is at most `ε` a route.** -/
theorem bound_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {c : Circ} {S : Finset Datum} (h : Covered c S) :
    bound ε c S ≤ c.1.2.length * ε := by
  sorry

/-- **Otherwise it is at least `1`.** -/
theorem one_le_bound {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {c : Circ} {S : Finset Datum} (h : ¬ Covered c S) :
    1 ≤ bound ε c S := by
  sorry

/-- (helper) -/
theorem bound_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) : 0 ≤ bound ε c S := by
  sorry

/-- **With `ε = 0` the bound is `0` exactly when every route has a term set.** -/
theorem bound_zero_iff (c : Circ) (S : Finset Datum) : bound 0 c S = 0 ↔ Covered c S := by
  sorry

/-! ## 2. Whether the least bound is zero (Proposition 10.32(a)) -/

/-- (definition) **Some configuration within the budget has bound `0`**, a safeguard that is on setting its terms to
`0`. -/
def LeastZero (c : Circ) : Prop := ∃ S, Feasible c S ∧ bound 0 c S = 0

/-- (definition) **Each safeguard has one term, its own, and each route two terms.** No safeguard is listed twice; each is named
by the one term that it sets, so no two set the same term; and each route multiplies two different terms. -/
def OneTwo (c : Circ) : Prop :=
  (names c).toFinset.card = (names c).length ∧ (∀ s ∈ c.1.1, s.2.length = 1 ∧ s.1 ∈ s.2) ∧
    ∀ r ∈ c.1.2, r.length = 2 ∧ r.toFinset.card = 2

/-- (definition) The check of `OneTwo`. -/
def oneTwo (c : Circ) : Bool :=
  decide ((names c).toFinset.card = (names c).length) && ((c.1.1.all fun s => decide (s.2.length = 1) && decide (s.1 ∈ s.2)) &&
    c.1.2.all fun r => decide (r.length = 2) && decide (r.toFinset.card = 2))

/-- (definition) The check that every route has a term set by a list of safeguards. -/
def covered (c : Circ) (S : List Datum) : Bool :=
  c.1.2.all fun r => r.any fun t => c.1.1.any fun s => decide (s.1 ∈ S) && decide (t ∈ s.2)

/-- (helper) -/
theorem covered_iff (c : Circ) (S : List Datum) : covered c S = true ↔ Covered c S.toFinset := by
  sorry

/-- (definition) The check that a list of names is within the budget. -/
def feasible (c : Circ) (S : List Datum) : Bool :=
  (S.all fun v => decide (v ∈ names c)) && decide (S.toFinset.card ≤ c.2)

/-- (helper) -/
theorem feasible_iff (c : Circ) (S : List Datum) : feasible c S = true ↔ Feasible c S.toFinset := by
  sorry

section Checks
variable {α : Type} [Rep α]

/-- (helper) -/
theorem fn_names {f : α → Circ} (hf : Fn f) : Fn fun x => names (f x) := by
  sorry

/-- (helper) -/
theorem fn_covered {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => covered (f x) (S x) := by
  sorry

/-- (helper) -/
theorem fn_feasible {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => feasible (f x) (S x) := by
  sorry

end Checks

/-- (helper) A set of names is a part of the list of names. -/
theorem part_of {l : List Datum} {S : Finset Datum} (h : S ⊆ l.toFinset) :
    (l.filter fun v => decide (v ∈ S)).toFinset = S := by
  sorry

/-- (helper) -/
theorem zero_inNP_of {R : Circ → Prop} {k : Circ → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ LeastZero c) := by
  sorry

/-- (helper) -/
theorem fn_oneTwo : Fn oneTwo := by
  sorry

/-- (helper) -/
theorem oneTwo_iff (c : Circ) : OneTwo c ↔ oneTwo c = true := by
  sorry

/-- **Whether the least bound is `0` is in NP.** -/
theorem zero_inNP : InNP InPolyTime (lang LeastZero) := by
  sorry

/-- (definition) **The circumstance of a graph.** Each vertex is a term with a safeguard of its own, each edge a route
over the terms of its ends. Lists that are not a graph go to one route that no safeguard touches. -/
def ofCover (p : Graph × ℕ) : Circ :=
  if isGraph p.1 = true then ((p.1.1.map fun v => (v, [v]), p.1.2.map fun e => [e.1, e.2]), p.2)
  else (([], [[Datum.leaf, Datum.yes]]), 0)

/-- **The map runs in polynomial time.** -/
theorem fn_ofCover : Fn ofCover := by
  sorry

/-- (helper) -/
theorem ofCover_eq {G : Graph} (hG : IsGraph G) (k : ℕ) :
    ofCover (G, k) = ((G.1.map fun v => (v, [v]), G.2.map fun e => [e.1, e.2]), k) := by
  sorry

/-- (helper) -/
theorem ofCover_names {G : Graph} (hG : IsGraph G) (k : ℕ) : names (ofCover (G, k)) = G.1 := by
  sorry

/-- (helper) -/
theorem ofCover_sets {G : Graph} (hG : IsGraph G) (k : ℕ) {S : Finset Datum} (hS : S ⊆ G.1.toFinset) (t : Datum) :
    Sets (ofCover (G, k)) S t ↔ t ∈ S := by
  sorry

/-- **On the circumstance of a graph the bound is the one of `Veil.AdviceHardness.edgeBound`**, a route `x_a x_b` for
each edge. -/
theorem ofCover_bound {G : Graph} (hG : IsGraph G) (k : ℕ) (ε : ℝ) {S : Finset Datum} (hS : S ⊆ G.1.toFinset) :
    bound ε (ofCover (G, k)) S = AdviceHardness.edgeBound ε G.2.toFinset S := by
  sorry

/-- (helper) -/
theorem ofCover_not {G : Graph} (hG : ¬ IsGraph G) (k : ℕ) : ofCover (G, k) = (([], [[Datum.leaf, Datum.yes]]), 0) := by
  sorry

/-- (helper) -/
theorem ofCover_oneTwo (p : Graph × ℕ) : OneTwo (ofCover p) := by
  sorry

/-- **The least bound of the graph's circumstance is `0` exactly when the graph has a cover within the budget.** -/
theorem ofCover_iff (p : Graph × ℕ) : HasCover p ↔ OneTwo (ofCover p) ∧ LeastZero (ofCover p) := by
  sorry

/-- **Proposition 10.32(a), at its narrowest.** If vertex cover is NP-hard (Karp 1972; Garey, Johnson, and Stockmeyer
1976), then deciding whether some configuration within the budget has bound `0` is NP-complete, with one
term to a safeguard, its own, and two terms to a route. Budgets are in unary, so the hardness is strong. -/
theorem zero_oneTwo_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => OneTwo c ∧ LeastZero c) := by
  sorry

/-- **Proposition 10.32(a).** If vertex cover is NP-hard, then deciding whether the least bound is `0` is
NP-complete. -/
theorem zero_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang LeastZero) := by
  sorry

/-! ## 3. No ratio (Proposition 10.32(b)) -/

/-- (helper) A polynomial-time map from which a check tells whether the least bound is `0` gives P = NP. -/
theorem pEqNP_of_check (cover_hard : NPHard InPolyTime (lang HasCover)) {k : Circ → Bool} (hk : Fn k)
    (h : ∀ c, OneTwo c → (LeastZero c ↔ k c = true)) : PEqNP InPolyTime := by
  sorry

/-- (helper) -/
theorem leastZero_iff_covered {c : Circ} {S : Finset Datum} (hS : Feasible c S)
    (h : (∃ S', Feasible c S' ∧ Covered c S') → Covered c S) : LeastZero c ↔ Covered c S := by
  sorry

/-- **Proposition 10.32(b).** Let a safeguard that is on set its terms to `ε = p / q`, numbers of the circumstance, with
`0 ≤ ε ≤ 1`. Let a polynomial-time map return, on every circumstance (with one term to a safeguard and two terms to a
route), a configuration within the budget whose bound is at most `K` times that of every other, for a fixed `K`
however large. If vertex cover is NP-hard, then P = NP. -/
theorem no_fixed_ratio (cover_hard : NPHard InPolyTime (lang HasCover)) (K : ℝ) {A : Circ × (ℕ × ℕ) → List Datum}
    (hA : Fn A) (hratio : ∀ (c : Circ) (p q : ℕ), OneTwo c → 0 < q → p ≤ q →
      Feasible c (A (c, p, q)).toFinset ∧ ∀ S, Feasible c S →
        bound (p / q) c (A (c, p, q)).toFinset ≤ K * bound (p / q) c S) : PEqNP InPolyTime := by
  sorry

/-- **Proposition 10.32(b), at `ε = 0`.** With terms set to `0`, no polynomial-time map returns a configuration within
any finite factor of the least, one that depends on the circumstance in any way included, unless P = NP. -/
theorem no_finite_ratio (cover_hard : NPHard InPolyTime (lang HasCover)) (K : Circ → ℝ) {A : Circ → List Datum} (hA : Fn A)
    (hratio : ∀ c, OneTwo c → Feasible c (A c).toFinset ∧
      ∀ S, Feasible c S → bound 0 c (A c).toFinset ≤ K c * bound 0 c S) : PEqNP InPolyTime := by
  sorry

/-- **The advice itself (Proposition 10.32(a)).** No polynomial-time map returns a configuration of least bound within
the budget on every circumstance, numbers in unary, unless P = NP. -/
theorem no_exact (cover_hard : NPHard InPolyTime (lang HasCover)) {A : Circ → List Datum} (hA : Fn A)
    (hbest : ∀ c, OneTwo c → Feasible c (A c).toFinset ∧ ∀ S, Feasible c S → bound 0 c (A c).toFinset ≤ bound 0 c S) :
    PEqNP InPolyTime := by
  sorry

/-! ## 4. The densest subgraph (Proposition 10.32(c)) -/

/-- (definition) The bound that the safeguards `S` remove, with a route `x_a ⊕ x_b = x_a + x_b - x_a x_b` for each edge:
the number of routes less the bound. -/
noncomputable def removed (G : Graph) (S : Finset Datum) : ℝ :=
  (G.2.toFinset.card : ℝ) - ∑ e ∈ G.2.toFinset,
    (AdviseScale.offTerm S e.1 + AdviseScale.offTerm S e.2 - AdviseScale.offTerm S e.1 * AdviseScale.offTerm S e.2)

/-- (definition) The edges with both ends in `S`. -/
def spans (G : Graph) (S : Finset Datum) : Finset (Datum × Datum) := G.2.toFinset.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- (helper) What is removed is the number of edges with both ends on (`Veil.AdviseScale.oplus_removed`). -/
theorem removed_eq (G : Graph) (S : Finset Datum) : removed G S = ((spans G S).card : ℝ) := by
  sorry

/-- (definition) **`B` safeguards remove `B (B - 1) / 2`.** -/
def RemovesAll (p : Graph × ℕ) : Prop :=
  IsGraph p.1 ∧ ∃ S : Finset Datum, S ⊆ p.1.1.toFinset ∧ S.card ≤ p.2 ∧ (p.2 : ℝ) * (p.2 - 1) / 2 ≤ removed p.1 S

/-- (helper) -/
theorem mk_mem_offDiag {S : Finset Datum} {u v : Datum} :
    s(u, v) ∈ (S.offDiag.image fun p => s(p.1, p.2)) ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  sorry

/-- (helper) The edges within `S`, as pairs without direction. -/
theorem card_spans {G : Graph} (hG : IsGraph G) (S : Finset Datum) :
    (spans G S).card = ((spans G S).image fun e => s(e.1, e.2)).card ∧
      ((spans G S).image fun e => s(e.1, e.2)) ⊆ S.offDiag.image fun p => s(p.1, p.2) := by
  sorry

/-- **A set of `n` vertices spans at most `n (n - 1) / 2` edges, and that many exactly when it is a clique.** -/
theorem spans_iff_clique {G : Graph} (hG : IsGraph G) (S : Finset Datum) :
    (spans G S).card ≤ S.card.choose 2 ∧
      ((spans G S).card = S.card.choose 2 ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ G.2 ∨ (v, u) ∈ G.2) := by
  sorry

/-- **The most that `B` safeguards remove is the number of edges of a densest subgraph on `B` vertices**, where the graph
has `B`: whatever at most `B` vertices span, some `B` vertices span as much. -/
theorem most_removed (G : Graph) {B : ℕ} (hB : B ≤ G.1.toFinset.card) {S : Finset Datum} (hS : S ⊆ G.1.toFinset)
    (hc : S.card ≤ B) : ∃ T ⊆ G.1.toFinset, T.card = B ∧ removed G S ≤ removed G T := by
  sorry

/-- (helper) -/
theorem reaches_iff (G : Graph) (B : ℕ) (S : Finset Datum) :
    (B : ℝ) * (B - 1) / 2 ≤ removed G S ↔ B.choose 2 ≤ (spans G S).card := by
  sorry

/-- **Asking whether `B` safeguards remove `B (B - 1) / 2` is asking for a clique of `B` vertices**, in a graph that has
`B` vertices. -/
theorem removesAll_iff {G : Graph} {B : ℕ} (hB : B ≤ G.1.length) : RemovesAll (G, B) ↔ HasClique (G, B) := by
  sorry

/-- (definition) The check of a list of vertices for `RemovesAll`. -/
def removesAll (p : Graph × ℕ) (S : List Datum) : Bool :=
  (isGraph p.1 && ((S.all fun v => decide (v ∈ p.1.1)) && decide (S.toFinset.card ≤ p.2))) &&
    decide (p.2 * (p.2 - 1) ≤ 2 * (p.1.2.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)).length)

/-- (helper) -/
theorem removesAll_check (p : Graph × ℕ) (S : List Datum) : removesAll p S = true ↔
    IsGraph p.1 ∧ S.toFinset ⊆ p.1.1.toFinset ∧ S.toFinset.card ≤ p.2 ∧ (p.2 : ℝ) * (p.2 - 1) / 2 ≤ removed p.1 S.toFinset := by
  sorry

/-- (helper) -/
theorem fn_removesAll {α : Type} [Rep α] {f : α → Graph × ℕ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => removesAll (f x) (S x) := by
  sorry

/-- (helper) A bound above the number of vertices goes to a graph without edges, asked for one. -/
def ofClique (p : Graph × ℕ) : Graph × ℕ := if decide (p.2 ≤ p.1.1.length) = true then p else (([], []), 2)

/-- (helper) -/
theorem ofClique_iff (p : Graph × ℕ) : HasClique p ↔ RemovesAll (ofClique p) := by
  sorry

/-- **Proposition 10.32(c).** If clique is NP-hard (Karp 1972), then deciding whether `B` safeguards remove
`B (B - 1) / 2`, with a route `x_a ⊕ x_b` for each edge of a graph, is NP-complete. -/
theorem dense_npComplete (clique_hard : NPHard InPolyTime (lang HasClique)) : NPComplete InPolyTime (lang RemovesAll) := by
  sorry

/-- **So for finding the `B` safeguards that remove the most.** If clique is NP-hard and a polynomial-time map returns
at most `B` vertices that remove as much as any do, then P = NP. -/
theorem no_densest (clique_hard : NPHard InPolyTime (lang HasClique)) {A : Graph × ℕ → List Datum} (hA : Fn A)
    (hbest : ∀ G B, IsGraph G → ((A (G, B)).toFinset ⊆ G.1.toFinset ∧ (A (G, B)).toFinset.card ≤ B) ∧
      ∀ S ⊆ G.1.toFinset, S.card ≤ B → removed G S ≤ removed G (A (G, B)).toFinset) : PEqNP InPolyTime := by
  sorry

/-! ## 5. Set cover (Proposition 10.32(d)) -/

/-- (definition) A configuration of least bound, the budget set aside. -/
def Least (c : Circ) (S : Finset Datum) : Prop :=
  S ⊆ (names c).toFinset ∧ ∀ S' ⊆ (names c).toFinset, bound 0 c S ≤ bound 0 c S'

/-- (definition) **Some configuration of least bound costs at most `B`.** -/
def LeastCost (c : Circ) : Prop := ∃ S, Least c S ∧ S.card ≤ c.2

/-- (definition) One term to a route, and each such term set by exactly two safeguards. -/
def OneByTwo (c : Circ) : Prop :=
  (∀ r ∈ c.1.2, r.length = 1) ∧
    ∀ r ∈ c.1.2, ∀ t ∈ r, ((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2

/-- (helper) A route with a term set is at `0`. -/
theorem routeVal_zero {c : Circ} {S : Finset Datum} {r : List Datum} (h : ∃ t ∈ r, Sets c S t) : routeVal 0 c S r = 0 := by
  sorry

/-- **A configuration has least bound exactly when it sets a term of every route on which any safeguard sets one.** -/
theorem least_iff (c : Circ) (S : Finset Datum) : Least c S ↔ S ⊆ (names c).toFinset ∧
    ∀ r ∈ c.1.2, (∃ t ∈ r, Sets c (names c).toFinset t) → ∃ t ∈ r, Sets c S t := by
  sorry

/-- (definition) The check that a list of names is a configuration of least bound within the budget. -/
def leastCost (c : Circ) (S : List Datum) : Bool :=
  feasible c S && c.1.2.all fun r => !(r.any fun t => c.1.1.any fun s => decide (s.1 ∈ names c) && decide (t ∈ s.2)) ||
    r.any fun t => c.1.1.any fun s => decide (s.1 ∈ S) && decide (t ∈ s.2)

/-- (helper) -/
theorem leastCost_iff (c : Circ) (S : List Datum) :
    leastCost c S = true ↔ Least c S.toFinset ∧ S.toFinset.card ≤ c.2 := by
  sorry

/-- (helper) -/
theorem fn_leastCost {α : Type} [Rep α] {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => leastCost (f x) (S x) := by
  sorry

/-- (helper) -/
theorem leastCost_inNP_of {R : Circ → Prop} {k : Circ → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ LeastCost c) := by
  sorry

/-- (helper) -/
theorem fn_oneByTwo : Fn fun c : Circ => (c.1.2.all fun r => decide (r.length = 1)) &&
    c.1.2.all fun r => r.all fun t =>
      decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2) := by
  sorry

/-- (helper) The term of an edge. -/
def edgeName (e : Datum × Datum) : Datum := Datum.node e.1 e.2

/-- (helper) -/
theorem edgeName_inj {e f : Datum × Datum} (h : edgeName e = edgeName f) : e = f := by
  sorry

/-- (definition) **The circumstance of a graph, its edges the terms.** Each vertex is a safeguard that sets the edges at
it, and each route reads one edge. Lists that are not a graph go to one term that two safeguards set, at budget
`0`. -/
def ofCoverEdges (p : Graph × ℕ) : Circ :=
  if isGraph p.1 = true then
    ((p.1.1.map fun v => (v, (p.1.2.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map edgeName),
      p.1.2.map fun e => [edgeName e]), p.2)
  else (([(Datum.leaf, [Datum.leaf]), (Datum.yes, [Datum.leaf])], [[Datum.leaf]]), 0)

/-- **The map runs in polynomial time.** -/
theorem fn_ofCoverEdges : Fn ofCoverEdges := by
  sorry

/-- (helper) -/
theorem ofCoverEdges_iff (p : Graph × ℕ) :
    OneByTwo (ofCoverEdges p) ∧ (HasCover p ↔ LeastCost (ofCoverEdges p)) := by
  sorry

/-- **Proposition 10.32(d), at its narrowest.** If vertex cover is NP-hard, then deciding whether some configuration of
least bound costs at most `B` is NP-complete, with one term to a route and each term set by exactly two
safeguards. -/
theorem leastCost_two_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => OneByTwo c ∧ LeastCost c) := by
  sorry

/-- **Proposition 10.32(d).** The same with no restriction on the circumstance. -/
theorem leastCost_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang LeastCost) := by
  sorry

/-- **To find a least-cost configuration of least bound is NP-hard too (Proposition 10.32(d)).** If vertex cover is
NP-hard and a polynomial-time map returns one on every circumstance with one term to a route and two safeguards to a
term, then P = NP. -/
theorem no_least_cost (cover_hard : NPHard InPolyTime (lang HasCover)) {A : Circ → List Datum} (hA : Fn A)
    (hbest : ∀ c, OneByTwo c → Least c (A c).toFinset ∧ ∀ S, Least c S → (A c).toFinset.card ≤ S.card) :
    PEqNP InPolyTime := by
  sorry

end Veil.AdviceNP
