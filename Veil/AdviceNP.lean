/-
veil: how hard the advice is, part 2: the questions, and their hardness (Proposition 10.32(a) to (d)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceNP_Statements.lean, word for word. Helper lemmas carry docstrings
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
  unfold term; split_ifs
  · exact ⟨h0, h1⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- (helper) -/
theorem routeVal_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) (r : List Datum) :
    0 ≤ routeVal ε c S r ∧ routeVal ε c S r ≤ 1 := by
  unfold routeVal
  induction r with
  | nil => simp
  | cons t r ih =>
    have := term_mem h0 h1 c S t
    rw [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg this.1 ih.1, (mul_le_of_le_one_right this.1 ih.2).trans this.2⟩

/-- (helper) A route with a term that is set is at most `ε`. -/
theorem routeVal_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) (r : List Datum)
    (h : ∃ t ∈ r, Sets c S t) : routeVal ε c S r ≤ ε := by
  induction r with
  | nil => obtain ⟨t, ht, -⟩ := h; exact absurd ht List.not_mem_nil
  | cons a r ih =>
    have ha := term_mem h0 h1 c S a
    have hr := routeVal_mem h0 h1 c S r
    have h2 : routeVal ε c S (a :: r) = term ε c S a * routeVal ε c S r := by simp [routeVal]
    rw [h2]
    obtain ⟨t, ht, hs⟩ := h
    rcases List.mem_cons.1 ht with rfl | ht
    · have : term ε c S t = ε := by unfold term; exact ite_eq_left hs
      rw [this]; exact mul_le_of_le_one_right h0 hr.2
    · exact (mul_le_of_le_one_left hr.1 ha.2).trans (ih ⟨t, ht, hs⟩)

/-- (helper) A route with no term set is at `1`. -/
theorem routeVal_one (ε : ℝ) (c : Circ) (S : Finset Datum) (r : List Datum) (h : ¬ ∃ t ∈ r, Sets c S t) :
    routeVal ε c S r = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  unfold term; exact ite_eq_right fun hs => h ⟨t, ht, hs⟩

/-- **When every route has a term set, the bound is at most `ε` a route.** -/
theorem bound_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {c : Circ} {S : Finset Datum} (h : Covered c S) :
    bound ε c S ≤ c.1.2.length * ε := by
  have := List.sum_le_length_nsmul (c.1.2.map (routeVal ε c S)) ε fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact routeVal_le h0 h1 c S r (h r hr)
  rwa [List.length_map, nsmul_eq_mul] at this

/-- **Otherwise it is at least `1`.** -/
theorem one_le_bound {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {c : Circ} {S : Finset Datum} (h : ¬ Covered c S) :
    1 ≤ bound ε c S := by
  unfold Covered at h
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  have h2 : routeVal ε c S r = 1 := routeVal_one ε c S r (by push Not; exact h)
  rw [← h2]
  exact List.single_le_sum (fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact (routeVal_mem h0 h1 c S r).1) _ (List.mem_map.2 ⟨r, hr, rfl⟩)

/-- (helper) -/
theorem bound_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Circ) (S : Finset Datum) : 0 ≤ bound ε c S := by
  exact List.sum_nonneg fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact (routeVal_mem h0 h1 c S r).1

/-- **With `ε = 0` the bound is `0` exactly when every route has a term set.** -/
theorem bound_zero_iff (c : Circ) (S : Finset Datum) : bound 0 c S = 0 ↔ Covered c S := by
  constructor
  · intro h
    by_contra hc
    have := one_le_bound le_rfl zero_le_one hc
    rw [h] at this; exact absurd this (by norm_num)
  · intro h
    refine le_antisymm ?_ (bound_nonneg le_rfl zero_le_one c S)
    simpa using bound_le le_rfl zero_le_one h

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
  simp [covered, Covered, Sets, List.all_eq_true, List.any_eq_true]

/-- (definition) The check that a list of names is within the budget. -/
def feasible (c : Circ) (S : List Datum) : Bool :=
  (S.all fun v => decide (v ∈ names c)) && decide (S.toFinset.card ≤ c.2)

/-- (helper) -/
theorem feasible_iff (c : Circ) (S : List Datum) : feasible c S = true ↔ Feasible c S.toFinset := by
  simp [feasible, Feasible, List.all_eq_true, Finset.subset_iff]

section Checks
variable {α : Type} [Rep α]

/-- (helper) -/
theorem fn_names {f : α → Circ} (hf : Fn f) : Fn fun x => names (f x) := by
  exact Fn.map (g := fun (s : Datum × List Datum) _ => s.1) hf.fst.fst Fn.id.fst.fst

/-- (helper) -/
theorem fn_covered {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => covered (f x) (S x) := by
  refine Fn.all (p := fun (r : List Datum) x => r.any fun t => (f x).1.1.any fun s => decide (s.1 ∈ S x) &&
    decide (t ∈ s.2)) hf.fst.snd ?_
  refine Fn.any (p := fun (t : Datum) (q : List Datum × α) => (f q.2).1.1.any fun s => decide (s.1 ∈ S q.2) &&
    decide (t ∈ s.2)) Fn.id.fst ?_
  refine Fn.any (p := fun (s : Datum × List Datum) (q : Datum × (List Datum × α)) => decide (s.1 ∈ S q.2.2) &&
    decide (q.1 ∈ s.2)) (hf.comp Fn.id.snd.snd).fst.fst ?_
  exact (Fn.mem Fn.id.fst.fst (hS.comp Fn.id.snd.snd.snd)).and (Fn.mem Fn.id.snd.fst Fn.id.fst.snd)

/-- (helper) -/
theorem fn_feasible {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) : Fn fun x => feasible (f x) (S x) := by
  exact (Fn.all (p := fun (v : Datum) x => decide (v ∈ names (f x))) hS
      (Fn.mem Fn.id.fst (fn_names (hf.comp Fn.id.snd)))).and (hS.card.le hf.snd)

end Checks

/-- (helper) A set of names is a part of the list of names. -/
theorem part_of {l : List Datum} {S : Finset Datum} (h : S ⊆ l.toFinset) :
    (l.filter fun v => decide (v ∈ S)).toFinset = S := by
  ext v
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.1 (h hv), hv⟩⟩

/-- (helper) -/
theorem zero_inNP_of {R : Circ → Prop} {k : Circ → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ LeastZero c) := by
  refine inNP_of (cand := names) (ver := fun q : Circ × List Datum => k q.1 && (feasible q.1 q.2 && covered q.1 q.2))
    (fn_names Fn.id) ((hk.comp Fn.id.fst).and ((fn_feasible Fn.id.fst Fn.id.snd).and (fn_covered Fn.id.fst Fn.id.snd))) ?_ ?_
  · intro c S h
    simp only [Bool.and_eq_true, feasible_iff, covered_iff] at h
    exact ⟨(hR c).2 h.1, _, h.2.1, (bound_zero_iff _ _).2 h.2.2⟩
  · rintro c ⟨h0, S, hS, h⟩
    refine ⟨_, List.filter_sublist (p := fun v => decide (v ∈ S)), ?_⟩
    simp only [Bool.and_eq_true, feasible_iff, covered_iff, part_of hS.1]
    exact ⟨(hR c).1 h0, hS, (bound_zero_iff _ _).1 h⟩

/-- (helper) -/
theorem fn_oneTwo : Fn oneTwo := by
  refine ((fn_names Fn.id).card.eqNat (fn_names Fn.id).length).and (Fn.and ?_ ?_)
  · exact Fn.all (p := fun (s : Datum × List Datum) (_ : Circ) => decide (s.2.length = 1) && decide (s.1 ∈ s.2)) Fn.id.fst.fst
      ((Fn.id.fst.snd.length.eqNat (Fn.const 1)).and (Fn.mem Fn.id.fst.fst Fn.id.fst.snd))
  · exact Fn.all (p := fun (r : List Datum) (_ : Circ) => decide (r.length = 2) && decide (r.toFinset.card = 2)) Fn.id.fst.snd
      ((Fn.id.fst.length.eqNat (Fn.const 2)).and (Fn.id.fst.card.eqNat (Fn.const 2)))

/-- (helper) -/
theorem oneTwo_iff (c : Circ) : OneTwo c ↔ oneTwo c = true := by simp [OneTwo, oneTwo, List.all_eq_true]

/-- **Whether the least bound is `0` is in NP.** -/
theorem zero_inNP : InNP InPolyTime (lang LeastZero) := by
  have h := zero_inNP_of (R := fun _ => True) (Fn.const true) (fun _ => by simp)
  simpa only [true_and] using h

/-- (definition) **The circumstance of a graph.** Each vertex is a term with a safeguard of its own, each edge a route
over the terms of its ends. Lists that are not a graph go to one route that no safeguard touches. -/
def ofCover (p : Graph × ℕ) : Circ :=
  if isGraph p.1 = true then ((p.1.1.map fun v => (v, [v]), p.1.2.map fun e => [e.1, e.2]), p.2)
  else (([], [[Datum.leaf, Datum.yes]]), 0)

/-- **The map runs in polynomial time.** -/
theorem fn_ofCover : Fn ofCover := by
  refine Fn.ite (fn_isGraph.comp Fn.id.fst) (Fn.pair (Fn.pair ?_ ?_) Fn.id.snd) (Fn.const _)
  · exact Fn.map (g := fun (v : Datum) (_ : Graph × ℕ) => (v, [v])) Fn.id.fst.fst (Fn.id.fst.pair Fn.id.fst.single)
  · exact Fn.map (g := fun (e : Datum × Datum) (_ : Graph × ℕ) => [e.1, e.2]) Fn.id.fst.snd
      (Fn.id.fst.fst.cons Fn.id.fst.snd.single)

/-- (helper) -/
theorem ofCover_eq {G : Graph} (hG : IsGraph G) (k : ℕ) :
    ofCover (G, k) = ((G.1.map fun v => (v, [v]), G.2.map fun e => [e.1, e.2]), k) := by
  unfold ofCover; exact ite_eq_left ((isGraph_iff G).2 hG)

/-- (helper) -/
theorem ofCover_names {G : Graph} (hG : IsGraph G) (k : ℕ) : names (ofCover (G, k)) = G.1 := by
  rw [ofCover_eq hG]; simp [names, Function.comp_def]

/-- (helper) -/
theorem ofCover_sets {G : Graph} (hG : IsGraph G) (k : ℕ) {S : Finset Datum} (hS : S ⊆ G.1.toFinset) (t : Datum) :
    Sets (ofCover (G, k)) S t ↔ t ∈ S := by
  rw [ofCover_eq hG]
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hs
    rwa [List.mem_singleton.1 h2]
  · intro h
    exact ⟨(t, [t]), List.mem_map.2 ⟨t, List.mem_toFinset.1 (hS h), rfl⟩, h, List.mem_singleton_self _⟩

/-- **On the circumstance of a graph the bound is the one of `Veil.AdviceHardness.edgeBound`**, a route `x_a x_b` for
each edge. -/
theorem ofCover_bound {G : Graph} (hG : IsGraph G) (k : ℕ) (ε : ℝ) {S : Finset Datum} (hS : S ⊆ G.1.toFinset) :
    bound ε (ofCover (G, k)) S = AdviceHardness.edgeBound ε G.2.toFinset S := by
  have ht : ∀ t, term ε (ofCover (G, k)) S t = AdviceHardness.setTerm ε S t := by
    intro t
    unfold term AdviceHardness.setTerm
    by_cases h : t ∈ S
    · rw [ite_eq_left ((ofCover_sets hG k hS t).2 h), ite_eq_left h]
    · rw [ite_eq_right (mt (ofCover_sets hG k hS t).1 h), ite_eq_right h]
  have hr : (ofCover (G, k)).1.2 = G.2.map fun e => [e.1, e.2] := by rw [ofCover_eq hG]
  rw [AdviceHardness.edgeBound, List.sum_toFinset _ hG.nodup.2, bound, hr, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  simp [routeVal, ht]

/-- (helper) -/
theorem ofCover_not {G : Graph} (hG : ¬ IsGraph G) (k : ℕ) : ofCover (G, k) = (([], [[Datum.leaf, Datum.yes]]), 0) := by
  unfold ofCover; exact ite_eq_right fun h => hG ((isGraph_iff G).1 h)

/-- (helper) -/
theorem ofCover_oneTwo (p : Graph × ℕ) : OneTwo (ofCover p) := by
  obtain ⟨G, k⟩ := p
  by_cases hG : IsGraph G
  · refine ⟨?_, ?_, ?_⟩
    · rw [ofCover_names hG]; exact List.toFinset_card_of_nodup hG.nodup.1
    · rw [ofCover_eq hG]; intro s hs; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hs; exact ⟨rfl, List.mem_singleton_self v⟩
    · rw [ofCover_eq hG]; intro r hr; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      exact ⟨rfl, List.toFinset_card_of_nodup (by simpa using (hG.2 e he).1.2.2)⟩
  · rw [ofCover_not hG]; unfold OneTwo; decide

/-- **The least bound of the graph's circumstance is `0` exactly when the graph has a cover within the budget.** -/
theorem ofCover_iff (p : Graph × ℕ) : HasCover p ↔ OneTwo (ofCover p) ∧ LeastZero (ofCover p) := by
  obtain ⟨G, k⟩ := p
  by_cases hG : IsGraph G
  · have hs := ofCover_oneTwo (G, k)
    have hf : ∀ S, Feasible (ofCover (G, k)) S ↔ S ⊆ G.1.toFinset ∧ S.card ≤ k := by
      intro S; rw [Feasible, ofCover_names hG, ofCover_eq hG]
    have hc : ∀ S, S ⊆ G.1.toFinset → (bound 0 (ofCover (G, k)) S = 0 ↔ ∀ e ∈ G.2, e.1 ∈ S ∨ e.2 ∈ S) := by
      intro S hS
      rw [bound_zero_iff, Covered]
      have hr : (ofCover (G, k)).1.2 = G.2.map fun e => [e.1, e.2] := by rw [ofCover_eq hG]
      rw [hr]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ofCover_sets hG k hS,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨-, S, h1, h2, h3⟩
      exact ⟨hs, S, (hf S).2 ⟨h1, h2⟩, (hc S h1).2 h3⟩
    · rintro ⟨-, S, h1, h2⟩
      have h1 := (hf S).1 h1
      exact ⟨hG, S, h1.1, h1.2, (hc S h1.1).1 h2⟩
  · have h0 := ofCover_not hG k
    refine ⟨fun h => absurd h.1 hG, ?_⟩
    rintro ⟨-, S, -, h⟩
    rw [bound_zero_iff, h0] at h
    obtain ⟨t, -, s, hs, -⟩ := h _ (List.mem_singleton_self _)
    exact absurd hs List.not_mem_nil

/-- **Proposition 10.32(a), at its narrowest.** If vertex cover is NP-hard (Karp 1972; Garey, Johnson, and Stockmeyer
1976), then deciding whether some configuration within the budget has bound `0` is NP-complete, with one
term to a safeguard, its own, and two terms to a route. Budgets are in unary, so the hardness is strong. -/
theorem zero_oneTwo_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => OneTwo c ∧ LeastZero c) := by
  exact ⟨zero_inNP_of fn_oneTwo oneTwo_iff, cover_hard.of_reduces (reduces_of fn_ofCover ofCover_iff)⟩

/-- **Proposition 10.32(a).** If vertex cover is NP-hard, then deciding whether the least bound is `0` is
NP-complete. -/
theorem zero_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang LeastZero) := by
  exact ⟨zero_inNP, cover_hard.of_reduces (reduces_of fn_ofCover fun p =>
      (ofCover_iff p).trans (and_iff_right (ofCover_oneTwo p)))⟩

/-! ## 3. No ratio (Proposition 10.32(b)) -/

/-- (helper) A polynomial-time map from which a check tells whether the least bound is `0` gives P = NP. -/
theorem pEqNP_of_check (cover_hard : NPHard InPolyTime (lang HasCover)) {k : Circ → Bool} (hk : Fn k)
    (h : ∀ c, OneTwo c → (LeastZero c ↔ k c = true)) : PEqNP InPolyTime := by
  refine PEqNP.of_hard (zero_oneTwo_npComplete cover_hard).2 (inP_of (fn_oneTwo.and hk) fun c => ?_)
  rw [Bool.and_eq_true, ← oneTwo_iff]
  exact and_congr_right fun h1 => h c h1

/-- (helper) -/
theorem leastZero_iff_covered {c : Circ} {S : Finset Datum} (hS : Feasible c S)
    (h : (∃ S', Feasible c S' ∧ Covered c S') → Covered c S) : LeastZero c ↔ Covered c S := by
  exact ⟨fun ⟨S', h1, h2⟩ => h ⟨S', h1, (bound_zero_iff _ _).1 h2⟩, fun h1 => ⟨S, hS, (bound_zero_iff _ _).2 h1⟩⟩

/-- **Proposition 10.32(b).** Let a safeguard that is on set its terms to `ε = p / q`, numbers of the circumstance, with
`0 ≤ ε ≤ 1`. Let a polynomial-time map return, on every circumstance (with one term to a safeguard and two terms to a
route), a configuration within the budget whose bound is at most `K` times that of every other, for a fixed `K`
however large. If vertex cover is NP-hard, then P = NP. -/
theorem no_fixed_ratio (cover_hard : NPHard InPolyTime (lang HasCover)) (K : ℝ) {A : Circ × (ℕ × ℕ) → List Datum}
    (hA : Fn A) (hratio : ∀ (c : Circ) (p q : ℕ), OneTwo c → 0 < q → p ≤ q →
      Feasible c (A (c, p, q)).toFinset ∧ ∀ S, Feasible c S →
        bound (p / q) c (A (c, p, q)).toFinset ≤ K * bound (p / q) c S) : PEqNP InPolyTime := by
  have hin : Fn fun c : Circ => (c, ((1 : ℕ), ⌈K⌉₊ * c.1.2.length + 1)) :=
    Fn.id.pair ((Fn.const 1).pair (((Fn.const _).mul Fn.id.fst.snd.length).add (Fn.const 1)))
  refine pEqNP_of_check cover_hard (fn_covered Fn.id (hA.comp hin)) fun c hc => ?_
  have hq : (0 : ℝ) < ((⌈K⌉₊ * c.1.2.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  obtain ⟨h1, h2⟩ := hratio c 1 (⌈K⌉₊ * c.1.2.length + 1) hc (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le _))
  rw [covered_iff]
  refine leastZero_iff_covered h1 ?_
  rintro ⟨S, hS, hcov⟩
  by_contra hne
  set ε : ℝ := ((1 : ℕ) : ℝ) / ((⌈K⌉₊ * c.1.2.length + 1 : ℕ) : ℝ) with hε
  have he0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg _) hq.le
  have he1 : ε ≤ 1 := by
    rw [hε, div_le_one hq]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have h3 := one_le_bound he0 he1 hne
  have h4 := h2 S hS
  have h5 : K * bound ε c S ≤ ⌈K⌉₊ * (c.1.2.length * ε) :=
    mul_le_mul (Nat.le_ceil K) (bound_le he0 he1 hcov) (bound_nonneg he0 he1 c S) (Nat.cast_nonneg _)
  have h6 : (⌈K⌉₊ : ℝ) * (c.1.2.length * ε) < 1 := by
    rw [hε, Nat.cast_one, ← mul_assoc, mul_one_div, div_lt_one hq]
    push_cast; linarith
  linarith

/-- **Proposition 10.32(b), at `ε = 0`.** With terms set to `0`, no polynomial-time map returns a configuration within
any finite factor of the least, one that depends on the circumstance in any way included, unless P = NP. -/
theorem no_finite_ratio (cover_hard : NPHard InPolyTime (lang HasCover)) (K : Circ → ℝ) {A : Circ → List Datum} (hA : Fn A)
    (hratio : ∀ c, OneTwo c → Feasible c (A c).toFinset ∧
      ∀ S, Feasible c S → bound 0 c (A c).toFinset ≤ K c * bound 0 c S) : PEqNP InPolyTime := by
  refine pEqNP_of_check cover_hard (fn_covered Fn.id hA) fun c hc => ?_
  obtain ⟨h1, h2⟩ := hratio c hc
  rw [covered_iff]
  refine leastZero_iff_covered h1 ?_
  rintro ⟨S, hS, hcov⟩
  have h3 := h2 S hS
  rw [(bound_zero_iff c S).2 hcov, mul_zero] at h3
  exact (bound_zero_iff _ _).1 (le_antisymm h3 (bound_nonneg le_rfl zero_le_one _ _))

/-- **The advice itself (Proposition 10.32(a)).** No polynomial-time map returns a configuration of least bound within
the budget on every circumstance, numbers in unary, unless P = NP. -/
theorem no_exact (cover_hard : NPHard InPolyTime (lang HasCover)) {A : Circ → List Datum} (hA : Fn A)
    (hbest : ∀ c, OneTwo c → Feasible c (A c).toFinset ∧ ∀ S, Feasible c S → bound 0 c (A c).toFinset ≤ bound 0 c S) :
    PEqNP InPolyTime := by
  exact no_finite_ratio cover_hard (fun _ => 1) hA fun c hc => ⟨(hbest c hc).1, fun S hS => by
      rw [one_mul]; exact (hbest c hc).2 S hS⟩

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
  rw [removed, AdviseScale.oplus_removed, spans]; ring

/-- (definition) **`B` safeguards remove `B (B - 1) / 2`.** -/
def RemovesAll (p : Graph × ℕ) : Prop :=
  IsGraph p.1 ∧ ∃ S : Finset Datum, S ⊆ p.1.1.toFinset ∧ S.card ≤ p.2 ∧ (p.2 : ℝ) * (p.2 - 1) / 2 ≤ removed p.1 S

/-- (helper) -/
theorem mk_mem_offDiag {S : Finset Datum} {u v : Datum} :
    s(u, v) ∈ (S.offDiag.image fun p => s(p.1, p.2)) ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, h1, h2⟩ := Finset.mem_image.1 h
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 h1
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_offDiag.2 ⟨h1, h2, h3⟩, rfl⟩

/-- (helper) The edges within `S`, as pairs without direction. -/
theorem card_spans {G : Graph} (hG : IsGraph G) (S : Finset Datum) :
    (spans G S).card = ((spans G S).image fun e => s(e.1, e.2)).card ∧
      ((spans G S).image fun e => s(e.1, e.2)) ⊆ S.offDiag.image fun p => s(p.1, p.2) := by
  constructor
  · refine (Finset.card_image_of_injOn fun e he f hf h => ?_).symm
    have he' := List.mem_toFinset.1 (Finset.mem_filter.1 he).1
    have hf' := List.mem_toFinset.1 (Finset.mem_filter.1 hf).1
    refine hG.one_way hf' he' ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [sameEdge, h1, h2]
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 he
    exact mk_mem_offDiag.2 ⟨h2, h3, (hG.2 e (List.mem_toFinset.1 h1)).1.2.2⟩

/-- **A set of `n` vertices spans at most `n (n - 1) / 2` edges, and that many exactly when it is a clique.** -/
theorem spans_iff_clique {G : Graph} (hG : IsGraph G) (S : Finset Datum) :
    (spans G S).card ≤ S.card.choose 2 ∧
      ((spans G S).card = S.card.choose 2 ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ G.2 ∨ (v, u) ∈ G.2) := by
  obtain ⟨h1, h2⟩ := card_spans hG S
  have h3 : (S.offDiag.image fun p => s(p.1, p.2)).card = S.card.choose 2 := Sym2.card_image_offDiag S
  refine ⟨by rw [h1, ← h3]; exact Finset.card_le_card h2, ?_⟩
  rw [h1, ← h3]
  constructor
  · intro h u hu v hv huv
    have h4 := Finset.eq_of_subset_of_card_le h2 h.ge
    have h5 : s(u, v) ∈ (spans G S).image fun e => s(e.1, e.2) := by
      rw [h4]; exact mk_mem_offDiag.2 ⟨hu, hv, huv⟩
    obtain ⟨e, he, h6⟩ := Finset.mem_image.1 h5
    have he' := List.mem_toFinset.1 (Finset.mem_filter.1 he).1
    rcases Sym2.eq_iff.1 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he'
    · exact Or.inr he'
  · intro h
    refine congrArg Finset.card (Finset.Subset.antisymm h2 fun z hz => ?_)
    obtain ⟨⟨u, v⟩, h4, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.1 h4
    rcases h u hu v hv huv with h5 | h5
    · exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨List.mem_toFinset.2 h5, hu, hv⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨(v, u), Finset.mem_filter.2 ⟨List.mem_toFinset.2 h5, hv, hu⟩, Sym2.eq_swap⟩

/-- **The most that `B` safeguards remove is the number of edges of a densest subgraph on `B` vertices**, where the graph
has `B`: whatever at most `B` vertices span, some `B` vertices span as much. -/
theorem most_removed (G : Graph) {B : ℕ} (hB : B ≤ G.1.toFinset.card) {S : Finset Datum} (hS : S ⊆ G.1.toFinset)
    (hc : S.card ≤ B) : ∃ T ⊆ G.1.toFinset, T.card = B ∧ removed G S ≤ removed G T := by
  obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hS hc hB
  refine ⟨T, h2, h3, ?_⟩
  rw [removed_eq, removed_eq]
  exact_mod_cast Finset.card_le_card fun e he => by
    simp only [spans, Finset.mem_filter] at he ⊢
    exact ⟨he.1, h1 he.2.1, h1 he.2.2⟩

/-- (helper) -/
theorem reaches_iff (G : Graph) (B : ℕ) (S : Finset Datum) :
    (B : ℝ) * (B - 1) / 2 ≤ removed G S ↔ B.choose 2 ≤ (spans G S).card := by
  rw [removed_eq, ← Nat.cast_choose_two ℝ B]; exact Nat.cast_le

/-- **Asking whether `B` safeguards remove `B (B - 1) / 2` is asking for a clique of `B` vertices**, in a graph that has
`B` vertices. -/
theorem removesAll_iff {G : Graph} {B : ℕ} (hB : B ≤ G.1.length) : RemovesAll (G, B) ↔ HasClique (G, B) := by
  refine and_congr_right fun hG => ⟨?_, ?_⟩
  · rintro ⟨S, h1, h2, h3⟩
    rw [reaches_iff] at h3
    dsimp only at *
    rw [← List.toFinset_card_of_nodup hG.nodup.1] at hB
    obtain ⟨T, h4, h5, h6⟩ := most_removed G hB h1 h2
    rw [removed_eq, removed_eq, Nat.cast_le] at h6
    obtain ⟨h7, h8⟩ := spans_iff_clique hG T
    rw [h5] at h7 h8
    exact ⟨T, h4, h5, h8.1 (le_antisymm h7 (h3.trans h6))⟩
  · rintro ⟨S, h1, h2, h3⟩
    refine ⟨S, h1, h2.le, (reaches_iff _ _ _).2 ?_⟩
    dsimp only at *
    rw [← h2]
    exact ((spans_iff_clique hG S).2.2 h3).ge

/-- (definition) The check of a list of vertices for `RemovesAll`. -/
def removesAll (p : Graph × ℕ) (S : List Datum) : Bool :=
  (isGraph p.1 && ((S.all fun v => decide (v ∈ p.1.1)) && decide (S.toFinset.card ≤ p.2))) &&
    decide (p.2 * (p.2 - 1) ≤ 2 * (p.1.2.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)).length)

/-- (helper) -/
theorem removesAll_check (p : Graph × ℕ) (S : List Datum) : removesAll p S = true ↔
    IsGraph p.1 ∧ S.toFinset ⊆ p.1.1.toFinset ∧ S.toFinset.card ≤ p.2 ∧ (p.2 : ℝ) * (p.2 - 1) / 2 ≤ removed p.1 S.toFinset := by
  rw [reaches_iff]
  have h1 : (removesAll p S = true) ↔ (IsGraph p.1 ∧ S.toFinset ⊆ p.1.1.toFinset ∧ S.toFinset.card ≤ p.2) ∧
      p.2 * (p.2 - 1) ≤ 2 * (p.1.2.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)).length := by
    simp [removesAll, isGraph_iff, List.all_eq_true, Finset.subset_iff]
  rw [h1, and_assoc, and_assoc]
  refine and_congr_right fun hG => and_congr_right fun _ => and_congr_right fun _ => ?_
  have h2 : (p.1.2.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)).length = (spans p.1 S.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (hG.nodup.2.filter _), spans]
    congr 1
    ext e
    simp
  rw [h2, Nat.choose_two_right, Nat.div_le_iff_le_mul_add_pred (by norm_num)]
  have h3 : 2 ∣ p.2 * (p.2 - 1) := (Nat.even_mul_pred_self p.2).two_dvd
  omega

/-- (helper) -/
theorem fn_removesAll {α : Type} [Rep α] {f : α → Graph × ℕ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => removesAll (f x) (S x) := by
  refine ((fn_isGraph.comp hf.fst).and ((Fn.all (p := fun (v : Datum) x => decide (v ∈ (f x).1.1)) hS
    (Fn.mem Fn.id.fst (hf.comp Fn.id.snd).fst.fst)).and (hS.card.le hf.snd))).and ?_
  refine (hf.snd.mul (hf.snd.sub (Fn.const 1))).le ((Fn.const 2).mul (Fn.length ?_))
  exact Fn.filter (p := fun (e : Datum × Datum) x => decide (e.1 ∈ S x) && decide (e.2 ∈ S x)) hf.fst.snd
    ((Fn.mem Fn.id.fst.fst (hS.comp Fn.id.snd)).and (Fn.mem Fn.id.fst.snd (hS.comp Fn.id.snd)))

/-- (helper) A bound above the number of vertices goes to a graph without edges, asked for one. -/
def ofClique (p : Graph × ℕ) : Graph × ℕ := if decide (p.2 ≤ p.1.1.length) = true then p else (([], []), 2)

/-- (helper) -/
theorem ofClique_iff (p : Graph × ℕ) : HasClique p ↔ RemovesAll (ofClique p) := by
  unfold ofClique
  split_ifs with h
  · exact (removesAll_iff (of_decide_eq_true h)).symm
  · constructor
    · rintro ⟨hG, S, h1, h2, -⟩
      refine absurd (decide_eq_true ?_) h
      rw [← h2, ← List.toFinset_card_of_nodup hG.nodup.1]; exact Finset.card_le_card h1
    · rintro ⟨-, S, -, -, h3⟩
      rw [reaches_iff] at h3
      simp [spans] at h3

/-- **Proposition 10.32(c).** If clique is NP-hard (Karp 1972), then deciding whether `B` safeguards remove
`B (B - 1) / 2`, with a route `x_a ⊕ x_b` for each edge of a graph, is NP-complete. -/
theorem dense_npComplete (clique_hard : NPHard InPolyTime (lang HasClique)) : NPComplete InPolyTime (lang RemovesAll) := by
  constructor
  · refine inNP_of (cand := fun p : Graph × ℕ => p.1.1) (ver := fun q : (Graph × ℕ) × List Datum => removesAll q.1 q.2)
      Fn.id.fst.fst (fn_removesAll Fn.id.fst Fn.id.snd) ?_ ?_
    · intro p S h
      obtain ⟨h1, h2, h3, h4⟩ := (removesAll_check p S).1 h
      exact ⟨h1, _, h2, h3, h4⟩
    · rintro p ⟨hG, S, h1, h2, h3⟩
      refine ⟨_, List.filter_sublist (p := fun v => decide (v ∈ S)), (removesAll_check p _).2 ?_⟩
      rw [part_of h1]; exact ⟨hG, h1, h2, h3⟩
  · refine clique_hard.of_reduces (reduces_of ?_ ofClique_iff)
    exact Fn.ite (Fn.id.snd.le Fn.id.fst.fst.length) Fn.id (Fn.const _)

/-- **So for finding the `B` safeguards that remove the most.** If clique is NP-hard and a polynomial-time map returns
at most `B` vertices that remove as much as any do, then P = NP. -/
theorem no_densest (clique_hard : NPHard InPolyTime (lang HasClique)) {A : Graph × ℕ → List Datum} (hA : Fn A)
    (hbest : ∀ G B, IsGraph G → ((A (G, B)).toFinset ⊆ G.1.toFinset ∧ (A (G, B)).toFinset.card ≤ B) ∧
      ∀ S ⊆ G.1.toFinset, S.card ≤ B → removed G S ≤ removed G (A (G, B)).toFinset) : PEqNP InPolyTime := by
  refine PEqNP.of_hard (dense_npComplete clique_hard).2 (inP_of (fn_removesAll Fn.id hA) fun p => ?_)
  rw [removesAll_check]
  constructor
  · rintro ⟨hG, S, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := hbest p.1 p.2 hG
    exact ⟨hG, h4.1, h4.2, h3.trans (h5 S h1 h2)⟩
  · rintro ⟨hG, h1, h2, h3⟩; exact ⟨hG, _, h1, h2, h3⟩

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
  exact le_antisymm (routeVal_le le_rfl zero_le_one c S r h) (routeVal_mem le_rfl zero_le_one c S r).1

/-- **A configuration has least bound exactly when it sets a term of every route on which any safeguard sets one.** -/
theorem least_iff (c : Circ) (S : Finset Datum) : Least c S ↔ S ⊆ (names c).toFinset ∧
    ∀ r ∈ c.1.2, (∃ t ∈ r, Sets c (names c).toFinset t) → ∃ t ∈ r, Sets c S t := by
  refine and_congr_right fun hS => ⟨fun h r hr hn => ?_, fun h S' hS' => ?_⟩
  · by_contra hne
    refine absurd (h _ Finset.Subset.rfl) (not_le.2 ?_)
    refine List.sum_lt_sum _ _ (fun r' _ => ?_) ⟨r, hr, ?_⟩
    · by_cases h1 : ∃ t ∈ r', Sets c S t
      · obtain ⟨t, ht, s, hs, h2, h3⟩ := h1
        rw [routeVal_zero ⟨t, ht, s, hs, hS h2, h3⟩]; exact (routeVal_mem le_rfl zero_le_one _ _ _).1
      · rw [routeVal_one 0 c S r' h1]; exact (routeVal_mem le_rfl zero_le_one _ _ _).2
    · rw [routeVal_zero hn, routeVal_one 0 c S r hne]; exact zero_lt_one
  · refine List.sum_le_sum fun r hr => ?_
    by_cases h1 : ∃ t ∈ r, Sets c S' t
    · obtain ⟨t, ht, s, hs, h2, h3⟩ := h1
      rw [routeVal_zero (h r hr ⟨t, ht, s, hs, hS' h2, h3⟩)]; exact (routeVal_mem le_rfl zero_le_one _ _ _).1
    · rw [routeVal_one 0 c S' r h1]; exact (routeVal_mem le_rfl zero_le_one _ _ _).2

/-- (definition) The check that a list of names is a configuration of least bound within the budget. -/
def leastCost (c : Circ) (S : List Datum) : Bool :=
  feasible c S && c.1.2.all fun r => !(r.any fun t => c.1.1.any fun s => decide (s.1 ∈ names c) && decide (t ∈ s.2)) ||
    r.any fun t => c.1.1.any fun s => decide (s.1 ∈ S) && decide (t ∈ s.2)

/-- (helper) -/
theorem leastCost_iff (c : Circ) (S : List Datum) :
    leastCost c S = true ↔ Least c S.toFinset ∧ S.toFinset.card ≤ c.2 := by
  have h : ∀ (r : List Datum) (T : List Datum), (r.any fun t => c.1.1.any fun s => decide (s.1 ∈ T) && decide (t ∈ s.2)) = true ↔
      ∃ t ∈ r, Sets c T.toFinset t := by intro r T; simp [Sets, List.any_eq_true]
  rw [leastCost, Bool.and_eq_true, feasible_iff, least_iff, List.all_eq_true, Feasible]
  have h2 : (∀ r ∈ c.1.2, (!(r.any fun t => c.1.1.any fun s => decide (s.1 ∈ names c) && decide (t ∈ s.2)) ||
      r.any fun t => c.1.1.any fun s => decide (s.1 ∈ S) && decide (t ∈ s.2)) = true) ↔
      ∀ r ∈ c.1.2, (∃ t ∈ r, Sets c (names c).toFinset t) → ∃ t ∈ r, Sets c S.toFinset t := by
    refine forall₂_congr fun r _ => ?_
    rw [← h, ← h, Bool.or_eq_true, Bool.not_eq_true']
    cases r.any fun t => c.1.1.any fun s => decide (s.1 ∈ names c) && decide (t ∈ s.2) <;> simp
  rw [h2]; tauto

/-- (helper) -/
theorem fn_leastCost {α : Type} [Rep α] {f : α → Circ} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => leastCost (f x) (S x) := by
  have key : ∀ {T : α → List Datum}, Fn T → Fn fun q : List Datum × α => q.1.any fun t => (f q.2).1.1.any fun s =>
      decide (s.1 ∈ T q.2) && decide (t ∈ s.2) := by
    intro T hT
    refine Fn.any (p := fun (t : Datum) (q : List Datum × α) => (f q.2).1.1.any fun s => decide (s.1 ∈ T q.2) &&
      decide (t ∈ s.2)) Fn.id.fst ?_
    refine Fn.any (p := fun (s : Datum × List Datum) (q : Datum × (List Datum × α)) => decide (s.1 ∈ T q.2.2) &&
      decide (q.1 ∈ s.2)) (hf.comp Fn.id.snd.snd).fst.fst ?_
    exact (Fn.mem Fn.id.fst.fst (hT.comp Fn.id.snd.snd.snd)).and (Fn.mem Fn.id.snd.fst Fn.id.fst.snd)
  refine (fn_feasible hf hS).and ?_
  exact Fn.all (p := fun (r : List Datum) x => !(r.any fun t => (f x).1.1.any fun s => decide (s.1 ∈ names (f x)) &&
    decide (t ∈ s.2)) || r.any fun t => (f x).1.1.any fun s => decide (s.1 ∈ S x) && decide (t ∈ s.2)) hf.fst.snd
    ((key (fn_names hf)).not.or (key hS))

/-- (helper) -/
theorem leastCost_inNP_of {R : Circ → Prop} {k : Circ → Bool} (hk : Fn k) (hR : ∀ c, R c ↔ k c = true) :
    InNP InPolyTime (lang fun c => R c ∧ LeastCost c) := by
  refine inNP_of (cand := names) (ver := fun q : Circ × List Datum => k q.1 && leastCost q.1 q.2)
    (fn_names Fn.id) ((hk.comp Fn.id.fst).and (fn_leastCost Fn.id.fst Fn.id.snd)) ?_ ?_
  · intro c S h
    simp only [Bool.and_eq_true, leastCost_iff] at h
    exact ⟨(hR c).2 h.1, _, h.2⟩
  · rintro c ⟨h0, S, h1, h2⟩
    refine ⟨_, List.filter_sublist (p := fun v => decide (v ∈ S)), ?_⟩
    simp only [Bool.and_eq_true, leastCost_iff, part_of h1.1]
    exact ⟨(hR c).1 h0, h1, h2⟩

/-- (helper) -/
theorem fn_oneByTwo : Fn fun c : Circ => (c.1.2.all fun r => decide (r.length = 1)) &&
    c.1.2.all fun r => r.all fun t =>
      decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2) := by
  refine (Fn.all (p := fun (r : List Datum) (_ : Circ) => decide (r.length = 1)) Fn.id.fst.snd
    (Fn.id.fst.length.eqNat (Fn.const 1))).and ?_
  refine Fn.all (p := fun (r : List Datum) (c : Circ) => r.all fun t =>
      decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2)) Fn.id.fst.snd ?_
  refine Fn.all (p := fun (t : Datum) (q : List Datum × Circ) =>
      decide (((q.2.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2)) Fn.id.fst ?_
  refine Fn.eqNat (Fn.card ?_) (Fn.const 2)
  refine Fn.map (g := fun (s : Datum × List Datum) (_ : Datum × (List Datum × Circ)) => s.1) ?_ Fn.id.fst.fst
  exact Fn.filter (p := fun (s : Datum × List Datum) (q : Datum × (List Datum × Circ)) => decide (q.1 ∈ s.2))
    Fn.id.snd.snd.fst.fst (Fn.mem Fn.id.snd.fst Fn.id.fst.snd)

/-- (helper) The term of an edge. -/
def edgeName (e : Datum × Datum) : Datum := Datum.node e.1 e.2

/-- (helper) -/
theorem edgeName_inj {e f : Datum × Datum} (h : edgeName e = edgeName f) : e = f := by
  obtain ⟨h1, h2⟩ := Datum.node.inj h; exact Prod.ext h1 h2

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
  have hn : ∀ {α : Type} [Rep α] {f : α → Datum × Datum}, Fn f → Fn fun x => edgeName (f x) :=
    fun hf => hf.fst.join hf.snd
  refine Fn.ite (fn_isGraph.comp Fn.id.fst) (Fn.pair (Fn.pair ?_ ?_) Fn.id.snd) (Fn.const _)
  · refine Fn.map (g := fun (v : Datum) (p : Graph × ℕ) =>
      (v, (p.1.2.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map edgeName)) Fn.id.fst.fst (Fn.id.fst.pair ?_)
    refine Fn.map (g := fun (e : Datum × Datum) (_ : Datum × (Graph × ℕ)) => edgeName e) ?_ (hn Fn.id.fst)
    exact Fn.filter (p := fun (e : Datum × Datum) (q : Datum × (Graph × ℕ)) => decide (e.1 = q.1) || decide (e.2 = q.1))
      Fn.id.snd.fst.snd ((Fn.eqTree Fn.id.fst.fst Fn.id.snd.fst).or (Fn.eqTree Fn.id.fst.snd Fn.id.snd.fst))
  · exact Fn.map (g := fun (e : Datum × Datum) (_ : Graph × ℕ) => [edgeName e]) Fn.id.fst.snd (hn Fn.id.fst).single

/-- (helper) -/
theorem ofCoverEdges_iff (p : Graph × ℕ) :
    OneByTwo (ofCoverEdges p) ∧ (HasCover p ↔ LeastCost (ofCoverEdges p)) := by
  obtain ⟨G, k⟩ := p
  by_cases hG : IsGraph G
  · have h0 : ofCoverEdges (G, k) = ((G.1.map fun v => (v, (G.2.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map
        edgeName), G.2.map fun e => [edgeName e]), k) := by
      unfold ofCoverEdges; exact ite_eq_left ((isGraph_iff G).2 hG)
    have hmem : ∀ e ∈ G.2, ∀ v, edgeName e ∈ (G.2.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map edgeName ↔
        e.1 = v ∨ e.2 = v := by
      intro e he v
      constructor
      · intro h
        obtain ⟨f, hf, h1⟩ := List.mem_map.1 h
        rw [edgeName_inj h1] at hf
        simpa using (List.mem_filter.1 hf).2
      · intro h; exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using h⟩, rfl⟩
    have hn : names (ofCoverEdges (G, k)) = G.1 := by rw [h0]; simp [names, Function.comp_def]
    have hs : ∀ S, S ⊆ G.1.toFinset → ∀ e ∈ G.2, (Sets (ofCoverEdges (G, k)) S (edgeName e) ↔ e.1 ∈ S ∨ e.2 ∈ S) := by
      intro S hS e he
      rw [h0]
      constructor
      · rintro ⟨s, hs, h1, h2⟩
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hs
        rcases (hmem e he v).1 h2 with rfl | rfl
        · exact Or.inl h1
        · exact Or.inr h1
      · have key : ∀ v ∈ S, e.1 = v ∨ e.2 = v → Sets ((G.1.map fun v => (v, (G.2.filter fun e => decide (e.1 = v) ||
            decide (e.2 = v)).map edgeName), G.2.map fun e => [edgeName e]), k) S (edgeName e) := fun v hv h =>
          ⟨_, List.mem_map.2 ⟨v, List.mem_toFinset.1 (hS hv), rfl⟩, hv, (hmem e he v).2 h⟩
        rintro (h | h)
        · exact key _ h (Or.inl rfl)
        · exact key _ h (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · have h1 : (ofCoverEdges (G, k)).1.2 = G.2.map fun e => [edgeName e] := by rw [h0]
      have h2 : (ofCoverEdges (G, k)).1.1 = G.1.map fun v => (v, (G.2.filter fun e => decide (e.1 = v) ||
          decide (e.2 = v)).map edgeName) := by rw [h0]
      unfold OneByTwo
      rw [h1, h2]
      constructor
      · intro r hr; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr; rfl
      · intro r hr t ht
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        rw [List.mem_singleton.1 ht]
        obtain ⟨⟨h3, h4, h5⟩, -⟩ := hG.2 e he
        rw [← Finset.card_pair h5]
        congr 1
        ext v
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨s, ⟨⟨u, -, rfl⟩, h6⟩, rfl⟩
          rcases (hmem e he u).1 (of_decide_eq_true h6) with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (rfl | rfl)
          · exact ⟨_, ⟨⟨_, h3, rfl⟩, decide_eq_true ((hmem e he _).2 (Or.inl rfl))⟩, rfl⟩
          · exact ⟨_, ⟨⟨_, h4, rfl⟩, decide_eq_true ((hmem e he _).2 (Or.inr rfl))⟩, rfl⟩
    · have h1 : (ofCoverEdges (G, k)).1.2 = G.2.map fun e => [edgeName e] := by rw [h0]
      have h2 : (ofCoverEdges (G, k)).2 = k := by rw [h0]
      have hl : ∀ S, Least (ofCoverEdges (G, k)) S ↔ S ⊆ G.1.toFinset ∧ ∀ e ∈ G.2, e.1 ∈ S ∨ e.2 ∈ S := by
        intro S
        rw [least_iff, hn, h1]
        refine and_congr_right fun hS => ?_
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_singleton,
          exists_eq_left, forall_eq]
        refine forall₂_congr fun e he => ?_
        rw [hs _ Finset.Subset.rfl e he, hs S hS e he]
        exact ⟨fun h => h (Or.inl (List.mem_toFinset.2 (hG.2 e he).1.1)), fun h _ => h⟩
      constructor
      · rintro ⟨-, S, h3, h4, h5⟩; exact ⟨S, (hl S).2 ⟨h3, h5⟩, by rw [h2]; exact h4⟩
      · rintro ⟨S, h3, h4⟩
        rw [h2] at h4
        exact ⟨hG, S, ((hl S).1 h3).1, h4, ((hl S).1 h3).2⟩
  · have h0 : ofCoverEdges (G, k) = (([(Datum.leaf, [Datum.leaf]), (Datum.yes, [Datum.leaf])], [[Datum.leaf]]), 0) := by
      unfold ofCoverEdges; exact ite_eq_right fun h => hG ((isGraph_iff G).1 h)
    rw [h0]
    refine ⟨?_, fun h => absurd h.1 hG, ?_⟩
    · unfold OneByTwo; decide
    · rintro ⟨S, h1, h2⟩
      have h3 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h2)
      subst h3
      obtain ⟨t, -, s, -, h4, -⟩ := ((least_iff _ _).1 h1).2 _ (List.mem_singleton_self _)
        ⟨Datum.leaf, List.mem_singleton_self _, (Datum.leaf, [Datum.leaf]), List.mem_cons_self, by simp [names],
          List.mem_singleton_self _⟩
      exact absurd h4 (Finset.notMem_empty _)

/-- **Proposition 10.32(d), at its narrowest.** If vertex cover is NP-hard, then deciding whether some configuration of
least bound costs at most `B` is NP-complete, with one term to a route and each term set by exactly two
safeguards. -/
theorem leastCost_two_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) :
    NPComplete InPolyTime (lang fun c => OneByTwo c ∧ LeastCost c) := by
  exact ⟨leastCost_inNP_of fn_oneByTwo fun c => by simp only [OneByTwo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff],
      cover_hard.of_reduces (reduces_of fn_ofCoverEdges fun p =>
        ((ofCoverEdges_iff p).2.trans (and_iff_right (ofCoverEdges_iff p).1).symm))⟩

/-- **Proposition 10.32(d).** The same with no restriction on the circumstance. -/
theorem leastCost_npComplete (cover_hard : NPHard InPolyTime (lang HasCover)) : NPComplete InPolyTime (lang LeastCost) := by
  refine ⟨?_, cover_hard.of_reduces (reduces_of fn_ofCoverEdges fun p => (ofCoverEdges_iff p).2)⟩
  have h := leastCost_inNP_of (R := fun _ => True) (Fn.const true) (fun _ => by simp)
  simpa only [true_and] using h

/-- **To find a least-cost configuration of least bound is NP-hard too (Proposition 10.32(d)).** If vertex cover is
NP-hard and a polynomial-time map returns one on every circumstance with one term to a route and two safeguards to a
term, then P = NP. -/
theorem no_least_cost (cover_hard : NPHard InPolyTime (lang HasCover)) {A : Circ → List Datum} (hA : Fn A)
    (hbest : ∀ c, OneByTwo c → Least c (A c).toFinset ∧ ∀ S, Least c S → (A c).toFinset.card ≤ S.card) :
    PEqNP InPolyTime := by
  refine PEqNP.of_hard (leastCost_two_npComplete cover_hard).2 (inP_of (fn_oneByTwo.and (fn_leastCost Fn.id hA)) fun c => ?_)
  rw [Bool.and_eq_true, leastCost_iff]
  have h : OneByTwo c ↔ ((c.1.2.all fun r => decide (r.length = 1)) && c.1.2.all fun r => r.all fun t =>
      decide (((c.1.1.filter fun s => decide (t ∈ s.2)).map fun s => s.1).toFinset.card = 2)) = true := by
    simp only [OneByTwo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  rw [← h]
  refine and_congr_right fun h1 => ⟨?_, fun h2 => ⟨_, h2⟩⟩
  rintro ⟨S, h2, h3⟩
  exact ⟨(hbest c h1).1, ((hbest c h1).2 S h2).trans h3⟩

end Veil.AdviceNP
