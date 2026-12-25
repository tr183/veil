/-
veil: how hard the advice is, part 5: controls for `Veil.AdviceNP`, `Veil.AdviceNPSearch`, and `Veil.AdviceNPReadOnce`
(Proposition 10.32). PROOFS, 24 December 2026.
The statements are those of statements/AdviceNPControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceNPTools
import Veil.AdviceNP
import Veil.AdviceNPSearch
import Veil.AdviceNPReadOnce

/-!
# Veil.AdviceNPControls: what the hardness of the advice rests on

1. *The definitions are not empty.* `empty_not_hard`: not every problem is NP-hard. `no_answer_not_hard`: a search without right
   answers is not NP-hard. `any_answer_not_hard`: nor is one in which every answer is right, unless P = NP.
2. *The premises on an algorithm can be met*, by a map that need not be fast: `advice_by_search`.
3. *P ≠ NP is needed*: `pEqNP_decides`.
4. *What makes the advice hard.* `no_budget_easy`: a budget that pays for every safeguard puts the question in P.
   `fixed_epsilon_easy`: with an `ε > 0` fixed once for all circumstances, doing nothing is within the factor `1 / ε²`, so part (b) needs
   an `ε` that the circumstance gives.
5. *The maps.* `graph_check_needed`: without the check that the lists are a graph, the map from vertex cover would be wrong.
   `clique_needs_vertices`: part (c)'s "asking whether it reaches `B (B - 1) / 2` is asking for a clique" fails for a graph
   without `B` vertices, at `B = 1`.
6. *Read-once routes.* `readOnce_example`: a route to which the theorem applies, and its answer. `either_needs_chances`: with `⊕` taken
   of a value above `1` the program gives a value that is not the least.
-/

open Veil.PolyTime Veil.HardProblems Veil.AdviceNPTools Veil.AdviceNP Veil.AdviceNPSearch Veil.AdviceNPReadOnce

namespace Veil.AdviceNPControls

/-! ## 1. The definitions are not empty -/

/-- (helper) A problem whose answer is always yes is in NP. -/
theorem univ_inNP : InNP InPolyTime Set.univ := by
  exact inNP_of_inP ⟨_, InPolyTime.const Datum.yes, fun x => ⟨fun _ => rfl, fun h => absurd (Set.mem_univ x) h⟩⟩

/-- **Not every problem is NP-hard**: the one whose answer is always no is not. -/
theorem empty_not_hard : ¬ NPHard InPolyTime ∅ := by
  intro h
  obtain ⟨f, -, h1⟩ := h _ univ_inNP
  exact (h1 Datum.leaf).1 (Set.mem_univ _)

/-- **A search without right answers is not NP-hard.** So `SearchHard` does not hold for want of answers. -/
theorem no_answer_not_hard (D : Set Datum) : ¬ SearchHard D fun _ _ => False := by
  intro h
  obtain ⟨g, k, -, -, h1⟩ := h _ univ_inNP
  exact (h1 Datum.leaf).2.1.choose_spec

/-- **A search in which every answer is right is not NP-hard, unless P = NP.** -/
theorem any_answer_not_hard (h : SearchHard Set.univ fun _ _ => True) : PEqNP InPolyTime := by
  exact h.pEqNP InPolyTime.id fun _ _ => trivial

/-! ## 2. The premises can be met, and P ≠ NP is needed -/

/-- **Some map gives the advice on every circumstance**, so within every factor `K ≥ 1` of the least: what fails, unless P = NP, is that
it be made in polynomial time. -/
theorem advice_by_search : ∃ F : Datum → Datum, ∀ x, IsAdvice (read x) (read (F x) : List Datum).toFinset := by
  have h : ∀ x : Datum, ∃ y, IsAdvice (read x) (read y : List Datum).toFinset := fun x => by
    obtain ⟨S, hS⟩ := exists_advice (read x)
    obtain ⟨y, hy⟩ := Rep.onto S.toList
    exact ⟨y, by rw [hy, Finset.toList_toFinset]; exact hS⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

/-- **If P = NP, the question of part (a) is in P.** So the hardness says no more than that. -/
theorem pEqNP_decides (h : PEqNP InPolyTime) : InP InPolyTime (lang WLeastZero) := by
  exact h _ wzero_inNP

/-! ## 3. What makes the advice hard -/

/-- **Without a budget that binds the question is in P**: where the budget pays for every safeguard, one looks at all of them on. -/
theorem no_budget_easy : InP InPolyTime (lang fun c : Circ => (names c).length ≤ c.2 ∧ LeastZero c) := by
  refine inP_of (((fn_names Fn.id).length.le Fn.id.snd).and (fn_covered Fn.id (fn_names Fn.id))) fun c => ?_
  rw [Bool.and_eq_true, decide_eq_true_iff, covered_iff]
  refine and_congr_right fun h => ⟨?_, fun h1 => ⟨_, ⟨Finset.Subset.rfl, (List.toFinset_card_le _).trans h⟩, (bound_zero_iff _ _).2 h1⟩⟩
  rintro ⟨S, hS, h1⟩ r hr
  obtain ⟨t, ht, s, hs, h2, h3⟩ := (bound_zero_iff _ _).1 h1 r hr
  exact ⟨t, ht, s, hs, hS.1 h2, h3⟩

/-- **With one `ε > 0` for every circumstance a fixed factor is easy (control for part (b)).** On routes of two terms, no safeguard at all
is within the factor `1 / ε ^ 2` of every configuration. So the numbers of `ε` must come with the circumstance. -/
theorem fixed_epsilon_easy {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ A : Circ → List Datum, Fn A ∧ ∀ c, OneTwo c →
    Feasible c (A c).toFinset ∧ ∀ S, Feasible c S → bound ε c (A c).toFinset ≤ 1 / ε ^ 2 * bound ε c S := by
  refine ⟨fun _ => [], Fn.const [], fun c hc => ⟨⟨by simp, by simp⟩, fun S _ => ?_⟩⟩
  have h2 : ∀ r ∈ c.1.2, routeVal ε c ([] : List Datum).toFinset r ≤ 1 / ε ^ 2 * routeVal ε c S r := by
    intro r hr
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (hc.2.2 r hr).1
    have ht : ∀ t, ε ≤ term ε c S t := fun t => by unfold term; split_ifs <;> [exact le_rfl; exact h1]
    have h3 : ε ^ 2 ≤ routeVal ε c S [a, b] := by
      simp only [routeVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      nlinarith [ht a, ht b, mul_le_mul (ht a) (ht b) h0.le (h0.le.trans (ht a))]
    refine (routeVal_mem h0.le h1 c _ _).2.trans ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  unfold bound
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum h2

/-! ## 4. The maps -/

/-- **The map from vertex cover must check that it is given a graph.** One vertex with an edge to itself is no graph, so the answer for
vertex cover is no; the circumstance of its lists, unchecked, has a configuration of bound `0`. -/
theorem graph_check_needed : ¬ HasCover (([Datum.leaf], [(Datum.leaf, Datum.leaf)]), 1) ∧
    LeastZero (([(Datum.leaf, [Datum.leaf])], [[Datum.leaf, Datum.leaf]]), 1) := by
  constructor
  · rintro ⟨h, -⟩; exact (h.2 _ (List.mem_singleton_self _)).1.2.2 rfl
  · refine ⟨{Datum.leaf}, ⟨by simp [names], by simp⟩, (bound_zero_iff _ _).2 fun r hr => ?_⟩
    rw [List.mem_singleton.1 hr]
    exact ⟨Datum.leaf, List.mem_cons_self, _, List.mem_singleton_self _, Finset.mem_singleton_self _, List.mem_singleton_self _⟩

/-- **Part (c)'s last sentence needs `B` vertices.** In the graph with none, one safeguard removes `1 (1 - 1) / 2 = 0`, and there is no
clique of one vertex. -/
theorem clique_needs_vertices : RemovesAll (([], []), 1) ∧ ¬ HasClique (([], []), 1) := by
  constructor
  · exact ⟨⟨by simp, by simp⟩, ∅, by simp, by simp, by simp [removed]⟩
  · rintro ⟨-, S, h1, h2, -⟩
    have h3 := Finset.card_le_card h1
    simp only [List.toFinset_nil, Finset.card_empty] at h3
    dsimp only at h2
    omega

/-! ## 5. Read-once routes -/

/-- (definition) The fraction `p / q`. -/
def frac (p q : ℕ) : Val := (⟨p⟩, ⟨q⟩)

/-- (definition) Two terms at `1/2`, multiplied; a level of cost `1` takes the first to `1/4`, the second to `1/8`. -/
def twoTerms : RO := .node .times (.leaf Datum.leaf (frac 1 2) [(1, frac 1 4)]) (.leaf Datum.yes (frac 1 2) [(1, frac 1 8)])

/-- **The theorem on read-once routes applies, and its answer is what one expects**: `1/4`, `1/16`, `1/32` within `0`, `1`, `2`. -/
theorem readOnce_example : twoTerms.route.Once ∧ Proper twoTerms ∧ (answer (twoTerms, 2)).map toRat = [1 / 4, 1 / 16, 1 / 32] := by
  refine ⟨⟨trivial, trivial, ?_⟩, ⟨trivial, trivial, fun h => by cases h⟩, by decide +kernel⟩
  simp [RO.route, Veil.StepCounts.Route.terms, Datum.yes]

/-- (definition) `x ⊕ y` with `x` at `2` and `y` at `1`, or `0` at no cost. -/
def notChance : RO := .node .either (.leaf Datum.leaf (frac 2 1) []) (.leaf Datum.yes (frac 1 1) [(0, frac 0 1)])

/-- **`⊕` must be taken of chances (control for `Proper`).** Within the budget `0` the route reaches `1`, and the program gives `2`. -/
theorem either_needs_chances : Veil.AdviceNPReadOnce.Reach notChance 0 1 ∧ (answer (notChance, 0)).map toRat = [2] := by
  refine ⟨⟨0, 2, 0, 1, Or.inl ⟨rfl, ?_⟩, Or.inl ⟨rfl, ?_⟩, rfl, ?_⟩, by decide +kernel⟩
  · norm_num [toRat, den, frac]
  · norm_num [toRat, den, frac]
  · norm_num [Op.fn]

end Veil.AdviceNPControls
