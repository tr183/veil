/-
veil: how hard a computation is, part 2: the textbook problems, stated in Lean (for Propositions 4.4, 10.32, and
10.33). PROOFS, 24 December 2026.
The statements are those of statements/HardProblems_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.PolyTime

/-!
# Veil.HardProblems: 3-satisfiability, 3-coloring, vertex cover, clique, and 2-satisfiability

The problems whose hardness the paper cites, as properties of values that trees are read as (`Veil.PolyTime.Rep`).
Names of variables and vertices are arbitrary trees. **Nothing here says that a problem is hard.** Where a later
theorem needs that, it has a premise of the form `NPHard C (lang ThreeSat)`, and the premise is a textbook theorem:

* `NPHard C (lang ThreeSat)`: satisfiability with at most three literals a clause (Cook 1971; Karp 1972);
* `NPHard C (lang ThreeColorable)`: 3-coloring of a graph (Garey, Johnson, and Stockmeyer 1976);
* `NPHard C (lang HasCover)`: vertex cover (Karp 1972, "node cover"; Garey, Johnson, and Stockmeyer 1976);
* `NPHard C (lang HasClique)`: clique (Karp 1972);
* `InP C (lang TwoSat)`: satisfiability with at most two literals a clause is in P (Krom 1967; Aspvall, Plass, and
  Tarjan 1979).

A graph is a list of vertices, none twice, and a list of edges, each between two different vertices of the list and
none twice, in either direction (`IsGraph`); `simple` is the graph of Mathlib that it stands for, and
`threeColorable_iff`, `hasCover_iff`, and `hasClique_iff` say that the three problems are Mathlib's own notions of a
coloring, a vertex cover, and a clique on that graph. The bounds of the last two are in unary, as the vertices are
listed one by one.
-/

open Veil.PolyTime

namespace Veil.HardProblems

/-! ## 1. Formulas -/

/-- (definition) A formula: a list of clauses, a clause a list of literals, a literal a variable's name and its sign. -/
abbrev Formula : Type := List (List (Datum × Bool))

/-- (definition) An assignment makes a literal of every clause true. -/
def Satisfiable (φ : Formula) : Prop := ∃ σ : Datum → Bool, ∀ C ∈ φ, ∃ l ∈ C, σ l.1 = l.2

/-- (definition) **3-satisfiability**: at most three literals a clause, and satisfiable. -/
def ThreeSat (φ : Formula) : Prop := (∀ C ∈ φ, C.length ≤ 3) ∧ Satisfiable φ

/-- (definition) **2-satisfiability**: at most two literals a clause, and satisfiable. -/
def TwoSat (φ : Formula) : Prop := (∀ C ∈ φ, C.length ≤ 2) ∧ Satisfiable φ

/-! ## 2. Graphs -/

/-- (definition) A list of vertices and a list of edges. -/
abbrev Graph : Type := List Datum × List (Datum × Datum)

/-- (definition) The same edge, in one direction or the other. -/
def sameEdge (e f : Datum × Datum) : Bool :=
  (decide (e.1 = f.1) && decide (e.2 = f.2)) || (decide (e.1 = f.2) && decide (e.2 = f.1))

/-- (definition) A simple graph: no vertex listed twice; each edge between two different vertices of the list; and no
edge listed twice, in either direction. -/
def IsGraph (G : Graph) : Prop :=
  (∀ v ∈ G.1, (G.1.filter fun u => decide (u = v)).length ≤ 1) ∧
    ∀ e ∈ G.2, (e.1 ∈ G.1 ∧ e.2 ∈ G.1 ∧ e.1 ≠ e.2) ∧ (G.2.filter fun f => sameEdge f e).length ≤ 1

/-- (definition) **3-coloring**: a graph whose vertices take three colors, the two ends of an edge never the same. -/
def ThreeColorable (G : Graph) : Prop := IsGraph G ∧ ∃ c : Datum → Fin 3, ∀ e ∈ G.2, c e.1 ≠ c e.2

/-- (definition) **Vertex cover**: a graph with a set of at most `k` vertices that has an end of every edge. -/
def HasCover (p : Graph × ℕ) : Prop :=
  IsGraph p.1 ∧ ∃ S : Finset Datum, S ⊆ p.1.1.toFinset ∧ S.card ≤ p.2 ∧ ∀ e ∈ p.1.2, e.1 ∈ S ∨ e.2 ∈ S

/-- (definition) **Clique**: a graph with `k` vertices, every two of them joined by an edge. -/
def HasClique (p : Graph × ℕ) : Prop :=
  IsGraph p.1 ∧ ∃ S : Finset Datum, S ⊆ p.1.1.toFinset ∧ S.card = p.2 ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ p.1.2 ∨ (v, u) ∈ p.1.2

/-! ## 3. The same notions on Mathlib's graphs -/

/-- (definition) The simple graph of Mathlib that a pair of lists stands for, on the vertices of the list. -/
def simple (G : Graph) : SimpleGraph {v // v ∈ G.1} where
  Adj u v := u ≠ v ∧ ((u.1, v.1) ∈ G.2 ∨ (v.1, u.1) ∈ G.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **3-coloring is Mathlib's.** -/
theorem threeColorable_iff (G : Graph) : ThreeColorable G ↔ IsGraph G ∧ (simple G).Colorable 3 := by
  refine and_congr_right fun hG => ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => c v.1) fun {u v} h => ?_⟩
    rcases h.2 with h | h
    · exact hc _ h
    · exact (hc _ h).symm
  · rintro ⟨C⟩
    refine ⟨fun v => if h : v ∈ G.1 then C ⟨v, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hG.2 e he
    simp only [h1, h2, dite_true]
    exact C.valid ⟨fun h => h3 (congrArg Subtype.val h), Or.inl he⟩

/-- **A vertex cover is Mathlib's.** -/
theorem hasCover_iff (G : Graph) (k : ℕ) :
    HasCover (G, k) ↔ IsGraph G ∧ ∃ S : Finset {v // v ∈ G.1}, S.card ≤ k ∧ (simple G).IsVertexCover S := by
  classical
  refine and_congr_right fun hG => ⟨?_, ?_⟩
  · rintro ⟨S, hS, hk, hc⟩
    have hm : ∀ v : {v // v ∈ G.1}, v ∈ S.subtype (fun v => v ∈ G.1) ↔ v.1 ∈ S := fun v => Finset.mem_subtype
    refine ⟨S.subtype _, ?_, fun u v h => ?_⟩
    · rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans hk
    · simp only [Finset.mem_coe, hm]
      rcases h.2 with h | h
      · exact hc _ h
      · exact (hc _ h).symm
  · rintro ⟨S, hk, hc⟩
    refine ⟨S.map (Function.Embedding.subtype _), fun v hv => ?_, by rwa [Finset.card_map], fun e he => ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
      exact List.mem_toFinset.2 u.2
    · obtain ⟨⟨h1, h2, h3⟩, -⟩ := hG.2 e he
      have h := hc (v := ⟨e.1, h1⟩) (w := ⟨e.2, h2⟩) ⟨fun h => h3 (congrArg Subtype.val h), Or.inl he⟩
      rcases h with h | h
      · exact Or.inl (Finset.mem_map.2 ⟨_, h, rfl⟩)
      · exact Or.inr (Finset.mem_map.2 ⟨_, h, rfl⟩)

/-- **A clique is Mathlib's.** -/
theorem hasClique_iff (G : Graph) (k : ℕ) :
    HasClique (G, k) ↔ IsGraph G ∧ ∃ S : Finset {v // v ∈ G.1}, (simple G).IsNClique k S := by
  classical
  refine and_congr_right fun hG => ⟨?_, ?_⟩
  · rintro ⟨S, hS, hk, hc⟩
    have hm : ∀ v : {v // v ∈ G.1}, v ∈ S.subtype (fun v => v ∈ G.1) ↔ v.1 ∈ S := fun v => Finset.mem_subtype
    refine ⟨S.subtype _, ⟨fun u hu v hv huv => ?_, ?_⟩⟩
    · exact ⟨huv, hc _ ((hm u).1 hu) _ ((hm v).1 hv) fun h => huv (Subtype.ext h)⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv => List.mem_toFinset.1 (hS hv), hk]
  · rintro ⟨S, hc, hk⟩
    refine ⟨S.map (Function.Embedding.subtype _), fun v hv => ?_, by rw [Finset.card_map]; exact hk, ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
      exact List.mem_toFinset.2 u.2
    · intro u hu v hv huv
      obtain ⟨u, hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
      exact (hc hu' hv' fun h => huv (congrArg Subtype.val h)).2

/-! ## 4. Checking a graph -/

/-- (definition) The check that a pair of lists is a graph. -/
def isGraph (G : Graph) : Bool :=
  (G.1.all fun v => decide ((G.1.filter fun u => decide (u = v)).length ≤ 1)) &&
    G.2.all fun e => (decide (e.1 ∈ G.1) && (decide (e.2 ∈ G.1) && !decide (e.1 = e.2))) &&
      decide ((G.2.filter fun f => sameEdge f e).length ≤ 1)

/-- (helper) -/
theorem isGraph_iff (G : Graph) : isGraph G = true ↔ IsGraph G := by
  simp [isGraph, IsGraph, List.all_eq_true]

/-- **Whether a pair of lists is a graph is checked in polynomial time.** -/
theorem fn_isGraph : Fn isGraph := by
  refine Fn.and ?_ ?_
  · refine Fn.all (p := fun v (G : Graph) => decide ((G.1.filter fun u => decide (u = v)).length ≤ 1)) Fn.id.fst ?_
    refine Fn.le (Fn.length ?_) (Fn.const 1)
    exact Fn.filter (p := fun u (q : Datum × Graph) => decide (u = q.1)) Fn.id.snd.fst
      (Fn.eqTree Fn.id.fst Fn.id.snd.fst)
  · refine Fn.all (p := fun e (G : Graph) => (decide (e.1 ∈ G.1) && (decide (e.2 ∈ G.1) && !decide (e.1 = e.2))) &&
      decide ((G.2.filter fun f => sameEdge f e).length ≤ 1)) Fn.id.snd ?_
    refine Fn.and (Fn.and (Fn.mem Fn.id.fst.fst Fn.id.snd.fst) (Fn.and (Fn.mem Fn.id.fst.snd Fn.id.snd.fst)
      (Fn.not (Fn.eqTree Fn.id.fst.fst Fn.id.fst.snd)))) (Fn.le (Fn.length ?_) (Fn.const 1))
    refine Fn.filter (p := fun f (q : (Datum × Datum) × Graph) => sameEdge f q.1) Fn.id.snd.snd ?_
    exact Fn.or (Fn.and (Fn.eqTree Fn.id.fst.fst Fn.id.snd.fst.fst) (Fn.eqTree Fn.id.fst.snd Fn.id.snd.fst.snd))
      (Fn.and (Fn.eqTree Fn.id.fst.fst Fn.id.snd.fst.snd) (Fn.eqTree Fn.id.fst.snd Fn.id.snd.fst.fst))

/-- (helper) A graph's lists have no item twice. -/
theorem IsGraph.nodup {G : Graph} (h : IsGraph G) : G.1.Nodup ∧ G.2.Nodup := by
  constructor
  · rw [List.nodup_iff_count_le_one]
    intro v
    by_cases hv : v ∈ G.1
    · have := h.1 v hv
      rwa [List.count, List.countP_eq_length_filter]
    · rw [List.count_eq_zero_of_not_mem hv]; exact Nat.zero_le _
  · rw [List.nodup_iff_count_le_one]
    intro e
    by_cases he : e ∈ G.2
    · refine le_trans ?_ (h.2 e he).2
      rw [List.count, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun f _ hf => ?_
      simp only [beq_iff_eq] at hf
      simp [sameEdge, hf]
    · rw [List.count_eq_zero_of_not_mem he]; exact Nat.zero_le _

/-- (helper) An edge is not listed in both directions. -/
theorem IsGraph.one_way {G : Graph} (h : IsGraph G) {e f : Datum × Datum} (he : e ∈ G.2) (hf : f ∈ G.2)
    (hs : sameEdge f e = true) : f = e := by
  by_contra hne
  have h1 := (h.2 e he).2
  have h2 : ({e, f} : Finset (Datum × Datum)) ⊆ (G.2.filter fun f => sameEdge f e).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [he, sameEdge]
    · simp [hf, hs]
  have h3 := (Finset.card_le_card h2).trans (List.toFinset_card_le _)
  rw [Finset.card_pair (Ne.symm hne)] at h3
  omega

/-! ## 5. The hard problems are in NP -/

/-- **3-satisfiability is in NP**: the variables that are true are the certificate. So its hardness is its
completeness. -/
theorem threeSat_inNP : InNP InPolyTime (lang ThreeSat) := by
  refine inNP_of (cand := fun φ : Formula => φ.flatMap fun C : List (Datum × Bool) => C.map fun l : Datum × Bool => l.1)
    (ver := fun p : Formula × List Datum => (p.1.all fun C => decide (C.length ≤ 3)) &&
      p.1.all fun C => C.any fun l => decide (decide (l.1 ∈ p.2) = l.2)) ?_ ?_ ?_ ?_
  · exact Fn.flatMap (g := fun (C : List (Datum × Bool)) (_ : Formula) => C.map fun l => l.1) Fn.id
      (Fn.map (g := fun (l : Datum × Bool) (_ : List (Datum × Bool) × Formula) => l.1) Fn.id.fst Fn.id.fst.fst)
  · refine Fn.and (Fn.all (p := fun (C : List (Datum × Bool)) (_ : Formula × List Datum) => decide (C.length ≤ 3)) Fn.id.fst (Fn.le Fn.id.fst.length (Fn.const 3))) ?_
    refine Fn.all (p := fun (C : List (Datum × Bool)) (q : Formula × List Datum) => C.any fun l => decide (decide (l.1 ∈ q.2) = l.2))
      Fn.id.fst ?_
    exact Fn.any (p := fun (l : Datum × Bool) (q : List (Datum × Bool) × (Formula × List Datum)) =>
      decide (decide (l.1 ∈ q.2.2) = l.2)) Fn.id.fst
      (Fn.eqBool (Fn.mem Fn.id.fst.fst Fn.id.snd.snd.snd) Fn.id.fst.snd)
  · intro φ S h
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_iff] at h
    exact ⟨h.1, fun v => decide (v ∈ S), h.2⟩
  · rintro φ ⟨h3, σ, hσ⟩
    refine ⟨_, List.filter_sublist (p := σ), ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_iff]
    refine ⟨h3, fun C hC => ?_⟩
    obtain ⟨l, hl, h⟩ := hσ C hC
    refine ⟨l, hl, ?_⟩
    have h1 : l.1 ∈ φ.flatMap fun C => C.map fun l => l.1 :=
      List.mem_flatMap.2 ⟨C, hC, List.mem_map.2 ⟨l, hl, rfl⟩⟩
    rw [← h]
    simp only [List.mem_filter, h1, true_and, Bool.decide_eq_true]

end Veil.HardProblems
