/-
veil: how hard a computation is, part 2: the textbook problems, stated in Lean (for Propositions 4.4, 10.32, and
10.33). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/HardProblems.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- **A vertex cover is Mathlib's.** -/
theorem hasCover_iff (G : Graph) (k : ℕ) :
    HasCover (G, k) ↔ IsGraph G ∧ ∃ S : Finset {v // v ∈ G.1}, S.card ≤ k ∧ (simple G).IsVertexCover S := by
  sorry

/-- **A clique is Mathlib's.** -/
theorem hasClique_iff (G : Graph) (k : ℕ) :
    HasClique (G, k) ↔ IsGraph G ∧ ∃ S : Finset {v // v ∈ G.1}, (simple G).IsNClique k S := by
  sorry

/-! ## 4. Checking a graph -/

/-- (definition) The check that a pair of lists is a graph. -/
def isGraph (G : Graph) : Bool :=
  (G.1.all fun v => decide ((G.1.filter fun u => decide (u = v)).length ≤ 1)) &&
    G.2.all fun e => (decide (e.1 ∈ G.1) && (decide (e.2 ∈ G.1) && !decide (e.1 = e.2))) &&
      decide ((G.2.filter fun f => sameEdge f e).length ≤ 1)

/-- (helper) -/
theorem isGraph_iff (G : Graph) : isGraph G = true ↔ IsGraph G := by
  sorry

/-- **Whether a pair of lists is a graph is checked in polynomial time.** -/
theorem fn_isGraph : Fn isGraph := by
  sorry

/-- (helper) A graph's lists have no item twice. -/
theorem IsGraph.nodup {G : Graph} (h : IsGraph G) : G.1.Nodup ∧ G.2.Nodup := by
  sorry

/-- (helper) An edge is not listed in both directions. -/
theorem IsGraph.one_way {G : Graph} (h : IsGraph G) {e f : Datum × Datum} (he : e ∈ G.2) (hf : f ∈ G.2)
    (hs : sameEdge f e = true) : f = e := by
  sorry

/-! ## 5. The hard problems are in NP -/

/-- **3-satisfiability is in NP**: the variables that are true are the certificate. So its hardness is its
completeness. -/
theorem threeSat_inNP : InNP InPolyTime (lang ThreeSat) := by
  sorry

end Veil.HardProblems
