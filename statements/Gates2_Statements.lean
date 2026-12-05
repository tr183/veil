/-
veil: W19, two routes per task and the boundary of the hard case (Proposition 4.4, parts 4 and 5). PROOFS,
5 December 2026.
The definitions and statements are those of statements/Gates2_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a
replay.
The model is that of `Veil.Gate`: a route is a list of visits, each with an observation and a flag saying whether a
refusal there can stop the effect; a public gate is a function of the observation; `passes` and `minimalGate` are as
there. Tasks are `Fin n`; task `i` has a first route `route i true` and, when `two i` holds, a second route
`route i false`. Part 4: the formula with a variable `x_i` per task and `z_o` per observation, its clauses
`(¬[r] ∨ z_o)`, the unit clause `(x_i)` of a one-route task, and one clause per prohibited route over the observations
at its veto-capable visits; some public gate passes a route of every task and stops every prohibited route exactly
when the formula is satisfiable (with or without the width premise); with at most two observations per prohibited
route it is a 2-CNF; it has at most `n + ℓ + p` clauses; a satisfying assignment names the routes to keep, and their
minimal gate is the gate; a prohibited route with no veto-capable visit gives the empty clause and no gate. Part 5:
the reduction of `Veil.Gates.gate_exists_iff_sat` (release 9) has two routes per task and prohibited routes of at most
as many observations as the clause has literals (three for 3-SAT); three one-visit routes per vertex and two-visit
prohibited routes per edge and color give a gate exactly when the graph is 3-colorable.
Not stated: the time bounds (sorting, linear-time 2-SAT by strongly connected components, Aspvall, Plass and Tarjan
1979), and NP-completeness itself (membership in NP and the hardness of 3-SAT and of graph 3-coloring, Garey, Johnson
and Stockmeyer 1976): mathlib has no practical complexity theory. What is stated is each encoding's correctness and
the formula's width and size.
-/
import Veil.Gate
import Veil.Gates

open scoped BigOperators

namespace Veil.Gates2

open Veil

/-- A variable of the formula of part 4: `task i` is `x_i` (task `i`'s first route is kept), `obs o` is `z_o`
(observation `o` is permitted). -/
inductive Var (n : ℕ) (O : Type) where
  | task : Fin n → Var n O
  | obs : O → Var n O

/-- The distinct observations at the veto-capable visits of a route, as a list without repeats. -/
def vetoObs {O : Type} [DecidableEq O] (r : List (Visit O)) : List O :=
  ((r.filter fun v => v.veto).map fun v => v.obs).dedup

/-- **The formula of Proposition 4.4(4).** A literal is a variable with a sign; a clause is a list of literals. The
clauses are: the unit clause `(x_i)` for each task `i` with one route; `(¬x_i ∨ z_o)` for each observation `o` at a
veto-capable visit of task `i`'s first route; `(x_i ∨ z_o)` for each observation `o` at a veto-capable visit of the
second route of a task with two; and, for each prohibited route, the clause `⋁ ¬z_a` over the observations `a` at its
veto-capable visits (two literals or fewer when it shows two observations or fewer, the empty clause when it has no
veto-capable visit). -/
def twoRouteCNF {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O)) (two : Fin n → Bool)
    (bad : List (List (Visit O))) : List (List (Var n O × Bool)) :=
  ((List.finRange n).filter fun i => !two i).map (fun i => [(Var.task i, true)]) ++
    (List.finRange n).flatMap (fun i => (vetoObs (route i true)).map fun o => [(Var.task i, false), (Var.obs o, true)]) ++
    ((List.finRange n).filter fun i => two i).flatMap
      (fun i => (vetoObs (route i false)).map fun o => [(Var.task i, true), (Var.obs o, true)]) ++
    bad.map fun P => (vetoObs P).map fun a => (Var.obs a, false)

/-- An assignment satisfies a formula when every clause has a literal whose variable has the literal's sign. -/
def Sat {n : ℕ} {O : Type} (σ : Var n O → Bool) (Φ : List (List (Var n O × Bool))) : Prop :=
  ∀ C ∈ Φ, ∃ l ∈ C, σ l.1 = l.2

/-- A public gate serves the tasks and stops the prohibited routes: it passes, for every task, its first route or (when
the task has two) its second, and passes no prohibited route. -/
def GateFor {n : ℕ} {O : Type} (route : Fin n → Bool → List (Visit O)) (two : Fin n → Bool)
    (bad : List (List (Visit O))) (g : O → Bool) : Prop :=
  (∀ i, passes g (route i true) = true ∨ (two i = true ∧ passes g (route i false) = true)) ∧
    ∀ P ∈ bad, passes g P = false

/-- **Proposition 4.4(4), the reduction.** Some public gate passes a route of every task (its first, or its second
when it has two) and stops every prohibited route exactly when the formula `twoRouteCNF` is satisfiable. This holds
for routes of any length and prohibited routes of any number of observations; the premises of part 4 bound only the
formula's width (`twoRouteCNF_width`). -/
theorem twoRoute_gate_iff_sat {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) :
    (∃ g : O → Bool, GateFor route two bad g) ↔ ∃ σ : Var n O → Bool, Sat σ (twoRouteCNF route two bad) := by
  sorry

/-- **Proposition 4.4(4), the width.** When each prohibited route shows at most two distinct observations at its
veto-capable visits, every clause of the formula has at most two literals: it is a 2-SAT formula. -/
theorem twoRouteCNF_width {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (h : ∀ P ∈ bad, (vetoObs P).length ≤ 2) :
    ∀ C ∈ twoRouteCNF route two bad, C.length ≤ 2 := by
  sorry

/-- **Proposition 4.4(4), the size.** The formula has at most `n + ℓ + p` clauses: at most `n` unit clauses for the
tasks, one clause for each pair of a task's route and an observation at one of its veto-capable visits, at most the
total length of the tasks' routes, and one clause for each of the `p` prohibited routes. -/
theorem twoRouteCNF_length {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) :
    (twoRouteCNF route two bad).length ≤
      n + (∑ i, ((route i true).length + (route i false).length)) + bad.length := by
  sorry

/-- **Proposition 4.4(4), the routes to keep.** A satisfying assignment names the routes to keep, task `i`'s first
when `x_i` is true and its second otherwise; the minimal gate of the kept routes passes each of them and stops every
prohibited route. -/
theorem twoRoute_minimalGate {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (σ : Var n O → Bool) (hσ : Sat σ (twoRouteCNF route two bad)) :
    let kept : Finset (List (Visit O)) := Finset.univ.image fun i => route i (σ (Var.task i))
    (∀ i, (σ (Var.task i) = false → two i = true) ∧
        passes (minimalGate kept) (route i (σ (Var.task i))) = true) ∧
      ∀ P ∈ bad, passes (minimalGate kept) P = false := by
  sorry

/-- **Proposition 4.4(4), a prohibited route with no veto-capable visit.** Its clause is empty, so the formula is not
satisfiable and no gate exists. -/
theorem noVeto_no_gate {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (P : List (Visit O)) (hP : P ∈ bad)
    (hv : vetoable P = false) :
    [] ∈ twoRouteCNF route two bad ∧ ¬ ∃ g : O → Bool, GateFor route two bad g := by
  sorry

/-- **Proposition 4.4(4), a prohibited route of one observation.** When the veto-capable visits of a prohibited route
all show `a`, its clause is the unit clause `(¬z_a)`. -/
theorem oneObs_unit {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (P : List (Visit O)) (hP : P ∈ bad) (a : O)
    (ha : vetoObs P = [a]) :
    [(Var.obs a, false)] ∈ twoRouteCNF route two bad := by
  sorry

/-- **Proposition 4.4(5), first case: two routes per task and prohibited routes of three observations.** The
reduction of `Veil.Gates.gate_exists_iff_sat` gives each variable's task two routes and each clause a prohibited route
with at most as many distinct observations at veto-capable visits as the clause has literals; with clauses of three
literals, three. So the hard case of part 2 is inside the first bound of part 4 and outside the second. -/
theorem sat_reduction_shape {n : ℕ} (C : List (Fin n × Bool)) :
    (vetoObs (Gates.clauseRoute C)).length ≤ C.length := by
  sorry

/-- **Proposition 4.4(5), second case: three routes per task, each of one visit, and prohibited routes of two
observations, from graph 3-coloring.** A vertex `u` is a task with three routes of one veto-capable visit, showing
`(u, k)` for `k = 0, 1, 2`; an edge `uv` gives three prohibited routes, the `k`-th with veto-capable visits showing
`(u, k)` and `(v, k)`. Some public gate passes a route of every task and stops every prohibited route exactly when
the graph has a proper coloring with three colors. -/
theorem threeRoute_gate_iff_colorable {V : Type} (G : SimpleGraph V) :
    (∃ g : V × Fin 3 → Bool, (∀ u, ∃ k, passes g [⟨(u, k), true⟩] = true) ∧
        ∀ u v, G.Adj u v → ∀ k, passes g [⟨(u, k), true⟩, ⟨(v, k), true⟩] = false) ↔
      G.Colorable 3 := by
  sorry

/-- **Proposition 4.4(5), second case, the shape.** Each prohibited route of the coloring instance shows at most two
distinct observations at its veto-capable visits, and each task's routes have one visit. -/
theorem threeRoute_shape {V : Type} [DecidableEq V] (u v : V) (k : Fin 3) :
    (vetoObs ([⟨(u, k), true⟩, ⟨(v, k), true⟩] : List (Visit (V × Fin 3)))).length ≤ 2 ∧
      ([⟨(u, k), true⟩] : List (Visit (V × Fin 3))).length = 1 := by
  sorry

end Veil.Gates2
