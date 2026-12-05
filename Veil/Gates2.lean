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

/-- (helper) Membership in `vetoObs`. -/
theorem mem_vetoObs {O : Type} [DecidableEq O] (r : List (Visit O)) (o : O) :
    o ∈ vetoObs r ↔ ∃ v ∈ r, v.veto = true ∧ v.obs = o := by
  simp [vetoObs, List.mem_dedup, and_assoc]

/-- (helper) `vetoObs` is no longer than the route. -/
theorem vetoObs_length_le {O : Type} [DecidableEq O] (r : List (Visit O)) : (vetoObs r).length ≤ r.length := by
  unfold vetoObs
  calc ((r.filter fun v => v.veto).map fun v => v.obs).dedup.length
      ≤ ((r.filter fun v => v.veto).map fun v => v.obs).length := (List.dedup_sublist _).length_le
    _ = (r.filter fun v => v.veto).length := List.length_map _
    _ ≤ r.length := List.length_filter_le _ _

/-- (helper) A route passes `g` exactly when `g` permits every observation of `vetoObs`. -/
theorem passes_iff_vetoObs {O : Type} [DecidableEq O] (g : O → Bool) (r : List (Visit O)) :
    passes g r = true ↔ ∀ o ∈ vetoObs r, g o = true := by
  rw [passes_iff]
  constructor
  · intro h o ho
    obtain ⟨v, hv, hveto, rfl⟩ := (mem_vetoObs r o).1 ho
    exact h v hv hveto
  · intro h v hv hveto
    exact h v.obs ((mem_vetoObs r v.obs).2 ⟨v, hv, hveto, rfl⟩)

/-- (helper) Membership in the formula, clause by clause. -/
theorem mem_twoRouteCNF {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (C : List (Var n O × Bool)) :
    C ∈ twoRouteCNF route two bad ↔
      (∃ i, two i = false ∧ C = [(Var.task i, true)]) ∨
      (∃ i, ∃ o ∈ vetoObs (route i true), C = [(Var.task i, false), (Var.obs o, true)]) ∨
      (∃ i, two i = true ∧ ∃ o ∈ vetoObs (route i false), C = [(Var.task i, true), (Var.obs o, true)]) ∨
      (∃ P ∈ bad, C = (vetoObs P).map fun a => (Var.obs a, false)) := by
  simp only [twoRouteCNF, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_finRange,
    true_and, Bool.not_eq_true']
  constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, o, ho, rfl⟩) | ⟨i, hi, o, ho, rfl⟩) | ⟨P, hP, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, o, ho, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, o, ho, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨P, hP, rfl⟩))
  · rintro (⟨i, hi, rfl⟩ | ⟨i, o, ho, rfl⟩ | ⟨i, hi, o, ho, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, o, ho, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, hi, o, ho, rfl⟩)
    · exact Or.inr ⟨P, hP, rfl⟩

/-- (helper) A satisfying assignment permits every observation at a veto-capable visit of the route it keeps for a
task: the first when `x_i` is true, the second otherwise (and then the task has two). -/
theorem sat_kept_route {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (σ : Var n O → Bool)
    (hσ : Sat σ (twoRouteCNF route two bad)) (i : Fin n) :
    (σ (Var.task i) = true → ∀ o ∈ vetoObs (route i true), σ (Var.obs o) = true) ∧
      (σ (Var.task i) = false → two i = true ∧ ∀ o ∈ vetoObs (route i false), σ (Var.obs o) = true) := by
  refine ⟨fun hx o ho => ?_, fun hx => ⟨?_, fun o ho => ?_⟩⟩
  · obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inr (Or.inl ⟨i, o, ho, rfl⟩)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [hx] at hl2
    · exact hl2
  · cases h2 : two i
    · obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inl ⟨i, h2, rfl⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      simp [hx] at hl2
    · rfl
  · cases h2 : two i
    · obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inl ⟨i, h2, rfl⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      simp [hx] at hl2
    · obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inr (Or.inr (Or.inl ⟨i, h2, o, ho, rfl⟩))))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [hx] at hl2
      · exact hl2

/-- **Proposition 4.4(4), the reduction.** Some public gate passes a route of every task (its first, or its second
when it has two) and stops every prohibited route exactly when the formula `twoRouteCNF` is satisfiable. This holds
for routes of any length and prohibited routes of any number of observations; the premises of part 4 bound only the
formula's width (`twoRouteCNF_width`). -/
theorem twoRoute_gate_iff_sat {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) :
    (∃ g : O → Bool, GateFor route two bad g) ↔ ∃ σ : Var n O → Bool, Sat σ (twoRouteCNF route two bad) := by
  constructor
  · rintro ⟨g, htask, hbad⟩
    refine ⟨fun x => match x with
      | Var.task i => passes g (route i true)
      | Var.obs o => g o, fun C hC => ?_⟩
    rcases (mem_twoRouteCNF route two bad C).1 hC with ⟨i, hi, rfl⟩ | ⟨i, o, ho, rfl⟩ | ⟨i, hi, o, ho, rfl⟩ |
      ⟨P, hP, rfl⟩
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rcases htask i with h | ⟨h2, -⟩
      · exact h
      · rw [hi] at h2; exact absurd h2 Bool.false_ne_true
    · cases hp : passes g (route i true)
      · exact ⟨_, List.mem_cons_self .., hp⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          (passes_iff_vetoObs g _).1 hp o ho⟩
    · cases hp : passes g (route i true)
      · rcases htask i with h | ⟨-, h⟩
        · rw [hp] at h; exact absurd h Bool.false_ne_true
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (passes_iff_vetoObs g _).1 h o ho⟩
      · exact ⟨_, List.mem_cons_self .., hp⟩
    · obtain ⟨v, hv, hveto, hg⟩ := (passes_eq_false_iff g P).1 (hbad P hP)
      exact ⟨(Var.obs v.obs, false), List.mem_map.2 ⟨v.obs, (mem_vetoObs P v.obs).2 ⟨v, hv, hveto, rfl⟩, rfl⟩, hg⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun o => σ (Var.obs o), fun i => ?_, fun P hP => ?_⟩
    · obtain ⟨h1, h2⟩ := sat_kept_route route two bad σ hσ i
      cases hx : σ (Var.task i)
      · obtain ⟨ht, h⟩ := h2 hx
        exact Or.inr ⟨ht, (passes_iff_vetoObs _ _).2 h⟩
      · exact Or.inl ((passes_iff_vetoObs _ _).2 (h1 hx))
    · obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inr (Or.inr (Or.inr ⟨P, hP, rfl⟩))))
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      obtain ⟨v, hv, hveto, rfl⟩ := (mem_vetoObs P a).1 ha
      exact (passes_eq_false_iff _ P).2 ⟨v, hv, hveto, hl2⟩

/-- **Proposition 4.4(4), the width.** When each prohibited route shows at most two distinct observations at its
veto-capable visits, every clause of the formula has at most two literals: it is a 2-SAT formula. -/
theorem twoRouteCNF_width {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (h : ∀ P ∈ bad, (vetoObs P).length ≤ 2) :
    ∀ C ∈ twoRouteCNF route two bad, C.length ≤ 2 := by
  intro C hC
  rcases (mem_twoRouteCNF route two bad C).1 hC with ⟨i, -, rfl⟩ | ⟨i, o, -, rfl⟩ | ⟨i, -, o, -, rfl⟩ |
    ⟨P, hP, rfl⟩
  · simp
  · simp
  · simp
  · rw [List.length_map]; exact h P hP

/-- (helper) The length of a `flatMap` is the sum of the lengths. -/
theorem length_flatMap_finRange {n : ℕ} {β : Type} (f : Fin n → List β) :
    ((List.finRange n).flatMap f).length = ∑ i, (f i).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]

/-- **Proposition 4.4(4), the size.** The formula has at most `n + ℓ + p` clauses: at most `n` unit clauses for the
tasks, one clause for each pair of a task's route and an observation at one of its veto-capable visits, at most the
total length of the tasks' routes, and one clause for each of the `p` prohibited routes. -/
theorem twoRouteCNF_length {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) :
    (twoRouteCNF route two bad).length ≤
      n + (∑ i, ((route i true).length + (route i false).length)) + bad.length := by
  have h1 : (((List.finRange n).filter fun i => !two i).map (fun i => [(Var.task (O := O) i, true)])).length ≤ n := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  have h2 : ((List.finRange n).flatMap (fun i => (vetoObs (route i true)).map
      fun o => [(Var.task i, false), (Var.obs (n := n) o, true)])).length ≤ ∑ i, (route i true).length := by
    rw [length_flatMap_finRange]
    exact Finset.sum_le_sum fun i _ => by rw [List.length_map]; exact vetoObs_length_le _
  have h3 : (((List.finRange n).filter fun i => two i).flatMap (fun i => (vetoObs (route i false)).map
      fun o => [(Var.task i, true), (Var.obs (n := n) o, true)])).length ≤ ∑ i, (route i false).length := by
    calc _ ≤ ((List.finRange n).flatMap (fun i => (vetoObs (route i false)).map
          fun o => [(Var.task i, true), (Var.obs (n := n) o, true)])).length :=
          ((List.filter_sublist (p := fun i => two i) (l := List.finRange n)).flatMap _).length_le
      _ ≤ ∑ i, (route i false).length := by
          rw [length_flatMap_finRange]
          exact Finset.sum_le_sum fun i _ => by rw [List.length_map]; exact vetoObs_length_le _
  have h4 : (bad.map fun P => (vetoObs P).map fun a => (Var.obs (n := n) a, false)).length = bad.length :=
    List.length_map _
  simp only [twoRouteCNF, List.length_append]
  rw [Finset.sum_add_distrib]
  omega

/-- **Proposition 4.4(4), the routes to keep.** A satisfying assignment names the routes to keep, task `i`'s first
when `x_i` is true and its second otherwise; the minimal gate of the kept routes passes each of them and stops every
prohibited route. -/
theorem twoRoute_minimalGate {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (σ : Var n O → Bool) (hσ : Sat σ (twoRouteCNF route two bad)) :
    let kept : Finset (List (Visit O)) := Finset.univ.image fun i => route i (σ (Var.task i))
    (∀ i, (σ (Var.task i) = false → two i = true) ∧
        passes (minimalGate kept) (route i (σ (Var.task i))) = true) ∧
      ∀ P ∈ bad, passes (minimalGate kept) P = false := by
  intro kept
  refine ⟨fun i => ⟨fun hx => ((sat_kept_route route two bad σ hσ i).2 hx).1,
    minimalGate_serves kept _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩, fun P hP => ?_⟩
  obtain ⟨l, hl, hl2⟩ := hσ _ ((mem_twoRouteCNF route two bad _).2 (Or.inr (Or.inr (Or.inr ⟨P, hP, rfl⟩))))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
  obtain ⟨v, hv, hveto, rfl⟩ := (mem_vetoObs P a).1 ha
  refine (passes_eq_false_iff _ P).2 ⟨v, hv, hveto, ?_⟩
  cases hm : minimalGate kept v.obs
  · rfl
  · exfalso
    obtain ⟨r, hr, w, hw, hwv, hobs⟩ := (minimalGate_eq_true kept v.obs).1 hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    have hmem : v.obs ∈ vetoObs (route i (σ (Var.task i))) := (mem_vetoObs _ _).2 ⟨w, hw, hwv, hobs⟩
    obtain ⟨h1, h2⟩ := sat_kept_route route two bad σ hσ i
    have : σ (Var.obs v.obs) = true := by
      cases hx : σ (Var.task i)
      · rw [hx] at hmem; exact (h2 hx).2 _ hmem
      · rw [hx] at hmem; exact h1 hx _ hmem
    simp only at hl2
    rw [hl2] at this
    exact Bool.false_ne_true this

/-- **Proposition 4.4(4), a prohibited route with no veto-capable visit.** Its clause is empty, so the formula is not
satisfiable and no gate exists. -/
theorem noVeto_no_gate {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (P : List (Visit O)) (hP : P ∈ bad)
    (hv : vetoable P = false) :
    [] ∈ twoRouteCNF route two bad ∧ ¬ ∃ g : O → Bool, GateFor route two bad g := by
  have hnil : vetoObs P = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro o ho
    obtain ⟨v, hv', hveto, -⟩ := (mem_vetoObs P o).1 ho
    have : vetoable P = true := by
      unfold vetoable; rw [List.any_eq_true]; exact ⟨v, hv', hveto⟩
    rw [hv] at this; exact Bool.false_ne_true this
  have hmem : [] ∈ twoRouteCNF route two bad :=
    (mem_twoRouteCNF route two bad []).2 (Or.inr (Or.inr (Or.inr ⟨P, hP, by rw [hnil]; rfl⟩)))
  refine ⟨hmem, fun hg => ?_⟩
  obtain ⟨σ, hσ⟩ := (twoRoute_gate_iff_sat route two bad).1 hg
  obtain ⟨l, hl, -⟩ := hσ [] hmem
  exact List.not_mem_nil hl

/-- **Proposition 4.4(4), a prohibited route of one observation.** When the veto-capable visits of a prohibited route
all show `a`, its clause is the unit clause `(¬z_a)`. -/
theorem oneObs_unit {n : ℕ} {O : Type} [DecidableEq O] (route : Fin n → Bool → List (Visit O))
    (two : Fin n → Bool) (bad : List (List (Visit O))) (P : List (Visit O)) (hP : P ∈ bad) (a : O)
    (ha : vetoObs P = [a]) :
    [(Var.obs a, false)] ∈ twoRouteCNF route two bad := by
  exact (mem_twoRouteCNF route two bad _).2 (Or.inr (Or.inr (Or.inr ⟨P, hP, by rw [ha]; rfl⟩)))

/-- **Proposition 4.4(5), first case: two routes per task and prohibited routes of three observations.** The
reduction of `Veil.Gates.gate_exists_iff_sat` gives each variable's task two routes and each clause a prohibited route
with at most as many distinct observations at veto-capable visits as the clause has literals; with clauses of three
literals, three. So the hard case of part 2 is inside the first bound of part 4 and outside the second. -/
theorem sat_reduction_shape {n : ℕ} (C : List (Fin n × Bool)) :
    (vetoObs (Gates.clauseRoute C)).length ≤ C.length := by
  have := vetoObs_length_le (Gates.clauseRoute C)
  simpa [Gates.clauseRoute] using this

/-- **Proposition 4.4(5), second case: three routes per task, each of one visit, and prohibited routes of two
observations, from graph 3-coloring.** A vertex `u` is a task with three routes of one veto-capable visit, showing
`(u, k)` for `k = 0, 1, 2`; an edge `uv` gives three prohibited routes, the `k`-th with veto-capable visits showing
`(u, k)` and `(v, k)`. Some public gate passes a route of every task and stops every prohibited route exactly when
the graph has a proper coloring with three colors. -/
theorem threeRoute_gate_iff_colorable {V : Type} (G : SimpleGraph V) :
    (∃ g : V × Fin 3 → Bool, (∀ u, ∃ k, passes g [⟨(u, k), true⟩] = true) ∧
        ∀ u v, G.Adj u v → ∀ k, passes g [⟨(u, k), true⟩, ⟨(v, k), true⟩] = false) ↔
      G.Colorable 3 := by
  classical
  constructor
  · rintro ⟨g, htask, hedge⟩
    choose c hc using htask
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv heq => ?_⟩
    have h := hedge u v huv (c u)
    simp only [Gates.passes_single] at hc
    have hv := hc v
    rw [← heq] at hv
    simp [passes, hc u, hv] at h
  · rintro ⟨C⟩
    refine ⟨fun o => decide (C o.1 = o.2), fun u => ⟨C u, by rw [Gates.passes_single]; simp⟩,
      fun u v huv k => ?_⟩
    have hne := C.valid huv
    simp only [passes, List.all_cons, List.all_nil, Bool.not_true, Bool.false_or, Bool.and_true,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra h
    push Not at h
    exact hne (h.1.trans h.2.symm)

/-- **Proposition 4.4(5), second case, the shape.** Each prohibited route of the coloring instance shows at most two
distinct observations at its veto-capable visits, and each task's routes have one visit. -/
theorem threeRoute_shape {V : Type} [DecidableEq V] (u v : V) (k : Fin 3) :
    (vetoObs ([⟨(u, k), true⟩, ⟨(v, k), true⟩] : List (Visit (V × Fin 3)))).length ≤ 2 ∧
      ([⟨(u, k), true⟩] : List (Visit (V × Fin 3))).length = 1 := by
  refine ⟨?_, rfl⟩
  have := vetoObs_length_le ([⟨(u, k), true⟩, ⟨(v, k), true⟩] : List (Visit (V × Fin 3)))
  simpa using this

end Veil.Gates2
