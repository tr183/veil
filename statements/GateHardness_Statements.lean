/-
veil: how hard a computation is, part 3: which routes to keep (Proposition 4.4, parts 2, 4, and 5). STATEMENTS,
24 December 2026.
Every proof here is `sorry`; `Veil/GateHardness.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Gate
import Veil.Gates2
import Veil.PolyTime
import Veil.HardProblems

/-!
# Veil.GateHardness: deciding whether a gate exists is NP-complete

An instance lists the tasks, each with its routes, any one of which serves it, and the prohibited routes; a route is a
list of visits as in `Veil.Gate`, whose observations are names. `GateExists` asks for a public gate that passes a
route of every task and stops every prohibited route.

* `gate_inNP`: the question is in NP, with no premise. The certificate is the list of observations that the gate
  permits.
* `gate_npComplete`: **if 3-satisfiability is NP-hard, the question is NP-complete** (part 2).
* `gate_twoThree_npComplete`: it stays so with at most two routes a task and prohibited routes of at most three
  observations, from the same premise; `gate_threeTwo_npComplete`: and with at most three routes a task, each of one
  visit, and prohibited routes of at most two observations, if 3-coloring is NP-hard (part 5).
* `gate_twoTwo_inP`: with at most two routes a task and prohibited routes of at most two observations, routes of any
  length, it is in P if 2-satisfiability is (part 4). The formula used here (`toFormula`) has a product of clauses for
  each task; the text's formula, with at most `n + ℓ + p` clauses, is `Veil.Gates2.twoRouteCNF`, and that a program
  builds that one in polynomial time is not stated. Nor is the linear time that part 4 names.

The premises are the textbook theorems named in `Veil.HardProblems`, and are written out in each theorem. That the
maps and the checks run in polynomial time is proved.
-/

open Veil.PolyTime Veil.HardProblems

namespace Veil.GateHardness

/-! ## 1. The question -/

/-- A visit is read from a tree: the observation on the left, veto-capable or not on the right. -/
instance : Rep (Visit Datum) := ⟨fun x => ⟨read x.fst, read x.snd⟩, fun ⟨o, b⟩ => by
  obtain ⟨y, rfl⟩ := Rep.onto b
  exact ⟨Datum.node o y, rfl⟩⟩

/-- (definition) The tasks, each a list of routes, and the prohibited routes. -/
abbrev Routes : Type := List (List (List (Visit Datum))) × List (List (Visit Datum))

/-- (definition) **Some public gate passes a route of every task and stops every prohibited route.** -/
def GateExists (p : Routes) : Prop :=
  ∃ g : Datum → Bool, (∀ T ∈ p.1, ∃ r ∈ T, passes g r = true) ∧ ∀ P ∈ p.2, passes g P = false

/-- (definition) At most two routes a task; prohibited routes of at most three observations at their veto-capable
visits. -/
def TwoThree (p : Routes) : Prop := (∀ T ∈ p.1, T.length ≤ 2) ∧ ∀ P ∈ p.2, (Gates2.vetoObs P).length ≤ 3

/-- (definition) At most three routes a task, each of one visit; prohibited routes of at most two observations. -/
def ThreeTwo (p : Routes) : Prop :=
  (∀ T ∈ p.1, T.length ≤ 3 ∧ ∀ r ∈ T, r.length = 1) ∧ ∀ P ∈ p.2, (Gates2.vetoObs P).length ≤ 2

/-- (definition) At most two routes a task, and prohibited routes of at most two observations: part 4. -/
def TwoTwo (p : Routes) : Prop := (∀ T ∈ p.1, T.length ≤ 2) ∧ ∀ P ∈ p.2, (Gates2.vetoObs P).length ≤ 2

/-! ## 2. The checks run in polynomial time -/

section Checks
variable {α : Type} [Rep α]

/-- (helper) -/
theorem fn_obs {f : α → Visit Datum} (hf : Fn f) : Fn fun x => (f x).obs := by
  sorry

/-- (helper) -/
theorem fn_veto {f : α → Visit Datum} (hf : Fn f) : Fn fun x => (f x).veto := by
  sorry

/-- (helper) -/
theorem fn_visit {f : α → Datum} (hf : Fn f) : Fn fun x => (⟨f x, true⟩ : Visit Datum) := by
  sorry

/-- **Whether a route passes the gate that permits a list of observations.** -/
theorem fn_passes {f : α → List (Visit Datum)} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => passes (fun o => decide (o ∈ S x)) (f x) := by
  sorry

/-- (helper) The observations at the veto-capable visits of a route, repeats included. -/
theorem fn_veto_list {f : α → List (Visit Datum)} (hf : Fn f) :
    Fn fun x => ((f x).filter fun v => v.veto).map fun v => v.obs := by
  sorry

/-- (helper) -/
theorem fn_vetoObs_length {f : α → List (Visit Datum)} (hf : Fn f) : Fn fun x => (Gates2.vetoObs (f x)).length := by
  sorry

end Checks

/-- (helper) -/
theorem passes_filter {S : List Datum} {g : Datum → Bool} {r : List (Visit Datum)} (h : ∀ v ∈ r, v.obs ∈ S) :
    passes (fun o => decide (o ∈ S.filter g)) r = passes g r := by
  sorry

/-- **The question is in NP, under any restriction on the instance that is checked in polynomial time.** -/
theorem gate_inNP_of {R : Routes → Prop} {c : Routes → Bool} (hc : Fn c) (hR : ∀ p, R p ↔ c p = true) :
    InNP InPolyTime (lang fun p => R p ∧ GateExists p) := by
  sorry

/-- (helper) A problem on values that is another's, word for word. -/
theorem lang_congr {α : Type} [Rep α] {Q Q' : α → Prop} (h : ∀ a, Q a ↔ Q' a) : lang Q = lang Q' := by
  sorry

/-- **Proposition 4.4(2), membership.** Whether a gate exists is in NP. -/
theorem gate_inNP : InNP InPolyTime (lang GateExists) := by
  sorry

/-- (helper) -/
theorem fn_width {k : ℕ} : Fn fun p : Routes => p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ k) := by
  sorry

/-- (helper) -/
theorem fn_choices {k : ℕ} : Fn fun p : Routes => p.1.all fun T => decide (T.length ≤ k) := by
  sorry

/-- (helper) -/
theorem twoThree_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 2)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 3)) := by
  sorry

/-- (helper) -/
theorem twoTwo_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 2)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) := by
  sorry

/-- (helper) -/
theorem threeTwo_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 3) && T.all fun r => decide (r.length = 1)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) := by
  sorry

/-! ## 3. From 3-satisfiability -/

/-- (definition) The name of the observation that the variable `v` has the value `b`. -/
def lit (v : Datum) (b : Bool) : Datum := Datum.node v (if b = true then Datum.yes else Datum.leaf)

/-- (definition) An instance with no gate: one task without a route. -/
def noGate : Routes := ([[]], [])

/-- (helper) -/
theorem noGate_none : ¬ GateExists noGate := by
  sorry

/-- (definition) **The map of Proposition 4.4(2).** Each variable that the formula names is a task with two routes of
one veto-capable visit, true or false; each clause a prohibited route that shows, for each of its literals, the value
that makes it false. A formula with a clause of more than three literals goes to an instance with no gate. -/
def ofFormula (φ : Formula) : Routes :=
  if (φ.all fun C => decide (C.length ≤ 3)) = true then
    (φ.flatMap fun C => C.map fun l => [[⟨lit l.1 true, true⟩], [⟨lit l.1 false, true⟩]],
      φ.map fun C => C.map fun l => ⟨lit l.1 (!l.2), true⟩)
  else noGate

/-- (helper) -/
theorem fn_lit {α : Type} [Rep α] {f : α → Datum} {b : α → Bool} (hf : Fn f) (hb : Fn b) : Fn fun x => lit (f x) (b x) := by
  sorry

/-- **The map runs in polynomial time.** -/
theorem fn_ofFormula : Fn ofFormula := by
  sorry

/-- **A gate exists for the instance exactly when the formula is a satisfiable one of at most three literals a
clause.** -/
theorem ofFormula_iff (φ : Formula) : ThreeSat φ ↔ GateExists (ofFormula φ) := by
  sorry

/-- (helper) -/
theorem ofFormula_shape (φ : Formula) : TwoThree (ofFormula φ) := by
  sorry

/-- **Proposition 4.4(2).** If 3-satisfiability is NP-hard (Cook 1971; Karp 1972), then deciding whether some public
gate passes a route of every task and stops every prohibited route is NP-complete. -/
theorem gate_npComplete (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) : NPComplete InPolyTime (lang GateExists) := by
  sorry

/-- **Proposition 4.4(5), first case.** If 3-satisfiability is NP-hard, the question stays NP-complete with at most two
routes a task and prohibited routes of at most three observations. -/
theorem gate_twoThree_npComplete (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) :
    NPComplete InPolyTime (lang fun p => TwoThree p ∧ GateExists p) := by
  sorry

/-- **Without P = NP, no polynomial-time map decides the question.** If 3-satisfiability is NP-hard and the question is
in P, within the bounds of part 5 or without them, then P = NP. -/
theorem no_gate_algorithm (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) :
    (InP InPolyTime (lang GateExists) → PEqNP InPolyTime) ∧
      (InP InPolyTime (lang fun p => TwoThree p ∧ GateExists p) → PEqNP InPolyTime) := by
  sorry

/-! ## 4. From 3-coloring -/

/-- (definition) The names of the three colors. -/
def hue (k : Fin 3) : Datum := match k with
  | 0 => Datum.leaf
  | 1 => Datum.yes
  | 2 => Datum.node Datum.yes Datum.leaf

/-- (helper) -/
theorem hue_inj {j k : Fin 3} (h : hue j = hue k) : j = k := by
  sorry

/-- (definition) **The map of Proposition 4.4(5).** Each vertex is a task with three routes of one veto-capable visit,
one for each color; each edge gives three prohibited routes, that both ends show the same color. Lists that are not a
graph go to an instance with no gate. -/
def ofGraph (G : Graph) : Routes :=
  if isGraph G = true then
    (G.1.map fun v => [[⟨Datum.node v (hue 0), true⟩], [⟨Datum.node v (hue 1), true⟩], [⟨Datum.node v (hue 2), true⟩]],
      G.2.flatMap fun e => [[⟨Datum.node e.1 (hue 0), true⟩, ⟨Datum.node e.2 (hue 0), true⟩],
        [⟨Datum.node e.1 (hue 1), true⟩, ⟨Datum.node e.2 (hue 1), true⟩],
        [⟨Datum.node e.1 (hue 2), true⟩, ⟨Datum.node e.2 (hue 2), true⟩]])
  else noGate

/-- **The map runs in polynomial time.** -/
theorem fn_ofGraph : Fn ofGraph := by
  sorry

/-- **A gate exists for the instance exactly when the graph is 3-colorable.** -/
theorem ofGraph_iff (G : Graph) : ThreeColorable G ↔ GateExists (ofGraph G) := by
  sorry

/-- (helper) -/
theorem ofGraph_shape (G : Graph) : ThreeTwo (ofGraph G) := by
  sorry

/-- **Proposition 4.4(5), second case.** If 3-coloring is NP-hard (Garey, Johnson, and Stockmeyer 1976), the question
stays NP-complete with at most three routes a task, each of one visit, and prohibited routes of at most two
observations. -/
theorem gate_threeTwo_npComplete (threeColorable_hard : NPHard InPolyTime (lang ThreeColorable)) :
    NPComplete InPolyTime (lang fun p => ThreeTwo p ∧ GateExists p) := by
  sorry

/-! ## 5. To 2-satisfiability -/

/-- (definition) The observations at the veto-capable visits of a route, each once. -/
def shown (r : List (Visit Datum)) : List Datum := (Fn.once ((r.filter fun v => v.veto).map fun v => v.obs) Datum.leaf).items

/-- (helper) -/
theorem mem_shown {r : List (Visit Datum)} {o : Datum} : o ∈ shown r ↔ ∃ v ∈ r, v.veto = true ∧ v.obs = o := by
  sorry

/-- (helper) -/
theorem shown_length (r : List (Visit Datum)) : (shown r).length = (Gates2.vetoObs r).length := by
  sorry

/-- (helper) -/
theorem passes_iff_shown (g : Datum → Bool) (r : List (Visit Datum)) :
    passes g r = true ↔ ∀ o ∈ shown r, g o = true := by
  sorry

/-- (definition) The clauses of a task of at most two routes: one observation of its first route, or one of its last,
is permitted, for every such two. A task with no route has the empty clause. -/
def taskClauses (T : List (List (Visit Datum))) : Formula :=
  if T.isEmpty = true then [[]]
  else (shown (T.headD [])).flatMap fun o => (shown (if T.tail.isEmpty = true then T.headD [] else T.tail.headD [])).map
    fun o' => [(o, true), (o', true)]

/-- (definition) **The formula of an instance.** A variable for each observation, read as "permitted". It is that of
`Veil.Gates2.twoRouteCNF` with the variables of the tasks resolved away. An instance outside part 4 goes to the empty
clause. -/
def toFormula (p : Routes) : Formula :=
  if ((p.1.all fun T => decide (T.length ≤ 2)) && p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) = true then
    p.1.flatMap taskClauses ++ p.2.map fun P => (shown P).map fun o => (o, false)
  else [[]]

/-- (helper) -/
theorem fn_shown {α : Type} [Rep α] {f : α → List (Visit Datum)} (hf : Fn f) : Fn fun x => shown (f x) := by
  sorry

/-- (helper) -/
theorem fn_taskClauses : Fn taskClauses := by
  sorry

/-- **The formula is made in polynomial time.** -/
theorem fn_toFormula : Fn toFormula := by
  sorry

/-- (helper) A task of at most two routes is served exactly when its clauses hold. -/
theorem taskClauses_iff (g : Datum → Bool) (T : List (List (Visit Datum))) (hT : T.length ≤ 2) :
    (∃ r ∈ T, passes g r = true) ↔ ∀ C ∈ taskClauses T, ∃ l ∈ C, g l.1 = l.2 := by
  sorry

/-- **Within part 4's bounds a gate exists exactly when the 2-SAT formula is satisfiable.** -/
theorem toFormula_iff (p : Routes) : (TwoTwo p ∧ GateExists p) ↔ TwoSat (toFormula p) := by
  sorry

/-- **Proposition 4.4(4), in polynomial time.** If 2-satisfiability is in P (Krom 1967; Aspvall, Plass, and Tarjan
1979), then so is the question with at most two routes a task and prohibited routes of at most two observations, the
routes being of any length. The formula is `toFormula`, not `Veil.Gates2.twoRouteCNF`, and linear time is not shown. -/
theorem gate_twoTwo_inP (twoSat_inP : InP InPolyTime (lang TwoSat)) : InP InPolyTime (lang fun p => TwoTwo p ∧ GateExists p) := by
  sorry

end Veil.GateHardness
