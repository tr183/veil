/-
veil: how hard a computation is, part 3: which routes to keep (Proposition 4.4, parts 2, 4, and 5). PROOFS,
24 December 2026.
The statements are those of statements/GateHardness_Statements.lean, word for word. Helper lemmas carry docstrings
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
  exact let ⟨_, hF, h1⟩ := hf; ⟨_, InPolyTime.fst.comp hF, fun x => by beta_reduce; rw [← h1]; rfl⟩

/-- (helper) -/
theorem fn_veto {f : α → Visit Datum} (hf : Fn f) : Fn fun x => (f x).veto := by
  exact let ⟨_, hF, h1⟩ := hf; ⟨_, InPolyTime.snd.comp hF, fun x => by beta_reduce; rw [← h1]; rfl⟩

/-- (helper) -/
theorem fn_visit {f : α → Datum} (hf : Fn f) : Fn fun x => (⟨f x, true⟩ : Visit Datum) := by
  exact let ⟨_, hF, h1⟩ := hf
    ⟨_, hF.pair (InPolyTime.const Datum.yes), fun x => by beta_reduce; rw [← h1]; rfl⟩

/-- **Whether a route passes the gate that permits a list of observations.** -/
theorem fn_passes {f : α → List (Visit Datum)} {S : α → List Datum} (hf : Fn f) (hS : Fn S) :
    Fn fun x => passes (fun o => decide (o ∈ S x)) (f x) := by
  exact Fn.all (p := fun (v : Visit Datum) x => !v.veto || decide (v.obs ∈ S x)) hf
      ((fn_veto Fn.id.fst).not.or (Fn.mem (fn_obs Fn.id.fst) (hS.comp Fn.id.snd)))

/-- (helper) The observations at the veto-capable visits of a route, repeats included. -/
theorem fn_veto_list {f : α → List (Visit Datum)} (hf : Fn f) :
    Fn fun x => ((f x).filter fun v => v.veto).map fun v => v.obs := by
  exact Fn.map (g := fun (v : Visit Datum) _ => v.obs) (Fn.filter (p := fun (v : Visit Datum) _ => v.veto) hf (fn_veto Fn.id.fst))
      (fn_obs Fn.id.fst)

/-- (helper) -/
theorem fn_vetoObs_length {f : α → List (Visit Datum)} (hf : Fn f) : Fn fun x => (Gates2.vetoObs (f x)).length := by
  exact (fn_veto_list hf).card

end Checks

/-- (helper) -/
theorem passes_filter {S : List Datum} {g : Datum → Bool} {r : List (Visit Datum)} (h : ∀ v ∈ r, v.obs ∈ S) :
    passes (fun o => decide (o ∈ S.filter g)) r = passes g r := by
  rw [Bool.eq_iff_iff, passes_iff, passes_iff]
  refine forall₂_congr fun v hv => imp_congr_right fun _ => ?_
  rw [decide_eq_true_iff, List.mem_filter]
  exact and_iff_right (h v hv)

/-- **The question is in NP, under any restriction on the instance that is checked in polynomial time.** -/
theorem gate_inNP_of {R : Routes → Prop} {c : Routes → Bool} (hc : Fn c) (hR : ∀ p, R p ↔ c p = true) :
    InNP InPolyTime (lang fun p => R p ∧ GateExists p) := by
  refine inNP_of
    (cand := fun p : Routes => (p.1.flatMap fun T => T.flatMap fun r => r.map fun v => v.obs) ++
      p.2.flatMap fun r => r.map fun v => v.obs)
    (ver := fun q : Routes × List Datum => c q.1 && ((q.1.1.all fun T => T.any fun r => passes (fun o => decide (o ∈ q.2)) r) &&
      q.1.2.all fun P => !passes (fun o => decide (o ∈ q.2)) P)) ?_ ?_ ?_ ?_
  · have h1 : Fn fun r : List (Visit Datum) => r.map fun v => v.obs :=
      Fn.map (g := fun (v : Visit Datum) (_ : List (Visit Datum)) => v.obs) Fn.id (fn_obs Fn.id.fst)
    have h2 : Fn fun T : List (List (Visit Datum)) => T.flatMap fun r => r.map fun v => v.obs :=
      Fn.flatMap (g := fun (r : List (Visit Datum)) (_ : List (List (Visit Datum))) => r.map fun v => v.obs) Fn.id
        (h1.comp Fn.id.fst)
    exact Fn.append (Fn.flatMap (g := fun (T : List (List (Visit Datum))) (_ : Routes) => T.flatMap fun r =>
      r.map fun v => v.obs) Fn.id.fst (h2.comp Fn.id.fst)) (h2.comp Fn.id.snd)
  · refine (hc.comp Fn.id.fst).and (Fn.and ?_ ?_)
    · refine Fn.all (p := fun (T : List (List (Visit Datum))) (q : Routes × List Datum) =>
        T.any fun r => passes (fun o => decide (o ∈ q.2)) r) Fn.id.fst.fst ?_
      exact Fn.any (p := fun (r : List (Visit Datum)) (q : List (List (Visit Datum)) × (Routes × List Datum)) =>
        passes (fun o => decide (o ∈ q.2.2)) r) Fn.id.fst (fn_passes Fn.id.fst Fn.id.snd.snd.snd)
    · exact Fn.all (p := fun (P : List (Visit Datum)) (q : Routes × List Datum) => !passes (fun o => decide (o ∈ q.2)) P)
        Fn.id.fst.snd (fn_passes Fn.id.fst Fn.id.snd.snd).not
  · intro p S h
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
    exact ⟨(hR p).2 h.1, _, h.2.1, h.2.2⟩
  · rintro p ⟨h0, g, h1, h2⟩
    refine ⟨_, List.filter_sublist (p := g), ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true']
    refine ⟨(hR p).1 h0, fun T hT => ?_, fun P hP => ?_⟩
    · obtain ⟨r, hr, h⟩ := h1 T hT
      refine ⟨r, hr, (passes_filter fun v hv => ?_).trans h⟩
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨T, hT, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨v, hv, rfl⟩⟩⟩)
    · refine (passes_filter fun v hv => ?_).trans (h2 P hP)
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨P, hP, List.mem_map.2 ⟨v, hv, rfl⟩⟩)

/-- (helper) A problem on values that is another's, word for word. -/
theorem lang_congr {α : Type} [Rep α] {Q Q' : α → Prop} (h : ∀ a, Q a ↔ Q' a) : lang Q = lang Q' := by
  exact Set.ext fun x => h (read x)

/-- **Proposition 4.4(2), membership.** Whether a gate exists is in NP. -/
theorem gate_inNP : InNP InPolyTime (lang GateExists) := by
  have h := gate_inNP_of (R := fun _ => True) (Fn.const true) (fun _ => by simp)
  rwa [lang_congr (Q' := GateExists) fun p => iff_of_eq (true_and _)] at h

/-- (helper) -/
theorem fn_width {k : ℕ} : Fn fun p : Routes => p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ k) := by
  exact Fn.all (p := fun (P : List (Visit Datum)) (_ : Routes) => decide ((Gates2.vetoObs P).length ≤ k)) Fn.id.snd
      ((fn_vetoObs_length Fn.id.fst).le (Fn.const k))

/-- (helper) -/
theorem fn_choices {k : ℕ} : Fn fun p : Routes => p.1.all fun T => decide (T.length ≤ k) := by
  exact Fn.all (p := fun (T : List (List (Visit Datum))) (_ : Routes) => decide (T.length ≤ k)) Fn.id.fst
      (Fn.id.fst.length.le (Fn.const k))

/-- (helper) -/
theorem twoThree_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 2)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 3)) := by
  exact fn_choices.and fn_width

/-- (helper) -/
theorem twoTwo_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 2)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) := by
  exact fn_choices.and fn_width

/-- (helper) -/
theorem threeTwo_check : Fn (fun p : Routes => (p.1.all fun T => decide (T.length ≤ 3) && T.all fun r => decide (r.length = 1)) &&
    p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) := by
  refine Fn.and ?_ fn_width
  refine Fn.all (p := fun (T : List (List (Visit Datum))) (_ : Routes) => decide (T.length ≤ 3) && T.all fun r => decide (r.length = 1))
    Fn.id.fst ((Fn.id.fst.length.le (Fn.const 3)).and ?_)
  exact Fn.all (p := fun (r : List (Visit Datum)) (_ : List (List (Visit Datum)) × Routes) => decide (r.length = 1)) Fn.id.fst
    (Fn.id.fst.length.eqNat (Fn.const 1))

/-! ## 3. From 3-satisfiability -/

/-- (definition) The name of the observation that the variable `v` has the value `b`. -/
def lit (v : Datum) (b : Bool) : Datum := Datum.node v (if b = true then Datum.yes else Datum.leaf)

/-- (definition) An instance with no gate: one task without a route. -/
def noGate : Routes := ([[]], [])

/-- (helper) -/
theorem noGate_none : ¬ GateExists noGate := by
  rintro ⟨g, h, -⟩
  obtain ⟨r, hr, -⟩ := h [] (by simp [noGate])
  exact List.not_mem_nil hr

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
  exact hf.join (hb.ite (Fn.const Datum.yes) (Fn.const Datum.leaf))

/-- **The map runs in polynomial time.** -/
theorem fn_ofFormula : Fn ofFormula := by
  refine Fn.ite (Fn.all (p := fun (C : List (Datum × Bool)) (_ : Formula) => decide (C.length ≤ 3)) Fn.id
    (Fn.id.fst.length.le (Fn.const 3))) (Fn.pair ?_ ?_) (Fn.const _)
  · refine Fn.flatMap (g := fun (C : List (Datum × Bool)) (_ : Formula) => C.map fun l =>
      ([[⟨lit l.1 true, true⟩], [⟨lit l.1 false, true⟩]] : List (List (Visit Datum)))) Fn.id ?_
    refine Fn.map (g := fun (l : Datum × Bool) (_ : List (Datum × Bool) × Formula) =>
      ([[⟨lit l.1 true, true⟩], [⟨lit l.1 false, true⟩]] : List (List (Visit Datum)))) Fn.id.fst ?_
    exact (fn_visit (fn_lit Fn.id.fst.fst (Fn.const true))).single.cons
      (fn_visit (fn_lit Fn.id.fst.fst (Fn.const false))).single.single
  · refine Fn.map (g := fun (C : List (Datum × Bool)) (_ : Formula) => C.map fun l =>
      (⟨lit l.1 (!l.2), true⟩ : Visit Datum)) Fn.id ?_
    exact Fn.map (g := fun (l : Datum × Bool) (_ : List (Datum × Bool) × Formula) =>
      (⟨lit l.1 (!l.2), true⟩ : Visit Datum)) Fn.id.fst (fn_visit (fn_lit Fn.id.fst.fst Fn.id.fst.snd.not))

/-- **A gate exists for the instance exactly when the formula is a satisfiable one of at most three literals a
clause.** -/
theorem ofFormula_iff (φ : Formula) : ThreeSat φ ↔ GateExists (ofFormula φ) := by
  unfold ofFormula
  split_ifs with h3
  · have h3' : ∀ C ∈ φ, C.length ≤ 3 := by simpa [List.all_eq_true] using h3
    constructor
    · rintro ⟨-, σ, hσ⟩
      refine ⟨fun o => decide (o.snd = if σ o.fst = true then Datum.yes else Datum.leaf), fun T hT => ?_, fun P hP => ?_⟩
      · obtain ⟨C, -, hT⟩ := List.mem_flatMap.1 hT
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hT
        cases h : σ l.1
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
            rw [Gates.passes_single]; simp [lit, Datum.fst, Datum.snd, h]⟩
        · exact ⟨_, List.mem_cons_self, by rw [Gates.passes_single]; simp [lit, Datum.fst, Datum.snd, h]⟩
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hP
        obtain ⟨l, hl, h⟩ := hσ C hC
        refine (passes_eq_false_iff _ _).2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl, ?_⟩
        rw [decide_eq_false_iff_not]
        cases h2 : l.2 <;> rw [h2] at h <;> simp [lit, Datum.fst, Datum.snd, h, Datum.yes]
    · rintro ⟨g, h1, h2⟩
      refine ⟨h3', fun v => g (lit v true), fun C hC => ?_⟩
      obtain ⟨v, hv, -, hg⟩ := (passes_eq_false_iff _ _).1 (h2 _ (List.mem_map.2 ⟨C, hC, rfl⟩))
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
      refine ⟨l, hl, ?_⟩
      obtain ⟨r, hr, hp⟩ := h1 _ (List.mem_flatMap.2 ⟨C, hC, List.mem_map.2 ⟨l, hl, rfl⟩⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      cases h4 : l.2 <;> simp only [h4, Bool.not_false, Bool.not_true] at hg
      · exact hg
      · rcases hr with rfl | rfl
        · rwa [Gates.passes_single] at hp
        · rw [Gates.passes_single, hg] at hp; exact absurd hp Bool.false_ne_true
  · refine ⟨fun h => absurd ?_ h3, fun h => absurd h noGate_none⟩
    simpa [List.all_eq_true] using h.1

/-- (helper) -/
theorem ofFormula_shape (φ : Formula) : TwoThree (ofFormula φ) := by
  unfold ofFormula
  split_ifs with h3
  · have h3' : ∀ C ∈ φ, C.length ≤ 3 := by simpa [List.all_eq_true] using h3
    constructor
    · intro T hT
      obtain ⟨C, -, hT⟩ := List.mem_flatMap.1 hT
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hT
      exact le_rfl
    · intro P hP
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hP
      exact (Gates2.vetoObs_length_le _).trans (by rw [List.length_map]; exact h3' C hC)
  · exact ⟨fun T hT => by simp [noGate] at hT; simp [hT], fun P hP => by simp [noGate] at hP⟩

/-- **Proposition 4.4(2).** If 3-satisfiability is NP-hard (Cook 1971; Karp 1972), then deciding whether some public
gate passes a route of every task and stops every prohibited route is NP-complete. -/
theorem gate_npComplete (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) : NPComplete InPolyTime (lang GateExists) := by
  exact ⟨gate_inNP, threeSat_hard.of_reduces (reduces_of fn_ofFormula ofFormula_iff)⟩

/-- **Proposition 4.4(5), first case.** If 3-satisfiability is NP-hard, the question stays NP-complete with at most two
routes a task and prohibited routes of at most three observations. -/
theorem gate_twoThree_npComplete (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) :
    NPComplete InPolyTime (lang fun p => TwoThree p ∧ GateExists p) := by
  exact ⟨gate_inNP_of twoThree_check fun p => by simp [TwoThree, List.all_eq_true],
      threeSat_hard.of_reduces (reduces_of fn_ofFormula fun φ =>
        (ofFormula_iff φ).trans (and_iff_right (ofFormula_shape φ)).symm)⟩

/-- **Without P = NP, no polynomial-time map decides the question.** If 3-satisfiability is NP-hard and the question is
in P, within the bounds of part 5 or without them, then P = NP. -/
theorem no_gate_algorithm (threeSat_hard : NPHard InPolyTime (lang ThreeSat)) :
    (InP InPolyTime (lang GateExists) → PEqNP InPolyTime) ∧
      (InP InPolyTime (lang fun p => TwoThree p ∧ GateExists p) → PEqNP InPolyTime) := by
  exact ⟨PEqNP.of_hard (gate_npComplete threeSat_hard).2, PEqNP.of_hard (gate_twoThree_npComplete threeSat_hard).2⟩

/-! ## 4. From 3-coloring -/

/-- (definition) The names of the three colors. -/
def hue (k : Fin 3) : Datum := match k with
  | 0 => Datum.leaf
  | 1 => Datum.yes
  | 2 => Datum.node Datum.yes Datum.leaf

/-- (helper) -/
theorem hue_inj {j k : Fin 3} (h : hue j = hue k) : j = k := by revert h; revert j k; decide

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
  refine Fn.ite fn_isGraph (Fn.pair ?_ ?_) (Fn.const _)
  · refine Fn.map (g := fun (v : Datum) (_ : Graph) => ([[⟨Datum.node v (hue 0), true⟩], [⟨Datum.node v (hue 1), true⟩],
      [⟨Datum.node v (hue 2), true⟩]] : List (List (Visit Datum)))) Fn.id.fst ?_
    have h : ∀ k, Fn fun p : Datum × Graph => (⟨Datum.node p.1 (hue k), true⟩ : Visit Datum) :=
      fun k => fn_visit (Fn.id.fst.join (Fn.const _))
    exact (h 0).single.cons ((h 1).single.cons (h 2).single.single)
  · refine Fn.flatMap (g := fun (e : Datum × Datum) (_ : Graph) =>
      ([[⟨Datum.node e.1 (hue 0), true⟩, ⟨Datum.node e.2 (hue 0), true⟩],
        [⟨Datum.node e.1 (hue 1), true⟩, ⟨Datum.node e.2 (hue 1), true⟩],
        [⟨Datum.node e.1 (hue 2), true⟩, ⟨Datum.node e.2 (hue 2), true⟩]] : List (List (Visit Datum)))) Fn.id.snd ?_
    have h : ∀ k, Fn fun p : (Datum × Datum) × Graph =>
        ([⟨Datum.node p.1.1 (hue k), true⟩, ⟨Datum.node p.1.2 (hue k), true⟩] : List (Visit Datum)) :=
      fun k => (fn_visit (Fn.id.fst.fst.join (Fn.const _))).cons (fn_visit (Fn.id.fst.snd.join (Fn.const _))).single
    exact (h 0).cons ((h 1).cons (h 2).single)

/-- **A gate exists for the instance exactly when the graph is 3-colorable.** -/
theorem ofGraph_iff (G : Graph) : ThreeColorable G ↔ GateExists (ofGraph G) := by
  unfold ofGraph
  split_ifs with h0
  · have hG := (isGraph_iff G).1 h0
    constructor
    · rintro ⟨-, c, hc⟩
      refine ⟨fun o => decide (o.snd = hue (c o.fst)), fun T hT => ?_, fun P hP => ?_⟩
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hT
        refine ⟨[⟨Datum.node v (hue (c v)), true⟩], ?_, by rw [Gates.passes_single]; simp [Datum.fst, Datum.snd]⟩
        generalize c v = k
        fin_cases k <;> simp
      · obtain ⟨e, he, hP⟩ := List.mem_flatMap.1 hP
        have h1 := hc e he
        have key : ∀ k, passes (fun o => decide (o.snd = hue (c o.fst)))
            [⟨Datum.node e.1 (hue k), true⟩, ⟨Datum.node e.2 (hue k), true⟩] = false := by
          intro k
          simp only [passes, List.all_cons, List.all_nil, Bool.not_true, Bool.false_or, Bool.and_true,
            Bool.and_eq_false_iff, Datum.fst, Datum.snd]
          by_contra h
          push Not at h
          exact h1 ((hue_inj (of_decide_eq_true (Bool.eq_true_of_not_eq_false h.1))).symm.trans
            (hue_inj (of_decide_eq_true (Bool.eq_true_of_not_eq_false h.2))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl <;> exact key _
    · rintro ⟨g, h1, h2⟩
      have hv : ∀ v ∈ G.1, ∃ k, g (Datum.node v (hue k)) = true := by
        intro v hv
        obtain ⟨r, hr, hp⟩ := h1 _ (List.mem_map.2 ⟨v, hv, rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rw [Gates.passes_single] at hp <;> exact ⟨_, hp⟩
      classical
      refine ⟨hG, fun v => if h : ∃ k, g (Datum.node v (hue k)) = true then h.choose else 0, fun e he heq => ?_⟩
      obtain ⟨⟨he1, he2, -⟩, -⟩ := hG.2 e he
      have h3 := hv _ he1
      have h4 := hv _ he2
      simp only [h3, h4, dite_true] at heq
      have h5 := h3.choose_spec
      have h6 := h4.choose_spec
      rw [← heq] at h6
      generalize h3.choose = k at h5 h6
      have h7 : passes g [⟨Datum.node e.1 (hue k), true⟩, ⟨Datum.node e.2 (hue k), true⟩] = false :=
        h2 _ (List.mem_flatMap.2 ⟨e, he, by fin_cases k <;> simp⟩)
      simp [passes, h5, h6] at h7
  · refine ⟨fun h => absurd ((isGraph_iff G).2 h.1) h0, fun h => absurd h noGate_none⟩

/-- (helper) -/
theorem ofGraph_shape (G : Graph) : ThreeTwo (ofGraph G) := by
  unfold ofGraph
  split_ifs
  · constructor
    · intro T hT
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hT
      exact ⟨le_rfl, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rfl⟩
    · intro P hP
      obtain ⟨e, -, hP⟩ := List.mem_flatMap.1 hP
      refine (Gates2.vetoObs_length_le _).trans ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl <;> exact le_rfl
  · exact ⟨fun T hT => by simp [noGate] at hT; simp [hT], fun P hP => by simp [noGate] at hP⟩

/-- **Proposition 4.4(5), second case.** If 3-coloring is NP-hard (Garey, Johnson, and Stockmeyer 1976), the question
stays NP-complete with at most three routes a task, each of one visit, and prohibited routes of at most two
observations. -/
theorem gate_threeTwo_npComplete (threeColorable_hard : NPHard InPolyTime (lang ThreeColorable)) :
    NPComplete InPolyTime (lang fun p => ThreeTwo p ∧ GateExists p) := by
  exact ⟨gate_inNP_of threeTwo_check fun p => by simp [ThreeTwo, List.all_eq_true],
      threeColorable_hard.of_reduces (reduces_of fn_ofGraph fun G =>
        (ofGraph_iff G).trans (and_iff_right (ofGraph_shape G)).symm)⟩

/-! ## 5. To 2-satisfiability -/

/-- (definition) The observations at the veto-capable visits of a route, each once. -/
def shown (r : List (Visit Datum)) : List Datum := (Fn.once ((r.filter fun v => v.veto).map fun v => v.obs) Datum.leaf).items

/-- (helper) -/
theorem mem_shown {r : List (Visit Datum)} {o : Datum} : o ∈ shown r ↔ ∃ v ∈ r, v.veto = true ∧ v.obs = o := by
  rw [shown, Fn.mem_onceList]; simp [and_assoc]

/-- (helper) -/
theorem shown_length (r : List (Visit Datum)) : (shown r).length = (Gates2.vetoObs r).length := by
  exact Fn.length_onceList _

/-- (helper) -/
theorem passes_iff_shown (g : Datum → Bool) (r : List (Visit Datum)) :
    passes g r = true ↔ ∀ o ∈ shown r, g o = true := by
  rw [passes_iff]
  constructor
  · intro h o ho; obtain ⟨v, hv, h1, rfl⟩ := mem_shown.1 ho; exact h v hv h1
  · intro h v hv h1; exact h _ (mem_shown.2 ⟨v, hv, h1, rfl⟩)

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
  exact (fn_veto_list hf).onceList

/-- (helper) -/
theorem fn_taskClauses : Fn taskClauses := by
  refine Fn.ite Fn.id.isNil (Fn.const _) ?_
  refine Fn.flatMap (g := fun (o : Datum) (T : List (List (Visit Datum))) =>
    (shown (if T.tail.isEmpty = true then T.headD [] else T.tail.headD [])).map fun o' => [(o, true), (o', true)])
    (fn_shown Fn.id.headList) ?_
  refine Fn.map (g := fun (o' : Datum) (q : Datum × List (List (Visit Datum))) => [(q.1, true), (o', true)])
    (fn_shown (Fn.ite Fn.id.snd.tail.isNil Fn.id.snd.headList Fn.id.snd.tail.headList)) ?_
  exact (Fn.id.snd.fst.pair (Fn.const true)).cons (Fn.id.fst.pair (Fn.const true)).single

/-- **The formula is made in polynomial time.** -/
theorem fn_toFormula : Fn toFormula := by
  refine Fn.ite twoTwo_check (Fn.append ?_ ?_) (Fn.const _)
  · exact Fn.flatMap (g := fun (T : List (List (Visit Datum))) (_ : Routes) => taskClauses T) Fn.id.fst
      (fn_taskClauses.comp Fn.id.fst)
  · refine Fn.map (g := fun (P : List (Visit Datum)) (_ : Routes) => (shown P).map fun o => (o, false)) Fn.id.snd ?_
    exact Fn.map (g := fun (o : Datum) (_ : List (Visit Datum) × Routes) => (o, false)) (fn_shown Fn.id.fst)
      (Fn.id.fst.pair (Fn.const false))

/-- (helper) A task of at most two routes is served exactly when its clauses hold. -/
theorem taskClauses_iff (g : Datum → Bool) (T : List (List (Visit Datum))) (hT : T.length ≤ 2) :
    (∃ r ∈ T, passes g r = true) ↔ ∀ C ∈ taskClauses T, ∃ l ∈ C, g l.1 = l.2 := by
  have key : ∀ a b : List (Visit Datum), (passes g a = true ∨ passes g b = true) ↔
      ∀ C ∈ (shown a).flatMap fun o => (shown b).map fun o' => [(o, true), (o', true)], ∃ l ∈ C, g l.1 = l.2 := by
    intro a b
    rw [passes_iff_shown, passes_iff_shown]
    constructor
    · intro h C hC
      obtain ⟨o, ho, hC⟩ := List.mem_flatMap.1 hC
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hC
      rcases h with h | h
      · exact ⟨_, List.mem_cons_self, h o ho⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h o' ho'⟩
    · intro h
      by_contra hne
      push Not at hne
      obtain ⟨⟨o, ho, h1⟩, o', ho', h2⟩ := hne
      obtain ⟨l, hl, h3⟩ := h _ (List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨o', ho', rfl⟩⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact h1 h3
      · exact h2 h3
  match T, hT with
  | [], _ => simp [taskClauses]
  | [r], _ => rw [taskClauses]; simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons,
      List.isEmpty_nil, ite_true, List.headD_cons]; rw [← key]; simp
  | [r, r'], _ => rw [taskClauses]; simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons,
      List.headD_cons]; rw [← key]; simp

/-- **Within part 4's bounds a gate exists exactly when the 2-SAT formula is satisfiable.** -/
theorem toFormula_iff (p : Routes) : (TwoTwo p ∧ GateExists p) ↔ TwoSat (toFormula p) := by
  unfold toFormula
  have h0 : ((p.1.all fun T => decide (T.length ≤ 2)) && p.2.all fun P => decide ((Gates2.vetoObs P).length ≤ 2)) = true ↔
      TwoTwo p := by simp [TwoTwo, List.all_eq_true]
  split_ifs with h
  · have hp := h0.1 h
    have hbad : ∀ (g : Datum → Bool) (P : List (Visit Datum)), passes g P = false ↔
        ∃ l ∈ (shown P).map fun o => (o, false), g l.1 = l.2 := by
      intro g P
      rw [passes_eq_false_iff]
      constructor
      · rintro ⟨v, hv, h1, h2⟩; exact ⟨_, List.mem_map.2 ⟨_, mem_shown.2 ⟨v, hv, h1, rfl⟩, rfl⟩, h2⟩
      · rintro ⟨l, hl, h2⟩
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hl
        obtain ⟨v, hv, h1, rfl⟩ := mem_shown.1 ho
        exact ⟨v, hv, h1, h2⟩
    constructor
    · rintro ⟨-, g, h1, h2⟩
      refine ⟨fun C hC => ?_, g, fun C hC => ?_⟩
      · rcases List.mem_append.1 hC with hC | hC
        · obtain ⟨T, -, hC⟩ := List.mem_flatMap.1 hC
          unfold taskClauses at hC
          split_ifs at hC
          · rw [List.mem_singleton.1 hC]; exact Nat.zero_le _
          all_goals
            obtain ⟨o, -, hC⟩ := List.mem_flatMap.1 hC
            obtain ⟨o', -, rfl⟩ := List.mem_map.1 hC
            exact le_rfl
        · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hC
          rw [List.length_map, shown_length]; exact hp.2 P hP
      · rcases List.mem_append.1 hC with hC | hC
        · obtain ⟨T, hT, hC⟩ := List.mem_flatMap.1 hC
          exact (taskClauses_iff g T (hp.1 T hT)).1 (h1 T hT) C hC
        · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hC
          exact (hbad g P).1 (h2 P hP)
    · rintro ⟨-, g, hg⟩
      refine ⟨hp, g, fun T hT => (taskClauses_iff g T (hp.1 T hT)).2 fun C hC => ?_, fun P hP => (hbad g P).2 ?_⟩
      · exact hg C (List.mem_append_left _ (List.mem_flatMap.2 ⟨T, hT, hC⟩))
      · exact hg _ (List.mem_append_right _ (List.mem_map.2 ⟨P, hP, rfl⟩))
  · refine ⟨fun h1 => absurd (h0.2 h1.1) h, ?_⟩
    rintro ⟨-, g, hg⟩
    obtain ⟨l, hl, -⟩ := hg [] (List.mem_singleton_self _)
    exact absurd hl List.not_mem_nil

/-- **Proposition 4.4(4), in polynomial time.** If 2-satisfiability is in P (Krom 1967; Aspvall, Plass, and Tarjan
1979), then so is the question with at most two routes a task and prohibited routes of at most two observations, the
routes being of any length. The formula is `toFormula`, not `Veil.Gates2.twoRouteCNF`, and linear time is not shown. -/
theorem gate_twoTwo_inP (twoSat_inP : InP InPolyTime (lang TwoSat)) : InP InPolyTime (lang fun p => TwoTwo p ∧ GateExists p) := by
  exact twoSat_inP.of_reduces (reduces_of fn_toFormula toFormula_iff)

end Veil.GateHardness
