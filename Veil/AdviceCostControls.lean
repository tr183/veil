/-
veil: what the hardness of the advice costs, part 10: controls (Proposition 10.33). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LedgerSpace
import Veil.StepCounts
import Veil.PolyTime
import Veil.HardProblems
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables
import Veil.AdviceCost
import Veil.AdviceCostSearch
import Veil.AdviceCostTerms
import Veil.AdviceCostChecker
import Veil.AdviceCostLedger

/-!
# Veil.AdviceCostControls: controls for Proposition 10.33

1. **A scheme can be had, slowly**: some map is a scheme on every circumstance, and some map gives the list
   (`some_scheme`, `some_list`). So what `no_scheme` and `no_list` rule out, unless P = NP, is the time and nothing else.
2. **The two classes differ**: the circumstance of a graph of one edge has each term once, and there the scheme finds a
   cover (`edge_once`, `worked_scheme`); that of a path of two edges has a term twice (`path_not_once`).
3. **Chances are needed**: `⊕` falls as a part rises above `1` (`either_falls`).
4. **The checker refuses**: a false claim, whatever the certificate (`false_claim_refused`), and any claim with no moves or
   no room (`no_moves_refused`). It accepts a worked certificate (`worked_checker`).
5. **Each configuration must be charged its own bound**: charged the least one's bound instead, the ledger's conclusion can
   fail (`other_bound_fails`).
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.HardProblems Veil.StepCounts Veil.AdviceCost Finset

namespace Veil.AdviceCostControls

/-! ## 1. Some map is a scheme on every circumstance -/

/-- (helper) Reading a written bound back: one item, on a stack of trees. -/
def readItem (st : List Form) (t : ℕ × Datum) : List Form :=
  match t.1, st with
  | 0, st => .term t.2 :: st
  | 1, b :: a :: st => .node .mul a b :: st
  | 2, b :: a :: st => .node .add a b :: st
  | 3, b :: a :: st => .node .least a b :: st
  | 4, b :: a :: st => .node .greatest a b :: st
  | 5, b :: a :: st => .node .either a b :: st
  | 6, .term i :: a :: st => .seats a i :: st
  | _, st => st

/-- (helper) -/
theorem read_post (T : Form) (st : List Form) : T.post.foldl readItem st = T :: st := by
  induction T generalizing st with
  | term i => rfl
  | node o l r hl hr =>
    rw [Form.post, List.foldl_append, List.foldl_append, hl, hr]
    cases o <;> rfl
  | seats l i hl => rw [Form.post, List.foldl_append, hl]; rfl

/-- **A written bound is the bound of one tree only.** -/
theorem post_injective {T T' : Form} (h : T.post = T'.post) : T = T' := by
  have h1 := read_post T []
  rw [h, read_post T' []] at h1
  exact (List.cons.inj h1).1.symm

/-- (helper) A configuration within the levels is the one that its written form chooses. -/
theorem choice_writeOut_eq (C : Circ) {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) : choice (writeOut C σ) = σ := by
  funext i
  by_cases h : i ∈ C.1.map Prod.fst
  · exact choice_writeOut C σ h
  · have h1 : lvls C i = [] := by
      rcases lvls_mem C i with h2 | ⟨s, hs, h3, -⟩
      · exact h2
      · exact absurd (List.mem_map.2 ⟨s, hs, h3⟩) h
    have h2 : σ i = 0 := by have := hσ i; rw [top, h1] at this; simpa using this
    rcases choice_mem (writeOut C σ) i with h3 | h3
    · rw [h3, h2]
    · obtain ⟨s, hs, h4⟩ := List.mem_map.1 h3
      exact absurd (List.mem_map.2 ⟨s, hs, (congrArg Prod.fst h4 : s.1 = i)⟩) h

/-- (helper) Among the configurations within a budget some has the least bound. -/
theorem exists_least (C : Circ) (T : Form) (q : ℚ) (hC : Proper C) (hq : 0 ≤ q) : ∃ l : Config,
    (∀ i, choice l i ≤ top C i) ∧ (T.price C (choice l) : ℚ) ≤ q ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ q → T.eval C (choice l) ≤ T.eval C σ := by
  classical
  let L : List Config := (C.1.map fun s => (List.range (top C s.1 + 1)).map fun j => (s.1, j)).sections
  have hL : ∀ σ, (∀ i, σ i ≤ top C i) → writeOut C σ ∈ L := by
    intro σ hσ
    rw [List.mem_sections, writeOut, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun s _ => List.mem_map.2 ⟨σ s.1, List.mem_range.2 (Nat.lt_succ_of_le (hσ s.1)), rfl⟩
  let F : Finset Config := L.toFinset.filter fun l => (∀ i, choice l i ≤ top C i) ∧ (T.price C (choice l) : ℚ) ≤ q
  have hF : ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ q → writeOut C σ ∈ F := fun σ hσ hc => by
    rw [mem_filter, List.mem_toFinset, choice_writeOut_eq C hσ]; exact ⟨hL σ hσ, hσ, hc⟩
  have h0 : T.price C (fun _ => 0) = 0 := sum_eq_zero fun i _ => hC.cost_zero i
  obtain ⟨l, hl, h⟩ := exists_min_image F (fun l => T.eval C (choice l))
    ⟨_, hF (fun _ => 0) (fun _ => Nat.zero_le _) (by rw [h0]; simpa using hq)⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hl
  refine ⟨l, h1, h2, fun σ hσ hc => ?_⟩
  have := h _ (hF σ hσ hc)
  rwa [choice_writeOut_eq C hσ] at this

/-- **Some map is a scheme on every circumstance**, with no claim on its time. -/
theorem some_scheme : ∃ A, IsScheme (fun _ _ => True) A := by
  classical
  have key : ∀ x : Ask, ∃ l : Config, ∀ T : Form, Meets x.1.1 T x.1.2 → 0 < x.2.1.2.n → (∀ i, choice l i ≤ top x.1.1 i) ∧
      (T.price x.1.1 (choice l) : ℚ) ≤ rat x.2.1 ∧
        ∀ σ, (∀ i, σ i ≤ top x.1.1 i) → (T.price x.1.1 σ : ℚ) ≤ rat x.2.1 → T.eval x.1.1 (choice l) ≤ T.eval x.1.1 σ := by
    intro x
    by_cases h : ∃ T, Meets x.1.1 T x.1.2
    · obtain ⟨T, hT⟩ := h
      obtain ⟨l, hl⟩ := exists_least x.1.1 T (rat x.2.1) hT.proper (rat_nonneg _)
      refine ⟨l, fun T' hT' _ => ?_⟩
      rw [post_injective (hT'.post.symm.trans hT.post)]; exact hl
    · exact ⟨[], fun T hT => absurd ⟨T, hT⟩ h⟩
  choose A hA using key
  refine ⟨A, fun C T R q n hM _ hq hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hA ((C, R), (q, n)) T hM hq
  refine ⟨h1, h2.trans ?_, h3⟩
  have : (0 : ℚ) ≤ 1 / n := by positivity
  nlinarith [mul_nonneg this (rat_nonneg q)]

/-- **Some map gives an approximate Pareto set on every circumstance**, with no claim on its time. -/
theorem some_list : ∃ A, IsList (fun _ _ => True) A := by
  obtain ⟨A, hA⟩ := some_scheme; exact ⟨_, gridList_right hA⟩

/-! ## 2. Each term once, and a term twice -/

/-- (helper) -/
theorem vert_ne {u v : Datum} (h : u ≠ v) : vert u ≠ vert v := by
  exact fun h1 => h (by simpa [vert] using h1)

/-- **One edge**: each term once. -/
theorem edge_once {u v : Datum} (h : u ≠ v) : (graphForm [(u, v)]).route.Once := by
  refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
  · simpa [Form.route, Route.terms] using vert_ne h
  · simp [graphForm, Form.route, Route.terms, vert]

/-- **Two edges that share a vertex**: its term appears twice. -/
theorem path_not_once (u v w : Datum) : ¬ (graphForm [(u, v), (v, w)]).route.Once := by
  rintro ⟨-, -, h⟩
  exact Finset.disjoint_left.1 h (show vert v ∈ _ by simp [graphForm, Form.route, Route.terms])
    (by simp [Form.route, Route.terms])

/-- (definition) The graph of one edge. -/
def oneEdge : Graph := ([Datum.leaf, node Datum.leaf Datum.leaf], [(Datum.leaf, node Datum.leaf Datum.leaf)])

/-- **The scheme at work**: on the graph of one edge, at the budget `1` and `K₀ = 1 + 1 / 2`, it returns a configuration of
cost at most `1` and bound `0`, a cover. -/
theorem worked_scheme : (graphForm oneEdge.2).price (graphCirc oneEdge)
      (choice (scheme ((graphCirc oneEdge, room (graphCirc oneEdge)), ((⟨1⟩, ⟨1⟩), 2)))) ≤ 1 ∧
    (graphForm oneEdge.2).eval (graphCirc oneEdge)
      (choice (scheme ((graphCirc oneEdge, room (graphCirc oneEdge)), ((⟨1⟩, ⟨1⟩), 2)))) ≤ 0 := by
  have hG : IsGraph oneEdge := by rw [← isGraph_iff]; decide
  obtain ⟨-, h2, h3⟩ := scheme_right (graphCirc oneEdge) (graphForm oneEdge.2) (room (graphCirc oneEdge)) (⟨1⟩, ⟨1⟩) 2
    (graph_meets oneEdge) (edge_once (by simp)) one_pos two_pos
  constructor
  · have h4 := h2.trans_lt (by norm_num [rat] : (1 + 1 / ((2 : ℕ) : ℚ)) * rat (⟨1⟩, ⟨1⟩) < ((2 : ℕ) : ℚ))
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  · obtain ⟨σ, hσ, h5, h6⟩ := cover_config hG (S := {Datum.leaf}) (by simp [oneEdge]) (by simp [oneEdge])
    rw [← h6]
    refine h3 σ hσ ?_
    have : ((graphForm oneEdge.2).price (graphCirc oneEdge) σ : ℚ) ≤ ((1 : ℕ) : ℚ) := by exact_mod_cast h5
    simpa [rat] using this

/-! ## 3. Chances are needed -/

/-- **`⊕` falls as a part rises, above `1`.** So the least of a bound need not come from the least of its parts there. -/
theorem either_falls : Op.either.app 2 2 < Op.either.app 1 2 := by norm_num [Op.app]

/-! ## 4. The checker refuses -/

/-- **A false claim is refused, whatever the certificate.** -/
theorem false_claim_refused {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {Φ : Val} (hΦ : 0 < Φ.2.n)
    {σ : Datum → ℕ} (hσ : Feasible x Us σ) (hlt : T.eval x.1.1 σ < rat Φ) (cert : List Move × ℕ) :
    accepts ((x, Φ), cert) = false := by
  by_contra h1
  exact absurd (checker_sound (p := ((x, Φ), cert)) h hΦ (by simpa using h1) σ hσ) (not_le.2 hlt)

/-- **With no moves, nothing is accepted.** -/
theorem no_moves_refused (q : Quest × Val) (M : ℕ) : accepts (q, ([], M)) = false := by
  unfold accepts left foldG cap
  rw [List.foldl_nil]
  split_ifs <;> rfl

/-- (definition) The circumstance of one edge, at the budget `0`, with no thresholds. -/
def edgeQuest : Quest := ((graphCirc oneEdge, []), ((⟨0⟩, ⟨1⟩), room (graphCirc oneEdge)))

/-- **A worked certificate**: at the budget `0` every configuration of the one edge has a bound of at least `1`. The
certificate splits by one end, then the cell with that end off by the other end; the cell with both off closes by its bound,
and the two others by their cost. -/
theorem worked_checker : ∃ M, accepts ((edgeQuest, (⟨1⟩, ⟨1⟩)), ([(false, vert Datum.leaf),
    (false, vert (node Datum.leaf Datum.leaf)), (true, Datum.leaf), (true, Datum.leaf), (true, Datum.leaf)], M)) = true := by
  obtain ⟨M, hM⟩ := room_enough (false, ([] : List Config)) (move (edgeQuest, (⟨1⟩, ⟨1⟩))) (true, [[]])
    [(false, vert Datum.leaf), (false, vert (node Datum.leaf Datum.leaf)), (true, Datum.leaf), (true, Datum.leaf),
      (true, Datum.leaf)]
  refine ⟨M, ?_⟩
  unfold accepts left
  rw [hM]
  decide +kernel

/-! ## 5. Each configuration its own bound -/

/-- **Charged another configuration's bound, the ledger's conclusion can fail.** Two configurations, the least with bound `0`
and one with bound `1` under which a severe harm is sure. The second is installed. Its own bound covers; the allowance
is that of the least; and the chance of a severe harm in the first round, `1`, is above it. -/
theorem other_bound_fails : ∃ (S : ℕ → Set Unit) (b : Bool → ℝ), b false = 0 ∧ b true = 1 ∧
    (MeasureTheory.Measure.dirac ()) (S 1) ≤ ENNReal.ofReal (b true) ∧
      ¬ (MeasureTheory.Measure.dirac ()) (⋃ t ∈ range 1, S (t + 1)) ≤ ENNReal.ofReal (b false) := by
  refine ⟨fun _ => Set.univ, fun i => if i then 1 else 0, by simp, by simp, by simp, by simp⟩

end Veil.AdviceCostControls
