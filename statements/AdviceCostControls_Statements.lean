/-
veil: what the hardness of the advice costs, part 10: controls (Proposition 10.33). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- **A written bound is the bound of one tree only.** -/
theorem post_injective {T T' : Form} (h : T.post = T'.post) : T = T' := by
  sorry

/-- (helper) A configuration within the levels is the one that its written form chooses. -/
theorem choice_writeOut_eq (C : Circ) {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) : choice (writeOut C σ) = σ := by
  sorry

/-- (helper) Among the configurations within a budget some has the least bound. -/
theorem exists_least (C : Circ) (T : Form) (q : ℚ) (hC : Proper C) (hq : 0 ≤ q) : ∃ l : Config,
    (∀ i, choice l i ≤ top C i) ∧ (T.price C (choice l) : ℚ) ≤ q ∧
      ∀ σ, (∀ i, σ i ≤ top C i) → (T.price C σ : ℚ) ≤ q → T.eval C (choice l) ≤ T.eval C σ := by
  sorry

/-- **Some map is a scheme on every circumstance**, with no claim on its time. -/
theorem some_scheme : ∃ A, IsScheme (fun _ _ => True) A := by
  sorry

/-- **Some map gives an approximate Pareto set on every circumstance**, with no claim on its time. -/
theorem some_list : ∃ A, IsList (fun _ _ => True) A := by
  sorry

/-! ## 2. Each term once, and a term twice -/

/-- (helper) -/
theorem vert_ne {u v : Datum} (h : u ≠ v) : vert u ≠ vert v := by
  sorry

/-- **One edge**: each term once. -/
theorem edge_once {u v : Datum} (h : u ≠ v) : (graphForm [(u, v)]).route.Once := by
  sorry

/-- **Two edges that share a vertex**: its term appears twice. -/
theorem path_not_once (u v w : Datum) : ¬ (graphForm [(u, v), (v, w)]).route.Once := by
  sorry

/-- (definition) The graph of one edge. -/
def oneEdge : Graph := ([Datum.leaf, node Datum.leaf Datum.leaf], [(Datum.leaf, node Datum.leaf Datum.leaf)])

/-- **The scheme at work**: on the graph of one edge, at the budget `1` and `K₀ = 1 + 1 / 2`, it returns a configuration of
cost at most `1` and bound `0`, a cover. -/
theorem worked_scheme : (graphForm oneEdge.2).price (graphCirc oneEdge)
      (choice (scheme ((graphCirc oneEdge, room (graphCirc oneEdge)), ((⟨1⟩, ⟨1⟩), 2)))) ≤ 1 ∧
    (graphForm oneEdge.2).eval (graphCirc oneEdge)
      (choice (scheme ((graphCirc oneEdge, room (graphCirc oneEdge)), ((⟨1⟩, ⟨1⟩), 2)))) ≤ 0 := by
  sorry

/-! ## 3. Chances are needed -/

/-- **`⊕` falls as a part rises, above `1`.** So the least of a bound need not come from the least of its parts there. -/
theorem either_falls : Op.either.app 2 2 < Op.either.app 1 2 := by
  sorry

/-! ## 4. The checker refuses -/

/-- **A false claim is refused, whatever the certificate.** -/
theorem false_claim_refused {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {Φ : Val} (hΦ : 0 < Φ.2.n)
    {σ : Datum → ℕ} (hσ : Feasible x Us σ) (hlt : T.eval x.1.1 σ < rat Φ) (cert : List Move × ℕ) :
    accepts ((x, Φ), cert) = false := by
  sorry

/-- **With no moves, nothing is accepted.** -/
theorem no_moves_refused (q : Quest × Val) (M : ℕ) : accepts (q, ([], M)) = false := by
  sorry

/-- (definition) The circumstance of one edge, at the budget `0`, with no thresholds. -/
def edgeQuest : Quest := ((graphCirc oneEdge, []), ((⟨0⟩, ⟨1⟩), room (graphCirc oneEdge)))

/-- **A worked certificate**: at the budget `0` every configuration of the one edge has a bound of at least `1`. The
certificate splits by one end, then the cell with that end off by the other end; the cell with both off closes by its bound,
and the two others by their cost. -/
theorem worked_checker : ∃ M, accepts ((edgeQuest, (⟨1⟩, ⟨1⟩)), ([(false, vert Datum.leaf),
    (false, vert (node Datum.leaf Datum.leaf)), (true, Datum.leaf), (true, Datum.leaf), (true, Datum.leaf)], M)) = true := by
  sorry

/-! ## 5. Each configuration its own bound -/

/-- **Charged another configuration's bound, the ledger's conclusion can fail.** Two configurations, the least with bound `0`
and one with bound `1` under which a severe harm is sure. The second is installed. Its own bound covers; the allowance
is that of the least; and the chance of a severe harm in the first round, `1`, is above it. -/
theorem other_bound_fails : ∃ (S : ℕ → Set Unit) (b : Bool → ℝ), b false = 0 ∧ b true = 1 ∧
    (MeasureTheory.Measure.dirac ()) (S 1) ≤ ENNReal.ofReal (b true) ∧
      ¬ (MeasureTheory.Measure.dirac ()) (⋃ t ∈ range 1, S (t + 1)) ≤ ENNReal.ofReal (b false) := by
  sorry

end Veil.AdviceCostControls
