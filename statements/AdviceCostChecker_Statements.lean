/-
veil: what the hardness of the advice costs, part 7: a checker for certificates of optimality, in exact arithmetic
(Proposition 10.33(c)). STATEMENTS, 24 December 2026.
Every proof here is `sorry`; `Veil/AdviceCostChecker.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.StepCounts
import Veil.PolyTime
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables
import Veil.AdviceCostSearch

/-!
# Veil.AdviceCostChecker: the checker of Proposition 10.33(c)

A certificate is what a branch and bound leaves behind: a list of steps, each of which either splits the open cell on
top by the level of a term, one new cell for each level, or closes it. A cell is a set of terms with their levels; the
other terms are open. The checker opens with the cell of all configurations, splits as it is told, and closes a cell
only if, recomputed in exact arithmetic with every open term at its level of least value, the cell's bound is at least
the claimed `Φ̲`, or a threshold is passed, or if the levels already set cost more than the budget.

* `checker_sound`: **if it accepts, every feasible configuration has a bound of at least `Φ̲`.** Nothing is assumed of the
  certificate, of who wrote it, or of how. `checker_gap`: so the advice's bound less `Φ̲` bounds its gap.
* `pt_accepts`: it runs in time polynomial in the circumstance and the certificate, whose last entry is the room, in
  unary, that the checker may use for its open cells.
* `checker_complete`: for every true lower bound there is a certificate that it accepts. It may be long: it can list every
  choice.

The cells come from splits, so that they cover the feasible set by construction. For a bare list of cells, with no
account of how they arose, the question whether they cover is not treated here.
-/

open Veil.PolyTime Veil.PolyTime.Datum Veil.StepCounts Finset

namespace Veil.AdviceCost

/-! ## 1. The least level of a term, and a cell filled in -/

/-- (definition) Values with a level, compared by value. -/
def leN (a b : Val × ℕ) : Bool := leV a.1 b.1

/-- (definition) The level of least value on a term. -/
def leastLevel (C : Circ) (i : Datum) : ℕ :=
  (best leN ((lvl C i 0).2, 0) ((List.range (top C i + 1)).map fun j => ((lvl C i j).2, j))).2

/-- (definition) A cell with each open term at its level of least value. -/
def fillIn (C : Circ) (c : Config) : Config := c ++ C.1.map fun s => (s.1, leastLevel C s.1)

/-- (helper) -/
@[fun_prop] theorem pt_leastLevel {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {i : γ → Datum} (hC : PT C) (hi : PT i) :
    PT fun x => leastLevel (C x) (i x) := by
  sorry

/-- (helper) -/
@[fun_prop] theorem pt_fillIn {γ : Type} [PolyTime.Rep γ] {C : γ → Circ} {c : γ → Config} (hC : PT C) (hc : PT c) :
    PT fun x => fillIn (C x) (c x) := by
  sorry

/-- (helper) -/
theorem leastLevel_spec {C : Circ} (hC : Proper C) (i : Datum) :
    leastLevel C i ≤ top C i ∧ ∀ j ≤ top C i, value C i (leastLevel C i) ≤ value C i j := by
  sorry

/-- (helper) -/
theorem choice_const {l : Config} {i : Datum} {k : ℕ} (h : ∀ p ∈ l, p.1 = i → p.2 = k) (hi : i ∈ l.map Prod.fst) :
    choice l i = k := by
  sorry

/-- (definition) **A configuration lies in a cell**: it has the levels that the cell sets. -/
def InCell (σ : Datum → ℕ) (c : Config) : Prop := ∀ e ∈ c, σ e.1 = e.2

/-- (helper) What the filled-in cell chooses, against a configuration in the cell. -/
theorem fillIn_spec {C : Circ} (hC : Proper C) {c : Config} {σ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i) (hc : InCell σ c) :
    ∀ i, choice (fillIn C c) i ≤ top C i ∧ value C i (choice (fillIn C c) i) ≤ value C i (σ i) := by
  sorry

/-- (helper) A bound is no greater where every term has a value no greater. -/
theorem Form.eval_mono {C : Circ} (T : Form) (hT : T.Chances C) {σ τ : Datum → ℕ} (hσ : ∀ i, σ i ≤ top C i)
    (hτ : ∀ i, τ i ≤ top C i) (h : ∀ i, value C i (σ i) ≤ value C i (τ i)) : T.eval C σ ≤ T.eval C τ := by
  sorry

/-! ## 2. The checker -/

/-- (definition) What a certificate says to do with the open cell on top: close it (`true`), or split it by the levels of a
term. -/
abbrev Move : Type := Bool × Datum

/-- (definition) What the checker is given: the circumstance with its thresholds and budget; the claimed lower bound; the
certificate, its moves and its room. -/
abbrev Claim : Type := (Quest × Val) × (List Move × ℕ)

/-- (definition) **Whether a cell may be closed**: its set levels cost more than the budget; or, with every open term at its
level of least value, some threshold is passed, or the bound is at least the one claimed. -/
def closes (q : Quest × Val) (c : Config) : Bool :=
  !leV (priceOf q.1.1.1 c, ⟨1⟩) q.1.2.1 ||
    ((q.1.1.2.any fun h => !leV (valueOf q.1.1.1 h.1 q.1.2.2 (fillIn q.1.1.1 c)) h.2) ||
      leV q.2 (valueOf q.1.1.1 q.1.1.1.2 q.1.2.2 (fillIn q.1.1.1 c)))

/-- (definition) One move, on the open cells and whether all is right so far. -/
def move (q : Quest × Val) (s : Bool × List Config) (t : Move) : Bool × List Config :=
  if s.2.isEmpty = true then (false, []) else
  if t.1 = true then (s.1 && closes q (s.2.headD []), s.2.tail) else
    (s.1 && !((s.2.headD []).any fun e => decide (e.1 = t.2)),
      ((List.range (top q.1.1.1 t.2 + 1)).map fun j => (t.2, j) :: s.2.headD []) ++ s.2.tail)

/-- (definition) What is left after the certificate. Past its room the checker fails. -/
def left (p : Claim) : Bool × List Config := foldG (false, []) p.2.2 (move p.1) (true, [[]]) p.2.1

/-- (definition) **The checker accepts**: every move was right, and no cell is open. -/
def accepts (p : Claim) : Bool := (left p).1 && (left p).2.isEmpty

/-- **The checker runs in polynomial time**, in the size of the circumstance and of the certificate. -/
theorem pt_accepts : PT accepts := by
  sorry

/-- (helper) What a list of level choices with different names costs, over a set of terms. -/
theorem cell_cost {C : Circ} {c : Config} (hnd : (c.map Prod.fst).Nodup) {σ : Datum → ℕ} (hc : InCell σ c) :
    (c.map fun p => cost C p.1 p.2).sum = ∑ i ∈ (c.map Prod.fst).toFinset, cost C i (σ i) := by
  sorry

/-- (helper) -/
theorem menuPrice_sum {C : Circ} (hL : Listed C) (σ : Datum → ℕ) :
    menuPrice C σ = ∑ i ∈ (C.1.map Prod.fst).toFinset, cost C i (σ i) := by
  sorry

/-- (helper) The levels that a cell sets cost no more than a configuration in it. -/
theorem cell_price {C : Circ} (hL : Listed C) {c : Config} (hnd : (c.map Prod.fst).Nodup) {σ : Datum → ℕ}
    (hc : InCell σ c) : (c.map fun p => cost C p.1 p.2).sum ≤ menuPrice C σ := by
  sorry

/-- (helper) What `within` says of the thresholds, read on the trees. -/
theorem thresholds_iff {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {l : Config}
    (hl : ∀ i, choice l i ≤ top x.1.1 i) : (x.1.2.any fun h => !leV (valueOf x.1.1 h.1 x.2.2 l) h.2) = true ↔
      ¬ ∀ p ∈ List.zip Us (x.1.2.map fun h => h.2), p.1.eval x.1.1 (choice l) ≤ rat p.2 := by
  sorry

/-- (helper) A cell that may be closed holds no feasible configuration below the claimed bound. -/
theorem closes_sound {q : Quest × Val} {T : Form} {Us : List Form} (h : Asks q.1 T Us) (hq : 0 < q.2.2.n) {c : Config}
    (hnd : (c.map Prod.fst).Nodup) (hcl : closes q c = true) {σ : Datum → ℕ} (hσ : Feasible q.1 Us σ) (hc : InCell σ c) :
    rat q.2 ≤ T.eval q.1.1.1 σ := by
  sorry

/-- **The checker is sound (Proposition 10.33(c)).** If it accepts, the claimed number is at most the bound of every feasible
configuration. The certificate is arbitrary: nothing is assumed of the search, nor of its arithmetic. -/
theorem checker_sound {p : Claim} {T : Form} {Us : List Form} (h : Asks p.1.1 T Us) (hΦ : 0 < p.1.2.2.n)
    (hacc : accepts p = true) : ∀ σ, Feasible p.1.1 Us σ → rat p.1.2 ≤ T.eval p.1.1.1.1 σ := by
  sorry

/-- **So the advice's bound less the claimed number bounds its gap.** -/
theorem checker_gap {p : Claim} {T : Form} {Us : List Form} (h : Asks p.1.1 T Us) (hΦ : 0 < p.1.2.2.n)
    (hacc : accepts p = true) (adv : Datum → ℕ) : ∀ σ, Feasible p.1.1 Us σ →
      T.eval p.1.1.1.1 adv - T.eval p.1.1.1.1 σ ≤ T.eval p.1.1.1.1 adv - rat p.1.2 := by
  sorry

/-! ## 3. Every true bound has a certificate -/

/-- (definition) The certificate that splits by each of a list of terms, then closes every cell. -/
def fullCert (C : Circ) : List Datum → List Move
  | [] => [(true, Datum.leaf)]
  | i :: is => (false, i) :: (List.replicate (top C i + 1) (fullCert C is)).flatten

/-- (helper) With room enough, the limited loop is the plain one. -/
theorem room_enough {α σ : Type} [PolyTime.Rep σ] [Can σ] (d : σ) (g : σ → α → σ) (s : σ) (l : List α) :
    ∃ M, foldG d M g s l = l.foldl g s := by
  sorry

/-- (helper) A cell that sets every term may be closed, if the claim is true. -/
theorem closes_full {q : Quest × Val} {T : Form} {Us : List Form} (h : Asks q.1 T Us) (hq : 0 < q.2.2.n)
    (htrue : ∀ σ, Feasible q.1 Us σ → rat q.2 ≤ T.eval q.1.1.1 σ) {c : Config} (hnd : (c.map Prod.fst).Nodup)
    (hall : ∀ i ∈ q.1.1.1.1.map Prod.fst, i ∈ c.map Prod.fst) (htop : ∀ p ∈ c, p.2 ≤ top q.1.1.1 p.1) :
    closes q c = true := by
  sorry

/-- **Every true lower bound has a certificate that the checker accepts**, so it refuses none for want of one. -/
theorem checker_complete {x : Quest} {T : Form} {Us : List Form} (h : Asks x T Us) {Φ : Val} (hΦ : 0 < Φ.2.n)
    (htrue : ∀ σ, Feasible x Us σ → rat Φ ≤ T.eval x.1.1 σ) : ∃ cert : List Move × ℕ, accepts ((x, Φ), cert) = true := by
  sorry

end Veil.AdviceCost
