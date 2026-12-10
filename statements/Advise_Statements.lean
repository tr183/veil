/-
veil: release 48, the advice in Lean (Propositions 10.23, 10.24, 11.15, and 12.21). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/Advise.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Menu2
import Veil.Rest

/-!
# Veil.Advise: advising the safeguards, and the advice's optimality

The paper's Section 10 (Proposition 10.23, the advice) and the three gaps the bound could not see (Propositions
10.24, 11.15, and 12.21); the engine is `examples/advise.py`.

A circumstance fixes what is measured now: each term's certified value without new safeguards, which premises hold,
the type of harm, the budget, and the thresholds. The safeguards are grouped in *blocks*: a block is a term of the
model, or the few terms that one safeguard moves together. A block's *local configuration* is the level of each
safeguard on it (two levels for one that is on or off; more for one that comes in amounts: seats, draws of a common
cause, plants per round, a cap, a deposit). A local configuration has a cost in an ordered monoid `M` (one
coordinate per scarce resource: money, compute, reviewer time; under the least-hazard rule honest work refused and
delay are reported, not capped) and a value in a preorder `V b` (the certified value of the block's terms; lower is
better; a premise that fails is a higher value).

The advice: in each block keep the *frontier*, the local configurations no other one beats on both cost and value;
among the configurations drawn from the frontiers that meet the budget and the thresholds, take one of least
objective. The objective is any function monotone in the cost and in every block's value: the least certified
bound, then the least cost (`boundThenCost`), or the least cost that keeps the bound within a target. The regime's
own order after the bound, the worst-off position's floor and then total work, is not monotone in the safeguards
(Proposition 10.7(e)), so it is applied in a second stage, to every configuration of least bound (`two_stage`).
One level split in advance over the levels covers every configuration the advice may choose (`level_split`).

The main result (`advise_spec`, `advise_eq_none_iff`): the advice meets the budget and the thresholds, and no
configuration of the safeguards, at any levels, that meets them has a smaller objective; and the advice is empty only
when no configuration meets them. It holds for every circumstance, since it is proved for every cost, value,
feasible set, and objective of the kind described. `prune_sound` and `partial_bound` make the search with pruning
that `examples/advise.py` runs exact; the last section shows that the paper's bound is monotone, as the result needs.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Veil.Advise

section Setting

variable {β : Type*} [Fintype β] [DecidableEq β]
  {X : β → Type*} [∀ b, Fintype (X b)]
  {V : β → Type*} [∀ b, Preorder (V b)]
  {M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]

/-- **The cost of a configuration**: the sum, over the blocks, of its local configurations' costs. -/
def cost (c : ∀ b, X b → M) (σ : ∀ b, X b) : M := ∑ b, c b (σ b)

/-- **The values of a configuration**: each block's certified value. -/
def vals (v : ∀ b, X b → V b) (σ : ∀ b, X b) : ∀ b, V b := fun b => v b (σ b)

/-- **Dominance in a block.** `y` dominates `x` when it costs no more and its value is no worse. -/
def Dom (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (b : β) (y x : X b) : Prop :=
  c b y ≤ c b x ∧ v b y ≤ v b x

open Classical in
/-- **The frontier of a block**: the local configurations dominated only by those they dominate in turn. -/
noncomputable def front (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (b : β) : Finset (X b) :=
  univ.filter fun x => ∀ y, Dom c v b y x → Dom c v b x y

/-- **The frontier dominates the block.** Every local configuration is dominated by one on the frontier. -/
theorem exists_frontier_dom (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (b : β) (x : X b) :
    ∃ y ∈ front c v b, Dom c v b y x := by
  sorry

/-- **Frontier reduction.** Every configuration is dominated, block by block, by one drawn from the frontiers: it
costs no more, and no block's value is worse. -/
theorem exists_frontier_config (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (σ : ∀ b, X b) :
    ∃ σ' ∈ Fintype.piFinset (front c v), cost c σ' ≤ cost c σ ∧ vals v σ' ≤ vals v σ := by
  sorry

/-- **A feasible set closed downward**: what meets the budget and the thresholds still does at a lower cost and lower
values. -/
def DownClosed (Feas : M → (∀ b, V b) → Prop) : Prop :=
  ∀ m m' w w', m ≤ m' → w ≤ w' → Feas m' w' → Feas m w

/-- **An objective monotone in the cost and in every block's value.** -/
def Mono2 {γ : Type*} [Preorder γ] (Φ : M → (∀ b, V b) → γ) : Prop :=
  ∀ m m' w w', m ≤ m' → w ≤ w' → Φ m w ≤ Φ m' w'

open Classical in
/-- **The candidates**: the configurations drawn from the frontiers that meet the budget and the thresholds. -/
noncomputable def candidates (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (Feas : M → (∀ b, V b) → Prop) :
    Finset (∀ b, X b) :=
  (Fintype.piFinset (front c v)).filter fun σ => Feas (cost c σ) (vals v σ)

/-- (helper) Membership in the candidates. -/
theorem mem_candidates (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (Feas : M → (∀ b, V b) → Prop) (σ : ∀ b, X b) :
    σ ∈ candidates c v Feas ↔ σ ∈ Fintype.piFinset (front c v) ∧ Feas (cost c σ) (vals v σ) := by
  sorry

/-- **Optimality over the frontiers.** For a feasible set closed downward and a monotone objective, every feasible
configuration is matched or beaten by a candidate. -/
theorem frontier_optimal {γ : Type*} [Preorder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Feas : M → (∀ b, V b) → Prop} {Φ : M → (∀ b, V b) → γ} (hF : DownClosed Feas) (hΦ : Mono2 Φ)
    (σ : ∀ b, X b) (hσ : Feas (cost c σ) (vals v σ)) :
    ∃ σ' ∈ candidates c v Feas, Φ (cost c σ') (vals v σ') ≤ Φ (cost c σ) (vals v σ) := by
  sorry

/-- (helper) The candidates hold a configuration of least objective whenever they are not empty. -/
theorem exists_min_candidate {γ : Type*} [LinearOrder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    (Feas : M → (∀ b, V b) → Prop) (Φ : M → (∀ b, V b) → γ) (h : (candidates c v Feas).Nonempty) :
    ∃ σ ∈ candidates c v Feas, ∀ σ' ∈ candidates c v Feas,
      Φ (cost c σ) (vals v σ) ≤ Φ (cost c σ') (vals v σ') := by
  sorry

/-- **The advice**: a candidate of least objective, or nothing when there is no candidate. -/
noncomputable def advise {γ : Type*} [LinearOrder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    (Feas : M → (∀ b, V b) → Prop) (Φ : M → (∀ b, V b) → γ) : Option (∀ b, X b) :=
  if h : (candidates c v Feas).Nonempty then some (Classical.choose (exists_min_candidate c v Feas Φ h)) else none

/-- **The advice is optimal.** The configuration advised meets the budget and the thresholds, and no configuration of
the safeguards, at any levels, that meets them has a smaller objective. -/
theorem advise_spec {γ : Type*} [LinearOrder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Feas : M → (∀ b, V b) → Prop} {Φ : M → (∀ b, V b) → γ} (hF : DownClosed Feas) (hΦ : Mono2 Φ)
    {σ' : ∀ b, X b} (h : advise c v Feas Φ = some σ') :
    Feas (cost c σ') (vals v σ') ∧
      ∀ σ, Feas (cost c σ) (vals v σ) → Φ (cost c σ') (vals v σ') ≤ Φ (cost c σ) (vals v σ) := by
  sorry

/-- **The advice is empty only when nothing is feasible.** It is `none` exactly when no configuration of the
safeguards meets the budget and the thresholds: in target mode, when the target cannot be reached within the budget. -/
theorem advise_eq_none_iff {γ : Type*} [LinearOrder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Feas : M → (∀ b, V b) → Prop} (Φ : M → (∀ b, V b) → γ) (hF : DownClosed Feas) :
    advise c v Feas Φ = none ↔ ∀ σ, ¬ Feas (cost c σ) (vals v σ) := by
  sorry

/-- **Checking an answer on the candidates alone.** A configuration no worse than every candidate is no worse than
every feasible configuration. -/
theorem optimal_of_candidates {γ : Type*} [Preorder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Feas : M → (∀ b, V b) → Prop} {Φ : M → (∀ b, V b) → γ} (hF : DownClosed Feas) (hΦ : Mono2 Φ)
    (σ₀ : ∀ b, X b) (h : ∀ σ ∈ candidates c v Feas, Φ (cost c σ₀) (vals v σ₀) ≤ Φ (cost c σ) (vals v σ)) :
    ∀ σ, Feas (cost c σ) (vals v σ) → Φ (cost c σ₀) (vals v σ₀) ≤ Φ (cost c σ) (vals v σ) := by
  sorry

/-- **A lower value read from the frontier bounds the whole block.** What is no more than every value on a block's
frontier is no more than every value the block can take. -/
theorem front_lo_le (c : ∀ b, X b → M) (v : ∀ b, X b → V b) (b : β) (lo : V b)
    (h : ∀ y ∈ front c v b, lo ≤ v b y) (x : X b) : lo ≤ v b x := by
  sorry

/-! ## Budgets, thresholds, and the order of the objective -/

/-- **Budget and thresholds.** Feasible: within the budget `C` on every resource, and every threshold
`F j w ≤ τ j` met (a stock held below its threshold, a level that recovers, a floor owed to the honest, read as a
function of the values). -/
def budgetFeas {ι : Type*} (C : M) (F : ι → (∀ b, V b) → ℝ) (τ : ι → ℝ) : M → (∀ b, V b) → Prop :=
  fun m w => m ≤ C ∧ ∀ j, F j w ≤ τ j

/-- **Budget and monotone thresholds are closed downward.** -/
theorem budgetFeas_downClosed {ι : Type*} (C : M) (F : ι → (∀ b, V b) → ℝ) (τ : ι → ℝ)
    (hF : ∀ j, Monotone (F j)) : DownClosed (budgetFeas C F τ) := by
  sorry

/-- **The least bound, then the least cost**: the order of the advice's first stage, with the total cost `κ` as the
second key. The regime's order after the bound, the worst-off position's floor and then total work, is applied in the
second stage (`two_stage`), with cost last. -/
def boundThenCost {N : Type*} [LinearOrder N] (F : (∀ b, V b) → ℝ) (κ : M → N) :
    M → (∀ b, V b) → ℝ ×ₗ N :=
  fun m w => toLex (F w, κ m)

/-- **The least bound, then the least cost, is monotone** when the bound and the total cost are. -/
theorem boundThenCost_mono {N : Type*} [LinearOrder N] (F : (∀ b, V b) → ℝ) (κ : M → N)
    (hF : Monotone F) (hκ : Monotone κ) : Mono2 (boundThenCost F κ) := by
  sorry

/-- **The least cost** (target mode: the target is a threshold of `budgetFeas`). -/
theorem cost_mono {N : Type*} [Preorder N] (κ : M → N) (hκ : Monotone κ) :
    Mono2 (fun m (_ : ∀ b, V b) => κ m) := by
  sorry

/-! ## The search with pruning -/

/-- **Pruning loses nothing.** If a candidate kept, `σ₀`, is no worse than every candidate in a skipped part `P`,
a least candidate among those kept is a least candidate of all. -/
theorem prune_sound {α γ : Type*} [Preorder γ] [DecidableEq α] (S P : Finset α) (Φ : α → γ) (σ₀ σs : α)
    (h₀ : σ₀ ∈ S \ P) (hP : ∀ σ ∈ P, Φ σ₀ ≤ Φ σ) (hs : ∀ σ ∈ S \ P, Φ σs ≤ Φ σ) :
    ∀ σ ∈ S, Φ σs ≤ Φ σ := by
  sorry

/-- **The bound of a partial configuration.** Fix the blocks of `A` as `σ` has them, and let `lo b` be no more than
any value block `b` can take. With costs that are never negative, the objective at the fixed blocks' cost and at
the values `lo` elsewhere is at most that of `σ`: no completion of the partial configuration does better, so a part
whose bound is no better than a candidate already found is skipped by `prune_sound`. -/
theorem partial_bound {γ : Type*} [Preorder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Φ : M → (∀ b, V b) → γ} (hΦ : Mono2 Φ) (hc : ∀ b x, 0 ≤ c b x) (A : Finset β) (lo : ∀ b, V b)
    (hlo : ∀ b x, lo b ≤ v b x) (σ : ∀ b, X b) :
    Φ (∑ b ∈ A, c b (σ b)) (fun b => if b ∈ A then v b (σ b) else lo b) ≤ Φ (cost c σ) (vals v σ) := by
  sorry

/-- **An infeasible partial configuration has no feasible completion.** With costs never negative, if the fixed
blocks' cost and the values `lo` elsewhere already fail the budget or a threshold, every completion fails. -/
theorem partial_infeasible (c : ∀ b, X b → M) (v : ∀ b, X b → V b) {Feas : M → (∀ b, V b) → Prop}
    (hF : DownClosed Feas) (hc : ∀ b x, 0 ≤ c b x) (A : Finset β) (lo : ∀ b, V b) (hlo : ∀ b x, lo b ≤ v b x)
    (σ : ∀ b, X b) (h : ¬ Feas (∑ b ∈ A, c b (σ b)) (fun b => if b ∈ A then v b (σ b) else lo b)) :
    ¬ Feas (cost c σ) (vals v σ) := by
  sorry

/-! ### The search at scale: blocks of one safeguard, and the budget left -/

/-- **What an open block can still take.** With costs never negative, a configuration within the budget `C` spends
on any block outside the fixed set `A` no more than `C` less what `A` spends. -/
theorem level_affordable (c : ∀ b, X b → M) (hc : ∀ b x, 0 ≤ c b x) (A : Finset β) (σ : ∀ b, X b) {C : M}
    (hC : cost c σ ≤ C) {b : β} (hb : b ∉ A) : c b (σ b) + ∑ b' ∈ A, c b' (σ b') ≤ C := by
  sorry

/-- **The bound of a partial configuration, with the budget left.** As `partial_bound`, but `lo b` need only be no
more than the values of the levels block `b` could still afford: those whose cost, added to what the fixed blocks
spend, stays within the budget. It bounds every completion within the budget, which is every candidate. -/
theorem partial_bound_affordable {γ : Type*} [Preorder γ] (c : ∀ b, X b → M) (v : ∀ b, X b → V b)
    {Φ : M → (∀ b, V b) → γ} (hΦ : Mono2 Φ) (hc : ∀ b x, 0 ≤ c b x) (A : Finset β) (σ : ∀ b, X b) {C : M}
    (hC : cost c σ ≤ C) (lo : ∀ b, V b)
    (hlo : ∀ b, b ∉ A → ∀ x, c b x + ∑ b' ∈ A, c b' (σ b') ≤ C → lo b ≤ v b x) :
    Φ (∑ b ∈ A, c b (σ b)) (fun b => if b ∈ A then v b (σ b) else lo b) ≤ Φ (cost c σ) (vals v σ) := by
  sorry

/-- **An infeasible partial configuration, with the budget left.** As `partial_infeasible`, with `lo` bounding only
the levels each open block could still afford. -/
theorem partial_infeasible_affordable (c : ∀ b, X b → M) (v : ∀ b, X b → V b) {Feas : M → (∀ b, V b) → Prop}
    (hF : DownClosed Feas) (hc : ∀ b x, 0 ≤ c b x) (A : Finset β) (σ : ∀ b, X b) {C : M} (hC : cost c σ ≤ C)
    (lo : ∀ b, V b) (hlo : ∀ b, b ∉ A → ∀ x, c b x + ∑ b' ∈ A, c b' (σ b') ≤ C → lo b ≤ v b x)
    (h : ¬ Feas (∑ b ∈ A, c b (σ b)) (fun b => if b ∈ A then v b (σ b) else lo b)) :
    ¬ Feas (cost c σ) (vals v σ) := by
  sorry

end Setting

/-- **Certificates on one term combine by the best, and the best is monotone in each.** The value of a term is the
least of the values its safeguards certify (no effect counting as the top); lowering any one lowers it or leaves it.
So the objective is monotone in each safeguard's own effects, and a safeguard can be a block of its own. -/
theorem min_combine_mono {ι α : Type*} [SemilatticeInf α] [OrderTop α] (s : Finset ι) {f g : ι → α}
    (h : ∀ i ∈ s, f i ≤ g i) : s.inf f ≤ s.inf g := by
  sorry

/-- **Counts add, and the sum is monotone in each.** -/
theorem add_combine_mono {ι N : Type*} [AddCommMonoid N] [Preorder N] [IsOrderedAddMonoid N] (s : Finset ι)
    {f g : ι → N} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  sorry

/-- **A search stopped early certifies how far it is from the best.** If every candidate lies under some node `i` of
a set `I` whose bound `lb i` is no more than the objective of each candidate under it, any `ℓ` no more than every
node's bound is no more than the objective of every candidate. With the advice's own region among the nodes, `ℓ` can
be the smaller of the advice's objective and the least of the bounds of the parts left open, so the least objective
lies between `ℓ` and the advice's; with a real-valued objective, the advice exceeds the least by at most its own
objective less `ℓ` (Proposition 10.23(d)). -/
theorem certified_least {α ι γ : Type*} [Preorder γ] (S : Finset α) (I : Finset ι) (Φ : α → γ) (lb : ι → γ)
    (ℓ : γ) (hcover : ∀ σ ∈ S, ∃ i ∈ I, lb i ≤ Φ σ) (hℓ : ∀ i ∈ I, ℓ ≤ lb i) : ∀ σ ∈ S, ℓ ≤ Φ σ := by
  sorry

/-- **One level, split in advance over the levels, covers every configuration** (Proposition 10.23; the catalog's
Section 3.2). Let the level be split over every level `l` of every catalogued safeguard before any qualification data
are seen, the certificate of level `l` failing with chance at most `δ l` under the law `P`. If every configuration's
certified bound holds whenever no level's certificate fails, as it does when the bound is monotone in the terms and
certificates on one term combine by the best, then the chance that the bound of some configuration fails, the advised
one or any other, chosen by any rule from any data, is at most `Σ_l δ l`: the split runs over the levels, not over
the configurations, and rerunning the advice on the same certificates spends nothing more. -/
theorem level_split {X L C : Type} [Fintype X] [Fintype L] [Fintype C] (P : X → ℝ) (hP : ∀ x, 0 ≤ P x)
    (fail : L → X → Bool) (δ : L → ℝ) (hδ : ∀ l, Rest.massOf P (fun x => fail l x = true) ≤ δ l)
    (holds : C → X → Bool) (h : ∀ c x, (∀ l, fail l x = false) → holds c x = true) :
    Rest.massOf P (fun x => ∃ c, holds c x = false) ≤ ∑ l, δ l := by
  sorry

/-- **The second stage: the regime's order after the bound, by listing** (Proposition 10.23). Among a finite,
nonempty set `S` of configurations, those within the resources, one has the least bound `F` and, among those of least
bound, the least key, for any key whatever, monotone or not: the worst-off position's floor (negated), then total
work, then cost. It is found by listing every configuration of least bound; the frontiers cannot be used for this key,
which is not monotone in the safeguards (Proposition 10.7(e)). -/
theorem two_stage {α N : Type*} [LinearOrder N] (S : Finset α) (hS : S.Nonempty) (F : α → ℝ) (key : α → N) :
    ∃ a ∈ S, ∀ b ∈ S, F a < F b ∨ (F a = F b ∧ key a ≤ key b) := by
  sorry

/-! ## How much of a safeguard that comes in amounts -/

/-- **The largest affordable level is the best.** For a safeguard whose value is no worse as its level rises
(more seats, more draws, more plants), the level to take within a budget `B` is the largest one `B` pays for: its
value is no worse than that of any level `B` pays for. -/
theorem largest_affordable_best (n B : ℕ) (cst : ℕ → ℕ) (value : ℕ → ℝ) (hv : Antitone value) (i : ℕ)
    (hi : IsGreatest {j | j ≤ n ∧ cst j ≤ B} i) (j : ℕ) (hj : j ≤ n) (hjB : cst j ≤ B) :
    value i ≤ value j := by
  sorry

/-- **Combining certificates on one term: the best, not the product.** Several certified bounds on one term combine
into the least of them; a product would claim more than two certificates give (the catalog's Section 3.1;
`Veil.MeasuredII.joint_miss_attained`). The least of a base value and the values of the levels chosen is no more than
each of them. -/
theorem best_le {ι : Type*} (s : Finset ι) (base : ℝ) (val : ι → ℝ) (i : ι) (hi : i ∈ s) :
    min base (s.inf' ⟨i, hi⟩ val) ≤ val i := by
  sorry

/-! ## The paper's bound is monotone in its terms -/

/-- **Either of two chances.** `a ⊕ b = a + (1 − a) b`. -/
noncomputable def oplus (a b : ℝ) : ℝ := a + (1 - a) * b

/-- **Either of two chances rises with each, on chances at most 1.** -/
theorem oplus_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (ha' : a' ≤ 1) (hb1 : b ≤ 1) :
    oplus a b ≤ oplus a' b' := by
  sorry

/-- **A seat's pass chance** `ρ = q + (1 − q)(1 − d)` is either of two chances: the seat is the adversary's, or it is
honest and misses (Proposition 7.1; `Veil.one_pass_le`). -/
theorem pass_eq_oplus (q d : ℝ) : q + (1 - q) * (1 - d) = oplus q (1 - d) := by
  sorry

/-- **The escape chance rises with the blind-round chance and the pass chance, and falls with the seats**
(Proposition 7.1): for `s ≤ s' ≤ 1`, `0 ≤ ρ ≤ ρ' ≤ 1`, and `k' ≤ k`, `ῑ(s, ρ, k) ≤ ῑ(s', ρ', k')`. -/
theorem escape_mono {s s' ρ ρ' : ℝ} {k k' : ℕ} (hs : s ≤ s') (hs' : s' ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ')
    (hρ' : ρ' ≤ 1) (hk : k' ≤ k) : Veil.Menu2.escape s ρ k ≤ Veil.Menu2.escape s' ρ' k' := by
  sorry

/-- **The round's charge rises with each term** (Sections 2 and 6; Proposition 10.23(e)): `γ ῑ E + U` rises with
the potency `γ`, the escape chance `ῑ`, the exposure `E`, and the other charges `U`, for a potency, an escape chance,
and an exposure never negative. -/
theorem charge_mono {γ γ' ι ι' E E' U U' : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ') (hι0 : 0 ≤ ι) (hι : ι ≤ ι')
    (hE : 0 ≤ E) (hE' : E ≤ E') (hU : U ≤ U') : γ * ι * E + U ≤ γ' * ι' * E' + U' := by
  sorry

/-- **A sum of routes is monotone** when each route's bound is: the total certified hazard over every route of the
catalog. -/
theorem sum_routes_mono {ρ W : Type*} [Preorder W] (R : Finset ρ) (B : ρ → W → ℝ) (hB : ∀ r ∈ R, Monotone (B r)) :
    Monotone fun w => ∑ r ∈ R, B r w := by
  sorry

/-- **A premise as a switch.** A route's bound is `f w` while its premise holds (`p = false`) and the full charge
`full` when it fails (`p = true`); it is monotone in the premise and the values when `f` is monotone and never above
the full charge. -/
theorem switch_mono {W : Type*} [Preorder W] (f : W → ℝ) (full : ℝ) (hf : Monotone f) (hfull : ∀ w, f w ≤ full) :
    Monotone fun pw : Bool × W => if pw.1 then full else f pw.2 := by
  sorry

/-! ## Three gaps the bound could not see (Propositions 10.24, 11.15, and 12.21) -/

/-- **Work the gate ran beyond what it admitted passed no check.** If the executed exposure `X` is at most
`A(1 + μ)`, the admitted exposure `A` escaping with chance `ι` and the excess escaping with chance `1` carry hazard
at most `γ A (ι + μ)`: the excess share `μ` enters the charge beside the escape chance, not multiplied by it
(Proposition 12.21). -/
theorem unadmitted_charge {γ ι A X μ : ℝ} (hγ : 0 ≤ γ) (hX : X ≤ A * (1 + μ)) :
    γ * ι * A + γ * (X - A) ≤ γ * A * (ι + μ) := by
  sorry

/-- **Two meters held apart.** Charging the larger of two counts covers what ran whenever either count is complete:
the premise weakens from one authentic meter to two that do not both under-count (Proposition 12.21). -/
theorem max_meter_covers {X G B : ℝ} (h : X ≤ G ∨ X ≤ B) : X ≤ max G B := by
  sorry

/-- **Unforeseeable audits bound the excess over all time.** Each round is audited with chance `r ∈ (0, 1]`, and an
excess found removes the operator. If its `j`-th excess round (counting from `0`) contributes at most `E (1 − r)^j` in
expectation, `E` here being the most the governor lets one round exceed (the paper's `(g − 1)E`, for an admitted
exposure `E` and a governor's factor `g`), the operator's expected total excess over all time is at most `E / r`,
whichever rounds it picks (Proposition 12.21(3)). -/
theorem audit_excess_le {r E : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : ℕ → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hx : ∀ j, x j ≤ E * (1 - r) ^ j) : Summable x ∧ ∑' j, x j ≤ E / r := by
  sorry

/-- **The capture charge rises with the entry rate and falls as terms end faster** (Proposition 10.21(b)'s
last bound, `Σ_t b_t^{m*} / ((m* − 1)! τ^{m* − 1})`, term by term): for `0 ≤ b ≤ b'` and `0 < τ' ≤ τ`,
`b^m / τ^(m − 1) ≤ b'^m / τ'^(m − 1)`, where `τ` is the rate at which terms end (Proposition 10.24(c)). -/
theorem capture_charge_mono {b b' τ τ' : ℝ} (m : ℕ) (hb : 0 ≤ b) (hbb : b ≤ b') (hτ' : 0 < τ') (hττ : τ' ≤ τ) :
    b ^ m / τ ^ (m - 1) ≤ b' ^ m / τ' ^ (m - 1) := by
  sorry

/-- **Harm by omission keeps the total hazard monotone.** The round's total hazard `H` plus the hazard `h` averted per
unit of protective work times the protective work `R` refused or delayed rises with each (Proposition 11.15). -/
theorem omission_mono {H H' h h' R R' : ℝ} (hH : H ≤ H') (hh0 : 0 ≤ h) (hh : h ≤ h') (hR0 : 0 ≤ R) (hR : R ≤ R') :
    H + h * R ≤ H' + h' * R' := by
  sorry

end Veil.Advise
