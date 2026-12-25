/-
veil: release 52, subsystems and their budgets (Propositions 5.8, 5.9, 10.25, and 10.26, and Lemma S6.1). STATEMENTS,
9 December 2026. Every proof here is `sorry`. The proof file `Veil/Decompose.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
It imports Mathlib alone.
-/
import Mathlib

/-!
# Veil.Decompose: the advice and the allowance by subsystems

*Frontiers.* The frontier of a set is its minimal elements (`front`). Frontiers pass through any map that is
monotone in each argument, within any feasible set closed downward (`front_image2`, Lemma S6.1): so a subsystem
summarized by its frontier is a block of Proposition 10.23 at the next level (Proposition 10.25(a), (b), (d)). Merging
frontiers of subsystems that share only resources is associative and commutative, and merging a list in any order
gives the frontier of the sum (`merge_assoc`, `merge_comm`, `mergeAll_eq`, `mergeAll_perm`; Proposition 10.25(b)).
The frontier kept without the budget serves every budget (`front_serves_every_budget`, Proposition 10.25(d)), and holds at most
one point per cost and boundary key (`front_injOn_key`, Proposition 10.26(a)).

*Conservative charges.* Charging what crosses by any separable overestimate is safe, and its loss is at most the
overestimate's excess at the optimum (`conservative_safe_and_loss`, Proposition 10.25(e)); for a route reading one term on
each side the excess is at most the weight times the two ranges (`cut_price_product`, `cut_price_oplus`, Proposition 10.25(e)).

*The size of a subsystem.* With subsystem cost `c e^{α S}` and overhead `a` each, the total
`(n / S)(c e^{α S} + a)` has a single minimizer over `S > 0`, the root of `c e^{α S}(α S − 1) = a`, which exists
and is unique, and is the Lambert form `(α S − 1) e^{α S − 1} = a / (e c)` (`size_optimal`, `size_root_exists`,
`size_root_unique`, `size_balance_lambert`; Proposition 10.26(b)). With an overhead that grows with the size, the
best size need not be the whole (`growing_overhead_least_at_one`).

*Ledgers.* Ledgers of subsystems compose: with every harm attributed to some ledger, each ledger's cover, the joint
spend within `L₀` on every path, and the certificates' failure within `δ`, the chance of a severe harm is at most
`δ + L₀` (`ledgers_compose`, Proposition 5.8). Each premise is needed (`DecomposeControls`). An adversary that may put
all its seats in one subsystem is charged validly when each subsystem charges the whole adversary (`seats_split`).
A threshold split additively keeps attribution (`threshold_split`). The split of `L₀` that equalizes marginal value
is optimal (`equimarginal_optimal`), and for log utility it is proportional to the weights (`log_split_optimal`).
-/

open Set MeasureTheory
open scoped Pointwise ENNReal

set_option linter.unusedSectionVars false

namespace Veil.Decompose

/-! ## Frontiers through a monotone map (Lemma S6.1) -/

section Frontier

/-- **The frontier of a set**: its minimal elements. Lower is better. -/
def front {γ : Type*} [Preorder γ] (S : Set γ) : Set γ := {x | Minimal (· ∈ S) x}

/-- **A cover from below.** `P'` lies in `P`, and every element of `P` lies above some element of `P'`. -/
def Covers {α : Type*} [Preorder α] (P' P : Set α) : Prop := P' ⊆ P ∧ ∀ a ∈ P, ∃ a' ∈ P', a' ≤ a

/-- (helper) Every set covers itself. -/
theorem covers_self {α : Type*} [Preorder α] (P : Set α) : Covers P P := by
  sorry

/-- **A finite set is covered by its frontier.** -/
theorem front_covers {α : Type*} [Preorder α] {P : Set α} (hP : P.Finite) : Covers (front P) P := by
  sorry

/-- **Sets that cover one another from below have the same frontier** (in a partial order). -/
theorem front_eq_of_covers {γ : Type*} [PartialOrder γ] {S T : Set γ} (h : Covers S T) :
    front T = front S := by
  sorry

/-- **Lemma S6.1 (frontiers through a monotone map).** Let `f` be monotone in each argument, and `D` closed downward
(the budget and the thresholds that become decidable at this node). If `P'` covers `P` and `Q'` covers `Q` from
below, the feasible images of `P × Q` and of `P' × Q'` have the same frontier. With `P'`, `Q'` the frontiers of
finite `P`, `Q` (`front_image2_fronts`), this is Proposition 10.25(a): a node's frontier is the frontier of the merged
frontiers of its children. -/
theorem front_image2 {α β γ : Type*} [Preorder α] [Preorder β] [PartialOrder γ]
    (f : α → β → γ) (hf₁ : ∀ b, Monotone fun a => f a b) (hf₂ : ∀ a, Monotone (f a))
    {D : Set γ} (hD : IsLowerSet D) {P P' : Set α} {Q Q' : Set β}
    (hP : Covers P' P) (hQ : Covers Q' Q) :
    front (image2 f P Q ∩ D) = front (image2 f P' Q' ∩ D) := by
  sorry

/-- **Proposition 10.25(a).** A node's frontier from its children's frontiers. -/
theorem front_image2_fronts {α β γ : Type*} [Preorder α] [Preorder β] [PartialOrder γ]
    (f : α → β → γ) (hf₁ : ∀ b, Monotone fun a => f a b) (hf₂ : ∀ a, Monotone (f a))
    {D : Set γ} (hD : IsLowerSet D) {P : Set α} {Q : Set β} (hP : P.Finite) (hQ : Q.Finite) :
    front (image2 f P Q ∩ D) = front (image2 f (front P) (front Q) ∩ D) := by
  sorry

/-- **Proposition 10.25(d): the frontier serves every budget, and every monotone objective.** For any feasible
set closed downward (a budget, thresholds), each feasible point of a finite set is dominated by a feasible point of
its frontier, which is no worse under any monotone objective. -/
theorem front_serves_every_budget {γ R : Type*} [Preorder γ] [Preorder R] {S D : Set γ} (hS : S.Finite)
    (hD : IsLowerSet D) (Φ : γ → R) (hΦ : Monotone Φ) :
    ∀ x ∈ S ∩ D, ∃ y ∈ front S ∩ D, y ≤ x ∧ Φ y ≤ Φ x := by
  sorry

/-- **Proposition 10.26(a): one frontier point per key.** Summaries are a key (cost and boundary contributions) and a
hazard in a linear order. Two points of the frontier with the same key are equal, so the frontier is no larger than
the set of keys. -/
theorem front_injOn_key {K H : Type*} [PartialOrder K] [LinearOrder H] (S : Set (K × H)) :
    InjOn Prod.fst (front S) := by
  sorry

end Frontier

/-! ## Merging subsystems that share only resources (Proposition 10.25(b), (e)) -/

section Merge

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- **Merging two frontiers**: the frontier of their Minkowski sum. -/
def merge (A B : Set M) : Set M := front (A + B)

/-- (helper) Addition is monotone in the left argument. -/
theorem add_mono_left (b : M) : Monotone fun a : M => a + b := by
  sorry

/-- (helper) Addition is monotone in the right argument. -/
theorem add_mono_right (a : M) : Monotone fun b : M => a + b := by
  sorry

/-- **A frontier on the left may replace its set.** -/
theorem front_add_left {P : Set M} (hP : P.Finite) (Q : Set M) : front (front P + Q) = front (P + Q) := by
  sorry

/-- **A frontier on the right may replace its set.** -/
theorem front_add_right (P : Set M) {Q : Set M} (hQ : Q.Finite) : front (P + front Q) = front (P + Q) := by
  sorry

/-- **Merging is associative.** -/
theorem merge_assoc {A B C : Set M} (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) :
    merge (merge A B) C = merge A (merge B C) := by
  sorry

/-- **Merging is commutative.** -/
theorem merge_comm (A B : Set M) : merge A B = merge B A := by
  sorry

/-- **The frontier `{0}` is the identity.** -/
theorem merge_zero {A : Set M} (hA : A.Finite) : merge 0 (front A) = front A := by
  sorry

/-- **Merging a list of subsystems**, one by one. -/
def mergeAll : List (Set M) → Set M
  | [] => front 0
  | A :: l => merge A (mergeAll l)

/-- (helper) A finite sum of finite sets is finite. -/
theorem sum_finite (l : List (Set M)) (hl : ∀ A ∈ l, A.Finite) : l.sum.Finite := by
  sorry

/-- **Proposition 10.25(b): the merged frontier is the frontier of the sum.** -/
theorem mergeAll_eq (l : List (Set M)) (hl : ∀ A ∈ l, A.Finite) : mergeAll l = front l.sum := by
  sorry

/-- **Proposition 10.25(b): any order of merging gives the same frontier.** -/
theorem mergeAll_perm {l l' : List (Set M)} (hp : l.Perm l') (hl : ∀ A ∈ l, A.Finite) :
    mergeAll l = mergeAll l' := by
  sorry

end Merge

/-! ## Charging what crosses conservatively (Proposition 10.25(e)) -/

section Conservative

/-- **Proposition 10.25(e).** Replace the true bound `H` by any overestimate `G` on the feasible set, and choose
by `G`. The bound `G` reports for its choice is safe, and the choice's true bound is above the optimum by at most
`G − H` at the optimum, so by at most any bound `Γ` on the excess. -/
theorem conservative_safe_and_loss {σ : Type*} (H G : σ → ℝ) (F : Set σ) (hHG : ∀ s ∈ F, H s ≤ G s)
    {sg sstar : σ} (hsg : sg ∈ F) (hmin : ∀ s ∈ F, G sg ≤ G s) (hstar : sstar ∈ F)
    (Γ : ℝ) (hΓ : ∀ s ∈ F, G s - H s ≤ Γ) :
    H sg ≤ G sg ∧ H sg - H sstar ≤ G sstar - H sstar ∧ H sg - H sstar ≤ Γ := by
  sorry

/-- **Proposition 10.25(e), a product route cut in two.** For `w x y` with `x` in one subsystem and `y` in the other,
the separable charge `w x ȳ + w ℓₓ y − w ℓₓ ȳ` is an overestimate, and its excess is at most `w (x̄ − ℓₓ)(ȳ − ℓ_y)`.
-/
theorem cut_price_product (w x y lx ly xb yb : ℝ) (hw : 0 ≤ w) (hx : lx ≤ x) (hxb : x ≤ xb)
    (hy : ly ≤ y) (hyb : y ≤ yb) :
    w * x * y ≤ w * x * yb + w * lx * y - w * lx * yb ∧
      (w * x * yb + w * lx * y - w * lx * yb) - w * x * y ≤ w * (xb - lx) * (yb - ly) := by
  sorry

/-- **Either of two**: `a ⊕ b = a + b − a b`. -/
def oplus (a b : ℝ) : ℝ := a + b - a * b

/-- **Proposition 10.25(e), an either-of route cut in two.** For `w (x ⊕ y)`, the separable charge
`w (x ⊕ ℓ_y) + w (ℓₓ ⊕ y) − w (ℓₓ ⊕ ℓ_y)` is an overestimate, and its excess is at most `w (x̄ − ℓₓ)(ȳ − ℓ_y)`. -/
theorem cut_price_oplus (w x y lx ly xb yb : ℝ) (hw : 0 ≤ w) (hx : lx ≤ x) (hxb : x ≤ xb)
    (hy : ly ≤ y) (hyb : y ≤ yb) :
    w * oplus x y ≤ w * oplus x ly + w * oplus lx y - w * oplus lx ly ∧
      (w * oplus x ly + w * oplus lx y - w * oplus lx ly) - w * oplus x y ≤ w * (xb - lx) * (yb - ly) := by
  sorry

end Conservative

/-! ## The size of a subsystem (Proposition 10.26(b)) -/

section Size

/-- **The total cost of subsystems of `S` blocks**: `n / S` subsystems, each costing `c e^{α S}` to solve plus an
overhead `a`. -/
noncomputable def sizeCost (n c α a S : ℝ) : ℝ := n / S * (c * Real.exp (α * S) + a)

/-- **Proposition 10.26(b): the root of the balance equation is the unique minimizer.** If `S₀ > 0` solves
`c e^{α S₀}(α S₀ − 1) = a`, every other `S > 0` costs strictly more. -/
theorem size_optimal {n c α a S₀ : ℝ} (hn : 0 < n) (hc : 0 < c) (hα : 0 < α) (hS₀ : 0 < S₀)
    (hbal : c * Real.exp (α * S₀) * (α * S₀ - 1) = a) {S : ℝ} (hS : 0 < S) (hne : S ≠ S₀) :
    sizeCost n c α a S₀ < sizeCost n c α a S := by
  sorry

/-- **Proposition 10.26(b): the balance equation has a positive root.** -/
theorem size_root_exists {c α a : ℝ} (hc : 0 < c) (hα : 0 < α) (ha : 0 ≤ a) :
    ∃ S₀, 0 < S₀ ∧ c * Real.exp (α * S₀) * (α * S₀ - 1) = a := by
  sorry

/-- **Proposition 10.26(b): the root is unique.** -/
theorem size_root_unique {c α a S₀ S₁ : ℝ} (hc : 0 < c) (hα : 0 < α) (h₀ : 0 < S₀) (h₁ : 0 < S₁)
    (hb₀ : c * Real.exp (α * S₀) * (α * S₀ - 1) = a) (hb₁ : c * Real.exp (α * S₁) * (α * S₁ - 1) = a) :
    S₀ = S₁ := by
  sorry

/-- **Proposition 10.26(b), the Lambert form.** `c e^{α S}(α S − 1) = a` exactly when `x = α S − 1` solves
`x e^x = a / (e c)`; so `S* = (1 + W(a / (e c))) / α`. -/
theorem size_balance_lambert {c α a S : ℝ} (hc : 0 < c) :
    c * Real.exp (α * S) * (α * S - 1) = a ↔
      (α * S - 1) * Real.exp (α * S - 1) = a / (Real.exp 1 * c) := by
  sorry

/-- **A growing overhead does not put the best size at the whole (Proposition 10.26(b)).** With `c = α = 1` and the
overhead `a(S) = S`, size `1` costs no more than any size `S > 0`. -/
theorem growing_overhead_least_at_one {n S : ℝ} (hn : 0 < n) (hS : 0 < S) :
    sizeCost n 1 1 1 1 ≤ sizeCost n 1 1 S S := by
  sorry

end Size

/-! ## Ledgers of subsystems (Propositions 5.8 and 5.9) -/

section Ledgers

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Attribution**: every severe harm in a round is charged by some ledger. -/
def Attribution (I : Finset ι) (T : ℕ) (harm : ℕ → Set Ω) (S : ι → ℕ → Set Ω) : Prop :=
  ∀ t < T, harm (t + 1) ⊆ ⋃ i ∈ I, S i (t + 1)

/-- **Certificates fall and stay fallen**: a certificate that holds at the horizon held at every earlier round. -/
def Falls (I : Finset ι) (T : ℕ) (G : ι → ℕ → Set Ω) : Prop :=
  ∀ i ∈ I, ∀ t ≤ T, G i T ⊆ G i t

/-- **Each ledger's cover**, integrated. Each ledger gets it from its conditional cover on its own filtration by
the tower property, as in Corollary 5.2's second form (`Veil.Rest.joint_cover_general`). -/
def Cover (μ : Measure Ω) (I : Finset ι) (T : ℕ) (S G : ι → ℕ → Set Ω) (a : ι → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ i ∈ I, ∀ t < T, μ (S i (t + 1) ∩ G i t) ≤ ∫⁻ ω, a i t ω ∂μ

/-- (helper) The allotments are measurable. -/
def Meas (I : Finset ι) (T : ℕ) (a : ι → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ i ∈ I, ∀ t < T, Measurable (a i t)

/-- **Joint spend**: on every path, all ledgers' allotments together stay within `L₀`. -/
def Spend (I : Finset ι) (T : ℕ) (a : ι → ℕ → Ω → ℝ≥0∞) (L₀ : ℝ≥0∞) : Prop :=
  ∀ ω, ∑ i ∈ I, ∑ t ∈ Finset.range T, a i t ω ≤ L₀

/-- **Certificates**: the chance that some ledger's certificate has failed by the horizon is within `δ`. -/
def Certs (μ : Measure Ω) (I : Finset ι) (T : ℕ) (G : ι → ℕ → Set Ω) (δ : ℝ≥0∞) : Prop :=
  μ (⋃ i ∈ I, (G i T)ᶜ) ≤ δ

/-- **Proposition 5.8 (ledgers of subsystems compose).** No independence between the subsystems and no common
information are needed: each ledger's cover is on its own filtration, and the union bound joins them. A ledger may
itself be split the same way (apply the theorem inside it). -/
theorem ledgers_compose (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (T : ℕ)
    (harm : ℕ → Set Ω) (S G : ι → ℕ → Set Ω) (a : ι → ℕ → Ω → ℝ≥0∞) (δ L₀ : ℝ≥0∞)
    (hA : Attribution I T harm S) (hF : Falls I T G) (hC : Cover μ I T S G a) (hM : Meas I T a)
    (hS : Spend I T a L₀) (hG : Certs μ I T G δ) :
    μ (⋃ t ∈ Finset.range T, harm (t + 1)) ≤ δ + L₀ := by
  sorry

/-- **Proposition 5.8, an adversary that concentrates, the valid way to charge an adversary with seats in two subsystems.** If each subsystem's
charge covers any `m` of its own seats, the two charges together cover any `m` seats of the union: each subsystem
charges the whole adversary. -/
theorem seats_split {κ : Type*} [DecidableEq κ] (e : κ → ℝ) (s₁ s₂ t : Finset κ) (m : ℕ) (B₁ B₂ : ℝ)
    (h₁ : ∀ u ⊆ s₁, u.card ≤ m → ∑ i ∈ u, e i ≤ B₁) (h₂ : ∀ u ⊆ s₂, u.card ≤ m → ∑ i ∈ u, e i ≤ B₂)
    (ht : t ⊆ s₁ ∪ s₂) (hm : t.card ≤ m) : ∑ i ∈ t, e i ≤ B₁ + B₂ := by
  sorry

/-- **Proposition 5.8, harm that aggregates, a threshold split additively keeps attribution.** If each subsystem's stock is below its
share and the shares add up to at most the threshold, the total is below the threshold. -/
theorem threshold_split {x₁ x₂ s₁ s₂ s : ℝ} (h₁ : x₁ < s₁) (h₂ : x₂ < s₂) (hs : s₁ + s₂ ≤ s) :
    x₁ + x₂ < s := by
  sorry

/-- (helper) **Equal marginal value, pointwise form.** If the value of each subsystem at `L i` lies below the
supporting line at `L* i` with slope `μ'`, and the shares spend no more than `L*` does, the split `L*` is no worse. -/
theorem equimarginal_core {κ : Type*} (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar L : κ → ℝ) (L₀ μ' : ℝ)
    (hμ : 0 ≤ μ') (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hsup : ∀ i ∈ I, V i (L i) ≤ V i (Lstar i) + μ' * (L i - Lstar i)) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  sorry

/-- **Proposition 5.9(b): the split that equalizes marginal value is optimal.** If every subsystem's value lies
below its supporting line at `L* i`, all with the same slope `μ' ≥ 0` (the shadow price of the allowance), and the
`L* i` add up to `L₀`, no split of `L₀` gives more total value. -/
theorem equimarginal_optimal {κ : Type*} (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar : κ → ℝ) (L₀ μ' : ℝ)
    (hμ : 0 ≤ μ') (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hsup : ∀ i ∈ I, ∀ x, 0 ≤ x → V i x ≤ V i (Lstar i) + μ' * (x - Lstar i))
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  sorry

/-- **Proposition 5.9(c): for log utility the optimal split is proportional to the weights.** With value
`v i · log L i`, the split `L₀ v i / Σ v` is at least as good as any split of `L₀` into positive shares. -/
theorem log_split_optimal {κ : Type*} (I : Finset κ) (v : κ → ℝ) (hv : ∀ i ∈ I, 0 < v i) (L₀ : ℝ)
    (hL₀ : 0 < L₀) (L : κ → ℝ) (hL : ∀ i ∈ I, 0 < L i) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, v i * Real.log (L i) ≤ ∑ i ∈ I, v i * Real.log (L₀ * v i / ∑ j ∈ I, v j) := by
  sorry

end Ledgers

end Veil.Decompose
