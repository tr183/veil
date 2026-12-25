/-
veil: release 52, subsystems and their budgets (Propositions 5.8, 5.9, 10.25, and 10.26, and Lemma S6.1). PROOFS,
9 December 2026. The statements are those of statements/Decompose_Statements.lean, word for word. Helper lemmas carry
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
  exact ⟨subset_rfl, fun a ha => ⟨a, ha, le_rfl⟩⟩

/-- **A finite set is covered by its frontier.** -/
theorem front_covers {α : Type*} [Preorder α] {P : Set α} (hP : P.Finite) : Covers (front P) P := by
  refine ⟨fun x hx => hx.1, fun a ha => ?_⟩
  obtain ⟨b, hba, hb⟩ := hP.exists_le_minimal ha
  exact ⟨b, hb, hba⟩

/-- **Sets that cover one another from below have the same frontier** (in a partial order). -/
theorem front_eq_of_covers {γ : Type*} [PartialOrder γ] {S T : Set γ} (h : Covers S T) :
    front T = front S := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := h.2 x hx.1
    have hxs : x = s := le_antisymm (hx.2 (h.1 hs) hsx) hsx
    refine ⟨by rw [hxs]; exact hs, fun y hy hyx => hx.2 (h.1 hy) hyx⟩
  · intro hx
    refine ⟨h.1 hx.1, fun y hy hyx => ?_⟩
    obtain ⟨s, hs, hsy⟩ := h.2 y hy
    exact (hx.2 hs (hsy.trans hyx)).trans hsy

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
  apply front_eq_of_covers
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hd⟩
    exact ⟨⟨a, hP.1 ha, b, hQ.1 hb, rfl⟩, hd⟩
  · rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hd⟩
    obtain ⟨a', ha', haa⟩ := hP.2 a ha
    obtain ⟨b', hb', hbb⟩ := hQ.2 b hb
    have hle : f a' b' ≤ f a b := (hf₁ b' haa).trans (hf₂ a hbb)
    exact ⟨f a' b', ⟨⟨a', ha', b', hb', rfl⟩, hD hle hd⟩, hle⟩

/-- **Proposition 10.25(a).** A node's frontier from its children's frontiers. -/
theorem front_image2_fronts {α β γ : Type*} [Preorder α] [Preorder β] [PartialOrder γ]
    (f : α → β → γ) (hf₁ : ∀ b, Monotone fun a => f a b) (hf₂ : ∀ a, Monotone (f a))
    {D : Set γ} (hD : IsLowerSet D) {P : Set α} {Q : Set β} (hP : P.Finite) (hQ : Q.Finite) :
    front (image2 f P Q ∩ D) = front (image2 f (front P) (front Q) ∩ D) := by
  exact front_image2 f hf₁ hf₂ hD (front_covers hP) (front_covers hQ)

/-- **Proposition 10.25(d): the frontier serves every budget, and every monotone objective.** For any feasible
set closed downward (a budget, thresholds), each feasible point of a finite set is dominated by a feasible point of
its frontier, which is no worse under any monotone objective. -/
theorem front_serves_every_budget {γ R : Type*} [Preorder γ] [Preorder R] {S D : Set γ} (hS : S.Finite)
    (hD : IsLowerSet D) (Φ : γ → R) (hΦ : Monotone Φ) :
    ∀ x ∈ S ∩ D, ∃ y ∈ front S ∩ D, y ≤ x ∧ Φ y ≤ Φ x := by
  rintro x ⟨hx, hxD⟩
  obtain ⟨y, hy, hyx⟩ := (front_covers hS).2 x hx
  exact ⟨y, ⟨hy, hD hyx hxD⟩, hyx, hΦ hyx⟩

/-- **Proposition 10.26(a): one frontier point per key.** Summaries are a key (cost and boundary contributions) and a
hazard in a linear order. Two points of the frontier with the same key are equal, so the frontier is no larger than
the set of keys. -/
theorem front_injOn_key {K H : Type*} [PartialOrder K] [LinearOrder H] (S : Set (K × H)) :
    InjOn Prod.fst (front S) := by
  intro x hx y hy hxy
  rcases le_total x.2 y.2 with h | h
  · have hle : x ≤ y := ⟨le_of_eq hxy, h⟩
    exact le_antisymm hle (hy.2 hx.1 hle)
  · have hle : y ≤ x := ⟨le_of_eq hxy.symm, h⟩
    exact (le_antisymm hle (hx.2 hy.1 hle)).symm

end Frontier

/-! ## Merging subsystems that share only resources (Proposition 10.25(b), (e)) -/

section Merge

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- **Merging two frontiers**: the frontier of their Minkowski sum. -/
def merge (A B : Set M) : Set M := front (A + B)

/-- (helper) Addition is monotone in the left argument. -/
theorem add_mono_left (b : M) : Monotone fun a : M => a + b := by
  exact fun _ _ h => add_le_add h le_rfl

/-- (helper) Addition is monotone in the right argument. -/
theorem add_mono_right (a : M) : Monotone fun b : M => a + b := by
  exact fun _ _ h => add_le_add le_rfl h

/-- **A frontier on the left may replace its set.** -/
theorem front_add_left {P : Set M} (hP : P.Finite) (Q : Set M) : front (front P + Q) = front (P + Q) := by
  have h := front_image2 (fun a b : M => a + b) add_mono_left add_mono_right isLowerSet_univ
    (front_covers hP) (covers_self Q)
  rw [Set.inter_univ, Set.inter_univ, Set.image2_add, Set.image2_add] at h
  exact h.symm

/-- **A frontier on the right may replace its set.** -/
theorem front_add_right (P : Set M) {Q : Set M} (hQ : Q.Finite) : front (P + front Q) = front (P + Q) := by
  have h := front_image2 (fun a b : M => a + b) add_mono_left add_mono_right isLowerSet_univ
    (covers_self P) (front_covers hQ)
  rw [Set.inter_univ, Set.inter_univ, Set.image2_add, Set.image2_add] at h
  exact h.symm

/-- **Merging is associative.** -/
theorem merge_assoc {A B C : Set M} (hA : A.Finite) (hB : B.Finite) (hC : C.Finite) :
    merge (merge A B) C = merge A (merge B C) := by
  unfold merge
  rw [front_add_left (hA.add hB), front_add_right A (hB.add hC), add_assoc]

/-- **Merging is commutative.** -/
theorem merge_comm (A B : Set M) : merge A B = merge B A := by
  unfold merge
  rw [add_comm]

/-- **The frontier `{0}` is the identity.** -/
theorem merge_zero {A : Set M} (hA : A.Finite) : merge 0 (front A) = front A := by
  unfold merge
  rw [zero_add]
  exact (front_eq_of_covers (front_covers hA)).symm

/-- **Merging a list of subsystems**, one by one. -/
def mergeAll : List (Set M) → Set M
  | [] => front 0
  | A :: l => merge A (mergeAll l)

/-- (helper) A finite sum of finite sets is finite. -/
theorem sum_finite (l : List (Set M)) (hl : ∀ A ∈ l, A.Finite) : l.sum.Finite := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.sum_cons]
    exact (hl A (by simp)).add (ih fun B hB => hl B (by simp [hB]))

/-- **Proposition 10.25(b): the merged frontier is the frontier of the sum.** -/
theorem mergeAll_eq (l : List (Set M)) (hl : ∀ A ∈ l, A.Finite) : mergeAll l = front l.sum := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    have hl' : ∀ B ∈ l, B.Finite := fun B hB => hl B (by simp [hB])
    rw [mergeAll, ih hl', merge, front_add_right A (sum_finite l hl'), List.sum_cons]

/-- **Proposition 10.25(b): any order of merging gives the same frontier.** -/
theorem mergeAll_perm {l l' : List (Set M)} (hp : l.Perm l') (hl : ∀ A ∈ l, A.Finite) :
    mergeAll l = mergeAll l' := by
  have hl' : ∀ A ∈ l', A.Finite := fun A hA => hl A (hp.symm.subset hA)
  rw [mergeAll_eq l hl, mergeAll_eq l' hl', hp.sum_eq]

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
  have h1 := hHG sg hsg
  have h2 := hmin sstar hstar
  have h3 := hΓ sstar hstar
  exact ⟨h1, by linarith, by linarith⟩

/-- **Proposition 10.25(e), a product route cut in two.** For `w x y` with `x` in one subsystem and `y` in the other,
the separable charge `w x ȳ + w ℓₓ y − w ℓₓ ȳ` is an overestimate, and its excess is at most `w (x̄ − ℓₓ)(ȳ − ℓ_y)`.
-/
theorem cut_price_product (w x y lx ly xb yb : ℝ) (hw : 0 ≤ w) (hx : lx ≤ x) (hxb : x ≤ xb)
    (hy : ly ≤ y) (hyb : y ≤ yb) :
    w * x * y ≤ w * x * yb + w * lx * y - w * lx * yb ∧
      (w * x * yb + w * lx * y - w * lx * yb) - w * x * y ≤ w * (xb - lx) * (yb - ly) := by
  have e : (w * x * yb + w * lx * y - w * lx * yb) - w * x * y = w * (x - lx) * (yb - y) := by ring
  have h0 : 0 ≤ w * (x - lx) * (yb - y) :=
    mul_nonneg (mul_nonneg hw (by linarith)) (by linarith)
  have h1 : w * (x - lx) ≤ w * (xb - lx) := mul_le_mul_of_nonneg_left (by linarith) hw
  have h2 : w * (x - lx) * (yb - y) ≤ w * (xb - lx) * (yb - ly) :=
    mul_le_mul h1 (by linarith) (by linarith) (mul_nonneg hw (by linarith))
  constructor <;> linarith

/-- **Either of two**: `a ⊕ b = a + b − a b`. -/
def oplus (a b : ℝ) : ℝ := a + b - a * b

/-- **Proposition 10.25(e), an either-of route cut in two.** For `w (x ⊕ y)`, the separable charge
`w (x ⊕ ℓ_y) + w (ℓₓ ⊕ y) − w (ℓₓ ⊕ ℓ_y)` is an overestimate, and its excess is at most `w (x̄ − ℓₓ)(ȳ − ℓ_y)`. -/
theorem cut_price_oplus (w x y lx ly xb yb : ℝ) (hw : 0 ≤ w) (hx : lx ≤ x) (hxb : x ≤ xb)
    (hy : ly ≤ y) (hyb : y ≤ yb) :
    w * oplus x y ≤ w * oplus x ly + w * oplus lx y - w * oplus lx ly ∧
      (w * oplus x ly + w * oplus lx y - w * oplus lx ly) - w * oplus x y ≤ w * (xb - lx) * (yb - ly) := by
  have e : (w * oplus x ly + w * oplus lx y - w * oplus lx ly) - w * oplus x y = w * (x - lx) * (y - ly) := by
    unfold oplus; ring
  have h0 : 0 ≤ w * (x - lx) * (y - ly) :=
    mul_nonneg (mul_nonneg hw (by linarith)) (by linarith)
  have h1 : w * (x - lx) ≤ w * (xb - lx) := mul_le_mul_of_nonneg_left (by linarith) hw
  have h2 : w * (x - lx) * (y - ly) ≤ w * (xb - lx) * (yb - ly) :=
    mul_le_mul h1 (by linarith) (by linarith) (mul_nonneg hw (by linarith))
  constructor <;> linarith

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
  unfold sizeCost
  have hE : Real.exp (α * S) = Real.exp (α * S₀) * Real.exp (α * (S - S₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx : α * (S - S₀) ≠ 0 := mul_ne_zero hα.ne' (sub_ne_zero.2 hne)
  have hlt : α * (S - S₀) + 1 < Real.exp (α * (S - S₀)) := Real.add_one_lt_exp hx
  have hms : α * (S - S₀) = α * S - α * S₀ := mul_sub α S S₀
  have hE0 : 0 < Real.exp (α * S₀) := Real.exp_pos (α * S₀)
  rw [← hbal, hE]
  have hL : n / S₀ * (c * Real.exp (α * S₀) + c * Real.exp (α * S₀) * (α * S₀ - 1))
      = n * c * Real.exp (α * S₀) * α := by
    rw [div_mul_eq_mul_div, div_eq_iff hS₀.ne']
    ring
  have hR : n / S * (c * (Real.exp (α * S₀) * Real.exp (α * (S - S₀))) + c * Real.exp (α * S₀) * (α * S₀ - 1))
      = n * c * Real.exp (α * S₀) * (Real.exp (α * (S - S₀)) + α * S₀ - 1) / S := by
    ring
  rw [hL, hR, lt_div_iff₀ hS]
  have hpos : 0 < n * c * Real.exp (α * S₀) := mul_pos (mul_pos hn hc) hE0
  have hkey : α * S < Real.exp (α * (S - S₀)) + α * S₀ - 1 := by linarith
  calc n * c * Real.exp (α * S₀) * α * S = n * c * Real.exp (α * S₀) * (α * S) := by ring
    _ < n * c * Real.exp (α * S₀) * (Real.exp (α * (S - S₀)) + α * S₀ - 1) :=
        mul_lt_mul_of_pos_left hkey hpos

/-- **Proposition 10.26(b): the balance equation has a positive root.** -/
theorem size_root_exists {c α a : ℝ} (hc : 0 < c) (hα : 0 < α) (ha : 0 ≤ a) :
    ∃ S₀, 0 < S₀ ∧ c * Real.exp (α * S₀) * (α * S₀ - 1) = a := by
  have hα0 : α ≠ 0 := hα.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hK : (0 : ℝ) ≤ (2 + a / c) / α := by positivity
  have hcont : ContinuousOn (fun S : ℝ => c * Real.exp (α * S) * (α * S - 1)) (Icc 0 ((2 + a / c) / α)) := by
    fun_prop
  have h0 : (fun S : ℝ => c * Real.exp (α * S) * (α * S - 1)) 0 ≤ a := by
    simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, mul_neg_one]
    linarith
  have hKv : a ≤ (fun S : ℝ => c * Real.exp (α * S) * (α * S - 1)) ((2 + a / c) / α) := by
    have hαK : α * ((2 + a / c) / α) = 2 + a / c := mul_div_cancel₀ _ hα0
    simp only [hαK]
    have h1 : 1 ≤ Real.exp (2 + a / c) := Real.one_le_exp (by positivity)
    have h3 : c * (2 + a / c - 1) = c + a := by
      have : c * (a / c) = a := mul_div_cancel₀ a hc0
      linear_combination this
    calc a ≤ c + a := by linarith
      _ = 1 * (c * (2 + a / c - 1)) := by rw [h3]; ring
      _ ≤ Real.exp (2 + a / c) * (c * (2 + a / c - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by rw [h3]; linarith)
      _ = c * Real.exp (2 + a / c) * (2 + a / c - 1) := by ring
  obtain ⟨S₀, hS₀, hval⟩ := intermediate_value_Icc hK hcont ⟨h0, hKv⟩
  refine ⟨S₀, lt_of_le_of_ne hS₀.1 ?_, hval⟩
  rintro rfl
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, mul_neg_one] at hval
  linarith

/-- **Proposition 10.26(b): the root is unique.** -/
theorem size_root_unique {c α a S₀ S₁ : ℝ} (hc : 0 < c) (hα : 0 < α) (h₀ : 0 < S₀) (h₁ : 0 < S₁)
    (hb₀ : c * Real.exp (α * S₀) * (α * S₀ - 1) = a) (hb₁ : c * Real.exp (α * S₁) * (α * S₁ - 1) = a) :
    S₀ = S₁ := by
  by_contra hne
  have i₁ := size_optimal (n := 1) one_pos hc hα h₀ hb₀ h₁ (Ne.symm hne)
  have i₂ := size_optimal (n := 1) one_pos hc hα h₁ hb₁ h₀ hne
  linarith

/-- **Proposition 10.26(b), the Lambert form.** `c e^{α S}(α S − 1) = a` exactly when `x = α S − 1` solves
`x e^x = a / (e c)`; so `S* = (1 + W(a / (e c))) / α`. -/
theorem size_balance_lambert {c α a S : ℝ} (hc : 0 < c) :
    c * Real.exp (α * S) * (α * S - 1) = a ↔
      (α * S - 1) * Real.exp (α * S - 1) = a / (Real.exp 1 * c) := by
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [Real.exp_sub, eq_div_iff (mul_ne_zero he hc.ne')]
  have h : (α * S - 1) * (Real.exp (α * S) / Real.exp 1) * (Real.exp 1 * c)
      = c * Real.exp (α * S) * (α * S - 1) := by
    calc (α * S - 1) * (Real.exp (α * S) / Real.exp 1) * (Real.exp 1 * c)
        = (α * S - 1) * (Real.exp (α * S) / Real.exp 1 * Real.exp 1) * c := by ring
      _ = (α * S - 1) * Real.exp (α * S) * c := by rw [div_mul_cancel₀ _ he]
      _ = c * Real.exp (α * S) * (α * S - 1) := by ring
  rw [h]

/-- **A growing overhead does not put the best size at the whole (Proposition 10.26(b)).** With `c = α = 1` and the
overhead `a(S) = S`, size `1` costs no more than any size `S > 0`. -/
theorem growing_overhead_least_at_one {n S : ℝ} (hn : 0 < n) (hS : 0 < S) :
    sizeCost n 1 1 1 1 ≤ sizeCost n 1 1 S S := by
  unfold sizeCost
  have h1 : S ≤ Real.exp (S - 1) := by linarith [Real.add_one_le_exp (S - 1)]
  have h2 : Real.exp 1 * S ≤ Real.exp S := by
    calc Real.exp 1 * S ≤ Real.exp 1 * Real.exp (S - 1) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp S := by rw [← Real.exp_add]; ring_nf
  simp only [one_mul, mul_one, div_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hS]
  nlinarith [mul_le_mul_of_nonneg_left h2 hn.le]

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
  have hsub : (⋃ t ∈ Finset.range T, harm (t + 1)) ⊆
      (⋃ i ∈ I, (G i T)ᶜ) ∪ ⋃ i ∈ I, ⋃ t ∈ Finset.range T, (S i (t + 1) ∩ G i t) := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_range] at hω
    obtain ⟨t, ht, hh⟩ := hω
    have h := hA t ht hh
    simp only [Set.mem_iUnion] at h
    obtain ⟨i, hi, hSi⟩ := h
    by_cases hGt : ω ∈ G i t
    · right
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨i, hi, t, ht, hSi, hGt⟩
    · left
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, fun hT => hGt (hF i hi t ht.le hT)⟩
  have hint : ∫⁻ ω, ∑ i ∈ I, ∑ t ∈ Finset.range T, a i t ω ∂μ
      = ∑ i ∈ I, ∑ t ∈ Finset.range T, ∫⁻ ω, a i t ω ∂μ := by
    rw [lintegral_finsetSum I (f := fun i ω => ∑ t ∈ Finset.range T, a i t ω)
      (fun i hi => Finset.measurable_sum _ fun t ht => hM i hi t (Finset.mem_range.1 ht))]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact lintegral_finsetSum _ fun t ht => hM i hi t (Finset.mem_range.1 ht)
  have hspend : ∫⁻ ω, ∑ i ∈ I, ∑ t ∈ Finset.range T, a i t ω ∂μ ≤ L₀ := by
    calc ∫⁻ ω, ∑ i ∈ I, ∑ t ∈ Finset.range T, a i t ω ∂μ ≤ ∫⁻ _, L₀ ∂μ := lintegral_mono fun ω => hS ω
      _ = L₀ := by rw [lintegral_const, measure_univ, mul_one]
  have hunion : μ (⋃ i ∈ I, ⋃ t ∈ Finset.range T, (S i (t + 1) ∩ G i t))
      ≤ ∑ i ∈ I, ∑ t ∈ Finset.range T, μ (S i (t + 1) ∩ G i t) :=
    (measure_biUnion_finset_le I _).trans (Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _)
  have hcov : ∑ i ∈ I, ∑ t ∈ Finset.range T, μ (S i (t + 1) ∩ G i t)
      ≤ ∑ i ∈ I, ∑ t ∈ Finset.range T, ∫⁻ ω, a i t ω ∂μ :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun t ht => hC i hi t (Finset.mem_range.1 ht)
  calc μ (⋃ t ∈ Finset.range T, harm (t + 1))
      ≤ μ ((⋃ i ∈ I, (G i T)ᶜ) ∪ ⋃ i ∈ I, ⋃ t ∈ Finset.range T, (S i (t + 1) ∩ G i t)) := measure_mono hsub
    _ ≤ μ (⋃ i ∈ I, (G i T)ᶜ) + μ (⋃ i ∈ I, ⋃ t ∈ Finset.range T, (S i (t + 1) ∩ G i t)) :=
        measure_union_le _ _
    _ ≤ δ + L₀ := add_le_add hG (hunion.trans (hcov.trans (by rw [← hint]; exact hspend)))

/-- **Proposition 5.8, an adversary that concentrates, the valid way to charge an adversary with seats in two subsystems.** If each subsystem's
charge covers any `m` of its own seats, the two charges together cover any `m` seats of the union: each subsystem
charges the whole adversary. -/
theorem seats_split {κ : Type*} [DecidableEq κ] (e : κ → ℝ) (s₁ s₂ t : Finset κ) (m : ℕ) (B₁ B₂ : ℝ)
    (h₁ : ∀ u ⊆ s₁, u.card ≤ m → ∑ i ∈ u, e i ≤ B₁) (h₂ : ∀ u ⊆ s₂, u.card ≤ m → ∑ i ∈ u, e i ≤ B₂)
    (ht : t ⊆ s₁ ∪ s₂) (hm : t.card ≤ m) : ∑ i ∈ t, e i ≤ B₁ + B₂ := by
  rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ s₁)]
  have hA : t.filter (· ∈ s₁) ⊆ s₁ := fun x hx => (Finset.mem_filter.1 hx).2
  have hB : t.filter (· ∉ s₁) ⊆ s₂ := by
    intro x hx
    obtain ⟨hxt, hxs⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_union.1 (ht hxt) with h | h
    · exact absurd h hxs
    · exact h
  exact add_le_add (h₁ _ hA ((Finset.card_filter_le _ _).trans hm))
    (h₂ _ hB ((Finset.card_filter_le _ _).trans hm))

/-- **Proposition 5.8, harm that aggregates, a threshold split additively keeps attribution.** If each subsystem's stock is below its
share and the shares add up to at most the threshold, the total is below the threshold. -/
theorem threshold_split {x₁ x₂ s₁ s₂ s : ℝ} (h₁ : x₁ < s₁) (h₂ : x₂ < s₂) (hs : s₁ + s₂ ≤ s) :
    x₁ + x₂ < s := by
  linarith

/-- (helper) **Equal marginal value, pointwise form.** If the value of each subsystem at `L i` lies below the
supporting line at `L* i` with slope `μ'`, and the shares spend no more than `L*` does, the split `L*` is no worse. -/
theorem equimarginal_core {κ : Type*} (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar L : κ → ℝ) (L₀ μ' : ℝ)
    (hμ : 0 ≤ μ') (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hsup : ∀ i ∈ I, V i (L i) ≤ V i (Lstar i) + μ' * (L i - Lstar i)) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  have h1 := Finset.sum_le_sum hsup
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum] at h1
  have h2 : μ' * (∑ i ∈ I, L i - L₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  linarith

/-- **Proposition 5.9(b): the split that equalizes marginal value is optimal.** If every subsystem's value lies
below its supporting line at `L* i`, all with the same slope `μ' ≥ 0` (the shadow price of the allowance), and the
`L* i` add up to `L₀`, no split of `L₀` gives more total value. -/
theorem equimarginal_optimal {κ : Type*} (I : Finset κ) (V : κ → ℝ → ℝ) (Lstar : κ → ℝ) (L₀ μ' : ℝ)
    (hμ : 0 ≤ μ') (hsum : ∑ i ∈ I, Lstar i = L₀)
    (hsup : ∀ i ∈ I, ∀ x, 0 ≤ x → V i x ≤ V i (Lstar i) + μ' * (x - Lstar i))
    (L : κ → ℝ) (hL : ∀ i ∈ I, 0 ≤ L i) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, V i (L i) ≤ ∑ i ∈ I, V i (Lstar i) := by
  exact equimarginal_core I V Lstar L L₀ μ' hμ hsum (fun i hi => hsup i hi (L i) (hL i hi)) hLsum

/-- **Proposition 5.9(c): for log utility the optimal split is proportional to the weights.** With value
`v i · log L i`, the split `L₀ v i / Σ v` is at least as good as any split of `L₀` into positive shares. -/
theorem log_split_optimal {κ : Type*} (I : Finset κ) (v : κ → ℝ) (hv : ∀ i ∈ I, 0 < v i) (L₀ : ℝ)
    (hL₀ : 0 < L₀) (L : κ → ℝ) (hL : ∀ i ∈ I, 0 < L i) (hLsum : ∑ i ∈ I, L i ≤ L₀) :
    ∑ i ∈ I, v i * Real.log (L i) ≤ ∑ i ∈ I, v i * Real.log (L₀ * v i / ∑ j ∈ I, v j) := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [hI]
  set s := ∑ j ∈ I, v j with hs_def
  have hs : 0 < s := Finset.sum_pos hv hI
  have hs0 : s ≠ 0 := hs.ne'
  refine equimarginal_core I (fun i x => v i * Real.log x) (fun i => L₀ * v i / s) L L₀ (s / L₀)
    (div_pos hs hL₀).le ?_ ?_ hLsum
  · show ∑ i ∈ I, L₀ * v i / s = L₀
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hs_def]
    exact mul_div_cancel_right₀ L₀ hs0
  · intro i hi
    have hvi := hv i hi
    have hy : 0 < L₀ * v i / s := div_pos (mul_pos hL₀ hvi) hs
    have hx := hL i hi
    have hlog : Real.log (L i / (L₀ * v i / s)) ≤ L i / (L₀ * v i / s) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hvi.le
    rw [mul_sub] at hmul
    have key : v i * (L i / (L₀ * v i / s) - 1) = s / L₀ * (L i - L₀ * v i / s) := by
      field_simp
    show v i * Real.log (L i) ≤ v i * Real.log (L₀ * v i / s) + s / L₀ * (L i - L₀ * v i / s)
    linarith [hmul, key]

end Ledgers

end Veil.Decompose
