/-
veil: release 56, how hard the advice is with certified values above zero, and what makes it easy
(Proposition 10.32(b) and (e)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdviceHardness.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.AdviceHardness: no ratio at values above zero, and the tables of a read-once route

`Veil.AdviseScale` has Proposition 10.32 with terms that a safeguard sets to `0`, and the step of the dynamic program as
an equivalence over all splits of a budget. Here:

1. Part (b). A safeguard that is on sets its term to `ε`, with `0 ≤ ε ≤ 1`. `cover_bound_le`: a cover gives a bound of
   at most `|E| ε`; `uncovered_bound_ge`: without one every bound is at least `1`; `ratio_decides_cover`: a
   configuration within a factor `K` of the least tells whether the graph has a cover within the budget, when
   `K |E| ε < 1`. At `ε = 0` that holds for every `K`. That deciding a cover is NP-complete is cited, not formalized.
2. Part (e). `least_antitone`, `node_least`: a node's least value within a budget `b` is the least, over the `b + 1`
   splits `b₁ + b₂ = b`, of the node at its children's least values, for any node that rises with each argument on the
   values its children take; `splits_count`; `nodes_monotone`: the nodes that part (e) names are such, and keep their
   values in range; `power_node_least`: a power `ρ ^ k`, by the least `ρ` and the greatest `k`; `leaf_least`.
-/

open Finset

namespace Veil.AdviceHardness

/-! ### 1. No ratio -/

section Cover

variable {V : Type*} [DecidableEq V]

/-- (definition) A vertex's term: `ε` when its safeguard is on (in `S`), `1` when it is off. -/
noncomputable def setTerm (ε : ℝ) (S : Finset V) (v : V) : ℝ := if v ∈ S then ε else 1

/-- (definition) The bound of the safeguards `S`: a route `x_a x_b` for each edge. -/
noncomputable def edgeBound (ε : ℝ) (E : Finset (V × V)) (S : Finset V) : ℝ :=
  ∑ e ∈ E, setTerm ε S e.1 * setTerm ε S e.2

/-- (helper) A term is a chance. -/
theorem setTerm_mem (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset V) (v : V) :
    0 ≤ setTerm ε S v ∧ setTerm ε S v ≤ 1 := by
  sorry

/-- **A cover gives a small bound (Proposition 10.32(b)).** If `S` covers every edge, its bound is at most `|E| ε`. -/
theorem cover_bound_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (E : Finset (V × V)) (S : Finset V)
    (hS : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) : edgeBound ε E S ≤ E.card * ε := by
  sorry

/-- **Without a cover every bound is at least one (Proposition 10.32(b)).** An edge with both ends off is a route at
`1`. -/
theorem uncovered_bound_ge (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (E : Finset (V × V)) (S : Finset V)
    (hS : ¬ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) : 1 ≤ edgeBound ε E S := by
  sorry

/-- **A ratio decides a cover (Proposition 10.32(b)).** Let `A` be a configuration within the budget `B` whose bound is
within the factor `K` of every other's. If `K |E| ε < 1`, the graph has a cover of at most `B` vertices exactly when
the bound of `A` is below one. So an algorithm that kept within a fixed factor of the least, however large, would
decide vertex cover; and with `ε = 0`, one that kept within any finite factor. -/
theorem ratio_decides_cover (ε K : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hK : 0 ≤ K) (E : Finset (V × V)) (B : ℕ)
    (hε : K * (E.card * ε) < 1) (A : Finset V) (hA : A.card ≤ B)
    (hratio : ∀ S : Finset V, S.card ≤ B → edgeBound ε E A ≤ K * edgeBound ε E S) :
    (∃ S : Finset V, S.card ≤ B ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) ↔ edgeBound ε E A < 1 := by
  sorry

end Cover

/-! ### 2. Read-once -/

section Split

variable {α β γ C₁ C₂ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- **A part's least value does not rise with its budget (Proposition 10.32(e)).** So only the splits that spend the
whole budget are needed. -/
theorem least_antitone (cost : C₁ → ℕ) (f : C₁ → α) (L : ℕ → α)
    (hL : ∀ b, IsLeast (f '' {c | cost c ≤ b}) (L b)) : Antitone L := by
  sorry

/-- **A node's table from its children's (Proposition 10.32(e)).** The parts below a node read safeguards of their own,
at whole costs that add. `L₁ b` and `L₂ b` are their least values within the budget `b`, and the node `φ` rises with
each argument on the values `D₁` and `D₂` that they can take. Then the node's least value within `b` is the least of `φ
(L₁ b₁) (L₂ b₂)` over `b₁ + b₂ = b`. Values may lie in any linear order. -/
theorem node_least (cost₁ : C₁ → ℕ) (cost₂ : C₂ → ℕ) (f₁ : C₁ → α) (f₂ : C₂ → β) (D₁ : Set α) (D₂ : Set β)
    (h₁ : ∀ c, f₁ c ∈ D₁) (h₂ : ∀ c, f₂ c ∈ D₂) (φ : α → β → γ)
    (hφ₁ : ∀ x ∈ D₁, ∀ x' ∈ D₁, ∀ y ∈ D₂, x ≤ x' → φ x y ≤ φ x' y)
    (hφ₂ : ∀ x ∈ D₁, ∀ y ∈ D₂, ∀ y' ∈ D₂, y ≤ y' → φ x y ≤ φ x y') (L₁ : ℕ → α) (L₂ : ℕ → β)
    (hL₁ : ∀ b, IsLeast (f₁ '' {c | cost₁ c ≤ b}) (L₁ b)) (hL₂ : ∀ b, IsLeast (f₂ '' {c | cost₂ c ≤ b}) (L₂ b))
    (b : ℕ) :
    IsLeast ((fun c : C₁ × C₂ => φ (f₁ c.1) (f₂ c.2)) '' {c | cost₁ c.1 + cost₂ c.2 ≤ b})
      ((antidiagonal b).inf' ⟨(0, b), by simp⟩ fun p => φ (L₁ p.1) (L₂ p.2)) := by
  sorry

end Split

/-- **The number of splits (Proposition 10.32(e)).** `b + 1` for the budget `b`, and `(B + 1)(B + 2) / 2` in all for
the budgets up to `B`: of the order of `B²` for each node. -/
theorem splits_count (B : ℕ) :
    (∀ b, (antidiagonal b).card = b + 1) ∧ (∑ b ∈ range (B + 1), (antidiagonal b).card) * 2 = (B + 1) * (B + 2) := by
  sorry

/-- **The nodes of Proposition 10.32(e).** On values at least `0`, a product, a sum, the least, and the greatest rise
with each argument and stay at least `0`; on chances so do `x ⊕ y = x + y − x y`, and a power `ρ ^ k`, which rises in
`ρ` and falls in `k`, and both stay chances. -/
theorem nodes_monotone :
    (∀ x x' y y' : ℝ, 0 ≤ x → 0 ≤ y → x ≤ x' → y ≤ y' → 0 ≤ x * y ∧ x * y ≤ x' * y') ∧
      (∀ x x' y y' : ℝ, 0 ≤ x → 0 ≤ y → x ≤ x' → y ≤ y' → 0 ≤ x + y ∧ x + y ≤ x' + y') ∧
      (∀ x x' y y' : ℝ, 0 ≤ x → 0 ≤ y → x ≤ x' → y ≤ y' → 0 ≤ min x y ∧ min x y ≤ min x' y') ∧
      (∀ x x' y y' : ℝ, 0 ≤ x → 0 ≤ y → x ≤ x' → y ≤ y' → 0 ≤ max x y ∧ max x y ≤ max x' y') ∧
      (∀ x x' y y' : ℝ, 0 ≤ x → 0 ≤ y → x ≤ x' → y ≤ y' → x' ≤ 1 → y' ≤ 1 →
        0 ≤ x + y - x * y ∧ x + y - x * y ≤ x' + y' - x' * y' ∧ x' + y' - x' * y' ≤ 1) ∧
      (∀ (ρ ρ' : ℝ) (k k' : ℕ), 0 ≤ ρ → ρ ≤ ρ' → ρ' ≤ 1 → k' ≤ k → 0 ≤ ρ ^ k ∧ ρ ^ k ≤ ρ' ^ k' ∧ ρ' ^ k' ≤ 1) := by
  sorry

/-- **A power as a node (Proposition 10.32(e)).** The least `ρ ^ k` within a budget comes from the least `ρ` and the
greatest count `k` within each part of it. -/
theorem power_node_least {C₁ C₂ : Type*} (cost₁ : C₁ → ℕ) (cost₂ : C₂ → ℕ) (ρ : C₁ → ℝ) (k : C₂ → ℕ)
    (hρ : ∀ c, ρ c ∈ Set.Icc (0 : ℝ) 1) (L : ℕ → ℝ) (M : ℕ → ℕ)
    (hL : ∀ b, IsLeast (ρ '' {c | cost₁ c ≤ b}) (L b)) (hM : ∀ b, IsGreatest (k '' {c | cost₂ c ≤ b}) (M b)) (b : ℕ) :
    IsLeast ((fun c : C₁ × C₂ => ρ c.1 ^ k c.2) '' {c | cost₁ c.1 + cost₂ c.2 ≤ b})
      ((antidiagonal b).inf' ⟨(0, b), by simp⟩ fun p => L p.1 ^ M p.2) := by
  sorry

/-- **A leaf (Proposition 10.32(e)).** A term that falls with the level of its safeguard is least, within the budget
`b`, at the deepest level that costs at most `b`. -/
theorem leaf_least (n : ℕ) (cost : ℕ → ℕ) (x : ℕ → ℝ) (hx : Antitone x) (b l : ℕ) (hl : l ≤ n) (hlb : cost l ≤ b)
    (hdeep : ∀ j ≤ n, l < j → b < cost j) : IsLeast (x '' {j | j ≤ n ∧ cost j ≤ b}) (x l) := by
  sorry

end Veil.AdviceHardness
