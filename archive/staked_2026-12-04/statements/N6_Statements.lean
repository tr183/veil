/-
Staked Responsibility II: two additions to Corollaries 4.1 and 4.2, 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 e817b1243ac30f56…), §4,
Corollary 4.1, the paragraph after its proof ("δ must bound the failure of every certificate over the whole
horizon: a chance of failure for each round is not δ unless the rounds' chances are added up"), and Corollary 4.2
("The δ cannot be dropped").

This module imports `StakedResponsibility.N5`, and through it N4, N3 and milestone 1's M1. It uses their finite model
and definitions unchanged (`Process`, `reach`, `now`, `count`, `mean`, `outside`, `countOn`, `affineBound`,
`atLeast`). Nothing of them is restated or changed.

How the additions are represented. As in N4: G is a predicate on histories closed under prefixes (`nested`), so
G_{t+1} ⊆ G_t and each G_t is determined by F_t; P(G_tᶜ) is `P.mean (outside G) t`.
* `delta_needed`: an explicit process with one role and a trivial record (N = 1, Ω = Unit), T = t = 0, s = c = 0,
  b₀ = 0, b = 1, G₀ = {B₀ = 0} (G depends only on the start), and the start bad with chance δ. It meets every premise
  of N5's `affine_delta_tail`, and P(B₀ ≥ 1) = δ > 0 = m₀/b. `delta_needed_not` states that the conclusion of
  `affine_delta_tail` with δ removed is false.
* `failure_composition`: P(G₀ᶜ) ≤ η, and "the conditional chance of leaving G at the next round, at a reachable
  history of t < T rounds in G, is at most ε_t" is Σ_r law(r)·1{(r :: hist) ∉ G} ≤ ε_t at every such history. Nothing is assumed
  about how the rounds' failures depend on one another. ε_t ≥ 0 is a premise.
-/
import StakedResponsibility.N5

open scoped BigOperators

namespace AfS

noncomputable section

/-! ### The δ term cannot be dropped -/

/-- One role, bad. -/
def badStart : State 1 Unit := (fun _ => true, ())

/-- One role, good. -/
def goodStart : State 1 Unit := (fun _ => false, ())

/-- The start is bad with chance δ and good with chance 1 − δ; every round makes the role good. -/
def deltaProcess (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Process 1 Unit where
  init z := (if z = badStart then δ else 0) + (if z = goodStart then 1 - δ else 0)
  init_nonneg := sorry
  init_total := sorry
  law _ _ r := if r = (false, goodStart) then 1 else 0
  nonneg := sorry
  total := sorry

/-- G₀ = {B₀ = 0}, and G_t is G₀ for every t (it depends only on the start). -/
def deltaG (z : State 1 Unit) (_ : Rounds 1 Unit) : Prop := count z.1 = 0

/-- **The δ term of Corollary 4.2 cannot be dropped.** For every δ with 0 < δ ≤ 1, `deltaProcess δ` with T = t = 0,
s = c = 0, b₀ = 0 and G = `deltaG` meets every premise of `affine_delta_tail` (nesting, s, c ≥ 0, the start, the step,
P(G_Tᶜ) ≤ δ, t ≤ T, b = 1 > 0), and P(B₀ ≥ 1) = δ + m₀/1 > m₀/1 = 0. -/
theorem delta_needed (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ z r hist, deltaG z (r :: hist) → deltaG z hist) ∧
    (∀ t, t < 0 → 0 ≤ (fun _ => (0 : ℝ)) t) ∧
    (∀ t, t < 0 → 0 ≤ (fun _ => (0 : ℝ)) t) ∧
    (deltaProcess δ hδ.le hδ1).mean (countOn deltaG) 0 ≤ 0 ∧
    (∀ z hist, hist.length < 0 → (deltaProcess δ hδ.le hδ1).reach z hist → deltaG z hist →
      ∑ r, (deltaProcess δ hδ.le hδ1).law z hist r * (count r.2.1 : ℝ) ≤
        (fun _ => (0 : ℝ)) hist.length * (count (now z hist).1 : ℝ) + (fun _ => (0 : ℝ)) hist.length) ∧
    (deltaProcess δ hδ.le hδ1).mean (outside deltaG) 0 ≤ δ ∧
    (0 : ℕ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
    (deltaProcess δ hδ.le hδ1).mean (atLeast 1) 0 = δ + affineBound (fun _ => 0) (fun _ => 0) 0 0 / 1 ∧
    affineBound (fun _ => 0) (fun _ => 0) 0 0 / 1 < (deltaProcess δ hδ.le hδ1).mean (atLeast 1) 0 := by
  sorry

/-- **`affine_delta_tail` with δ removed is false**, already for one role and a trivial record: it is not true that
under its premises P(B_t ≥ b) ≤ min(1, m_t/b) for every t ≤ T and b > 0. Here δ appears only in the coverage
premise; `delta_needed` gives the stronger form, a counterexample for every δ with 0 < δ ≤ 1. -/
theorem delta_needed_not :
    ¬ ∀ (P : Process 1 Unit) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ) (G : State 1 Unit → Rounds 1 Unit → Prop),
      (∀ z r hist, G z (r :: hist) → G z hist) →
      (∀ t, t < T → 0 ≤ s t) → (∀ t, t < T → 0 ≤ c t) →
      P.mean (countOn G) 0 ≤ b₀ →
      (∀ z hist, hist.length < T → P.reach z hist → G z hist →
        ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
          s hist.length * (count (now z hist).1 : ℝ) + c hist.length) →
      P.mean (outside G) T ≤ δ →
      ∀ t, t ≤ T → ∀ b : ℝ, 0 < b → P.mean (atLeast b) t ≤ min 1 (affineBound s c b₀ t / b) := by
  sorry

/-! ### Per-round failure allowances add up -/

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- **Failure allowances compose by addition.** Let G be closed under prefixes, P(G₀ᶜ) ≤ η, and suppose that at
every reachable history of t < T rounds in G the chance of leaving G at the next round (round t) is at most ε_t, with
each ε_t ≥ 0 fixed in advance. Then P(G_tᶜ) ≤ η + Σ_{u<t} ε_u for every t ≤ T, and in particular
P(G_Tᶜ) ≤ η + Σ_{t<T} ε_t. η bounds the failure at the start; ε_0 is the allowance of round 0. Nothing is
assumed about how the rounds' failures depend on one another. -/
theorem failure_composition (P : Process N Ω) (T : ℕ) (ε : ℕ → ℝ) (η : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hε : ∀ t, t < T → 0 ≤ ε t)
    (start : P.mean (outside G) 0 ≤ η)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * outside G z (r :: hist) ≤ ε hist.length) :
    P.mean (outside G) T ≤ η + ∑ t ∈ Finset.range T, ε t ∧
    ∀ t, t ≤ T → P.mean (outside G) t ≤ η + ∑ u ∈ Finset.range t, ε u := by
  sorry

end

end AfS
