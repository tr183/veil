/-
Staked Responsibility II: reaching b in any round, without the premise of Corollary 4.3(ii), 3 December 2026.
STATEMENTS (every proof open).
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md), §4, Corollary 4.3, a proposed part (iv):
if the slope s_t is at most 1 in every round of the window, the chance of reaching b in some round from t₀ to T is at
most P(G_Tᶜ) + (m_{t₀} + Σ_{t=t₀}^{T−1} c_t)/b, whether or not s_t·b + c_t ≤ b.

Uses M1's finite model, N4's and N5's definitions and Anytime's `everInd` unchanged (`Process`, `reach`, `now`,
`count`, `mean`, `outside`, `countOn`, `affineBound`, `twoRateBound`, `everInd`). Nothing of them is restated or
changed. P(max_{t₀ ≤ t ≤ T} B_t ≥ b) is `P.mean (everInd b t₀) T`, as in Anytime.
-/
import StakedResponsibility.Anytime

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- **The drift bound (Corollary 4.3(iv)).** Under the hypotheses of `affine_delta` (G closed under prefixes,
s_t ≥ 0 and c_t ≥ 0 fixed in advance, E[B₀1_{G₀}] ≤ b₀, the affine step on G, P(G_Tᶜ) ≤ δ), for t₀ ≤ T and b > 0,
if s_u ≤ 1 for t₀ ≤ u < T, then
P(max_{t₀≤t≤T} B_t ≥ b) ≤ min(1, P(G_Tᶜ) + (m_{t₀} + Σ_{u=t₀}^{T−1} c_u)/b), and the same with δ.
No premise s_u·b + c_u ≤ b is made. -/
theorem anytime_drift (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hle : ∀ u, t₀ ≤ u → u < T → s u ≤ 1) :
    P.mean (everInd b t₀) T ≤
        min 1 (P.mean (outside G) T + (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b) ∧
    P.mean (everInd b t₀) T ≤ min 1 (δ + (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b) := by
  sorry

/-- **The drift bound is never above the union bound.** With b₀ ≥ 0, s_t ≥ 0 and c_t ≥ 0 for t < T, t₀ ≤ T and
b > 0: (m_{t₀} + Σ_{u=t₀}^{T−1} c_u)/b ≤ Σ_{t=t₀}^{T} m_t/b. No premise on s ≤ 1 or on s·b + c ≤ b is needed. -/
theorem drift_le_union (T : ℕ) (s c : ℕ → ℝ) (b₀ : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b) :
    (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b ≤
      ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b := by
  sorry

/-- **The drift bound in part (b)'s form.** Under the hypotheses of `two_rates_delta_mean` (a_t ≥ 0, r_t any real),
if a_u + r_u ≥ 0 for t₀ ≤ u < T (so that the slope max(0, 1 − a_u − r_u) is at most 1), then
P(max_{t₀≤t≤T} B_t ≥ b) ≤ min(1, δ + (m_{t₀} + Σ_{u=t₀}^{T−1} N a_u)/b), with m the bound of (b). -/
theorem anytime_drift_two_rates (P : Process N Ω) (T : ℕ) (a r : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z x hist, G z (x :: hist) → G z hist)
    (ha : ∀ t, t < T → 0 ≤ a t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤
        N * a hist.length + max 0 (1 - a hist.length - r hist.length) * (count (now z hist).1 : ℝ))
    (coverage : P.mean (outside G) T ≤ δ) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hle : ∀ u, t₀ ≤ u → u < T → 0 ≤ a u + r u) :
    P.mean (everInd b t₀) T ≤
      min 1 (δ + (twoRateBound a r N b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, (N : ℝ) * a u) / b) := by
  sorry

end

end AfS
