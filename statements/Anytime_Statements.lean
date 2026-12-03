/-
Staked Responsibility II: an anytime bound on a failure event, 3 December 2026. STATEMENTS (every proof open).
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md), §4, Corollaries 4.1 and 4.2, and the
proposed Corollary 4.3: the chance that the count of bad roles reaches b in SOME round from t₀ to T, not only at T.

Uses M1's finite model and N4's and N5's definitions and lemmas unchanged (`Process`, `reach`, `now`, `count`,
`crossing`, `mean`, `outside`, `countOn`, `affineBound`, `twoRateBound`, `affine_delta`). Nothing of M1, N3, N4
or N5 is restated or changed.

How the event is represented.
* Time 0 is the start; a history of t rounds is time t. `reachedSince b t₀ z hist` holds when the count was at
  least b at some time t with t₀ ≤ t ≤ hist.length, read along the prefixes of `hist`.
* P(max_{t₀ ≤ t ≤ T} B_t ≥ b) is `P.mean (everInd b t₀) T`.
* `anytime_crossing` ties it to M1's `crossing`, the event of §6's outbreak: P(B_t ≥ h for some t from 1 to T).
* `holdBound s c b₀ b t₀ T` is 1 − (1 − m_{t₀}/b)·∏_{u=t₀}^{T−1}(1 − c_u/b), with m the affine bound of N4.
-/
import StakedResponsibility.N5

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- The count was at least b at some time t from t₀ to the length of `hist` (time 0 is the start). -/
def reachedSince (b : ℝ) (t₀ : ℕ) (z : State N Ω) : Rounds N Ω → Prop
  | [] => t₀ = 0 ∧ b ≤ (count z.1 : ℝ)
  | r :: hist => reachedSince b t₀ z hist ∨ (t₀ ≤ hist.length + 1 ∧ b ≤ (count r.2.1 : ℝ))

open scoped Classical in
/-- The indicator of max_{t₀ ≤ t ≤ now} B_t ≥ b: P(max_{t₀ ≤ t ≤ T} B_t ≥ b) = `P.mean (everInd b t₀) T`. -/
def everInd (b : ℝ) (t₀ : ℕ) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if reachedSince b t₀ z hist then 1 else 0

/-- The maximal bound: 1 − (1 − m_{t₀}/b)·∏_{u=t₀}^{T−1}(1 − c_u/b). -/
def holdBound (s c : ℕ → ℝ) (b₀ b : ℝ) (t₀ T : ℕ) : ℝ :=
  1 - (1 - affineBound s c b₀ t₀ / b) * ∏ u ∈ Finset.Ico t₀ T, (1 - c u / b)

/-- **The event is §6's outbreak.** For h ≥ 1 rounds counted from 1, the anytime event is M1's `crossing`. -/
theorem anytime_crossing (P : Process N Ω) (h T : ℕ) :
    P.mean (everInd (h : ℝ) 1) T = P.crossing h T := by
  sorry

/-- **The union bound.** Under the hypotheses of `affine_delta` (G closed under prefixes, s_t ≥ 0 and c_t ≥ 0 fixed
in advance, E[B₀1_{G₀}] ≤ b₀, the affine step on G, P(G_Tᶜ) ≤ δ), for t₀ ≤ T and b > 0:
P(max_{t₀≤t≤T} B_t ≥ b) ≤ min(1, P(G_Tᶜ) + Σ_{t=t₀}^{T} m_t/b) and ≤ min(1, δ + Σ_{t=t₀}^{T} m_t/b). -/
theorem anytime_union (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b) :
    P.mean (everInd b t₀) T ≤
        min 1 (P.mean (outside G) T + ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b) ∧
    P.mean (everInd b t₀) T ≤ min 1 (δ + ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b) := by
  sorry

/-- **The maximal bound.** Under the same hypotheses, and if b is not below the image of b under the step in each
round of the window (s_u·b + c_u ≤ b for t₀ ≤ u < T), then
P(max_{t₀≤t≤T} B_t ≥ b) ≤ min(1, P(G_Tᶜ) + 1 − (1 − m_{t₀}/b)·∏_{u=t₀}^{T−1}(1 − c_u/b)), and the same with δ. -/
theorem anytime_maximal (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hfix : ∀ u, t₀ ≤ u → u < T → s u * b + c u ≤ b) :
    P.mean (everInd b t₀) T ≤ min 1 (P.mean (outside G) T + holdBound s c b₀ b t₀ T) ∧
    P.mean (everInd b t₀) T ≤ min 1 (δ + holdBound s c b₀ b t₀ T) := by
  sorry

/-- **The maximal bound is never above the union bound.** With b₀ ≥ 0 and the hypotheses on s, c and b of
`anytime_maximal`: 1 − (1 − m_{t₀}/b)·∏(1 − c_u/b) ≤ m_{t₀}/b + Σ_{u=t₀}^{T−1} c_u/b ≤ Σ_{t=t₀}^{T} m_t/b. -/
theorem holdBound_le_union (T : ℕ) (s c : ℕ → ℝ) (b₀ : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hfix : ∀ u, t₀ ≤ u → u < T → s u * b + c u ≤ b) :
    holdBound s c b₀ b t₀ T ≤ affineBound s c b₀ t₀ / b + ∑ u ∈ Finset.Ico t₀ T, c u / b ∧
    affineBound s c b₀ t₀ / b + ∑ u ∈ Finset.Ico t₀ T, c u / b ≤
      ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b := by
  sorry

/-- **At t₀ = T it is Corollary 4.2's bound.** The window of one time gives m_T/b. -/
theorem holdBound_at_T (s c : ℕ → ℝ) (b₀ b : ℝ) (hb : 0 < b) (T : ℕ) :
    holdBound s c b₀ b T T = affineBound s c b₀ T / b := by
  sorry

/-- **The maximal bound in part (b)'s form.** Under the hypotheses of `two_rates_delta_mean` (a_t ≥ 0, r_t any
real), if max(0, 1 − a_u − r_u)·b + N·a_u ≤ b for t₀ ≤ u < T, then
P(max_{t₀≤t≤T} B_t ≥ b) ≤ min(1, δ + 1 − (1 − m_{t₀}/b)·∏_{u=t₀}^{T−1}(1 − N a_u/b)), with m the bound of (b). -/
theorem anytime_two_rates (P : Process N Ω) (T : ℕ) (a r : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z x hist, G z (x :: hist) → G z hist)
    (ha : ∀ t, t < T → 0 ≤ a t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤
        N * a hist.length + max 0 (1 - a hist.length - r hist.length) * (count (now z hist).1 : ℝ))
    (coverage : P.mean (outside G) T ≤ δ) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hfix : ∀ u, t₀ ≤ u → u < T → max 0 (1 - a u - r u) * b + N * a u ≤ b) :
    P.mean (everInd b t₀) T ≤
      min 1 (δ + (1 - (1 - twoRateBound a r N b₀ t₀ / b) * ∏ u ∈ Finset.Ico t₀ T, (1 - N * a u / b))) := by
  sorry

/-- **The outbreak of §6, on a failure event.** With the hypotheses of `anytime_maximal` for t₀ = 1, a threshold
h ≥ 1 and T ≥ 1: M1's `crossing h T` (B_t ≥ h for some t from 1 to T) is at most
min(1, δ + 1 − (1 − m₁/h)·∏_{u=1}^{T−1}(1 − c_u/h)). -/
theorem anytime_crossing_bound (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) (hT : 1 ≤ T) (h : ℕ) (hh : 1 ≤ h)
    (hfix : ∀ u, 1 ≤ u → u < T → s u * h + c u ≤ h) :
    P.crossing h T ≤ min 1 (δ + holdBound s c b₀ h 1 T) := by
  sorry

/-- **The maximal bound is attained.** For every N, every whole b with 1 ≤ b ≤ N, every p₀ and q in [0, 1], every
s ≥ 0 with s·b + b·q ≤ b and every T, there is a process of the model, with G every history (so δ = 0), slope s,
inflow c_u = b·q and b₀ = b·p₀, that meets every hypothesis of `anytime_maximal` for t₀ = 0 and whose chance of
max_{0≤t≤T} B_t ≥ b equals the bound, which is 1 − (1 − p₀)(1 − q)^T. -/
theorem anytime_attained (N b : ℕ) (hb1 : 1 ≤ b) (hbN : b ≤ N) (p₀ q s : ℝ)
    (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hs : 0 ≤ s)
    (hfix : s * b + b * q ≤ b) (T : ℕ) :
    ∃ P : Process N Unit,
      P.mean (countOn (fun _ _ => True)) 0 ≤ b * p₀ ∧
      (∀ z hist, hist.length < T → P.reach z hist →
        ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤ s * (count (now z hist).1 : ℝ) + b * q) ∧
      P.mean (outside (fun _ _ => True)) T ≤ 0 ∧
      P.mean (everInd (b : ℝ) 0) T = 0 + holdBound (fun _ => s) (fun _ => b * q) (b * p₀) b 0 T ∧
      holdBound (fun _ => s) (fun _ => b * q) (b * p₀) b 0 T = 1 - (1 - p₀) * (1 - q) ^ T := by
  sorry

end

end AfS
