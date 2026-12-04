/-
Staked Responsibility II: rates that change by round, on events that fail with chance at most δ, 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 64f6ad7166e902e2…), the bullet
"Rates that change by round" after Proposition 3, and Proposition 4 (coverage); the new corollary drafted
from a test of an outside package (3 December 2026).

This module imports `StakedResponsibility.N3`, and through it milestone 1's `StakedResponsibility.M1`. It uses their
finite model and definitions unchanged (`Process`, `reach`, `now`, `count`, `marginal`, `expectedFrom`, `expected`,
`proposition3_step`, `roundBound`). Nothing of M1 or N3 is restated or changed. Like N3, it must not be imported
together with M2 to M7b.

How the corollary is represented. The model is M1's: a finite history space (a random start `z` and the rounds so
far), with probabilities as real numbers in finite sums. There is no measure theory; an expectation is a finite sum.
* `P.mean f t` is E[f(start, first t rounds)], for any real function `f` of the history. `mean_count` says that for
  f = B (the count now) it is M1's `P.expected t`.
* The events G₀, G₁, … are one predicate `G z hist` on histories: a history of t rounds from start z lies in G_t when
  `G z hist` holds. Every such event is determined by F_t, the start and the first t rounds, which hold everything the
  record holds (what was observed, what is hidden, the controls chosen). Conversely every family of events with G_t
  determined by F_t is of this form.
* G_{t+1} ⊆ G_t is the hypothesis `nested`: a history in G has its one-round-shorter prefix in G, so G is closed
  under prefixes.
* P(G_tᶜ) is `P.mean (outside G) t` and E[B_t 1_{G_t}] is `P.mean (countOn G) t`.
* "On G_t, E[B_{t+1} | F_t] ≤ …" is the inequality on every reachable history of t rounds that lies in G.
* Rates fixed in advance are functions of the round number alone. Rounds are counted from 0: the round run after a
  history of t rounds is round t, as in N3.
* "The expected time spent bad over rounds 1 to H" is Σ_{t=1}^{H} E[B_t], in role-rounds, as in N3.
-/
import StakedResponsibility.N3

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

namespace Process

variable (P : Process N Ω)

/-- The expected value of `f` at the history after `n` more rounds. -/
def meanFrom (f : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) : ℕ → Rounds N Ω → ℝ
  | 0, hist => f z hist
  | n + 1, hist => ∑ r, P.law z hist r * meanFrom f z n (r :: hist)

/-- E[f(start, first t rounds)]. -/
def mean (f : State N Ω → Rounds N Ω → ℝ) (t : ℕ) : ℝ := ∑ z, P.init z * P.meanFrom f z t []

end Process

open scoped Classical in
/-- The indicator of the complement of G: P(G_tᶜ) = `P.mean (outside G) t`. -/
def outside (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if G z hist then 0 else 1

open scoped Classical in
/-- B·1_G: E[B_t 1_{G_t}] = `P.mean (countOn G) t`. -/
def countOn (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if G z hist then (count (now z hist).1 : ℝ) else 0

/-- m₀ = b₀ and m_{t+1} = s_t·m_t + c_t: the bound of a step with slope s_t and intercept c_t. -/
def affineBound (s c : ℕ → ℝ) (b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 => s t * affineBound s c b₀ t + c t

/-- The bound of part (b): m₀ = b₀ and m_{t+1} = N·a_t + max(0, 1 − a_t − r_t)·m_t. -/
def twoRateBound (a r : ℕ → ℝ) (N : ℕ) (b₀ : ℝ) : ℕ → ℝ :=
  affineBound (fun t => max 0 (1 - a t - r t)) (fun t => (N : ℝ) * a t) b₀

/-- `P.mean` of the count is M1's expected count. -/
theorem mean_count (P : Process N Ω) (t : ℕ) :
    P.mean (fun z hist => (count (now z hist).1 : ℝ)) t = P.expected t := by
  sorry

/-- **An affine step on a failure event.** Let G be closed under prefixes (G_{t+1} ⊆ G_t), with P(G_Tᶜ) ≤ δ.
Suppose that on every reachable history of t < T rounds in G the expected count after the next round is at most
s_t·B_t + c_t, with s_t ≥ 0 and c_t ≥ 0 fixed in advance, and that E[B₀ 1_{G₀}] ≤ b₀. Then for every t ≤ T:
E[B_t 1_{G_t}] ≤ m_t, P(G_tᶜ) ≤ δ, E[B_t] ≤ min(N, m_t + N·P(G_tᶜ)) and E[B_t] ≤ min(N, m_t + Nδ); and for every
H ≤ T, Σ_{t=1}^{H} E[B_t] is at most Σ_{t=1}^{H} m_t + N·Σ_{t=1}^{H} P(G_tᶜ) and at most Σ_{t=1}^{H} m_t + HNδ. -/
theorem affine_delta (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.mean (countOn G) t ≤ affineBound s c b₀ t) ∧
    (∀ t, t ≤ T → P.mean (outside G) t ≤ δ) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (affineBound s c b₀ t + N * P.mean (outside G) t)) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (affineBound s c b₀ t + N * δ)) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, affineBound s c b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, affineBound s c b₀ t + H * N * δ) := by
  sorry

/-- **Rates that change by round on a failure event, the general form (part (a)).** Let G be closed under
prefixes (G_{t+1} ⊆ G_t), with P(G_Tᶜ) ≤ δ. Suppose that on every reachable history of t < T rounds in G the
expected count after the next round is at most (1 − κ_t)·B_t + κ_t·k_t·N, with κ_t ≤ 1 and κ_t·k_t ≥ 0 fixed in
advance, and that E[B₀ 1_{G₀}] ≤ b₀. Then for every t ≤ T, with m_t N3's `roundBound`: E[B_t 1_{G_t}] ≤ m_t,
E[B_t] ≤ min(N, m_t + N·P(G_tᶜ)) and E[B_t] ≤ min(N, m_t + Nδ); and for every H ≤ T, Σ_{t=1}^{H} E[B_t] is at most
Σ_{t=1}^{H} m_t + N·Σ_{t=1}^{H} P(G_tᶜ) and at most Σ_{t=1}^{H} m_t + HNδ. -/
theorem rates_by_round_delta_mean (P : Process N Ω) (T : ℕ) (κ k : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hκ1 : ∀ t, t < T → κ t ≤ 1) (hκk : ∀ t, t < T → 0 ≤ κ t * k t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        (1 - κ hist.length) * (count (now z hist).1 : ℝ) + κ hist.length * k hist.length * N)
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.mean (countOn G) t ≤ roundBound κ k N b₀ t) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (roundBound κ k N b₀ t + N * P.mean (outside G) t)) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (roundBound κ k N b₀ t + N * δ)) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t + H * N * δ) := by
  sorry

/-- **Rates that change by round on a failure event (part (a)), from (3).** As `rates_by_round_delta_mean`, with
the step given by (3) in round t, role by role: on every reachable history of t < T rounds in G, a good role is bad
after the next round with chance at most κ_t·k_t and a bad role with chance at most 1 − κ_t·(1 − k_t). -/
theorem rates_by_round_delta (P : Process N Ω) (T : ℕ) (κ k : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hκ1 : ∀ t, t < T → κ t ≤ 1) (hκk : ∀ t, t < T → 0 ≤ κ t * k t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → G z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ κ hist.length * k hist.length)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → G z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ hist.length * (1 - k hist.length))
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.mean (countOn G) t ≤ roundBound κ k N b₀ t) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (roundBound κ k N b₀ t + N * P.mean (outside G) t)) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (roundBound κ k N b₀ t + N * δ)) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t + H * N * δ) := by
  sorry

/-- **The step of part (b).** If on a history a good role is bad after the next round with chance at most a and a
bad role with chance at most 1 − r, then the expected count after it is at most N·a + max(0, 1 − a − r)·B. Nothing
is asked of a and r; in particular a + r > 1 is allowed. -/
theorem two_rates_step (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (a r : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i ≤ a)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - r) :
    ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤ N * a + max 0 (1 - a - r) * (count (now z hist).1 : ℝ) := by
  sorry

/-- **Part (b), the general form.** As `rates_by_round_delta_mean`, with the step
E[B_{t+1} | F_t] ≤ N·a_t + max(0, 1 − a_t − r_t)·B_t on G_t, a_t ≥ 0 fixed in advance and r_t any real fixed in
advance, and m_t the bound `twoRateBound`. No bound κ_t ≤ 1 is asked. -/
theorem two_rates_delta_mean (P : Process N Ω) (T : ℕ) (a r : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z x hist, G z (x :: hist) → G z hist)
    (ha : ∀ t, t < T → 0 ≤ a t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤
        N * a hist.length + max 0 (1 - a hist.length - r hist.length) * (count (now z hist).1 : ℝ))
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.mean (countOn G) t ≤ twoRateBound a r N b₀ t) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (twoRateBound a r N b₀ t + N * P.mean (outside G) t)) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (twoRateBound a r N b₀ t + N * δ)) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, twoRateBound a r N b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, twoRateBound a r N b₀ t + H * N * δ) := by
  sorry

/-- **Part (b), from the two rates.** As `two_rates_delta_mean`, with the step given role by role: on every
reachable history of t < T rounds in G, a good role is bad after the next round with chance at most a_t (p₀ ≤ a_t)
and a bad role with chance at most 1 − r_t (p₁ ≤ 1 − r_t). -/
theorem two_rates_delta (P : Process N Ω) (T : ℕ) (a r : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z x hist, G z (x :: hist) → G z hist)
    (ha : ∀ t, t < T → 0 ≤ a t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → G z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ a hist.length)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → G z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - r hist.length)
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.mean (countOn G) t ≤ twoRateBound a r N b₀ t) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (twoRateBound a r N b₀ t + N * P.mean (outside G) t)) ∧
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (twoRateBound a r N b₀ t + N * δ)) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, twoRateBound a r N b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t) ∧
    (∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, twoRateBound a r N b₀ t + H * N * δ) := by
  sorry

end

end AfS
