/-
Staked Responsibility II: Proposition 3 with rates that change by round, 3 December 2026.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md, sha256 f776c60b33f2c87c…), §3, the
bullet "Rates that change by round" after Proposition 3.

This module imports milestone 1's proof module `StakedResponsibility.M1` and uses its finite model unchanged
(`Process`, `reach`, `now`, `count`, `marginal`, `expectedFrom`, `expected`) and its `proposition3_step`. Nothing of
M1 is restated or changed. It must not be imported together with M2 to M7b, which declare the same names.

How the bullet is represented. Rounds are counted from 0: the round run after a history of `t` rounds is round
`t`, with rates `κ t` and `k t`, fixed in advance (functions of `t` only). (3) in round `t` is milestone 1's pair of
hypotheses on every reachable history of length `t` (`good_roles`, `bad_roles`). The general form asks only the
consequence used in the proof: on every such history the expected count after the round is at most
(1 − κ_t)·B_t + κ_t·k_t·N. "The mean time spent bad over rounds 1 to H" is Σ_{t=1}^{H} E[B_t], which is
E[Σ_{t=1}^{H} B_t] by linearity.
-/
import StakedResponsibility.M1

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- m₀ = b₀ and m_{t+1} = (1 − κ_t)m_t + κ_t k_t N. -/
def roundBound (κ k : ℕ → ℝ) (N : ℕ) (b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 => (1 - κ t) * roundBound κ k N b₀ t + κ t * k t * N

/-- **Rates that change by round, the general form.** If, on every reachable history of `t < T` rounds, the
expected count after the next round is at most (1 − κ_t)·B_t + κ_t·k_t·N, with κ_t ≤ 1 fixed in advance, and
E[B₀] ≤ b₀, then E[B_t] ≤ m_t for every t ≤ T, and Σ_{t=1}^{H} E[B_t] ≤ m₁ + … + m_H for every H ≤ T. -/
theorem rates_by_round_mean (P : Process N Ω) (T : ℕ) (κ k : ℕ → ℝ) (b₀ : ℝ)
    (hκ1 : ∀ t, t < T → κ t ≤ 1) (start : P.expected 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        (1 - κ hist.length) * (count (now z hist).1 : ℝ) + κ hist.length * k hist.length * N) :
    (∀ t, t ≤ T → P.expected t ≤ roundBound κ k N b₀ t) ∧
    ∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤ ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t := by
  sorry

/-- **Rates that change by round.** "If (3) holds in round t with κ_t and k_t that are fixed in advance and hold
on every history, then E[B_T] ≤ m_T, where m₀ = b₀ and m_{t+1} = (1 − κ_t)m_t + κ_t k_t N, by the same induction,
since each 1 − κ_t ≥ 0. The mean time spent bad over rounds 1 to H is then at most m₁ + … + m_H." (3) in round t is
milestone 1's pair of hypotheses with κ_t and k_t, on every reachable history of t rounds. κ_t ≤ 1 is the bullet's
"1 − κ_t ≥ 0"; nothing else is asked of κ_t and k_t. -/
theorem rates_by_round (P : Process N Ω) (T : ℕ) (κ k : ℕ → ℝ) (b₀ : ℝ)
    (hκ1 : ∀ t, t < T → κ t ≤ 1) (start : P.expected 0 ≤ b₀)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = false → P.marginal z hist i ≤ κ hist.length * k hist.length)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist →
      (now z hist).1 i = true → P.marginal z hist i ≤ 1 - κ hist.length * (1 - k hist.length)) :
    (∀ t, t ≤ T → P.expected t ≤ roundBound κ k N b₀ t) ∧
    ∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤ ∑ t ∈ Finset.Icc 1 H, roundBound κ k N b₀ t := by
  sorry

/-- **Constant rates.** "with constant rates it is at most HK + (b₀ − K)(1 − κ)(1 − (1 − κ)^H)/κ", K = kN:
for κ ≠ 0, m₁ + … + m_H equals it. -/
theorem rates_constant_sum (κ k b₀ : ℝ) (N H : ℕ) (hκ : κ ≠ 0) :
    ∑ t ∈ Finset.Icc 1 H, roundBound (fun _ => κ) (fun _ => k) N b₀ t =
      H * (k * N) + (b₀ - k * N) * (1 - κ) * (1 - (1 - κ) ^ H) / κ := by
  sorry

end

end AfS
