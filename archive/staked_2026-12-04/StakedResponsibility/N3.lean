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

/-! ### Helper lemmas (proofs only) -/

/-- (helper) The bound applied from round `j` for `n` rounds, starting from `x`. -/
def n3_comp (κ k : ℕ → ℝ) (N : ℕ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, x => x
  | j, n + 1, x => n3_comp κ k N (j + 1) n ((1 - κ j) * x + κ j * k j * N)

/-- (helper) It is affine in its start with a nonnegative slope, when every κ it uses is at most 1. -/
theorem n3_comp_affine (κ k : ℕ → ℝ) (N : ℕ) (T : ℕ) (hκ1 : ∀ t, t < T → κ t ≤ 1) :
    ∀ n j, j + n ≤ T → ∃ a c : ℝ, 0 ≤ a ∧ ∀ x, n3_comp κ k N j n x = a * x + c := by
  intro n
  induction n with
  | zero => intro j _; exact ⟨1, 0, zero_le_one, fun x => by simp [n3_comp]⟩
  | succ n ih =>
    intro j hj
    obtain ⟨a, c, ha, hac⟩ := ih (j + 1) (by omega)
    have hk : 0 ≤ 1 - κ j := by linarith [hκ1 j (by omega)]
    refine ⟨a * (1 - κ j), a * (κ j * k j * N) + c, mul_nonneg ha hk, fun x => ?_⟩
    simp only [n3_comp, hac]
    ring

/-- (helper) One more round at the end. -/
theorem n3_comp_succ (κ k : ℕ → ℝ) (N : ℕ) :
    ∀ n j x, n3_comp κ k N j (n + 1) x = (1 - κ (j + n)) * n3_comp κ k N j n x + κ (j + n) * k (j + n) * N := by
  intro n
  induction n with
  | zero => intro j x; simp [n3_comp]
  | succ n ih =>
    intro j x
    rw [n3_comp, ih (j + 1), n3_comp]
    have e : j + 1 + n = j + (n + 1) := by omega
    rw [e]

/-- (helper) From the start, it is m_t. -/
theorem n3_comp_eq (κ k : ℕ → ℝ) (N : ℕ) (b₀ : ℝ) : ∀ t, n3_comp κ k N 0 t b₀ = roundBound κ k N b₀ t := by
  intro t
  induction t with
  | zero => simp [n3_comp, roundBound]
  | succ t ih => rw [n3_comp_succ, ih, roundBound, zero_add]

/-- (helper) The induction from a history of `j` rounds. -/
theorem n3_from (P : Process N Ω) (T : ℕ) (κ k : ℕ → ℝ) (hκ1 : ∀ t, t < T → κ t ≤ 1)
    (step : ∀ z hist, hist.length < T → P.reach z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        (1 - κ hist.length) * (count (now z hist).1 : ℝ) + κ hist.length * k hist.length * N)
    (z : State N Ω) :
    ∀ n hist, hist.length + n ≤ T → P.reach z hist →
      P.expectedFrom z n hist ≤ n3_comp κ k N hist.length n (count (now z hist).1 : ℝ) := by
  intro n
  induction n with
  | zero => intro hist _ _; simp [Process.expectedFrom, n3_comp]
  | succ n ih =>
    intro hist hlen hr
    obtain ⟨a, c, ha, hac⟩ := n3_comp_affine κ k N T hκ1 n (hist.length + 1) (by omega)
    have h1 : P.expectedFrom z (n + 1) hist ≤ ∑ r, P.law z hist r * (a * (count r.2.1 : ℝ) + c) := by
      show ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist) ≤ _
      apply Finset.sum_le_sum
      intro r _
      rcases (P.nonneg z hist r).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ h0.le
        have := ih (r :: hist) (by simp only [List.length_cons]; omega) ⟨hr, h0⟩
        rw [← hac]
        simpa [now] using this
    have h2 : ∑ r, P.law z hist r * (a * (count r.2.1 : ℝ) + c) =
        a * ∑ r, P.law z hist r * (count r.2.1 : ℝ) + c := by
      have e : ∑ r, P.law z hist r * (a * (count r.2.1 : ℝ) + c) =
          a * ∑ r, P.law z hist r * (count r.2.1 : ℝ) + c * ∑ r, P.law z hist r := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)
      rw [e, P.total, mul_one]
    have h3 := mul_le_mul_of_nonneg_left (step z hist (by omega) hr) ha
    rw [n3_comp, hac]
    linarith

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
  have hmean : ∀ t, t ≤ T → P.expected t ≤ roundBound κ k N b₀ t := by
    intro t ht
    obtain ⟨a, c, ha, hac⟩ := n3_comp_affine κ k N T hκ1 t 0 (by omega)
    have h0 : P.expected 0 = ∑ z, P.init z * (count z.1 : ℝ) := by
      simp [Process.expected, Process.expectedFrom, now]
    have h1 : P.expected t ≤ ∑ z, P.init z * (a * (count z.1 : ℝ) + c) := by
      refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
      have := n3_from P T κ k hκ1 step z t [] (by simpa using ht) hz
      rw [← hac]
      simpa [now] using this
    have h2 : ∑ z, P.init z * (a * (count z.1 : ℝ) + c) = a * P.expected 0 + c := by
      have e : ∑ z, P.init z * (a * (count z.1 : ℝ) + c) =
          a * ∑ z, P.init z * (count z.1 : ℝ) + c * ∑ z, P.init z := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      rw [e, P.init_total, mul_one, h0]
    have h3 := mul_le_mul_of_nonneg_left start ha
    rw [← n3_comp_eq κ k N b₀ t, hac]
    linarith
  exact ⟨hmean, fun H hH => Finset.sum_le_sum (fun t ht => hmean t (by
    have := (Finset.mem_Icc.1 ht).2
    omega))⟩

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
  exact rates_by_round_mean P T κ k b₀ hκ1 start (fun z hist hl hr =>
    proposition3_step P z hist (κ hist.length) (k hist.length) (fun i => good_roles z hist i hl hr)
      (fun i => bad_roles z hist i hl hr) |>.trans (le_of_eq (by ring)))

/-- **Constant rates.** "with constant rates it is at most HK + (b₀ − K)(1 − κ)(1 − (1 − κ)^H)/κ", K = kN:
for κ ≠ 0, m₁ + … + m_H equals it. -/
theorem rates_constant_sum (κ k b₀ : ℝ) (N H : ℕ) (hκ : κ ≠ 0) :
    ∑ t ∈ Finset.Icc 1 H, roundBound (fun _ => κ) (fun _ => k) N b₀ t =
      H * (k * N) + (b₀ - k * N) * (1 - κ) * (1 - (1 - κ) ^ H) / κ := by
  have hm : ∀ t, roundBound (fun _ => κ) (fun _ => k) N b₀ t = k * N + (b₀ - k * N) * (1 - κ) ^ t := by
    intro t
    induction t with
    | zero => simp [roundBound]
    | succ t ih => rw [roundBound, ih, pow_succ]; ring
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, hm]
    field_simp
    push_cast
    ring

end

end AfS
