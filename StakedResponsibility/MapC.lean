/-
Staked Responsibility II, §10, Proposition 51(a) in the finite model of the release package. Statements first,
3 December 2026; this file holds the proofs, after each statement.

This module imports `StakedResponsibility.M4a` (milestone 4's finite model: `Process`, `marginal`, `reach`,
`expected`, and `proposition2_mean_path`, used unchanged) and `StakedResponsibility.MapA` (`mseq`, `AH`).

How Proposition 51(a) is represented. One action is used in every round whatever the signals; with kinds drawn
independently of the past, a good role then ends each round bad with chance a, averaged over the kind of round, and a
bad role with chance 1 − r, given everything so far. That is the hypothesis: on every reachable history of fewer than
T rounds, each role's chance of being bad after the next round (M4a's `marginal`, which sums over every record and
kind) is a if it is good now and 1 − r if it is bad now. The roles may depend on one another in any way (Proposition 2
needs no independence). The start is B₀ = `P.expected 0`.
-/
import StakedResponsibility.M4a
import StakedResponsibility.MapA

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- **Proposition 51(a), the process:** under one fixed action with averaged rates a and 1 − r, the mean count after t
rounds is the recursion `mseq`, for every t ≤ T; so, with κ = a + r ≠ 0 and k = a/κ,
E[B_t] = Nk + (B₀ − Nk)(1 − κ)^t. -/
theorem proposition51a_process (P : Process N Ω) (T : ℕ) (a r : ℝ)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
      P.marginal z hist i = a)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
      P.marginal z hist i = 1 - r)
    (t : ℕ) (ht : t ≤ T) :
    P.expected t = Map.mseq N a r (P.expected 0) t ∧
    (a + r ≠ 0 → P.expected t =
      N * (a / (a + r)) + (P.expected 0 - N * (a / (a + r))) * (1 - (a + r)) ^ t) := by
  have main : ∀ t, t ≤ T → P.expected t = Map.mseq N a r (P.expected 0) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht'
      rw [proposition2_mean_path P T (fun _ => a) (fun _ => 1 - r) good_roles bad_roles t (by omega),
        ih (by omega), Map.mseq]
      ring
  refine ⟨main t ht, fun hκ => ?_⟩
  rw [main t ht, Map.proposition51a_mean _ _ _ _ hκ]

/-- **Proposition 51(a), A_H for the process:** with κ > 0, N ≥ 1 and 1 ≤ H ≤ T,
(1/(NH)) Σ_{t=1}^{H} E[B_t] = k + (B₀/N − k)(1 − κ)(1 − (1 − κ)^H)/(κH). -/
theorem proposition51a_process_AH (P : Process N Ω) (T : ℕ) (a r : ℝ)
    (good_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = false →
      P.marginal z hist i = a)
    (bad_roles : ∀ z hist i, hist.length < T → P.reach z hist → (now z hist).1 i = true →
      P.marginal z hist i = 1 - r)
    (hN : 1 ≤ N) (hκ : 0 < a + r) (H : ℕ) (hH1 : 1 ≤ H) (hHT : H ≤ T) :
    (∑ t ∈ Finset.range H, P.expected (t + 1)) / (N * H) =
      a / (a + r) + (P.expected 0 / N - a / (a + r)) * (1 - (a + r)) * (1 - (1 - (a + r)) ^ H) /
        ((a + r) * H) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∑ t ∈ Finset.range H, P.expected (t + 1) = ∑ t ∈ Finset.range H, Map.mseq N a r (P.expected 0) (t + 1) :=
    Finset.sum_congr rfl fun t ht => (proposition51a_process P T a r good_roles bad_roles (t + 1)
      (by have := Finset.mem_range.1 ht; omega)).1
  rw [e]
  exact Map.proposition51a_AH (N : ℝ) a r (P.expected 0) hN' hκ H hH1

end

end AfS
