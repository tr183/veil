/-
Staked Responsibility II: Proposition 22 as a bound, 4 December 2026. STATEMENTS, written before any proof;
every proof is open (sorry). Paper: Answering_for_Successors_II_Mathematics.md, §9, a proposed paragraph
"Proposition 22 as a bound" after Proposition 22. Uses the release package's M1, N3, N4, N5, Anytime and
AnytimeDrift unchanged.
-/
import StakedResponsibility.AnytimeDrift

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

/-- **The step of Proposition 22 as a bound.** On a history, if each bad role is bad after the next round with
chance at most 1 − Λ, and the chances that the good roles are bad after it add up to at most e, then the expected
count after the round is at most (1 − Λ)·B + e. Nothing is assumed about the dependence between roles. -/
theorem removal_entry_step (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (Λ e : ℝ)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - Λ)
    (entries : ∑ i ∈ Finset.univ.filter (fun i => (now z hist).1 i = false), P.marginal z hist i ≤ e) :
    ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤ (1 - Λ) * (count (now z hist).1 : ℝ) + e := by
  sorry

/-- **The closed form.** For Λ ≠ 0, the bound with constant slope 1 − Λ and constant inflow e is
m_t = e/Λ + (1 − Λ)^t·(b₀ − e/Λ). -/
theorem removal_entry_closed (Λ e b₀ : ℝ) (hΛ : Λ ≠ 0) (t : ℕ) :
    affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t = e / Λ + (1 - Λ) ^ t * (b₀ - e / Λ) := by
  sorry

/-- **Proposition 22 as a bound, with Corollaries 4.1 to 4.3.** Let G be closed under prefixes, with
P(G_Tᶜ) ≤ δ, and let 0 ≤ Λ ≤ 1 and e ≥ 0. Suppose that on every reachable history of t < T rounds in G each bad
role is bad after the next round with chance at most 1 − Λ and the chances that the good roles are bad after it
add up to at most e, and that E[B₀ 1_{G₀}] ≤ b₀. Write m_t for `affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t`.
Then (1) for every t ≤ T, E[B_t] ≤ min(N, m_t + Nδ); (2) for every t ≤ T and b > 0, P(B_t ≥ b) ≤ min(1, δ + m_t/b);
(3) for every t₀ ≤ T and b > 0, the chance that B_t ≥ b for some t from t₀ to T is at most
min(1, δ + (m_{t₀} + (T − t₀)·e)/b); and (4) if moreover (1 − Λ)·b + e ≤ b, that chance is at most
min(1, δ + 1 − (1 − m_{t₀}/b)·(1 − e/b)^(T − t₀)). -/
theorem removal_entry_bound (P : Process N Ω) (T : ℕ) (Λ e b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (he : 0 ≤ e)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (bad_roles : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - Λ)
    (entries : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ i ∈ Finset.univ.filter (fun i => (now z hist).1 i = false), P.marginal z hist i ≤ e)
    (coverage : P.mean (outside G) T ≤ δ) :
    (∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t + N * δ)) ∧
    (∀ t, t ≤ T → ∀ b : ℝ, 0 < b →
      P.mean (atLeast b) t ≤ min 1 (δ + affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t / b)) ∧
    (∀ t₀, t₀ ≤ T → ∀ b : ℝ, 0 < b →
      P.mean (everInd b t₀) T ≤
        min 1 (δ + (affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t₀ + ((T - t₀ : ℕ) : ℝ) * e) / b)) ∧
    (∀ t₀, t₀ ≤ T → ∀ b : ℝ, 0 < b → (1 - Λ) * b + e ≤ b →
      P.mean (everInd b t₀) T ≤
        min 1 (δ + (1 - (1 - affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t₀ / b) * (1 - e / b) ^ (T - t₀)))) := by
  sorry

end

end AfS
