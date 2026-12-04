/-
Staked Responsibility II: Proposition 22 as a bound, 4 December 2026
(written in the review of the outside package of 4 December 2026, which proves a weighted form for a ledger of
bad identities in a finite model of its own).
PROOFS. The statements are those of statements/Prop22Bound_Statements.lean, word for word.
Paper: Staked Responsibility II (Answering_for_Successors_II_Mathematics.md), §9, after Proposition 22: a proposed
paragraph "Proposition 22 as a bound". If, given the past, each bad role is bad after the round with chance at most
1 − Λ and the chances that the good roles are bad after it add up to at most e (a role that was good and is bad
after the round counts as an entry), then E[B_{t+1} | F_t] ≤ (1 − Λ)B_t + e, whatever the dependence between roles,
and Corollaries 4.1, 4.2 and 4.3(ii) and (iv) apply with s_t = 1 − Λ and c_t = e.

Uses M1's finite model, N4's and N5's definitions and lemmas, Anytime's `everInd`, `holdBound` and
`anytime_maximal`, and AnytimeDrift's `anytime_drift`, unchanged. Nothing of them is restated or changed.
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
  rw [sum_count, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (now z hist).1 i = true)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => (now z hist).1 i = true), P.marginal z hist i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => (now z hist).1 i = true), (1 - Λ) :=
    Finset.sum_le_sum fun i hi => bad_roles i (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => (now z hist).1 i = true), (1 - Λ)
      = (1 - Λ) * (count (now z hist).1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [count]
    ring
  have h3 : Finset.univ.filter (fun i => ¬ (now z hist).1 i = true)
      = Finset.univ.filter (fun i => (now z hist).1 i = false) := by
    ext i
    simp
  rw [h3]
  linarith

/-- **The closed form.** For Λ ≠ 0, the bound with constant slope 1 − Λ and constant inflow e is
m_t = e/Λ + (1 − Λ)^t·(b₀ − e/Λ). -/
theorem removal_entry_closed (Λ e b₀ : ℝ) (hΛ : Λ ≠ 0) (t : ℕ) :
    affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t = e / Λ + (1 - Λ) ^ t * (b₀ - e / Λ) := by
  induction t with
  | zero => simp [affineBound]
  | succ t ih =>
    have key : (1 - Λ) * (e / Λ) + e = e / Λ := by
      field_simp
      ring
    show (1 - Λ) * affineBound (fun _ => 1 - Λ) (fun _ => e) b₀ t + e = _
    rw [ih, pow_succ]
    linear_combination key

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
  have step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        (fun _ : ℕ => 1 - Λ) hist.length * (count (now z hist).1 : ℝ) + (fun _ : ℕ => e) hist.length :=
    fun z hist hl hr hG =>
      removal_entry_step P z hist Λ e (bad_roles z hist hl hr hG) (entries z hist hl hr hG)
  have hs : ∀ t, t < T → 0 ≤ (fun _ : ℕ => 1 - Λ) t := fun _ _ => by
    show 0 ≤ 1 - Λ
    linarith
  have hc : ∀ t, t < T → 0 ≤ (fun _ : ℕ => e) t := fun _ _ => he
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, h, -, -⟩ :=
      affine_delta P T (fun _ => 1 - Λ) (fun _ => e) b₀ δ G nested hs hc start step coverage
    exact h
  · intro t ht b hb
    exact (affine_delta_tail P T (fun _ => 1 - Λ) (fun _ => e) b₀ δ G nested hs hc start step coverage
      t ht b hb).2
  · intro t₀ ht₀ b hb
    have h := (anytime_drift P T (fun _ => 1 - Λ) (fun _ => e) b₀ δ G nested hs hc start step coverage
      t₀ ht₀ b hb (fun _ _ _ => by show 1 - Λ ≤ 1; linarith)).2
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  · intro t₀ ht₀ b hb hfix
    have h := (anytime_maximal P T (fun _ => 1 - Λ) (fun _ => e) b₀ δ G nested hs hc start step coverage
      t₀ ht₀ b hb (fun _ _ _ => by show (1 - Λ) * b + e ≤ b; exact hfix)).2
    simp only [holdBound, Finset.prod_const, Nat.card_Ico] at h
    exact h

end

end AfS
