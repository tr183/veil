/-
Staked Responsibility II: a tail bound on a failure event, 3 December 2026
(written in the review of the outside package of 3 December 2026, which proves the same bound in its own model).
Adds Corollary 4.1(c) to N4: P(B_t ≥ b) ≤ P(G_tᶜ) + E[B_t 1_{G_t}]/b ≤ δ + m_t/b for b > 0.
Uses M1's finite model and N4's definitions and lemmas unchanged (`Process`, `mean`, `outside`, `countOn`,
`affineBound`, `twoRateBound`, `affine_delta`, `n4_mean_mono`, `n4_mean_lin`).
-/
import StakedResponsibility.N4

open scoped BigOperators

namespace AfS

noncomputable section

variable {N : ℕ} {Ω : Type} [Fintype Ω]

open scoped Classical in
/-- The indicator of B_t ≥ b: P(B_t ≥ b) = `P.mean (atLeast b) t`. -/
def atLeast (b : ℝ) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if b ≤ (count (now z hist).1 : ℝ) then 1 else 0

/-- (helper) The mean of a constant is that constant. -/
theorem n5_mean_const (P : Process N Ω) (c : ℝ) (t : ℕ) :
    P.mean (fun _ _ => c) t = c := by
  have h := n4_mean_lin P (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 0 0 c t
  simp only [zero_mul, zero_add] at h
  exact h

/-- **The split.** For every predicate G, every t and every b > 0:
P(B_t ≥ b) ≤ P(G_tᶜ) + E[B_t 1_{G_t}]/b, and P(B_t ≥ b) ≤ 1. No nesting is needed for this step. -/
theorem tail_split (P : Process N Ω) (G : State N Ω → Rounds N Ω → Prop) (t : ℕ) (b : ℝ) (hb : 0 < b) :
    P.mean (atLeast b) t ≤ P.mean (outside G) t + P.mean (countOn G) t / b ∧
    P.mean (atLeast b) t ≤ 1 := by
  classical
  constructor
  · have h := n4_mean_mono P (fun z h => b * atLeast b z h + 0 * atLeast b z h + 0)
      (fun z h => 1 * countOn G z h + b * outside G z h + 0) t (fun z h _ _ => by
        have hc0 : (0 : ℝ) ≤ (count (now z h).1 : ℝ) := Nat.cast_nonneg _
        unfold atLeast countOn outside
        by_cases hG : G z h <;> by_cases hc : b ≤ (count (now z h).1 : ℝ) <;>
          simp only [hG, hc, ite_true, ite_false] <;> nlinarith)
    rw [n4_mean_lin, n4_mean_lin] at h
    have h' : b * P.mean (atLeast b) t ≤ b * (P.mean (outside G) t + P.mean (countOn G) t / b) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hb)]
      linarith
    exact le_of_mul_le_mul_left h' hb
  · have h := n4_mean_mono P (atLeast b) (fun _ _ => (1 : ℝ)) t (fun z h _ _ => by
      unfold atLeast; split_ifs <;> norm_num)
    rwa [n5_mean_const] at h

/-- **Corollary 4.1(c), with the affine step of N4.** Under the hypotheses of `affine_delta` (G closed under
prefixes, s_t ≥ 0 and c_t ≥ 0 fixed in advance, E[B₀1_{G₀}] ≤ b₀, the step on G, P(G_Tᶜ) ≤ δ), for every t ≤ T and
every b > 0: P(B_t ≥ b) ≤ min(1, P(G_tᶜ) + m_t/b) and P(B_t ≥ b) ≤ min(1, δ + m_t/b). The failure enters once,
as δ, not as Nδ/b. -/
theorem affine_delta_tail (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (coverage : P.mean (outside G) T ≤ δ) (t : ℕ) (ht : t ≤ T) (b : ℝ) (hb : 0 < b) :
    P.mean (atLeast b) t ≤ min 1 (P.mean (outside G) t + affineBound s c b₀ t / b) ∧
    P.mean (atLeast b) t ≤ min 1 (δ + affineBound s c b₀ t / b) := by
  obtain ⟨h1, h2, -, -, -, -⟩ := affine_delta P T s c b₀ δ G nested hs hc start step coverage
  obtain ⟨k1, k2⟩ := tail_split P G t b hb
  have hm : P.mean (countOn G) t / b ≤ affineBound s c b₀ t / b :=
    div_le_div_of_nonneg_right (h1 t ht) hb.le
  have ho := h2 t ht
  exact ⟨le_min k2 (by linarith), le_min k2 (by linarith)⟩

/-- **Corollary 4.1(c), in part (b)'s form.** Under the hypotheses of `two_rates_delta_mean` (a_t ≥ 0 and r_t any
real, fixed in advance), for every t ≤ T and every b > 0: P(B_t ≥ b) ≤ min(1, δ + m_t/b), with m_t the bound
`twoRateBound`. -/
theorem two_rates_delta_tail (P : Process N Ω) (T : ℕ) (a r : ℕ → ℝ) (b₀ δ : ℝ)
    (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z x hist, G z (x :: hist) → G z hist)
    (ha : ∀ t, t < T → 0 ≤ a t)
    (start : P.mean (countOn G) 0 ≤ b₀)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤
        N * a hist.length + max 0 (1 - a hist.length - r hist.length) * (count (now z hist).1 : ℝ))
    (coverage : P.mean (outside G) T ≤ δ) (t : ℕ) (ht : t ≤ T) (b : ℝ) (hb : 0 < b) :
    P.mean (atLeast b) t ≤ min 1 (δ + twoRateBound a r N b₀ t / b) := by
  have := affine_delta_tail P T (fun t => max 0 (1 - a t - r t)) (fun t => (N : ℝ) * a t) b₀ δ G nested
    (fun t _ => le_max_left _ _) (fun t ht => mul_nonneg (Nat.cast_nonneg N) (ha t ht)) start
    (fun z hist hl hr hG => (step z hist hl hr hG).trans (le_of_eq (by ring))) coverage t ht b hb
  exact this.2

/-- **The split is attained.** If B_t ≥ b off G and B_t = 0 on G, then
P(B_t ≥ b) = P(G_tᶜ) + E[B_t 1_{G_t}]/b (both sides are P(G_tᶜ)). So the δ term of (c) cannot be dropped. -/
theorem tail_split_attained (P : Process N Ω) (G : State N Ω → Rounds N Ω → Prop) (t : ℕ) (b : ℝ) (hb : 0 < b)
    (hoff : ∀ z h, ¬ G z h → b ≤ (count (now z h).1 : ℝ))
    (hon : ∀ z h, G z h → (count (now z h).1 : ℝ) = 0) :
    P.mean (atLeast b) t = P.mean (outside G) t + P.mean (countOn G) t / b := by
  classical
  have e1 : (atLeast b : State N Ω → Rounds N Ω → ℝ) = outside G := by
    funext z h
    unfold atLeast outside
    by_cases hG : G z h
    · have h0 := hon z h hG
      have : ¬ b ≤ (count (now z h).1 : ℝ) := by rw [h0]; exact not_le.mpr hb
      simp only [hG, this, ite_true, ite_false]
    · simp only [hG, hoff z h hG, ite_true, ite_false]
  have e2 : (countOn G : State N Ω → Rounds N Ω → ℝ) = fun _ _ => 0 := by
    funext z h
    unfold countOn
    by_cases hG : G z h
    · simp only [hG, ite_true, hon z h hG]
    · simp only [hG, ite_false]
  rw [e1, e2, n5_mean_const, zero_div, add_zero]

end

end AfS
