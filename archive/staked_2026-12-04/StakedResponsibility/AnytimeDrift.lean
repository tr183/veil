/-
Staked Responsibility II: reaching b in any round, without the premise of Corollary 4.3(ii), 3 December 2026.
PROOFS. The statements are those of statements/AnytimeDrift_Statements.lean, word for word.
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

/-! ### Helper lemmas and definitions (proofs only) -/

/-- (helper) The inflow still to come: Σ_{u=t}^{T−1} c_u. -/
def driftRes (c : ℕ → ℝ) (T t : ℕ) : ℝ := ∑ u ∈ Finset.Ico t T, c u

theorem drift_res_succ (c : ℕ → ℝ) (T t : ℕ) (ht : t < T) :
    driftRes c T t = c t + driftRes c T (t + 1) := by
  unfold driftRes
  rw [Finset.sum_eq_sum_Ico_succ_bot ht]

theorem drift_res_nonneg (c : ℕ → ℝ) (T t : ℕ) (hc : ∀ u, u < T → 0 ≤ c u) : 0 ≤ driftRes c T t := by
  unfold driftRes
  exact Finset.sum_nonneg fun u hu => hc u (Finset.mem_Ico.1 hu).2

theorem drift_res_T (c : ℕ → ℝ) (T : ℕ) : driftRes c T T = 0 := by
  simp [driftRes]

open scoped Classical in
/-- (helper) The potential: 1 after the event, 0 once G fails, and (B_t + Σ_{u=t}^{T−1} c_u)/b otherwise. -/
def phiD (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (c : ℕ → ℝ) (T : ℕ) (z : State N Ω)
    (hist : Rounds N Ω) : ℝ :=
  if hitOn b t₀ G z hist then 1
  else if G z hist then ((count (now z hist).1 : ℝ) + driftRes c T hist.length) / b else 0

/-- (helper) The potential does not rise in expectation over one round of the window. -/
theorem drift_phi_step (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hc : ∀ t, t < T → 0 ≤ c t)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (t₀ : ℕ) (b : ℝ) (hb : 0 < b) (hle : ∀ u, t₀ ≤ u → u < T → s u ≤ 1)
    (z : State N Ω) (hist : Rounds N Ω) (hr : P.reach z hist) (h1 : t₀ ≤ hist.length) (h2 : hist.length < T) :
    ∑ r, P.law z hist r * phiD b t₀ G c T z (r :: hist) ≤ phiD b t₀ G c T z hist := by
  classical
  set t := hist.length with ht
  have hR := drift_res_nonneg c T (t + 1) hc
  set R := driftRes c T (t + 1) with hRdef
  by_cases hH : hitOn b t₀ G z hist
  · have : ∀ r, phiD b t₀ G c T z (r :: hist) = 1 := fun r => by simp [phiD, hitOn, hH]
    have h1 : phiD b t₀ G c T z hist = 1 := by simp [phiD, hH]
    rw [h1, Finset.sum_congr rfl fun r _ => by rw [this r, mul_one], P.total]
  by_cases hG : G z hist
  · have hbound : ∀ r, phiD b t₀ G c T z (r :: hist) ≤ ((count r.2.1 : ℝ) + R) / b := by
      intro r
      have hx : 0 ≤ ((count r.2.1 : ℝ) + R) / b := div_nonneg (by positivity) hb.le
      unfold phiD
      have hlen : (r :: hist).length = t + 1 := by simp [ht]
      split_ifs with hH' hG'
      · rcases hH' with hH' | hH'
        · exact absurd hH' hH
        · rw [le_div_iff₀ hb]; linarith [hH'.2.2]
      · rw [hlen]; simp only [now]; rw [← hRdef]
      · exact hx
    have e : ∀ r, P.law z hist r * (((count r.2.1 : ℝ) + R) / b) =
        (1 / b) * (P.law z hist r * (count r.2.1 : ℝ)) + (R / b) * P.law z hist r := fun r => by ring
    have hsum : ∑ r, P.law z hist r * phiD b t₀ G c T z (r :: hist) ≤
        ((∑ r, P.law z hist r * (count r.2.1 : ℝ)) + R) / b := by
      calc ∑ r, P.law z hist r * phiD b t₀ G c T z (r :: hist)
          ≤ ∑ r, P.law z hist r * (((count r.2.1 : ℝ) + R) / b) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbound r) (P.nonneg z hist r)
        _ = ((∑ r, P.law z hist r * (count r.2.1 : ℝ)) + R) / b := by
            rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, P.total]; ring
    have hst := step z hist h2 hr hG
    rw [← ht] at hst
    have hB : (0 : ℝ) ≤ (count (now z hist).1 : ℝ) := Nat.cast_nonneg _
    have hs1 := hle t h1 h2
    have hsB : s t * (count (now z hist).1 : ℝ) ≤ (count (now z hist).1 : ℝ) := by nlinarith
    have hphi : phiD b t₀ G c T z hist = ((count (now z hist).1 : ℝ) + (c t + R)) / b := by
      simp only [phiD, if_neg hH, if_pos hG, ← ht, drift_res_succ c T t h2, ← hRdef]
    rw [hphi]
    calc _ ≤ _ := hsum
      _ ≤ ((count (now z hist).1 : ℝ) + (c t + R)) / b :=
          div_le_div_of_nonneg_right (by linarith) hb.le
  · have : ∀ r, phiD b t₀ G c T z (r :: hist) = 0 := fun r => by
      have hG' : ¬ G z (r :: hist) := fun h => hG (nested z r hist h)
      simp [phiD, hitOn, hH, hG']
    have h0 : phiD b t₀ G c T z hist = 0 := by simp [phiD, hH, hG]
    simp [this, h0]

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
  classical
  obtain ⟨hM, -, -, -, -, -⟩ := affine_delta P T s c b₀ δ G nested hs hc start step coverage
  have hR0 := drift_res_nonneg c T t₀ hc
  have hdec : ∀ k, t₀ + k ≤ T → P.mean (phiD b t₀ G c T) (t₀ + k) ≤ P.mean (phiD b t₀ G c T) t₀ := by
    intro k
    induction k with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      have h1 : P.mean (phiD b t₀ G c T) (t₀ + k + 1) ≤ P.mean (phiD b t₀ G c T) (t₀ + k) := by
        rw [n4_mean_succ]
        exact n4_mean_mono P _ _ _ fun z h hr hl =>
          drift_phi_step P T s c G nested hc step t₀ b hb hle z h hr (by omega) (by omega)
      exact h1.trans (ih (by omega))
  have hend : P.mean (hitInd b t₀ G) T ≤ P.mean (phiD b t₀ G c T) T :=
    n4_mean_mono P _ _ T fun z h _ hl => by
      have hx : (0 : ℝ) ≤ (count (now z h).1 : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
      unfold hitInd phiD
      rw [hl, drift_res_T, add_zero]
      split_ifs <;> linarith
  have hstart : P.mean (phiD b t₀ G c T) t₀ ≤
      (1 / b) * P.mean (countOn G) t₀ + 0 * P.mean (countOn G) t₀ + driftRes c T t₀ / b := by
    rw [← n4_mean_lin]
    exact n4_mean_mono P _ _ t₀ fun z h _ hl => by
      have hRb : 0 ≤ driftRes c T t₀ / b := div_nonneg hR0 hb.le
      unfold phiD countOn
      rw [hl]
      by_cases hH : hitOn b t₀ G z h
      · obtain ⟨hG, hcount⟩ := any_hitOn_at_start b t₀ G z h hl hH
        rw [if_pos hH, if_pos hG]
        have h1 : 1 ≤ (count (now z h).1 : ℝ) / b := (le_div_iff₀ hb).2 (by linarith)
        have e : 1 / b * (count (now z h).1 : ℝ) = (count (now z h).1 : ℝ) / b := by ring
        linarith
      · rw [if_neg hH]
        split_ifs
        · exact le_of_eq (by ring)
        · linarith
  have hT := hdec (T - t₀) (by omega)
  rw [show t₀ + (T - t₀) = T by omega] at hT
  have hMt := hM t₀ ht₀
  have hfin : P.mean (hitInd b t₀ G) T ≤ (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b := by
    have h1 : 1 / b * P.mean (countOn G) t₀ ≤ 1 / b * affineBound s c b₀ t₀ :=
      mul_le_mul_of_nonneg_left hMt (by positivity)
    have e : (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b =
        1 / b * affineBound s c b₀ t₀ + driftRes c T t₀ / b := by
      unfold driftRes; ring
    linarith
  have hev : P.mean (everInd b t₀) T ≤ P.mean (hitInd b t₀ G) T + P.mean (outside G) T := by
    have h := n4_mean_mono P (everInd b t₀) (fun z h => 1 * hitInd b t₀ G z h + 1 * outside G z h + 0) T
      (fun z h _ _ => by have := (any_everInd_le b t₀ G nested z h).1; linarith)
    rw [n4_mean_lin] at h
    linarith
  have h1 := any_mean_le_one P b t₀ T
  exact ⟨le_min h1 (by linarith), le_min h1 (by linarith)⟩

/-- **The drift bound is never above the union bound.** With b₀ ≥ 0, s_t ≥ 0 and c_t ≥ 0 for t < T, t₀ ≤ T and
b > 0: (m_{t₀} + Σ_{u=t₀}^{T−1} c_u)/b ≤ Σ_{t=t₀}^{T} m_t/b. No premise on s ≤ 1 or on s·b + c ≤ b is needed. -/
theorem drift_le_union (T : ℕ) (s c : ℕ → ℝ) (b₀ : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b) :
    (affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ T, c u) / b ≤
      ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b := by
  have hm := any_m_nonneg T s c b₀ hb₀ hs hc
  have aux : ∀ k, t₀ + k ≤ T → affineBound s c b₀ t₀ + ∑ u ∈ Finset.Ico t₀ (t₀ + k), c u ≤
      ∑ t ∈ Finset.Icc t₀ (t₀ + k), affineBound s c b₀ t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have h1 := ih (by omega)
      have h2 : c (t₀ + k) ≤ affineBound s c b₀ (t₀ + k + 1) := by
        show c (t₀ + k) ≤ s (t₀ + k) * affineBound s c b₀ (t₀ + k) + c (t₀ + k)
        have := hs (t₀ + k) (by omega); have := hm (t₀ + k) (by omega); nlinarith
      linarith
  have := aux (T - t₀) (by omega)
  rw [show t₀ + (T - t₀) = T by omega] at this
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right this hb.le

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
  exact (anytime_drift P T (fun t => max 0 (1 - a t - r t)) (fun t => (N : ℝ) * a t) b₀ δ G nested
    (fun t _ => le_max_left _ _) (fun t ht => mul_nonneg (Nat.cast_nonneg N) (ha t ht)) start
    (fun z hist hl hr hG => (step z hist hl hr hG).trans (le_of_eq (by ring))) coverage t₀ ht₀ b hb
    (fun u h1 h2 => max_le (by norm_num) (by linarith [hle u h1 h2]))).2

end

end AfS
