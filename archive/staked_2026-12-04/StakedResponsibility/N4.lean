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

/-- (helper) `meanFrom` of the count is `expectedFrom`. -/
theorem n4_meanFrom_count (P : Process N Ω) (z : State N Ω) :
    ∀ n hist, P.meanFrom (fun z hist => (count (now z hist).1 : ℝ)) z n hist = P.expectedFrom z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.meanFrom (fun z hist => (count (now z hist).1 : ℝ)) z n (r :: hist) =
      ∑ r, P.law z hist r * P.expectedFrom z n (r :: hist)
    exact Finset.sum_congr rfl fun r _ => by rw [ih]

/-- `P.mean` of the count is M1's expected count. -/
theorem mean_count (P : Process N Ω) (t : ℕ) :
    P.mean (fun z hist => (count (now z hist).1 : ℝ)) t = P.expected t := by
  unfold Process.mean Process.expected
  exact Finset.sum_congr rfl fun z _ => by rw [n4_meanFrom_count]

/-! ### Helper lemmas (proofs only) -/

/-- (helper) One more round is one more conditional mean. -/
theorem n4_meanFrom_succ (P : Process N Ω) (f : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ∀ n hist, P.meanFrom f z (n + 1) hist =
      P.meanFrom (fun z h => ∑ r, P.law z h r * f z (r :: h)) z n hist := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.meanFrom f z (n + 1) (r :: hist) =
      ∑ r, P.law z hist r * P.meanFrom (fun z h => ∑ r, P.law z h r * f z (r :: h)) z n (r :: hist)
    exact Finset.sum_congr rfl fun r _ => by rw [ih]

theorem n4_mean_succ (P : Process N Ω) (f : State N Ω → Rounds N Ω → ℝ) (t : ℕ) :
    P.mean f (t + 1) = P.mean (fun z h => ∑ r, P.law z h r * f z (r :: h)) t := by
  unfold Process.mean
  exact Finset.sum_congr rfl fun z _ => by rw [n4_meanFrom_succ]

/-- (helper) Monotone on reachable histories of the right length. -/
theorem n4_meanFrom_mono (P : Process N Ω) (f g : State N Ω → Rounds N Ω → ℝ) (z : State N Ω) :
    ∀ n hist, P.reach z hist →
      (∀ h, P.reach z h → h.length = hist.length + n → f z h ≤ g z h) →
      P.meanFrom f z n hist ≤ P.meanFrom g z n hist := by
  intro n
  induction n with
  | zero => intro hist hr hfg; exact hfg hist hr (by simp)
  | succ n ih =>
    intro hist hr hfg
    show ∑ r, P.law z hist r * P.meanFrom f z n (r :: hist) ≤ ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist)
    refine Finset.sum_le_sum fun r _ => law_mul_le P z hist r _ _ fun hpos => ?_
    exact ih (r :: hist) ⟨hr, hpos⟩ (fun h hh hl => hfg h hh (by simp only [List.length_cons] at hl; omega))

theorem n4_mean_mono (P : Process N Ω) (f g : State N Ω → Rounds N Ω → ℝ) (t : ℕ)
    (hfg : ∀ z h, P.reach z h → h.length = t → f z h ≤ g z h) : P.mean f t ≤ P.mean g t := by
  unfold Process.mean
  refine Finset.sum_le_sum fun z _ => init_mul_le P z _ _ fun hz => ?_
  exact n4_meanFrom_mono P f g z t [] hz (fun h hh hl => hfg z h hh (by simpa using hl))

/-- (helper) Linear. -/
theorem n4_meanFrom_lin (P : Process N Ω) (f g : State N Ω → Rounds N Ω → ℝ) (a b c : ℝ) (z : State N Ω) :
    ∀ n hist, P.meanFrom (fun z h => a * f z h + b * g z h + c) z n hist =
      a * P.meanFrom f z n hist + b * P.meanFrom g z n hist + c := by
  intro n
  induction n with
  | zero => intro hist; rfl
  | succ n ih =>
    intro hist
    show ∑ r, P.law z hist r * P.meanFrom (fun z h => a * f z h + b * g z h + c) z n (r :: hist) =
      a * ∑ r, P.law z hist r * P.meanFrom f z n (r :: hist) +
        b * ∑ r, P.law z hist r * P.meanFrom g z n (r :: hist) + c
    have e : ∀ r, P.law z hist r * P.meanFrom (fun z h => a * f z h + b * g z h + c) z n (r :: hist) =
        a * (P.law z hist r * P.meanFrom f z n (r :: hist)) +
          b * (P.law z hist r * P.meanFrom g z n (r :: hist)) + c * P.law z hist r := by
      intro r; rw [ih]; ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.total, mul_one]

theorem n4_mean_lin (P : Process N Ω) (f g : State N Ω → Rounds N Ω → ℝ) (a b c : ℝ) (t : ℕ) :
    P.mean (fun z h => a * f z h + b * g z h + c) t = a * P.mean f t + b * P.mean g t + c := by
  unfold Process.mean
  have e : ∀ z, P.init z * P.meanFrom (fun z h => a * f z h + b * g z h + c) z t [] =
      a * (P.init z * P.meanFrom f z t []) + b * (P.init z * P.meanFrom g z t []) + c * P.init z := by
    intro z; rw [n4_meanFrom_lin]; ring
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.init_total, mul_one]

/-- (helper) E[B_t] ≤ N. -/
theorem n4_expected_le_N (P : Process N Ω) (t : ℕ) : P.expected t ≤ N := by
  calc P.expected t ≤ ∑ z, P.init z * (N : ℝ) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (expectedFrom_le_N P z t []) (P.init_nonneg z)
    _ = N := by rw [← Finset.sum_mul, P.init_total, one_mul]

/-- (helper) E[B_t] ≤ E[B_t 1_{G_t}] + N·P(G_tᶜ). -/
theorem n4_split (P : Process N Ω) (G : State N Ω → Rounds N Ω → Prop) (t : ℕ) :
    P.expected t ≤ P.mean (countOn G) t + N * P.mean (outside G) t := by
  have h := n4_mean_mono P (fun z hist => (count (now z hist).1 : ℝ))
    (fun z h => 1 * countOn G z h + (N : ℝ) * outside G z h + 0) t (fun z h _ _ => by
      classical
      unfold countOn outside
      by_cases hG : G z h
      · simp [hG]
      · simp only [hG, ↓reduceIte, one_mul, mul_one, zero_add, add_zero]
        exact_mod_cast count_le _)
  rw [mean_count, n4_mean_lin] at h
  linarith

/-- (helper) P(G_tᶜ) does not fall as t grows. -/
theorem n4_outside_mono (P : Process N Ω) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist) (t : ℕ) :
    P.mean (outside G) t ≤ P.mean (outside G) (t + 1) := by
  rw [n4_mean_succ]
  refine n4_mean_mono P _ _ t fun z h _ _ => ?_
  classical
  by_cases hG : G z h
  · simp only [outside, hG, ↓reduceIte]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (P.nonneg z h r) (by split_ifs <;> norm_num)
  · have : ∀ r, ¬ G z (r :: h) := fun r hr => hG (nested z r h hr)
    simp only [outside, hG, this, ↓reduceIte, mul_one, P.total]
    exact le_refl _

/-- (helper) The step for E[B 1_G]. -/
theorem n4_countOn_step (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist) (hc : ∀ t, t < T → 0 ≤ c t)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (t : ℕ) (ht : t < T) :
    P.mean (countOn G) (t + 1) ≤ s t * P.mean (countOn G) t + c t := by
  rw [n4_mean_succ]
  have h := n4_mean_mono P (fun z h => ∑ r, P.law z h r * countOn G z (r :: h))
    (fun z h => s t * countOn G z h + 0 * countOn G z h + c t) t (fun z h hr hl => by
      classical
      by_cases hG : G z h
      · have h1 : ∑ r, P.law z h r * countOn G z (r :: h) ≤ ∑ r, P.law z h r * (count r.2.1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z h r)
          unfold countOn
          split_ifs
          · simp [now]
          · exact Nat.cast_nonneg _
        have h2 := step z h (by omega) hr hG
        rw [hl] at h2
        have h3 : countOn G z h = (count (now z h).1 : ℝ) := by simp [countOn, hG]
        rw [h3]
        linarith
      · have : ∀ r, ¬ G z (r :: h) := fun r hr' => hG (nested z r h hr')
        simp only [countOn, this, hG, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
        linarith [hc t ht])
  rw [n4_mean_lin] at h
  linarith

/-- (helper) roundBound is affineBound with slope 1 − κ_t and intercept κ_t k_t N. -/
theorem n4_roundBound_eq (κ k : ℕ → ℝ) (N : ℕ) (b₀ : ℝ) :
    ∀ t, roundBound κ k N b₀ t = affineBound (fun t => 1 - κ t) (fun t => κ t * k t * N) b₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [roundBound, affineBound, ih]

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
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM : ∀ t, t ≤ T → P.mean (countOn G) t ≤ affineBound s c b₀ t := by
    intro t
    induction t with
    | zero => intro _; exact start
    | succ t ih =>
      intro ht
      have h1 := n4_countOn_step P T s c G nested hc step t (by omega)
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (hs t (by omega))
      show _ ≤ s t * affineBound s c b₀ t + c t
      linarith
  have hmono : Monotone (fun t => P.mean (outside G) t) :=
    monotone_nat_of_le_succ fun t => n4_outside_mono P G nested t
  have hO : ∀ t, t ≤ T → P.mean (outside G) t ≤ δ := fun t ht => (hmono ht).trans coverage
  have hE : ∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (affineBound s c b₀ t + N * P.mean (outside G) t) := by
    intro t ht
    exact le_min (n4_expected_le_N P t) (by linarith [n4_split P G t, hM t ht])
  have hEδ : ∀ t, t ≤ T → P.expected t ≤ min (N : ℝ) (affineBound s c b₀ t + N * δ) := by
    intro t ht
    refine (hE t ht).trans (min_le_min (le_refl _) ?_)
    linarith [mul_le_mul_of_nonneg_left (hO t ht) hN]
  have hS : ∀ H, H ≤ T → ∑ t ∈ Finset.Icc 1 H, P.expected t ≤
      ∑ t ∈ Finset.Icc 1 H, affineBound s c b₀ t + N * ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t := by
    intro H hH
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => (hE t (by have := (Finset.mem_Icc.1 ht).2; omega)).trans (min_le_right _ _)
  refine ⟨hM, hO, hE, hEδ, hS, fun H hH => (hS H hH).trans ?_⟩
  have h1 : ∑ t ∈ Finset.Icc 1 H, P.mean (outside G) t ≤ ∑ t ∈ Finset.Icc 1 H, δ :=
    Finset.sum_le_sum fun t ht => hO t (by have := (Finset.mem_Icc.1 ht).2; omega)
  have h2 : ∑ t ∈ Finset.Icc 1 H, δ = H * δ := by simp
  have h3 := mul_le_mul_of_nonneg_left h1 hN
  rw [h2] at h3
  nlinarith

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
  have e : ∀ t, roundBound κ k N b₀ t = affineBound (fun t => 1 - κ t) (fun t => κ t * k t * N) b₀ t :=
    n4_roundBound_eq κ k N b₀
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := affine_delta P T (fun t => 1 - κ t) (fun t => κ t * k t * N) b₀ δ G nested
    (fun t ht => by have := hκ1 t ht; linarith)
    (fun t ht => mul_nonneg (hκk t ht) (Nat.cast_nonneg N)) start step coverage
  simp only [e]
  exact ⟨h1, h3, h4, h5, h6⟩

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
  exact rates_by_round_delta_mean P T κ k b₀ δ G nested hκ1 hκk start (fun z hist hl hr hG =>
    proposition3_step P z hist (κ hist.length) (k hist.length) (fun i => good_roles z hist i hl hr hG)
      (fun i => bad_roles z hist i hl hr hG) |>.trans (le_of_eq (by ring))) coverage

/-- **The step of part (b).** If on a history a good role is bad after the next round with chance at most a and a
bad role with chance at most 1 − r, then the expected count after it is at most N·a + max(0, 1 − a − r)·B. Nothing
is asked of a and r; in particular a + r > 1 is allowed. -/
theorem two_rates_step (P : Process N Ω) (z : State N Ω) (hist : Rounds N Ω) (a r : ℝ)
    (good_roles : ∀ i, (now z hist).1 i = false → P.marginal z hist i ≤ a)
    (bad_roles : ∀ i, (now z hist).1 i = true → P.marginal z hist i ≤ 1 - r) :
    ∑ x, P.law z hist x * (count x.2.1 : ℝ) ≤ N * a + max 0 (1 - a - r) * (count (now z hist).1 : ℝ) := by
  rw [sum_count]
  have h1 : ∑ i, P.marginal z hist i ≤
      ∑ i : Fin N, (a + (if (now z hist).1 i = true then (1 - r - a) else 0)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : (now z hist).1 i = true
    · have := bad_roles i h
      simp only [h, ↓reduceIte]
      linarith
    · have h' : (now z hist).1 i = false := by simpa using h
      have := good_roles i h'
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      linarith
  have h2 : ∑ i : Fin N, (a + (if (now z hist).1 i = true then (1 - r - a) else 0)) =
      N * a + (1 - a - r) * (count (now z hist).1 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count]
    ring
  have h3 : (1 - a - r) * (count (now z hist).1 : ℝ) ≤ max 0 (1 - a - r) * (count (now z hist).1 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  linarith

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
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := affine_delta P T (fun t => max 0 (1 - a t - r t)) (fun t => (N : ℝ) * a t)
    b₀ δ G nested (fun t _ => le_max_left _ _) (fun t ht => mul_nonneg (Nat.cast_nonneg N) (ha t ht)) start
    (fun z hist hl hr hG => (step z hist hl hr hG).trans (le_of_eq (by ring))) coverage
  exact ⟨h1, h3, h4, h5, h6⟩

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
  exact two_rates_delta_mean P T a r b₀ δ G nested ha start (fun z hist hl hr hG =>
    two_rates_step P z hist (a hist.length) (r hist.length) (fun i => good_roles z hist i hl hr hG)
      (fun i => bad_roles z hist i hl hr hG)) coverage

end

end AfS
