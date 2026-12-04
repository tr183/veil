/-
Staked Responsibility II: an anytime bound on a failure event, 3 December 2026. PROOFS. The statements are those of statements/Anytime_Statements.lean, word for word.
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

/-! ### Helper lemmas and definitions (proofs only) -/

/-- (helper) Once reached, always reached. -/
theorem any_reached_cons (b : ℝ) (t₀ : ℕ) (z : State N Ω) (r : Round N Ω) (hist : Rounds N Ω)
    (h : reachedSince b t₀ z hist) : reachedSince b t₀ z (r :: hist) := Or.inl h

/-- (helper) The mean of a function of the history one round shorter. -/
theorem any_mean_tail (P : Process N Ω) (g : State N Ω → Rounds N Ω → ℝ) (t : ℕ) :
    P.mean (fun z h => g z h.tail) (t + 1) = P.mean g t := by
  rw [n4_mean_succ]
  congr 1
  funext z h
  simp only [List.tail_cons]
  rw [← Finset.sum_mul, P.total, one_mul]

/-- (helper) The anytime event of the window, inside G. -/
def hitOn (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) : Rounds N Ω → Prop
  | [] => t₀ = 0 ∧ G z [] ∧ b ≤ (count z.1 : ℝ)
  | r :: hist => hitOn b t₀ G z hist ∨ (t₀ ≤ hist.length + 1 ∧ G z (r :: hist) ∧ b ≤ (count r.2.1 : ℝ))

theorem any_hitOn_len (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) :
    ∀ hist, hitOn b t₀ G z hist → t₀ ≤ hist.length
  | [], h => by simp only [hitOn] at h; simp [h.1]
  | r :: hist, h => by
    rcases h with h | h
    · have := any_hitOn_len b t₀ G z hist h; simp only [List.length_cons]; omega
    · simp only [List.length_cons]; exact h.1

theorem any_hitOn_at_start (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) :
    ∀ hist, hist.length = t₀ → hitOn b t₀ G z hist → G z hist ∧ b ≤ (count (now z hist).1 : ℝ)
  | [], _, h => by simp only [hitOn] at h; exact ⟨h.2.1, h.2.2⟩
  | r :: hist, hl, h => by
    rcases h with h | h
    · have := any_hitOn_len b t₀ G z hist h; simp only [List.length_cons] at hl; omega
    · exact ⟨h.2.1, h.2.2⟩

theorem any_reached_hit (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist) (z : State N Ω) :
    ∀ hist, reachedSince b t₀ z hist → hitOn b t₀ G z hist ∨ ¬ G z hist
  | [], h => by
    by_cases hG : G z []
    · exact Or.inl ⟨h.1, hG, h.2⟩
    · exact Or.inr hG
  | r :: hist, h => by
    rcases h with h | h
    · rcases any_reached_hit b t₀ G nested z hist h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr fun hG => h' (nested z r hist hG)
    · by_cases hG : G z (r :: hist)
      · exact Or.inl (Or.inr ⟨h.1, hG, h.2⟩)
      · exact Or.inr hG

open scoped Classical in
/-- (helper) Indicator of `hitOn`. -/
def hitInd (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if hitOn b t₀ G z hist then 1 else 0

open scoped Classical in
/-- (helper) B_t ≥ b and G_t at time t, in the window. -/
def atOn (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) (hist : Rounds N Ω) : ℝ :=
  if t₀ ≤ hist.length ∧ G z hist ∧ b ≤ (count (now z hist).1 : ℝ) then 1 else 0

/-- (helper) The number of times in the window with B_t ≥ b and G_t. -/
def hitCnt (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) : Rounds N Ω → ℝ
  | [] => atOn b t₀ G z []
  | r :: hist => hitCnt b t₀ G z hist + atOn b t₀ G z (r :: hist)

theorem any_atOn_nonneg (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω)
    (hist : Rounds N Ω) : 0 ≤ atOn b t₀ G z hist := by
  unfold atOn; split_ifs <;> norm_num

theorem any_hitCnt_nonneg (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) :
    ∀ hist, 0 ≤ hitCnt b t₀ G z hist
  | [] => any_atOn_nonneg b t₀ G z []
  | r :: hist => add_nonneg (any_hitCnt_nonneg b t₀ G z hist) (any_atOn_nonneg b t₀ G z _)

theorem any_hit_cnt (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (z : State N Ω) :
    ∀ hist, hitOn b t₀ G z hist → 1 ≤ hitCnt b t₀ G z hist
  | [], h => by
    classical
    simp only [hitOn] at h
    show 1 ≤ atOn b t₀ G z []
    unfold atOn
    rw [if_pos (⟨by simp [h.1], h.2.1, h.2.2⟩ :
      t₀ ≤ ([] : Rounds N Ω).length ∧ G z [] ∧ b ≤ (count (now z []).1 : ℝ))]
  | r :: hist, h => by
    classical
    rcases h with h | h
    · have := any_hit_cnt b t₀ G z hist h
      have := any_atOn_nonneg b t₀ G z (r :: hist)
      simp only [hitCnt]; linarith
    · have := any_hitCnt_nonneg b t₀ G z hist
      have e : atOn b t₀ G z (r :: hist) = 1 := by
        unfold atOn
        rw [if_pos (⟨h.1, h.2.1, h.2.2⟩ :
          t₀ ≤ (r :: hist).length ∧ G z (r :: hist) ∧ b ≤ (count (now z (r :: hist)).1 : ℝ))]
      simp only [hitCnt]; linarith

theorem any_everInd_le (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist) (z : State N Ω) (hist : Rounds N Ω) :
    everInd b t₀ z hist ≤ hitInd b t₀ G z hist + outside G z hist ∧
    everInd b t₀ z hist ≤ hitCnt b t₀ G z hist + outside G z hist := by
  classical
  have h0 : 0 ≤ hitInd b t₀ G z hist := by unfold hitInd; split_ifs <;> norm_num
  have h1 : 0 ≤ outside G z hist := by unfold outside; split_ifs <;> norm_num
  have h2 := any_hitCnt_nonneg b t₀ G z hist
  unfold everInd
  split_ifs with hr
  · rcases any_reached_hit b t₀ G nested z hist hr with h | h
    · have := any_hit_cnt b t₀ G z hist h
      simp only [hitInd, if_pos h]; constructor <;> linarith
    · simp only [outside, if_neg h]; constructor <;> linarith
  · constructor <;> linarith

theorem any_mean_le_one (P : Process N Ω) (b : ℝ) (t₀ : ℕ) (t : ℕ) : P.mean (everInd b t₀) t ≤ 1 := by
  have h := n4_mean_mono P (everInd b t₀) (fun _ _ => (1 : ℝ)) t (fun z h _ _ => by
    unfold everInd; split_ifs <;> norm_num)
  rwa [n5_mean_const] at h

theorem any_hitCnt_mean (P : Process N Ω) (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) :
    ∀ t, P.mean (hitCnt b t₀ G) t ≤ ∑ u ∈ Finset.range (t + 1), P.mean (atOn b t₀ G) u := by
  intro t
  induction t with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    refine n4_mean_mono P _ _ 0 fun z h _ hl => ?_
    rw [List.length_eq_zero_iff.mp hl]; exact le_refl _
  | succ t ih =>
    have h := n4_mean_mono P (hitCnt b t₀ G)
      (fun z h => 1 * hitCnt b t₀ G z h.tail + 1 * atOn b t₀ G z h + 0) (t + 1) (fun z h _ hl => by
        match h, hl with
        | r :: h', _ => simp only [hitCnt, List.tail_cons]; linarith)
    rw [n4_mean_lin] at h
    have e := any_mean_tail P (hitCnt b t₀ G) t
    rw [Finset.sum_range_succ]
    linarith

theorem any_atOn_le (P : Process N Ω) (b : ℝ) (hb : 0 < b) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop)
    (u : ℕ) : P.mean (atOn b t₀ G) u ≤ if t₀ ≤ u then P.mean (countOn G) u / b else 0 := by
  classical
  split_ifs with hu
  · have h := n4_mean_mono P (atOn b t₀ G) (fun z h => (1 / b) * countOn G z h + 0 * countOn G z h + 0) u
      (fun z h _ _ => by
        unfold atOn countOn
        split_ifs with h1 h2 h2
        · have h3 : 1 ≤ (count (now z h).1 : ℝ) / b := (le_div_iff₀ hb).2 (by linarith [h1.2.2])
          have e : 1 / b * (count (now z h).1 : ℝ) = (count (now z h).1 : ℝ) / b := by ring
          linarith
        · exact absurd h1.2.1 h2
        · have : (0 : ℝ) ≤ (count (now z h).1 : ℝ) := Nat.cast_nonneg _
          positivity
        · simp)
    rw [n4_mean_lin] at h
    linarith [show 1 / b * P.mean (countOn G) u = P.mean (countOn G) u / b by ring]
  · have h := n4_mean_mono P (atOn b t₀ G) (fun _ _ => (0 : ℝ)) u (fun z h _ hl => by
      unfold atOn; rw [if_neg (fun h' => hu (hl ▸ h'.1))])
    rwa [n5_mean_const] at h

/-- (helper) ∏_{u=t}^{T−1}(1 − c_u/b). -/
def piFrom (c : ℕ → ℝ) (b : ℝ) (T t : ℕ) : ℝ := ∏ u ∈ Finset.Ico t T, (1 - c u / b)

theorem any_pi_bounds (c : ℕ → ℝ) (b : ℝ) (T t : ℕ)
    (hy : ∀ u, t ≤ u → u < T → 0 ≤ c u / b ∧ c u / b ≤ 1) :
    0 ≤ piFrom c b T t ∧ piFrom c b T t ≤ 1 := by
  unfold piFrom
  constructor
  · exact Finset.prod_nonneg fun u hu => by
      have := (hy u (Finset.mem_Ico.1 hu).1 (Finset.mem_Ico.1 hu).2).2; linarith
  · exact Finset.prod_le_one₀ (fun u hu => by
      have := (hy u (Finset.mem_Ico.1 hu).1 (Finset.mem_Ico.1 hu).2).2; linarith)
      (fun u hu => by
      have := (hy u (Finset.mem_Ico.1 hu).1 (Finset.mem_Ico.1 hu).2).1; linarith)

theorem any_pi_succ (c : ℕ → ℝ) (b : ℝ) (T t : ℕ) (ht : t < T) :
    piFrom c b T t = (1 - c t / b) * piFrom c b T (t + 1) := by
  unfold piFrom
  rw [Finset.prod_eq_prod_Ico_succ_bot ht]

theorem any_pi_T (c : ℕ → ℝ) (b : ℝ) (T : ℕ) : piFrom c b T T = 1 := by
  simp [piFrom]

open scoped Classical in
/-- (helper) The potential: 1 after the event, 0 once G fails, and 1 − π_t(1 − B_t/b) otherwise. -/
def psi (b : ℝ) (t₀ : ℕ) (G : State N Ω → Rounds N Ω → Prop) (c : ℕ → ℝ) (T : ℕ) (z : State N Ω)
    (hist : Rounds N Ω) : ℝ :=
  if hitOn b t₀ G z hist then 1
  else if G z hist then 1 - piFrom c b T hist.length * (1 - (count (now z hist).1 : ℝ) / b) else 0

theorem any_key (p y s x E : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ 1 - s - y) (hE : E ≤ s * x + y) :
    1 - p + p * E ≤ 1 - (1 - y) * p * (1 - x) := by
  nlinarith [mul_le_mul_of_nonneg_left hE hp, mul_nonneg (mul_nonneg hp hx) hy]

/-- (helper) The potential does not rise in expectation over one round of the window. -/
theorem any_psi_step (P : Process N Ω) (T : ℕ) (s c : ℕ → ℝ) (G : State N Ω → Rounds N Ω → Prop)
    (nested : ∀ z r hist, G z (r :: hist) → G z hist)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t)
    (step : ∀ z hist, hist.length < T → P.reach z hist → G z hist →
      ∑ r, P.law z hist r * (count r.2.1 : ℝ) ≤
        s hist.length * (count (now z hist).1 : ℝ) + c hist.length)
    (t₀ : ℕ) (b : ℝ) (hb : 0 < b) (hfix : ∀ u, t₀ ≤ u → u < T → s u * b + c u ≤ b)
    (z : State N Ω) (hist : Rounds N Ω) (hr : P.reach z hist) (h1 : t₀ ≤ hist.length) (h2 : hist.length < T) :
    ∑ r, P.law z hist r * psi b t₀ G c T z (r :: hist) ≤ psi b t₀ G c T z hist := by
  classical
  set t := hist.length with ht
  have hy : ∀ u, t + 1 ≤ u → u < T → 0 ≤ c u / b ∧ c u / b ≤ 1 := fun u h1' h2' => by
    have := hfix u (by omega) h2'; have := hs u h2'; have := hc u h2'
    refine ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by nlinarith)⟩
  obtain ⟨hp0, hp1⟩ := any_pi_bounds c b T (t + 1) hy
  set p := piFrom c b T (t + 1) with hpdef
  by_cases hH : hitOn b t₀ G z hist
  · have : ∀ r, psi b t₀ G c T z (r :: hist) = 1 := fun r => by simp [psi, hitOn, hH]
    have h1 : psi b t₀ G c T z hist = 1 := by simp [psi, hH]
    rw [h1, Finset.sum_congr rfl fun r _ => by rw [this r, mul_one], P.total]
  by_cases hG : G z hist
  · have hbound : ∀ r, psi b t₀ G c T z (r :: hist) ≤ 1 - p + p * ((count r.2.1 : ℝ) / b) := by
      intro r
      have hx : 0 ≤ (count r.2.1 : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
      unfold psi
      have hlen : (r :: hist).length = t + 1 := by simp [ht]
      split_ifs with hH' hG'
      · rcases hH' with hH' | hH'
        · exact absurd hH' hH
        · have : 1 ≤ (count r.2.1 : ℝ) / b := (le_div_iff₀ hb).2 (by linarith [hH'.2.2])
          nlinarith
      · rw [hlen]; simp only [now]; rw [← hpdef]; linarith
      · nlinarith
    have e : ∀ r, P.law z hist r * (1 - p + p * ((count r.2.1 : ℝ) / b)) =
        (1 - p) * P.law z hist r + (p / b) * (P.law z hist r * (count r.2.1 : ℝ)) := fun r => by ring
    have hsum : ∑ r, P.law z hist r * psi b t₀ G c T z (r :: hist) ≤
        1 - p + p * ((∑ r, P.law z hist r * (count r.2.1 : ℝ)) / b) := by
      calc ∑ r, P.law z hist r * psi b t₀ G c T z (r :: hist)
          ≤ ∑ r, P.law z hist r * (1 - p + p * ((count r.2.1 : ℝ) / b)) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbound r) (P.nonneg z hist r)
        _ = 1 - p + p * ((∑ r, P.law z hist r * (count r.2.1 : ℝ)) / b) := by
            rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, P.total]; ring
    have hst := step z hist h2 hr hG
    rw [← ht] at hst
    have hE : (∑ r, P.law z hist r * (count r.2.1 : ℝ)) / b ≤
        s t * ((count (now z hist).1 : ℝ) / b) + c t / b := by
      have := div_le_div_of_nonneg_right hst hb.le
      calc _ ≤ _ := this
        _ = _ := by ring
    have hy0 : 0 ≤ 1 - s t - c t / b := by
      have := hfix t h1 h2
      have : c t / b ≤ 1 - s t := by rw [div_le_iff₀ hb]; nlinarith
      linarith
    have hx : 0 ≤ (count (now z hist).1 : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
    have hk := any_key p (c t / b) (s t) _ _ hp0 hx hy0 hE
    have hpsi : psi b t₀ G c T z hist = 1 - (1 - c t / b) * p * (1 - (count (now z hist).1 : ℝ) / b) := by
      simp only [psi, if_neg hH, if_pos hG, ← ht, any_pi_succ c b T t h2, ← hpdef]
    rw [hpsi]; linarith
  · have : ∀ r, psi b t₀ G c T z (r :: hist) = 0 := fun r => by
      have hG' : ¬ G z (r :: hist) := fun h => hG (nested z r hist h)
      simp [psi, hitOn, hH, hG']
    have h0 : psi b t₀ G c T z hist = 0 := by simp [psi, hH, hG]
    simp [this, h0]

/-- (helper) m_t ≥ 0 when b₀, s and c are. -/
theorem any_m_nonneg (T : ℕ) (s c : ℕ → ℝ) (b₀ : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t) :
    ∀ t, t ≤ T → 0 ≤ affineBound s c b₀ t := by
  intro t
  induction t with
  | zero => intro _; exact hb₀
  | succ t ih =>
    intro ht
    show 0 ≤ s t * affineBound s c b₀ t + c t
    have := ih (by omega); have := hs t (by omega); have := hc t (by omega); positivity

/-- (helper) 1 − Σ y ≤ ∏ (1 − y) for y in [0, 1]. -/
theorem any_prod_ge (S : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ u ∈ S, 0 ≤ y u ∧ y u ≤ 1) :
    1 - ∑ u ∈ S, y u ≤ ∏ u ∈ S, (1 - y u) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih fun u hu => hy u (Finset.mem_insert_of_mem hu)
    have hya := hy a (Finset.mem_insert_self a S)
    have hS : 0 ≤ ∑ u ∈ S, y u := Finset.sum_nonneg fun u hu => (hy u (Finset.mem_insert_of_mem hu)).1
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - y a), mul_nonneg hya.1 hS]

/-! ### Attainment -/

/-- (helper) The first b roles bad, the rest good. -/
def topB (N b : ℕ) : Roles N := fun i => decide ((i : ℕ) < b)

/-- (helper) Every role good. -/
def noneB (N : ℕ) : Roles N := fun _ => false

theorem any_count_topB (N b : ℕ) (hbN : b ≤ N) : count (topB N b) = b := by
  unfold count topB
  simp only [decide_eq_true_eq]
  rw [Fin.card_filter_val_lt, min_eq_right hbN]

theorem any_count_noneB (N : ℕ) : count (noneB N) = 0 := by
  simp [count, noneB]

/-- (helper) The process: b bad roles with chance q in each round, none otherwise; the same at the start with p₀. -/
def jumpProc (N b : ℕ) (p₀ q : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    Process N Unit where
  init z := (if z = (topB N b, ()) then p₀ else 0) + (if z = (noneB N, ()) then 1 - p₀ else 0)
  init_nonneg z := by
    have : 0 ≤ 1 - p₀ := by linarith
    split_ifs <;> linarith
  init_total := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  law _ _ r := (if r = (false, (topB N b, ())) then q else 0) + (if r = (false, (noneB N, ())) then 1 - q else 0)
  nonneg _ _ r := by
    have : 0 ≤ 1 - q := by linarith
    split_ifs <;> linarith
  total _ _ := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp


/-! ### The statements, proved -/

/-- **The event is §6's outbreak.** With the window from round 1, the anytime event is M1's `crossing`, for every
h and T. -/
theorem anytime_crossing (P : Process N Ω) (h T : ℕ) :
    P.mean (everInd (h : ℝ) 1) T = P.crossing h T := by
  classical
  have key : ∀ (z : State N Ω) n hist, P.meanFrom (everInd (h : ℝ) 1) z n hist =
      if reachedSince (h : ℝ) 1 z hist then 1 else 1 - P.never h z n hist := by
    intro z n
    induction n with
    | zero => intro hist; simp only [Process.meanFrom, everInd, Process.never]; split_ifs <;> norm_num
    | succ n ih =>
      intro hist
      show ∑ r, P.law z hist r * P.meanFrom (everInd (h : ℝ) 1) z n (r :: hist) = _
      simp only [ih]
      split_ifs with hr
      · simp only [any_reached_cons _ _ z _ hist hr, if_true, mul_one, P.total]
      · have e : ∀ r : Round N Ω, P.law z hist r * (if reachedSince (h : ℝ) 1 z (r :: hist) then 1
            else 1 - P.never h z n (r :: hist)) = P.law z hist r -
            P.law z hist r * (if h ≤ count r.2.1 then 0 else P.never h z n (r :: hist)) := by
          intro r
          have hiff : reachedSince (h : ℝ) 1 z (r :: hist) ↔ h ≤ count r.2.1 := by
            constructor
            · rintro (h' | ⟨_, h'⟩)
              · exact absurd h' hr
              · exact_mod_cast h'
            · intro h'; exact Or.inr ⟨by omega, by exact_mod_cast h'⟩
          by_cases hc : h ≤ count r.2.1
          · rw [if_pos (hiff.2 hc), if_pos hc]; ring
          · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]; ring
        rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, P.total]
        rfl
  unfold Process.crossing Process.mean
  have e : ∀ z, P.init z * P.meanFrom (everInd (h : ℝ) 1) z T [] = P.init z - P.init z * P.never h z T [] := by
    intro z
    rw [key, if_neg (by simp [reachedSince])]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, P.init_total]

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
  obtain ⟨hM, -, -, -, -, -⟩ := affine_delta P T s c b₀ δ G nested hs hc start step coverage
  have hev : P.mean (everInd b t₀) T ≤ P.mean (hitCnt b t₀ G) T + P.mean (outside G) T := by
    have h := n4_mean_mono P (everInd b t₀) (fun z h => 1 * hitCnt b t₀ G z h + 1 * outside G z h + 0) T
      (fun z h _ _ => by have := (any_everInd_le b t₀ G nested z h).2; linarith)
    rw [n4_mean_lin] at h
    linarith
  have hcnt := any_hitCnt_mean P b t₀ G T
  have hsum : ∑ u ∈ Finset.range (T + 1), P.mean (atOn b t₀ G) u ≤
      ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b := by
    calc _ ≤ ∑ u ∈ Finset.range (T + 1), (if t₀ ≤ u then affineBound s c b₀ u / b else 0) :=
          Finset.sum_le_sum fun u hu => by
            have h1 := any_atOn_le P b hb t₀ G u
            split_ifs at h1 ⊢ with h2
            · have := hM u (by have := Finset.mem_range.1 hu; omega)
              exact h1.trans (div_le_div_of_nonneg_right this hb.le)
            · exact h1
      _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega
  have h1 := any_mean_le_one P b t₀ T
  exact ⟨le_min h1 (by linarith), le_min h1 (by linarith)⟩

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
  classical
  obtain ⟨hM, -, -, -, -, -⟩ := affine_delta P T s c b₀ δ G nested hs hc start step coverage
  have hy : ∀ u, t₀ ≤ u → u < T → 0 ≤ c u / b ∧ c u / b ≤ 1 := fun u h1 h2 => by
    have := hfix u h1 h2; have := hs u h2; have := hc u h2
    exact ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by nlinarith)⟩
  have hdec : ∀ k, t₀ + k ≤ T → P.mean (psi b t₀ G c T) (t₀ + k) ≤ P.mean (psi b t₀ G c T) t₀ := by
    intro k
    induction k with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      have h1 : P.mean (psi b t₀ G c T) (t₀ + k + 1) ≤ P.mean (psi b t₀ G c T) (t₀ + k) := by
        rw [n4_mean_succ]
        exact n4_mean_mono P _ _ _ fun z h hr hl =>
          any_psi_step P T s c G nested hs hc step t₀ b hb hfix z h hr (by omega) (by omega)
      exact h1.trans (ih (by omega))
  have hend : P.mean (hitInd b t₀ G) T ≤ P.mean (psi b t₀ G c T) T :=
    n4_mean_mono P _ _ T fun z h _ hl => by
      have hx : (0 : ℝ) ≤ (count (now z h).1 : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hb.le
      unfold hitInd psi
      rw [hl, any_pi_T]
      split_ifs <;> linarith
  obtain ⟨hp0, hp1⟩ := any_pi_bounds c b T t₀ hy
  have hstart : P.mean (psi b t₀ G c T) t₀ ≤
      (piFrom c b T t₀ / b) * P.mean (countOn G) t₀ + 0 * P.mean (countOn G) t₀ + (1 - piFrom c b T t₀) := by
    rw [← n4_mean_lin]
    exact n4_mean_mono P _ _ t₀ fun z h _ hl => by
      have e : piFrom c b T t₀ / b * (count (now z h).1 : ℝ) =
          piFrom c b T t₀ * ((count (now z h).1 : ℝ) / b) := by ring
      unfold psi countOn
      rw [hl]
      by_cases hH : hitOn b t₀ G z h
      · obtain ⟨hG, hcount⟩ := any_hitOn_at_start b t₀ G z h hl hH
        rw [if_pos hH, if_pos hG]
        have h1 : 1 ≤ (count (now z h).1 : ℝ) / b := (le_div_iff₀ hb).2 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0]
      · rw [if_neg hH]
        split_ifs
        · exact le_of_eq (by ring)
        · linarith
  have hT := hdec (T - t₀) (by omega)
  rw [show t₀ + (T - t₀) = T by omega] at hT
  have hMt := hM t₀ ht₀
  have hfin : P.mean (hitInd b t₀ G) T ≤ holdBound s c b₀ b t₀ T := by
    have h1 : piFrom c b T t₀ / b * P.mean (countOn G) t₀ ≤ piFrom c b T t₀ / b * affineBound s c b₀ t₀ :=
      mul_le_mul_of_nonneg_left hMt (div_nonneg hp0 hb.le)
    have e : holdBound s c b₀ b t₀ T =
        piFrom c b T t₀ / b * affineBound s c b₀ t₀ + (1 - piFrom c b T t₀) := by
      unfold holdBound piFrom; ring
    linarith
  have hev : P.mean (everInd b t₀) T ≤ P.mean (hitInd b t₀ G) T + P.mean (outside G) T := by
    have h := n4_mean_mono P (everInd b t₀) (fun z h => 1 * hitInd b t₀ G z h + 1 * outside G z h + 0) T
      (fun z h _ _ => by have := (any_everInd_le b t₀ G nested z h).1; linarith)
    rw [n4_mean_lin] at h
    linarith
  have h1 := any_mean_le_one P b t₀ T
  exact ⟨le_min h1 (by linarith), le_min h1 (by linarith)⟩

/-- **The maximal bound is never above the union bound.** With b₀ ≥ 0 and the hypotheses on s, c and b of
`anytime_maximal`: 1 − (1 − m_{t₀}/b)·∏(1 − c_u/b) ≤ m_{t₀}/b + Σ_{u=t₀}^{T−1} c_u/b ≤ Σ_{t=t₀}^{T} m_t/b. -/
theorem holdBound_le_union (T : ℕ) (s c : ℕ → ℝ) (b₀ : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ t, t < T → 0 ≤ s t) (hc : ∀ t, t < T → 0 ≤ c t) (t₀ : ℕ) (ht₀ : t₀ ≤ T) (b : ℝ) (hb : 0 < b)
    (hfix : ∀ u, t₀ ≤ u → u < T → s u * b + c u ≤ b) :
    holdBound s c b₀ b t₀ T ≤ affineBound s c b₀ t₀ / b + ∑ u ∈ Finset.Ico t₀ T, c u / b ∧
    affineBound s c b₀ t₀ / b + ∑ u ∈ Finset.Ico t₀ T, c u / b ≤
      ∑ t ∈ Finset.Icc t₀ T, affineBound s c b₀ t / b := by
  have hm := any_m_nonneg T s c b₀ hb₀ hs hc
  have hy : ∀ u ∈ Finset.Ico t₀ T, 0 ≤ c u / b ∧ c u / b ≤ 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hu
    have := hfix u h1 h2; have := hs u h2; have := hc u h2
    exact ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by nlinarith)⟩
  have hpr := any_prod_ge (Finset.Ico t₀ T) (fun u => c u / b) hy
  have hp1 : ∏ u ∈ Finset.Ico t₀ T, (1 - c u / b) ≤ 1 :=
    Finset.prod_le_one₀ (fun u hu => by linarith [(hy u hu).2]) (fun u hu => by linarith [(hy u hu).1])
  have hS : 0 ≤ ∑ u ∈ Finset.Ico t₀ T, c u / b := Finset.sum_nonneg fun u hu => (hy u hu).1
  have hx : 0 ≤ affineBound s c b₀ t₀ / b := div_nonneg (hm t₀ ht₀) hb.le
  constructor
  · unfold holdBound
    by_cases hx1 : affineBound s c b₀ t₀ / b ≤ 1
    · nlinarith [mul_le_mul_of_nonneg_left hpr (by linarith : (0 : ℝ) ≤ 1 - affineBound s c b₀ t₀ / b),
        mul_nonneg hx hS]
    · nlinarith [mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ affineBound s c b₀ t₀ / b - 1)]
  · have aux : ∀ k, t₀ + k ≤ T → affineBound s c b₀ t₀ / b + ∑ u ∈ Finset.Ico t₀ (t₀ + k), c u / b ≤
        ∑ t ∈ Finset.Icc t₀ (t₀ + k), affineBound s c b₀ t / b := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        have h1 := ih (by omega)
        have h2 : c (t₀ + k) / b ≤ affineBound s c b₀ (t₀ + k + 1) / b := by
          apply div_le_div_of_nonneg_right _ hb.le
          show c (t₀ + k) ≤ s (t₀ + k) * affineBound s c b₀ (t₀ + k) + c (t₀ + k)
          have := hs (t₀ + k) (by omega); have := hm (t₀ + k) (by omega); nlinarith
        linarith
    have := aux (T - t₀) (by omega)
    rwa [show t₀ + (T - t₀) = T by omega] at this

/-- **At t₀ = T it is Corollary 4.2's bound.** The window of one time gives m_T/b. -/
theorem holdBound_at_T (s c : ℕ → ℝ) (b₀ b : ℝ) (hb : 0 < b) (T : ℕ) :
    holdBound s c b₀ b T T = affineBound s c b₀ T / b := by
  unfold holdBound
  simp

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
  exact (anytime_maximal P T (fun t => max 0 (1 - a t - r t)) (fun t => (N : ℝ) * a t) b₀ δ G nested
    (fun t _ => le_max_left _ _) (fun t ht => mul_nonneg (Nat.cast_nonneg N) (ha t ht)) start
    (fun z hist hl hr hG => (step z hist hl hr hG).trans (le_of_eq (by ring))) coverage t₀ ht₀ b hb hfix).2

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
  rw [← anytime_crossing]
  have hb : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  exact (anytime_maximal P T s c b₀ δ G nested hs hc start step coverage 1 hT (h : ℝ) hb hfix).2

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
  classical
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
  have hb0 : (b : ℝ) ≠ 0 := hbR.ne'
  have cA := any_count_topB N b hbN
  have cB := any_count_noneB N
  set P := jumpProc N b p₀ q hp₀ hp₁ hq₀ hq₁ with hP
  have hlaw : ∀ z hist r, P.law z hist r = (if r = (false, (topB N b, ())) then q else 0) +
      (if r = (false, (noneB N, ())) then 1 - q else 0) := fun _ _ _ => rfl
  have hinit : ∀ z, P.init z = (if z = (topB N b, ()) then p₀ else 0) +
      (if z = (noneB N, ()) then 1 - p₀ else 0) := fun _ => rfl
  have key : ∀ (z : State N Unit) n hist, P.meanFrom (everInd (b : ℝ) 0) z n hist =
      if reachedSince (b : ℝ) 0 z hist then 1 else 1 - (1 - q) ^ n := by
    intro z n
    induction n with
    | zero => intro hist; simp only [Process.meanFrom, everInd, pow_zero, sub_self]
    | succ n ih =>
      intro hist
      show ∑ r, P.law z hist r * P.meanFrom (everInd (b : ℝ) 0) z n (r :: hist) = _
      simp only [hlaw, ih, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have hA : reachedSince (b : ℝ) 0 z ((false, (topB N b, ())) :: hist) :=
        Or.inr ⟨Nat.zero_le _, by show (b : ℝ) ≤ (count (topB N b) : ℝ); rw [cA]⟩
      have hB : reachedSince (b : ℝ) 0 z ((false, (noneB N, ())) :: hist) ↔ reachedSince (b : ℝ) 0 z hist := by
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact h
          · exfalso
            have h' : (b : ℝ) ≤ (count (noneB N) : ℝ) := h
            rw [cB] at h'; push_cast at h'; linarith
        · exact Or.inl
      rw [if_pos hA]
      by_cases hr : reachedSince (b : ℝ) 0 z hist
      · rw [if_pos (hB.2 hr), if_pos hr]; ring
      · rw [if_neg (fun h => hr (hB.1 h)), if_neg hr]; ring
  have hval : P.mean (everInd (b : ℝ) 0) T = 1 - (1 - p₀) * (1 - q) ^ T := by
    unfold Process.mean
    simp only [key, hinit, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have hA0 : reachedSince (b : ℝ) 0 (topB N b, ()) [] :=
      ⟨rfl, by show (b : ℝ) ≤ (count (topB N b) : ℝ); rw [cA]⟩
    have hB0 : ¬ reachedSince (b : ℝ) 0 (noneB N, ()) [] := fun h => by
      have h' : (b : ℝ) ≤ (count (noneB N) : ℝ) := h.2
      rw [cB] at h'; push_cast at h'; linarith
    rw [if_pos hA0, if_neg hB0]; ring
  have hhold : holdBound (fun _ => s) (fun _ => b * q) (b * p₀) b 0 T = 1 - (1 - p₀) * (1 - q) ^ T := by
    unfold holdBound
    simp only [affineBound, Finset.prod_const, Nat.card_Ico, Nat.sub_zero]
    rw [show (b : ℝ) * q / b = q by field_simp, show (b : ℝ) * p₀ / b = p₀ by field_simp]
  refine ⟨P, ?_, ?_, ?_, ?_, hhold⟩
  · simp only [Process.mean, Process.meanFrom, countOn, if_true, now, hinit, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    rw [cA, cB]; push_cast
    exact le_of_eq (by ring)
  · intro z hist _ _
    simp only [hlaw, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have e1 : (count (topB N b) : ℝ) = b := by rw [cA]
    have e2 : (count (noneB N) : ℝ) = 0 := by rw [cB]; simp
    have : 0 ≤ s * (count (now z hist).1 : ℝ) := mul_nonneg hs (Nat.cast_nonneg _)
    show q * (count (topB N b) : ℝ) + (1 - q) * (count (noneB N) : ℝ) ≤ _
    rw [e1, e2]
    nlinarith
  · have : (outside (fun _ _ => True) : State N Unit → Rounds N Unit → ℝ) = fun _ _ => 0 := by
      funext z h; simp [outside]
    rw [this, n5_mean_const]
  · rw [hval, hhold]; ring

end

end AfS
