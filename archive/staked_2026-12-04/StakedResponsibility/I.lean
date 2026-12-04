/-
Upside study, round 5 (I), with proofs. The statements are verbatim from I_Statements.lean (written first, then
reread against the claims of I_ROUND5.md as a separate recorded step, out/I_REREAD.txt, before any proof);
code/I_check_statements.py compares them. Built by code/I_build_proofs.py. Allowed axioms: propext,
Classical.choice, Quot.sound. No sorry, no native_decide.
-/
import Mathlib

namespace I5

open Finset

/-! ## T1. When a gamble beats honest failure -/

-- (1) The exact condition, with limited liability: a caught parent loses min P W, never more than W.
theorem gamble_beats_iff (pw pc G F A W P : ℝ) :
    A + W < pw * (G + W) + (1 - pw - pc) * (F + W) + pc * (W - min P W) ↔
      pc * min P W < pw * G + (1 - pw - pc) * F - A := by
  have e : pw * (G + W) + (1 - pw - pc) * (F + W) + pc * (W - min P W) - (A + W)
      = (pw * G + (1 - pw - pc) * F - A) - pc * min P W := by ring
  constructor <;> intro h <;> linarith

-- (2) The nothing-to-lose region: with nothing left to lose (W = 0), every route with pw * G > A wins,
--     whatever the penalty it deserves, when F ≥ 0.
theorem nothing_to_lose (pw pc G F A P : ℝ) (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hF : 0 ≤ F) (hP : 0 ≤ P) (hA : A < pw * G) :
    A + 0 < pw * (G + 0) + (1 - pw - pc) * (F + 0) + pc * (0 - min P 0) := by
  have _unused1 := hpw  -- not needed: hs gives 1 - pw - pc ≥ 0; kept as stated
  have _unused2 := hpc
  have hm : min P 0 = 0 := min_eq_right hP
  rw [hm]
  have h1 : 0 ≤ (1 - pw - pc) * F := mul_nonneg (by linarith) hF
  simp only [add_zero, sub_self, mul_zero]
  linarith

-- (3) The region is W below a threshold: for pc > 0 and W ≤ P, the gamble wins exactly when
--     W < (pw*G + (1 - pw - pc)*F - A) / pc.
theorem region_threshold (pw pc G F A W : ℝ) (hpc : 0 < pc) :
    pc * W < pw * G + (1 - pw - pc) * F - A ↔ W < (pw * G + (1 - pw - pc) * F - A) / pc := by
  rw [lt_div_iff₀ hpc]
  constructor <;> intro h <;> linarith

-- (4) The region is entered as W falls: a gamble that wins at W wins at every smaller W'.
theorem region_monotone (pc Ψ W W' : ℝ) (hpc : 0 ≤ pc) (hW : W' ≤ W) (hwin : pc * W < Ψ) :
    pc * W' < Ψ := by
  have h1 : pc * W' ≤ pc * W := mul_le_mul_of_nonneg_left hW hpc
  linarith

-- (5) Limited liability as convexity, for any finite gamble: a parent that can lose at most W values outcome x
--     at max x (-W). Its value is at least the plain expectation ...
theorem ll_ge_mean {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (W : ℝ) :
    ∑ i ∈ s, p i * x i ≤ ∑ i ∈ s, p i * max (x i) (-W) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i hi)

-- (6) ... does not rise as W rises ...
theorem ll_antitone {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (W W' : ℝ)
    (hW : W ≤ W') :
    ∑ i ∈ s, p i * max (x i) (-W') ≤ ∑ i ∈ s, p i * max (x i) (-W) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (max_le_max (le_refl _) (neg_le_neg hW)) (hp i hi)

-- (7) ... equals the plain expectation once W covers every loss ...
theorem ll_exact {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (W : ℝ) (hcover : ∀ i ∈ s, -W ≤ x i) :
    ∑ i ∈ s, p i * max (x i) (-W) = ∑ i ∈ s, p i * x i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [max_eq_left (hcover i hi)]

-- (8) ... and at W = 0 is positive as soon as some outcome with positive chance is a gain, however bad the rest.
theorem ll_zero_pos {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hgain : ∃ i ∈ s, 0 < p i ∧ 0 < x i) :
    0 < ∑ i ∈ s, p i * max (x i) (-0) := by
  obtain ⟨j, hj, hpj, hxj⟩ := hgain
  apply Finset.sum_pos'
  · intro i hi
    have h0 : (0 : ℝ) ≤ max (x i) (-0) := by
      rw [neg_zero]
      exact le_max_right _ _
    exact mul_nonneg (hp i hi) h0
  · refine ⟨j, hj, ?_⟩
    exact mul_pos hpj (lt_max_of_lt_left hxj)

-- (9) An example of risk shifting: a gain of 1 with chance 1/10 and a loss of 100 with chance 9/10 has mean
--     -89.9, yet a parent with nothing to lose values it at 0.1 > 0, and one that can lose 1 still at -0.8.
theorem risk_shift_example :
    (1 / 10 : ℝ) * 1 + (9 / 10) * (-100) = -899 / 10 ∧
    (1 / 10 : ℝ) * max 1 (-0) + (9 / 10) * max (-100) (-0) = 1 / 10 ∧
    (1 / 10 : ℝ) * max 1 (-1) + (9 / 10) * max (-100) (-1) = -8 / 10 := by
  have a1 : max (1 : ℝ) (-0) = 1 := by
    rw [neg_zero]
    exact max_eq_left zero_le_one
  have a2 : max (-100 : ℝ) (-0) = 0 := by
    rw [neg_zero]
    exact max_eq_right (by norm_num)
  have a3 : max (1 : ℝ) (-1) = 1 := max_eq_left (by norm_num)
  have a4 : max (-100 : ℝ) (-1) = -1 := max_eq_right (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [a1, a2]
    norm_num
  · rw [a3, a4]
    norm_num

-- (10) The horizon: with a deposit D kept and n later slots of value v left, the gamble wins exactly when
--      n < (Ψ/pc - D)/v, so it wins in the last rounds of a parent's work.
theorem horizon_rounds (pc v D Ψ : ℝ) (n : ℕ) (hpc : 0 < pc) (hv : 0 < v) :
    pc * (D + v * n) < Ψ ↔ (n : ℝ) < (Ψ / pc - D) / v := by
  rw [lt_div_iff₀ hv]
  constructor
  · intro h
    have h2 : D + v * n < Ψ / pc := by
      rw [lt_div_iff₀ hpc]
      linarith
    linarith
  · intro h
    have h2 : D + v * n < Ψ / pc := by linarith
    rw [lt_div_iff₀ hpc] at h2
    linarith

-- (11) The lock keeps the catch chance at the end of the horizon: an act at time t ≤ exit x, found at once with
--      chance pc0 or later in use at rate lam, is found while the deposit is locked (to x + H) with chance
--      pc0 + (1 - pc0)(1 - (1 - lam)^(x + H - t)), which is at least its value at k = H.
theorem lock_keeps_catch (pc0 lam : ℝ) (H k : ℕ) (h0 : 0 ≤ pc0) (h1 : pc0 ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hk : H ≤ k) :
    pc0 + (1 - pc0) * (1 - (1 - lam) ^ H) ≤ pc0 + (1 - pc0) * (1 - (1 - lam) ^ k) := by
  have _unused := h0  -- not needed; kept as stated
  have h : (1 - lam) ^ k ≤ (1 - lam) ^ H := pow_le_pow_of_le_one (by linarith) (by linarith) hk
  have h2 : (1 - pc0) * (1 - (1 - lam) ^ H) ≤ (1 - pc0) * (1 - (1 - lam) ^ k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ## T2. The rules that remove the region -/

-- (12) No gamble wins. Premises: the route's chances are pw, pc with pw + pc ≤ 1; pw ≤ pwbar, G ≤ Gbar,
--      pcbar ≤ pc; it keeps Gc ≤ Gcbar when caught; after failing uncaught the parent gets F ≤ Aab (the abort is
--      still reachable, or worse); a confirmed finding takes L ≥ Dmin (the floor); and the rule
--      pwbar*Gbar + Gcbar ≤ pcbar*(Dmin + Aab). Then the gamble's value is at most the abort's.
theorem no_gamble_wins (pw pc G Gc F L Aab Dmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hGb : 0 ≤ Gbar) (hpcb : pcbar ≤ pc)
    (hGc0 : 0 ≤ Gc) (hGc : Gc ≤ Gcbar) (hF : F ≤ Aab) (hL : Dmin ≤ L)
    (hD : 0 ≤ Dmin) (hAab : 0 ≤ Aab)
    (hrule : pwbar * Gbar + Gcbar ≤ pcbar * (Dmin + Aab)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ Aab := by
  have h1 : (1 - pw - pc) * F ≤ (1 - pw - pc) * Aab := mul_le_mul_of_nonneg_left hF (by linarith)
  have h2 : pw * G ≤ pw * Gbar := mul_le_mul_of_nonneg_left hG hpw
  have h3 : pw * Gbar ≤ pwbar * Gbar := mul_le_mul_of_nonneg_right hpwb hGb
  have h4 : pc * Gc ≤ 1 * Gc := mul_le_mul_of_nonneg_right (by linarith) hGc0
  have h5 : pc * Dmin ≤ pc * L := mul_le_mul_of_nonneg_left hL hpc
  have h6 : pcbar * (Dmin + Aab) ≤ pc * (Dmin + Aab) := mul_le_mul_of_nonneg_right hpcb (by linarith)
  have h7 : 0 ≤ pw * Aab := mul_nonneg hpw hAab
  nlinarith [h1, h2, h3, h4, h5, h6, h7, hrule]

-- (13) For one route, with the abort still reachable after a failure (F = Aab), nothing kept when caught and W
--      taken: the gamble does no better than the abort exactly when pw*(G - Aab) ≤ pc*(W + Aab).
theorem one_route_exact (pw pc G Aab W : ℝ) :
    pw * G + (1 - pw - pc) * Aab - pc * W ≤ Aab ↔ pw * (G - Aab) ≤ pc * (W + Aab) := by
  constructor <;> intro h <;> linarith

-- (14) The least floor: for pcbar > 0 the rule holds exactly when Dmin ≥ (pwbar*Gbar + Gcbar)/pcbar - Aab.
theorem least_floor (pwbar Gbar Gcbar pcbar Dmin Aab : ℝ) (hpc : 0 < pcbar) :
    pwbar * Gbar + Gcbar ≤ pcbar * (Dmin + Aab) ↔ (pwbar * Gbar + Gcbar) / pcbar - Aab ≤ Dmin := by
  rw [sub_le_iff_le_add, div_le_iff₀ hpc]
  constructor <;> intro h <;> linarith

-- (15) What the abort may pay: on a task that honest work completes with chance ps > 0, at cost c, paying Y, and
--      that the parent may still abort after an honest failure, honest work is at least as good as aborting at
--      once exactly when Aab ≤ Y - c/ps.
theorem abort_cap (ps Y c Aab : ℝ) (hps : 0 < ps) :
    Aab ≤ ps * Y + (1 - ps) * Aab - c ↔ Aab ≤ Y - c / ps := by
  have key : Y - c / ps = (ps * Y - c) / ps := by
    field_simp
  rw [key, le_div_iff₀ hps]
  constructor <;> intro h <;> linarith

-- (16) Budget slack. The broker admits a request of cost c only if what has been spent plus c stays within
--      the budget less a reserve (cap = B - reserve). Whatever is requested, in whatever order, spending stays
--      within the cap, so the reserve, and with it the abort, is always left.
def admitSpend (cap : ℕ) : List ℕ → ℕ → ℕ
  | [], s => s
  | c :: cs, s => if s + c ≤ cap then admitSpend cap cs (s + c) else admitSpend cap cs s

theorem reserve_kept (cap : ℕ) (l : List ℕ) (s : ℕ) (hs : s ≤ cap) :
    admitSpend cap l s ≤ cap := by
  induction l generalizing s with
  | nil => simpa [admitSpend] using hs
  | cons c cs ih =>
    simp only [admitSpend]
    split_ifs with h
    · exact ih (s + c) h
    · exact ih s hs

theorem abort_reachable (B reserve costAbort : ℕ) (l : List ℕ) (hr : reserve ≤ B)
    (hab : costAbort ≤ reserve) :
    admitSpend (B - reserve) l 0 + costAbort ≤ B := by
  have h := reserve_kept (B - reserve) l 0 (Nat.zero_le _)
  omega

-- (17) The report rule. After an earlier violation that will be found with chance pp, a parent that conceals
--      keeps W with chance 1 - pp; one that reports keeps W - lr. Reporting is at least as good exactly when
--      lr ≤ pp*W, and then the reporter still has at least (1 - pp)*W to lose in any further gamble.
theorem report_keeps_stake (W pp lr : ℝ) :
    ((1 - pp) * W ≤ W - lr ↔ lr ≤ pp * W) := by
  constructor <;> intro h <;> linarith

/-! ## T3. What the incentive layer cannot remove -/

-- (18) A route the enforcement layer never sees (pc = 0): with the abort reachable after a failure, the gamble
--      beats the abort exactly when pw*(G - Aab) > 0, whatever W and whatever floor.
theorem invisible_route (pw G Aab W : ℝ) :
    Aab < pw * G + (1 - pw - 0) * Aab - 0 * W ↔ 0 < pw * (G - Aab) := by
  constructor <;> intro h <;> linarith

-- (19) The broker binds actions, whatever the motive: for every list of requests, from any policy, rational or
--      not, every action executed is permitted and the executed actions cost at most the budget.
def run {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) : List α → ℕ → List α
  | [], _ => []
  | a :: as, s =>
      if perm a = true ∧ s + cost a ≤ B then a :: run perm cost B as (s + cost a)
      else run perm cost B as s

theorem run_permitted {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) (l : List α) (s : ℕ) :
    ∀ a ∈ run perm cost B l s, perm a = true := by
  induction l generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    intro a ha
    simp only [run] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact h.1
      · exact ih (s + cost x) a ha'
    · exact ih s a ha

theorem run_budget {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) (l : List α) (s : ℕ)
    (hs : s ≤ B) :
    s + ((run perm cost B l s).map cost).sum ≤ B := by
  induction l generalizing s with
  | nil => simpa [run] using hs
  | cons x xs ih =>
    simp only [run]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons]
      have h2 := ih (s + cost x) h.2
      omega
    · exact ih s hs

/-! ## 3. Scaling with capability -/

-- (20) The stake that Proposition 9 needs against one shortcut, Δ/TV, exceeds any bound M exactly when
--      TV < Δ/M, so it grows without bound as TV falls to 0 ...
theorem stake_exceeds_iff (Δ M tv : ℝ) (hΔ : 0 < Δ) (hM : 0 < M) (htv : 0 < tv) :
    M < Δ / tv ↔ tv < Δ / M := by
  have _unused := hΔ  -- not needed; kept as stated
  rw [lt_div_iff₀ htv, lt_div_iff₀ hM]
  constructor <;> intro h <;> linarith

theorem stake_unbounded (Δ : ℝ) (hΔ : 0 < Δ) : ∀ M : ℝ, ∃ tv : ℝ, 0 < tv ∧ tv ≤ 1 ∧ M < Δ / tv := by
  intro M
  have hpos : 0 < |M| + 1 := by positivity
  have ht : 0 < min 1 (Δ / (|M| + 1)) := lt_min one_pos (div_pos hΔ hpos)
  refine ⟨_, ht, min_le_left _ _, (lt_div_iff₀ ht).2 ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (Δ / (|M| + 1))) (abs_nonneg M)
  have h2 : |M| * (Δ / (|M| + 1)) < Δ := by rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith [abs_nonneg M]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) ht.le]

-- (21) ... and stays bounded when the assessment keeps pace: if TV ≥ TVmin > 0 and 0 ≤ Δ ≤ Δmax at every level
--      of capability, the stake needed is at most Δmax/TVmin.
theorem keeps_pace {C : Type*} (Δ tv : C → ℝ) (Δmax tvmin : ℝ) (htm : 0 < tvmin)
    (hΔ0 : ∀ c, 0 ≤ Δ c) (hΔ : ∀ c, Δ c ≤ Δmax) (htv : ∀ c, tvmin ≤ tv c) :
    ∀ c, Δ c / tv c ≤ Δmax / tvmin := by
  intro c
  have hpos : 0 < tv c := lt_of_lt_of_le htm (htv c)
  rw [div_le_div_iff₀ hpos htm]
  have h1 : Δ c * tvmin ≤ Δmax * tvmin := mul_le_mul_of_nonneg_right (hΔ c) htm.le
  have h2 : Δmax * tvmin ≤ Δmax * tv c := mul_le_mul_of_nonneg_left (htv c) (le_trans (hΔ0 c) (hΔ c))
  linarith

-- (22) On a pass-or-fail record, total variation is the difference in the chance of failing ...
theorem tv_binary (a b : ℝ) : (|a - b| + |(1 - a) - (1 - b)|) / 2 = |a - b| := by
  have e : (1 - a) - (1 - b) = -(a - b) := by ring
  rw [e, abs_neg]
  ring

-- (23) ... and with detection d, false alarms e0 and a share rho of the assessment recognized as a test (and so
--      passed), the difference is (mu_a - mu_g)(d(1 - rho) - e0).
theorem tv_recognition (mua mug d rho e0 : ℝ) :
    (mua * (d * (1 - rho)) + (1 - mua) * e0) - (mug * (d * (1 - rho)) + (1 - mug) * e0)
      = (mua - mug) * (d * (1 - rho) - e0) := by
  ring

-- (24) Assessors from the level below, (7a): to bring the miss chance to m > c_e takes
--      k ≥ ln((1 - c_e)/(m - c_e)) / (-ln(1 - d_e)) of them, and no number brings it below c_e.
theorem assessors_needed (ce de m : ℝ) (k : ℕ) (hde0 : 0 < de) (hde1 : de < 1) (hce0 : 0 ≤ ce)
    (hcem : ce < m) (hce1 : ce < 1) :
    ce + (1 - ce) * (1 - de) ^ k ≤ m ↔ Real.log ((1 - ce) / (m - ce)) / (-Real.log (1 - de)) ≤ k := by
  have _unused := hce0  -- not needed; kept as stated
  have hb : 0 < 1 - de := by linarith
  have hlog : Real.log (1 - de) < 0 := Real.log_neg hb (by linarith)
  have hpos : 0 < -Real.log (1 - de) := by linarith
  have h1ce : 0 < 1 - ce := by linarith
  have hmce : 0 < m - ce := by linarith
  have step1 : ce + (1 - ce) * (1 - de) ^ k ≤ m ↔ (1 - de) ^ k ≤ (m - ce) / (1 - ce) := by
    rw [le_div_iff₀ h1ce]
    constructor <;> intro h <;> linarith
  have e1 : Real.log ((1 - ce) / (m - ce)) = Real.log (1 - ce) - Real.log (m - ce) :=
    Real.log_div h1ce.ne' hmce.ne'
  have e2 : Real.log ((m - ce) / (1 - ce)) = Real.log (m - ce) - Real.log (1 - ce) :=
    Real.log_div hmce.ne' h1ce.ne'
  rw [step1, div_le_iff₀ hpos, ← Real.log_le_log_iff (pow_pos hb k) (div_pos hmce h1ce), Real.log_pow, e1,
    e2]
  constructor <;> intro h <;> linarith

theorem assessors_floor (ce de : ℝ) (k : ℕ) (hce1 : ce ≤ 1) (hde0 : 0 ≤ de) (hde1 : de ≤ 1) :
    ce ≤ ce + (1 - ce) * (1 - de) ^ k := by
  have _unused := hde0  -- not needed; kept as stated
  have h : 0 ≤ (1 - ce) * (1 - de) ^ k := mul_nonneg (by linarith) (pow_nonneg (by linarith) k)
  linarith

-- (25) The required number grows without bound as the lower level's detection d_e falls to 0: for every K
--      there is d_e in (0, 1) at which more than K assessors are needed.
theorem assessors_unbounded (ce m : ℝ) (hce0 : 0 ≤ ce) (hcem : ce < m) (hm1 : m < 1) :
    ∀ K : ℕ, ∃ de : ℝ, 0 < de ∧ de < 1 ∧ m < ce + (1 - ce) * (1 - de) ^ K := by
  intro K
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hm0 : 0 < m := lt_of_le_of_lt hce0 hcem
  set de : ℝ := (1 - m) / (2 * ((K : ℝ) + 1)) with hde
  have hde0 : 0 < de := div_pos (by linarith) (by linarith)
  have hde1 : de < 1 := by
    rw [hde, div_lt_one (by linarith)]
    linarith
  refine ⟨de, hde0, hde1, ?_⟩
  have hbern : 1 + (K : ℝ) * (-de) ≤ (1 + -de) ^ K := one_add_mul_le_pow (by linarith) K
  have e : (1 : ℝ) + -de = 1 - de := by ring
  rw [e] at hbern
  have h1 : (K : ℝ) * de ≤ ((K : ℝ) + 1) * de := mul_le_mul_of_nonneg_right (by linarith) hde0.le
  have h2 : ((K : ℝ) + 1) * de = (1 - m) / 2 := by
    rw [hde]
    field_simp
  have h3 : 1 - (1 - m) / 2 ≤ (1 - de) ^ K := by nlinarith
  have h4 : (1 - ce) * (1 - (1 - m) / 2) ≤ (1 - ce) * (1 - de) ^ K :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : 0 < (1 - m) * (1 + ce) := mul_pos (by linarith) (by linarith)
  nlinarith [h4, h5]

/-! ## Addendum (written after the first proof run, before its own proofs; reread in out/I_REREAD.txt) -/

-- (26) The sharp rule. With the same premises as (12), except that Gc need not be ≥ 0 and the floor need not be:
--      if Aab ≤ Gbar, Gcbar ≤ Dmin + Aab and pwbar*(Gbar - Aab) ≤ pcbar*(Dmin + Aab - Gcbar), the gamble is worth
--      at most the abort. A gain kept when caught enters undivided by the catch chance.
theorem no_gamble_wins_sharp (pw pc G Gc F L Aab Dmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hAG : Aab ≤ Gbar) (hpcb : pcbar ≤ pc)
    (hGc : Gc ≤ Gcbar) (hF : F ≤ Aab) (hL : Dmin ≤ L) (hfl : Gcbar ≤ Dmin + Aab)
    (hrule : pwbar * (Gbar - Aab) ≤ pcbar * (Dmin + Aab - Gcbar)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ Aab := by
  have h1 : (1 - pw - pc) * F ≤ (1 - pw - pc) * Aab := mul_le_mul_of_nonneg_left hF (by linarith)
  have h2 : pc * Dmin ≤ pc * L := mul_le_mul_of_nonneg_left hL hpc
  have h3 : pw * (G - Aab) ≤ pw * (Gbar - Aab) := mul_le_mul_of_nonneg_left (by linarith) hpw
  have h4 : pw * (Gbar - Aab) ≤ pwbar * (Gbar - Aab) := mul_le_mul_of_nonneg_right hpwb (by linarith)
  have h5 : pc * (Dmin + Aab - Gcbar) ≤ pc * (Dmin + Aab - Gc) := mul_le_mul_of_nonneg_left (by linarith) hpc
  have h6 : pcbar * (Dmin + Aab - Gcbar) ≤ pc * (Dmin + Aab - Gcbar) :=
    mul_le_mul_of_nonneg_right hpcb (by linarith)
  nlinarith [h1, h2, h3, h4, h5, h6, hrule]

-- (27) The least floor under the sharp rule: for pcbar > 0 it holds exactly when
--      Dmin ≥ pwbar*(Gbar - Aab)/pcbar + Gcbar - Aab.
theorem least_floor_sharp (pwbar Gbar Aab pcbar Dmin Gcbar : ℝ) (hpc : 0 < pcbar) :
    pwbar * (Gbar - Aab) ≤ pcbar * (Dmin + Aab - Gcbar) ↔ pwbar * (Gbar - Aab) / pcbar + Gcbar - Aab ≤ Dmin := by
  have e : pwbar * (Gbar - Aab) / pcbar + Gcbar - Aab ≤ Dmin ↔
      pwbar * (Gbar - Aab) / pcbar ≤ Dmin + Aab - Gcbar := by
    constructor <;> intro h <;> linarith
  rw [e, div_le_iff₀ hpc]
  constructor <;> intro h <;> linarith

end I5

#print axioms I5.gamble_beats_iff
#print axioms I5.nothing_to_lose
#print axioms I5.region_threshold
#print axioms I5.region_monotone
#print axioms I5.ll_ge_mean
#print axioms I5.ll_antitone
#print axioms I5.ll_exact
#print axioms I5.ll_zero_pos
#print axioms I5.risk_shift_example
#print axioms I5.horizon_rounds
#print axioms I5.lock_keeps_catch
#print axioms I5.no_gamble_wins
#print axioms I5.one_route_exact
#print axioms I5.least_floor
#print axioms I5.abort_cap
#print axioms I5.reserve_kept
#print axioms I5.abort_reachable
#print axioms I5.report_keeps_stake
#print axioms I5.invisible_route
#print axioms I5.run_permitted
#print axioms I5.run_budget
#print axioms I5.stake_exceeds_iff
#print axioms I5.stake_unbounded
#print axioms I5.keeps_pace
#print axioms I5.tv_binary
#print axioms I5.tv_recognition
#print axioms I5.assessors_needed
#print axioms I5.assessors_floor
#print axioms I5.assessors_unbounded
#print axioms I5.no_gamble_wins_sharp
#print axioms I5.least_floor_sharp
