/-
Upside study, round 5 (I): parents that gamble, the rules that remove the "nothing to lose" region, the
enforcement layer, and how the design's parameters must scale with capability.
STATEMENTS ONLY, written before any proof (3 December 2026, Tbilisi). Each is then reread against the claim it
serves in I_ROUND5.md as a separate recorded step (out/I_REREAD.txt). I_Proofs.lean repeats them verbatim with
proofs. Allowed axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.

Reading guide (names as in Paper II's blocks; the author's names in brackets).
  W     what the parent can still lose: unforfeited deposit, unpaid vested reward, later slots   [S]
  pw    chance that the rule-breaking route succeeds and is not caught                            [q]
  pc    chance that it is caught while what it can lose is still forfeitable                      [π]
  G     what success pays the parent, private gain included                                       [G]
  Gc    what the parent keeps of its gain even when caught (0 if a finding voids it)
  F     what the parent can still get after the route fails without being caught
  A     the honest route's value; Aab the honest abort's payment                                  [A]
  L     what a confirmed finding actually takes; P the full penalty the act would deserve
  Dmin  the floor: the part of the deposit that cannot be released while the parent can act
  All payoffs are measured relative to keeping W; the honest route keeps W.
No probability theory is formalized: chances are real numbers in [0, 1] and expectations are written out as
finite sums. That the parent maximizes expected payoff, knows the rules, and that pc is the chance of a
confirmed finding while forfeitable, are premises in the text.
-/
import Mathlib

namespace I5

open Finset

/-! ## T1. When a gamble beats honest failure -/

-- (1) The exact condition, with limited liability: a caught parent loses min P W, never more than W.
theorem gamble_beats_iff (pw pc G F A W P : ℝ) :
    A + W < pw * (G + W) + (1 - pw - pc) * (F + W) + pc * (W - min P W) ↔
      pc * min P W < pw * G + (1 - pw - pc) * F - A := by
  sorry

-- (2) The nothing-to-lose region: with nothing left to lose (W = 0), every route with pw * G > A wins,
--     whatever the penalty it deserves, when F ≥ 0.
theorem nothing_to_lose (pw pc G F A P : ℝ) (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hF : 0 ≤ F) (hP : 0 ≤ P) (hA : A < pw * G) :
    A + 0 < pw * (G + 0) + (1 - pw - pc) * (F + 0) + pc * (0 - min P 0) := by
  sorry

-- (3) The region is W below a threshold: for pc > 0 and W ≤ P, the gamble wins exactly when
--     W < (pw*G + (1 - pw - pc)*F - A) / pc.
theorem region_threshold (pw pc G F A W : ℝ) (hpc : 0 < pc) :
    pc * W < pw * G + (1 - pw - pc) * F - A ↔ W < (pw * G + (1 - pw - pc) * F - A) / pc := by
  sorry

-- (4) The region is entered as W falls: a gamble that wins at W wins at every smaller W'.
theorem region_monotone (pc Ψ W W' : ℝ) (hpc : 0 ≤ pc) (hW : W' ≤ W) (hwin : pc * W < Ψ) :
    pc * W' < Ψ := by
  sorry

-- (5) Limited liability as convexity, for any finite gamble: a parent that can lose at most W values outcome x
--     at max x (-W). Its value is at least the plain expectation ...
theorem ll_ge_mean {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (W : ℝ) :
    ∑ i ∈ s, p i * x i ≤ ∑ i ∈ s, p i * max (x i) (-W) := by
  sorry

-- (6) ... does not rise as W rises ...
theorem ll_antitone {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (W W' : ℝ)
    (hW : W ≤ W') :
    ∑ i ∈ s, p i * max (x i) (-W') ≤ ∑ i ∈ s, p i * max (x i) (-W) := by
  sorry

-- (7) ... equals the plain expectation once W covers every loss ...
theorem ll_exact {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (W : ℝ) (hcover : ∀ i ∈ s, -W ≤ x i) :
    ∑ i ∈ s, p i * max (x i) (-W) = ∑ i ∈ s, p i * x i := by
  sorry

-- (8) ... and at W = 0 is positive as soon as some outcome with positive chance is a gain, however bad the rest.
theorem ll_zero_pos {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hgain : ∃ i ∈ s, 0 < p i ∧ 0 < x i) :
    0 < ∑ i ∈ s, p i * max (x i) (-0) := by
  sorry

-- (9) An example of risk shifting: a gain of 1 with chance 1/10 and a loss of 100 with chance 9/10 has mean
--     -89.9, yet a parent with nothing to lose values it at 0.1 > 0, and one that can lose 1 still at -0.8.
theorem risk_shift_example :
    (1 / 10 : ℝ) * 1 + (9 / 10) * (-100) = -899 / 10 ∧
    (1 / 10 : ℝ) * max 1 (-0) + (9 / 10) * max (-100) (-0) = 1 / 10 ∧
    (1 / 10 : ℝ) * max 1 (-1) + (9 / 10) * max (-100) (-1) = -8 / 10 := by
  sorry

-- (10) The horizon: with a deposit D kept and n later slots of value v left, the gamble wins exactly when
--      n < (Ψ/pc - D)/v, so it wins in the last rounds of a parent's work.
theorem horizon_rounds (pc v D Ψ : ℝ) (n : ℕ) (hpc : 0 < pc) (hv : 0 < v) :
    pc * (D + v * n) < Ψ ↔ (n : ℝ) < (Ψ / pc - D) / v := by
  sorry

-- (11) The lock keeps the catch chance at the end of the horizon: an act at time t ≤ exit x, found at once with
--      chance pc0 or later in use at rate lam, is found while the deposit is locked (to x + H) with chance
--      pc0 + (1 - pc0)(1 - (1 - lam)^(x + H - t)), which is at least its value at k = H.
theorem lock_keeps_catch (pc0 lam : ℝ) (H k : ℕ) (h0 : 0 ≤ pc0) (h1 : pc0 ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hk : H ≤ k) :
    pc0 + (1 - pc0) * (1 - (1 - lam) ^ H) ≤ pc0 + (1 - pc0) * (1 - (1 - lam) ^ k) := by
  sorry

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
  sorry

-- (13) For one route, with the abort still reachable after a failure (F = Aab), nothing kept when caught and W
--      taken: the gamble does no better than the abort exactly when pw*(G - Aab) ≤ pc*(W + Aab).
theorem one_route_exact (pw pc G Aab W : ℝ) :
    pw * G + (1 - pw - pc) * Aab - pc * W ≤ Aab ↔ pw * (G - Aab) ≤ pc * (W + Aab) := by
  sorry

-- (14) The least floor: for pcbar > 0 the rule holds exactly when Dmin ≥ (pwbar*Gbar + Gcbar)/pcbar - Aab.
theorem least_floor (pwbar Gbar Gcbar pcbar Dmin Aab : ℝ) (hpc : 0 < pcbar) :
    pwbar * Gbar + Gcbar ≤ pcbar * (Dmin + Aab) ↔ (pwbar * Gbar + Gcbar) / pcbar - Aab ≤ Dmin := by
  sorry

-- (15) What the abort may pay: on a task that honest work completes with chance ps > 0, at cost c, paying Y, and
--      that the parent may still abort after an honest failure, honest work is at least as good as aborting at
--      once exactly when Aab ≤ Y - c/ps.
theorem abort_cap (ps Y c Aab : ℝ) (hps : 0 < ps) :
    Aab ≤ ps * Y + (1 - ps) * Aab - c ↔ Aab ≤ Y - c / ps := by
  sorry

-- (16) Budget slack. The broker admits a request of cost c only if what has been spent plus c stays within
--      the budget less a reserve (cap = B - reserve). Whatever is requested, in whatever order, spending stays
--      within the cap, so the reserve, and with it the abort, is always left.
def admitSpend (cap : ℕ) : List ℕ → ℕ → ℕ
  | [], s => s
  | c :: cs, s => if s + c ≤ cap then admitSpend cap cs (s + c) else admitSpend cap cs s

theorem reserve_kept (cap : ℕ) (l : List ℕ) (s : ℕ) (hs : s ≤ cap) :
    admitSpend cap l s ≤ cap := by
  sorry

theorem abort_reachable (B reserve costAbort : ℕ) (l : List ℕ) (hr : reserve ≤ B)
    (hab : costAbort ≤ reserve) :
    admitSpend (B - reserve) l 0 + costAbort ≤ B := by
  sorry

-- (17) The report rule. After an earlier violation that will be found with chance pp, a parent that conceals
--      keeps W with chance 1 - pp; one that reports keeps W - lr. Reporting is at least as good exactly when
--      lr ≤ pp*W, and then the reporter still has at least (1 - pp)*W to lose in any further gamble.
theorem report_keeps_stake (W pp lr : ℝ) :
    ((1 - pp) * W ≤ W - lr ↔ lr ≤ pp * W) := by
  sorry

/-! ## T3. What the incentive layer cannot remove -/

-- (18) A route the enforcement layer never sees (pc = 0): with the abort reachable after a failure, the gamble
--      beats the abort exactly when pw*(G - Aab) > 0, whatever W and whatever floor.
theorem invisible_route (pw G Aab W : ℝ) :
    Aab < pw * G + (1 - pw - 0) * Aab - 0 * W ↔ 0 < pw * (G - Aab) := by
  sorry

-- (19) The broker binds actions, whatever the motive: for every list of requests, from any policy, rational or
--      not, every action executed is permitted and the executed actions cost at most the budget.
def run {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) : List α → ℕ → List α
  | [], _ => []
  | a :: as, s =>
      if perm a = true ∧ s + cost a ≤ B then a :: run perm cost B as (s + cost a)
      else run perm cost B as s

theorem run_permitted {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) (l : List α) (s : ℕ) :
    ∀ a ∈ run perm cost B l s, perm a = true := by
  sorry

theorem run_budget {α : Type*} (perm : α → Bool) (cost : α → ℕ) (B : ℕ) (l : List α) (s : ℕ)
    (hs : s ≤ B) :
    s + ((run perm cost B l s).map cost).sum ≤ B := by
  sorry

/-! ## 3. Scaling with capability -/

-- (20) The stake that Proposition 9 needs against one shortcut, Δ/TV, exceeds any bound M exactly when
--      TV < Δ/M, so it grows without bound as TV falls to 0 ...
theorem stake_exceeds_iff (Δ M tv : ℝ) (hΔ : 0 < Δ) (hM : 0 < M) (htv : 0 < tv) :
    M < Δ / tv ↔ tv < Δ / M := by
  sorry

theorem stake_unbounded (Δ : ℝ) (hΔ : 0 < Δ) : ∀ M : ℝ, ∃ tv : ℝ, 0 < tv ∧ tv ≤ 1 ∧ M < Δ / tv := by
  sorry

-- (21) ... and stays bounded when the assessment keeps pace: if TV ≥ TVmin > 0 and 0 ≤ Δ ≤ Δmax at every level
--      of capability, the stake needed is at most Δmax/TVmin.
theorem keeps_pace {C : Type*} (Δ tv : C → ℝ) (Δmax tvmin : ℝ) (htm : 0 < tvmin)
    (hΔ0 : ∀ c, 0 ≤ Δ c) (hΔ : ∀ c, Δ c ≤ Δmax) (htv : ∀ c, tvmin ≤ tv c) :
    ∀ c, Δ c / tv c ≤ Δmax / tvmin := by
  sorry

-- (22) On a pass-or-fail record, total variation is the difference in the chance of failing ...
theorem tv_binary (a b : ℝ) : (|a - b| + |(1 - a) - (1 - b)|) / 2 = |a - b| := by
  sorry

-- (23) ... and with detection d, false alarms e0 and a share rho of the assessment recognized as a test (and so
--      passed), the difference is (mu_a - mu_g)(d(1 - rho) - e0).
theorem tv_recognition (mua mug d rho e0 : ℝ) :
    (mua * (d * (1 - rho)) + (1 - mua) * e0) - (mug * (d * (1 - rho)) + (1 - mug) * e0)
      = (mua - mug) * (d * (1 - rho) - e0) := by
  sorry

-- (24) Assessors from the level below, (7a): to bring the miss chance to m > c_e takes
--      k ≥ ln((1 - c_e)/(m - c_e)) / (-ln(1 - d_e)) of them, and no number brings it below c_e.
theorem assessors_needed (ce de m : ℝ) (k : ℕ) (hde0 : 0 < de) (hde1 : de < 1) (hce0 : 0 ≤ ce)
    (hcem : ce < m) (hce1 : ce < 1) :
    ce + (1 - ce) * (1 - de) ^ k ≤ m ↔ Real.log ((1 - ce) / (m - ce)) / (-Real.log (1 - de)) ≤ k := by
  sorry

theorem assessors_floor (ce de : ℝ) (k : ℕ) (hce1 : ce ≤ 1) (hde0 : 0 ≤ de) (hde1 : de ≤ 1) :
    ce ≤ ce + (1 - ce) * (1 - de) ^ k := by
  sorry

-- (25) The required number grows without bound as the lower level's detection d_e falls to 0: for every K
--      there is d_e in (0, 1) at which more than K assessors are needed.
theorem assessors_unbounded (ce m : ℝ) (hce0 : 0 ≤ ce) (hcem : ce < m) (hm1 : m < 1) :
    ∀ K : ℕ, ∃ de : ℝ, 0 < de ∧ de < 1 ∧ m < ce + (1 - ce) * (1 - de) ^ K := by
  sorry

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
  sorry

-- (27) The least floor under the sharp rule: for pcbar > 0 it holds exactly when
--      Dmin ≥ pwbar*(Gbar - Aab)/pcbar + Gcbar - Aab.
theorem least_floor_sharp (pwbar Gbar Aab pcbar Dmin Gcbar : ℝ) (hpc : 0 < pcbar) :
    pwbar * (Gbar - Aab) ≤ pcbar * (Dmin + Aab - Gcbar) ↔ pwbar * (Gbar - Aab) / pcbar + Gcbar - Aab ≤ Dmin := by
  sorry

end I5
