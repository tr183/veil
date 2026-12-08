/-
veil: stocks of harm, second module (Section 11: Propositions 11.4(a) second sentence, (c) with a reserve, (d) the
register gate, 11.1, 11.2, 11.5, 11.6, 11.7, 11.11, and the text around them). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Stock2_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Built on `Veil.Stock` (release 12): its gate (`gateU`, `gateAdm`), its stock model and its alarm theorems are used,
not restated. The register gate of 11.4(d) models effects in flight explicitly (each admission's recorded latest
landing step and its landings), proves the stock below `U + R`, and discharges the premises `Veil.Stock.alarm_chance`
takes on the rise and on what lands after the stop (`alarm_chance_register`).
-/

import Mathlib
import Veil.Stock
import Veil.TopSum

open MeasureTheory
open scoped ENNReal BigOperators

namespace Veil.Stock2

open Veil.Stock

/-! ## Proposition 11.4: zero recovery, the alarm with a reserve, the register gate (d), and the link -/

section Reg

open MeasureTheory
open scoped ENNReal BigOperators
open Veil.Stock


/-! ### Zero recovery, the gate run (Proposition 11.4(a), second sentence) -/

/-- **Zero recovery, the gate run (Proposition 11.4(a)).** The gate of `Veil.Stock` run with no certified recovery
(`r_lo = 0`), from `0 ≤ U0 ≤ sStar`, with potency bound `g_hi > 0` and any nonnegative requests, admits at most
`(sStar − U0) / g_hi` of exposure in all: over every horizon `T`, `g_hi` times the total admitted is at most
`sStar − U0`. -/
theorem zero_recovery_lifetime (g_hi sStar U0 : ℝ) (req : ℕ → ℝ)
    (hg : 0 < g_hi) (hU0 : 0 ≤ U0) (hU0s : U0 ≤ sStar) (hreq : ∀ t, 0 ≤ req t) (T : ℕ) :
    g_hi * (∑ t ∈ Finset.range T, gateAdm 0 g_hi sStar U0 req t) ≤ sStar - U0 := by
  have hcl : ∀ t, gateU 0 g_hi sStar U0 req t = U0 + g_hi * ∑ k ∈ Finset.range t, gateAdm 0 g_hi sStar U0 req k := by
    intro t
    induction t with
    | zero => simp [gateU]
    | succ t ih =>
      rw [gateU_succ, ih, Finset.sum_range_succ]
      ring
  have hb := gateU_bounds 0 g_hi sStar U0 req le_rfl zero_le_one hg.le hreq hU0 hU0s T
  have := hcl T
  linarith [hb.2]

/-- **The worked zero-recovery run (examples/stock_latent.out, part 4).** With `sStar = 1`, `g_hi = 1/10`, no
recovery and requests of `1/4` every round from an upper stock of `4/5`, the gate admits at most `2` in all over every
horizon, and exactly `2` within the first `8` rounds (from an empty start the budget is `10`). -/
theorem worked_zero_recovery_run :
    (∀ T, ∑ t ∈ Finset.range T, gateAdm 0 (1 / 10) 1 (4 / 5) (fun _ => 1 / 4) t ≤ 2) ∧
    ∑ t ∈ Finset.range 8, gateAdm 0 (1 / 10) 1 (4 / 5) (fun _ => 1 / 4) t = 2 ∧
    ((1 : ℝ) - 0) / (1 / 10) = 10 := by
  refine ⟨fun T => ?_, ?_, by norm_num⟩
  · have := zero_recovery_lifetime (1 / 10) 1 (4 / 5) (fun _ => 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num) T
    linarith
  · simp [Finset.sum_range_succ, gateAdm, gateU]
    norm_num

/-! ### After the stop -/

/-- **After the stop.** With nonnegative recovery and a nonnegative stock that, from round `A` on, follows
`S (t + 1) = (1 − r t) · S t + y t` with landings `y t` whose total from `A` is at most `R`, the stock never
exceeds its value at `A` plus `R`. -/
theorem after_stop_le (S r y : ℕ → ℝ) (A : ℕ) (R : ℝ)
    (hr0 : ∀ t, 0 ≤ r t) (hS : ∀ t, 0 ≤ S t)
    (hstep : ∀ t, A ≤ t → S (t + 1) = (1 - r t) * S t + y t)
    (hR : ∀ t, A ≤ t → ∑ k ∈ Finset.Ico A t, y k ≤ R) :
    ∀ t, A ≤ t → S t ≤ S A + R := by
  have key : ∀ n, S (A + n) ≤ S A + ∑ k ∈ Finset.Ico A (A + n), y k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, hstep (A + n) (by omega), Finset.sum_Ico_succ_top (by omega)]
      have h1 : (1 - r (A + n)) * S (A + n) ≤ S (A + n) := by
        nlinarith [mul_nonneg (hr0 (A + n)) (hS (A + n))]
      linarith
  intro t ht
  have := key (t - A)
  rw [show A + (t - A) = t by omega] at this
  linarith [hR t ht]

/-! ### The alarm with a reserve, rising only while exposure runs (Proposition 11.4(c)) -/

/-- **One path under a detector, with a reserve (Proposition 11.4(c), on a path).** The stock rises by at most
`v ≥ 0` a round while exposure runs (rounds `t` with `t < A`, where the alarm stops exposure at the end of round `A`,
`A = ⊤`: never), and after the stop it rises by at most `R ≥ 0` in all above its value at the stop. With the alarm
level `xStar − v · (ℓ + 1) − R`, a start at most that level, and an alarm that comes by the end of round `τ + ℓ`,
`τ` the first round in which the stock exceeds the alarm level, the stock is at most `xStar` in every round. Nothing
is assumed about the rounds after the stop beyond the reserve. -/
theorem alarm_path_reserve (X : ℕ → ℝ) (A : ℕ∞) (v R xStar : ℝ) (ℓ : ℕ)
    (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hrise : ∀ t : ℕ, (t : ℕ∞) < A → X (t + 1) ≤ X t + v)
    (hafter : ∀ n : ℕ, A = n → ∀ s, n ≤ s → X s ≤ X n + R)
    (h0 : X 0 ≤ xStar - v * ((ℓ : ℝ) + 1) - R)
    (hintime : ∀ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X τ →
        (∀ s, s < τ → X s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) → A ≤ ((τ + ℓ : ℕ) : ℕ∞)) :
    ∀ t, X t ≤ xStar := by
  set xa := xStar - v * ((ℓ : ℝ) + 1) - R with hxa
  by_cases hA : A = ⊤
  · have hr : ∀ t, X (t + 1) ≤ X t + v := fun t => hrise t (by rw [hA]; exact ENat.natCast_lt_top t)
    have := alarm_path X A v xa xStar R ℓ hv hR (by rw [hxa]; linarith) hr h0 hafter hintime
    exact this
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, A = n := ⟨A.toNat, (ENat.natCast_toNat hA).symm⟩
    -- the path frozen at the stop
    set X' : ℕ → ℝ := fun t => if t ≤ n then X t else X n with hX'
    have hr' : ∀ t, X' (t + 1) ≤ X' t + v := by
      intro t
      by_cases ht : t + 1 ≤ n
      · have h1 : X' (t + 1) = X (t + 1) := by simp [hX', ht]
        have h2 : X' t = X t := by simp [hX', show t ≤ n by omega]
        rw [h1, h2]
        exact hrise t (by rw [hn]; exact_mod_cast (show t < n by omega))
      · have h1 : X' (t + 1) = X n := by simp [hX', ht]
        by_cases ht2 : t ≤ n
        · have h2 : X' t = X t := by simp [hX', ht2]
          have : t = n := by omega
          rw [h1, h2, this]
          linarith
        · have h2 : X' t = X n := by simp [hX', ht2]
          rw [h1, h2]
          linarith
    have h0' : X' 0 ≤ xa := by simp [hX']; exact h0
    have hafter' : ∀ m : ℕ, A = m → ∀ s, m ≤ s → X' s ≤ X' m + 0 := by
      intro m hm s hs
      have hmn : m = n := by rw [hn] at hm; exact_mod_cast hm.symm
      subst hmn
      by_cases hs2 : s ≤ m
      · have : s = m := by omega
        subst this
        simp
      · simp [hX', hs2]
    have hint' : ∀ τ : ℕ, xa < X' τ → (∀ s, s < τ → X' s ≤ xa) → A ≤ ((τ + ℓ : ℕ) : ℕ∞) := by
      intro τ hτ hbef
      by_cases hτn : τ ≤ n
      · have e1 : X' τ = X τ := by simp [hX', hτn]
        refine hintime τ (by rw [← e1]; exact hτ) (fun s hs => ?_)
        have := hbef s hs
        have e2 : X' s = X s := by simp [hX', show s ≤ n by omega]
        rw [← e2]; exact this
      · -- the frozen path is constant after n, so it crossed by round n
        have e1 : X' τ = X n := by simp [hX', hτn]
        have := hbef n (by omega)
        have e2 : X' n = X n := by simp [hX']
        rw [e2] at this
        rw [e1] at hτ
        linarith
    have hX'b := alarm_path X' A v xa (xStar - R) 0 ℓ hv le_rfl (by rw [hxa]; linarith) hr' h0' hafter' hint'
    intro t
    by_cases htn : t ≤ n
    · have := hX'b t
      have e : X' t = X t := by simp [hX', htn]
      rw [e] at this
      linarith
    · have h1 := hafter n hn t (by omega)
      have h2 := hX'b n
      have e : X' n = X n := by simp [hX']
      rw [e] at h2
      linarith

/-- **The chance of passing the threshold, with a reserve (Proposition 11.4(c)).** On any measure space of
outcomes, let every path rise by at most `v ≥ 0` a round while exposure runs, rise by at most `R ≥ 0` in all after
its alarm stops exposure, and start at most `xa = xStar − v · (ℓ + 1) − R`. If the outcomes on which the alarm comes
late (the stock first exceeds `xa` in some round `τ` and the alarm is not raised by the end of round `τ + ℓ`) have
measure at most `δa`, the outcomes on which the stock ever exceeds `xStar` have measure at most `δa`. No bound on
recovery is used, no horizon and no measurability. -/
theorem alarm_chance_reserve {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞) (v R xStar : ℝ) (ℓ : ℕ) (δa : ℝ≥0∞) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hrise : ∀ ω (t : ℕ), (t : ℕ∞) < A ω → X ω (t + 1) ≤ X ω t + v)
    (hafter : ∀ ω (n : ℕ), A ω = n → ∀ s, n ≤ s → X ω s ≤ X ω n + R)
    (h0 : ∀ ω, X ω 0 ≤ xStar - v * ((ℓ : ℝ) + 1) - R)
    (hlate : μ {ω | ∃ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X ω τ ∧
        (∀ s, s < τ → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) ∧ ((τ + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa := by
  refine le_trans (measure_mono ?_) hlate
  intro ω hω
  obtain ⟨t, ht⟩ := hω
  by_contra hno
  have hin : ∀ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X ω τ →
      (∀ s, s < τ → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) → A ω ≤ ((τ + ℓ : ℕ) : ℕ∞) :=
    fun τ h1 h2 => not_lt.mp (fun h3 => hno ⟨τ, h1, h2, h3⟩)
  have := alarm_path_reserve (X ω) (A ω) v R xStar ℓ hv hR (hrise ω) (hafter ω) (h0 ω) hin t
  linarith

/-! ### The register gate (Proposition 11.4(d)): effects that land later

Rounds as in `Veil.Stock`: the step from `t` to `t + 1` admits `e t`. The exposure admitted in step `s` carries a
recorded latest landing step `s + Δ s`; what of it lands in step `j` (adds to the stock at `j + 1`) is `L s j ≥ 0`,
zero outside the steps `s … s + Δ s`, and the amounts sum to at most `g_hi · e s`. -/

/-- **The register's reserve `R t`**: `g_hi` times the exposure admitted before round `t` whose latest landing step
is `t` or later (its increment is counted whole, undecayed, until then). -/
noncomputable def regR (g_hi : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  g_hi * ∑ s ∈ Finset.range t, if t ≤ s + Δ s then e s else 0

/-- **The register's decayed part `U t`**: from `U0`, decays at `r_lo` and takes in `g_hi · e s` at the step
`s + Δ s`, the latest step in which round `s`'s increment can land. -/
noncomputable def regU (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) : ℕ → ℝ
  | 0 => U0
  | t + 1 => (1 - r_lo) * regU r_lo g_hi U0 e Δ t
      + g_hi * ∑ s ∈ Finset.range (t + 1), if s + Δ s = t then e s else 0

/-- (helper) The landings of one admission, summed over any first steps, are at most its increment. -/
theorem reg_partial_le (L : ℕ → ℕ → ℝ) (Δ : ℕ → ℕ) (e : ℕ → ℝ) (g_hi : ℝ) (s : ℕ)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s) (n : ℕ) :
    ∑ j ∈ Finset.range n, L s j ≤ g_hi * e s := by
  classical
  have h1 : ∑ j ∈ Finset.range n, L s j = ∑ j ∈ (Finset.range n).filter (fun j => j ∈ Finset.Icc s (s + Δ s)), L s j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [Finset.mem_Icc] at h
      exact hLwin s j (by omega)
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hL0 s j) (hLsum s)
  intro j hj
  exact (Finset.mem_filter.mp hj).2

/-- (helper) What has landed by round `t` of the admissions still outstanding at `t`. -/
noncomputable def regLanded (L : ℕ → ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, if t ≤ s + Δ s then ∑ j ∈ Finset.range t, L s j else 0

/-- **Conservation of the register (Proposition 11.4(d)).** Moving an increment from `R` to `U` when its latest
step comes changes nothing: `U (t+1) + R (t+1) = (1 − r_lo) · U t + R t + g_hi · e t`. -/
theorem register_step (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1)
      = (1 - r_lo) * regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t + g_hi * e t := by
  have hR : regR g_hi e Δ t + g_hi * e t = g_hi * ∑ s ∈ Finset.range (t + 1), if t ≤ s + Δ s then e s else 0 := by
    rw [regR, Finset.sum_range_succ, ite_eq_left (by omega)]
    ring
  have hsplit : ∀ s ∈ Finset.range (t + 1), (if t ≤ s + Δ s then e s else 0)
      = (if s + Δ s = t then e s else 0) + (if t + 1 ≤ s + Δ s then e s else 0) := by
    intro s _
    by_cases h1 : s + Δ s = t
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]; ring
    · by_cases h2 : t + 1 ≤ s + Δ s
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]; ring
  rw [regU, regR]
  have := Finset.sum_congr rfl hsplit
  rw [Finset.sum_add_distrib] at this
  linarith [congrArg (fun x => g_hi * x) this, mul_add g_hi (∑ s ∈ Finset.range (t + 1), if s + Δ s = t then e s else 0)
    (∑ s ∈ Finset.range (t + 1), if t + 1 ≤ s + Δ s then e s else 0)]

/-- (helper) The register's decayed part is nonnegative. -/
theorem regU_nonneg (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (hr : r_lo ≤ 1) (hg : 0 ≤ g_hi)
    (he : ∀ s, 0 ≤ e s) (hU0 : 0 ≤ U0) : ∀ t, 0 ≤ regU r_lo g_hi U0 e Δ t := by
  intro t
  induction t with
  | zero => exact hU0
  | succ t ih =>
    rw [regU]
    have : 0 ≤ ∑ s ∈ Finset.range (t + 1), if s + Δ s = t then e s else 0 :=
      Finset.sum_nonneg fun s _ => by split_ifs; exacts [he s, le_rfl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) ih]

/-- (helper) The reserve is nonnegative. -/
theorem regR_nonneg (g_hi : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s) (t : ℕ) :
    0 ≤ regR g_hi e Δ t :=
  mul_nonneg hg (Finset.sum_nonneg fun s _ => by split_ifs; exacts [he s, le_rfl])

/-- **The register does not rise in a round that admits nothing (Proposition 11.4(d)).** -/
theorem register_noninc (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ)
    (hr : 0 ≤ r_lo) (hU : 0 ≤ regU r_lo g_hi U0 e Δ t) (he : e t = 0) :
    regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1)
      ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  rw [register_step, he, mul_zero, add_zero]
  nlinarith [mul_nonneg hr hU]

/-- **The register bounds the stock (Proposition 11.4(d)).** Let round `s` admit `e s ≥ 0` with recorded latest
landing step `s + Δ s`, let what of it lands in step `t` be `L s t ≥ 0`, zero outside the steps `s … s + Δ s`, the
amounts summing to at most `g_hi · e s`, and let the stock follow `S (t + 1) = (1 − r t) · S t + y t` with
`y t = Σ_{s ≤ t} L s t`, recovery `r t ∈ [r_lo, 1]`, `0 ≤ r_lo`, and `0 ≤ S 0 ≤ U0`. (The admitted `e s` need no
sign premise here: the landings are nonnegative and bounded by `g_hi · e s`.) Then in every round
`0 ≤ S t ≤ U t + R t`, with `U` and `R` the register's two parts. No bound on the true potency beyond the landings'
total is used. -/
theorem register_tracks (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (r_lo g_hi U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  have hpart := reg_partial_le L Δ e g_hi
  have hy0 : ∀ t, 0 ≤ y t := fun t => by rw [hy]; exact Finset.sum_nonneg fun s _ => hL0 s t
  have hSn : ∀ t, 0 ≤ S t := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih =>
      rw [hstep]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hr t).2) ih, hy0 t]
  have hP0 : ∀ t, 0 ≤ regLanded L Δ t := fun t =>
    Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact Finset.sum_nonneg fun j _ => hL0 s j
      · exact le_rfl
  have hPR : ∀ t, regLanded L Δ t ≤ regR g_hi e Δ t := by
    intro t
    rw [regLanded, regR, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs
    · exact hpart s hL0 hLwin hLsum t
    · simp
  -- the key step: what had landed plus this step's landings, against the register's intake
  have hkey : ∀ t, regLanded L Δ t + y t
      ≤ g_hi * (∑ s ∈ Finset.range (t + 1), if s + Δ s = t then e s else 0) + regLanded L Δ (t + 1) := by
    intro t
    have hP : regLanded L Δ t = ∑ s ∈ Finset.range (t + 1),
        if t ≤ s + Δ s then ∑ j ∈ Finset.range t, L s j else 0 := by
      rw [regLanded, Finset.sum_range_succ]
      have : ∑ j ∈ Finset.range t, L t j = 0 :=
        Finset.sum_eq_zero fun j hj => hLwin t j (Or.inl (Finset.mem_range.mp hj))
      rw [this]
      simp
    rw [hP, hy t, regLanded, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    by_cases h1 : s + Δ s < t
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hLwin s t (Or.inr h1)]
      simp
    · by_cases h2 : s + Δ s = t
      · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right (by omega), ← Finset.sum_range_succ]
        have := hpart s hL0 hLwin hLsum (t + 1)
        linarith
      · rw [ite_eq_left (by omega), ite_eq_right h2, ite_eq_left (by omega), ← Finset.sum_range_succ]
        simp
  have hinv : ∀ t, S t ≤ regU r_lo g_hi U0 e Δ t + regLanded L Δ t := by
    intro t
    induction t with
    | zero => simp [regU, regLanded]; exact hSU
    | succ t ih =>
      rw [hstep, regU]
      have h1 : (1 - r t) * S t ≤ (1 - r_lo) * S t := by nlinarith [(hr t).1, hSn t]
      have hq : 0 ≤ 1 - r_lo := by linarith [(hr t).1, (hr t).2]
      have h2 : (1 - r_lo) * S t ≤ (1 - r_lo) * (regU r_lo g_hi U0 e Δ t + regLanded L Δ t) :=
        mul_le_mul_of_nonneg_left ih hq
      have h3 : (1 - r_lo) * regLanded L Δ t ≤ regLanded L Δ t := by nlinarith [hP0 t]
      linarith [hkey t]
  intro t
  exact ⟨hSn t, by linarith [hinv t, hPR t]⟩

/-- **The register gate keeps the stock below its threshold (Proposition 11.4(d)).** In the model of
`register_tracks`, with `0 ≤ U0 ≤ sStar` and `g_hi ≥ 0`, let the gate admit a round's exposure only if the register
then stays at most `sStar`: whenever `e t > 0`, `U (t+1) + R (t+1) ≤ sStar`. Then in every round
`0 ≤ S t ≤ U t + R t ≤ sStar`. -/
theorem register_keeps_below (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (r_lo g_hi sStar U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0) (hU0 : U0 ≤ sStar)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t)
    (hgate : ∀ t, 0 < e t → regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1) ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t ∧
      regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t ≤ sStar := by
  have htr := register_tracks S r y L e Δ r_lo g_hi U0 hr_lo hr hS0 hSU hL0 hLwin hLsum hy hstep
  have hr1 : r_lo ≤ 1 := le_trans (hr 0).1 (hr 0).2
  have hUn := regU_nonneg r_lo g_hi U0 e Δ hr1 hg he (le_trans hS0 hSU)
  have hb : ∀ t, regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t ≤ sStar := by
    intro t
    induction t with
    | zero => simp [regU, regR]; exact hU0
    | succ t ih =>
      rcases (he t).lt_or_eq with hpos | hz
      · exact hgate t hpos
      · exact le_trans (register_noninc r_lo g_hi U0 e Δ t hr_lo (hUn t) hz.symm) ih
  intro t
  exact ⟨(htr t).1, (htr t).2, hb t⟩

/-- (helper) The register at round `t` depends only on the admissions before `t`. -/
theorem reg_congr (r_lo g_hi U0 : ℝ) (e e' : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) (h : ∀ s, s < t → e s = e' s) :
    regU r_lo g_hi U0 e Δ t = regU r_lo g_hi U0 e' Δ t ∧ regR g_hi e Δ t = regR g_hi e' Δ t := by
  constructor
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [regU, regU, ih (fun s hs => h s (by omega))]
      congr 2
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [h s (by simpa using hs)]
  · rw [regR, regR]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h s (Finset.mem_range.mp hs)]

/-- (helper) The register gate run up to round `n`: the admissions of the rounds before `n`, zero after. -/
noncomputable def regAdmUpTo (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n + 1 => Function.update (regAdmUpTo r_lo g_hi sStar U0 req Δ n) n
      (if (1 - r_lo) * regU r_lo g_hi U0 (regAdmUpTo r_lo g_hi sStar U0 req Δ n) Δ n
          + regR g_hi (regAdmUpTo r_lo g_hi sStar U0 req Δ n) Δ n + g_hi * req n ≤ sStar then req n else 0)

/-- **The register gate, run.** Round `t` requests `req t` with recorded latest landing step `t + Δ t`; the gate
admits the request in full if the register with it, `(1 − r_lo) · U t + R t + g_hi · req t`, is at most `sStar`, and
nothing otherwise. -/
noncomputable def regAdm (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  regAdmUpTo r_lo g_hi sStar U0 req Δ (t + 1) t

/-- (helper) The run up to `n` agrees with the run below `n`. -/
theorem regAdmUpTo_eq (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) :
    ∀ n s, s < n → regAdmUpTo r_lo g_hi sStar U0 req Δ n s = regAdm r_lo g_hi sStar U0 req Δ s := by
  intro n
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    intro s hs
    by_cases hsn : s = n
    · subst hsn; rfl
    · rw [regAdmUpTo, Function.update_of_ne hsn]
      exact ih s (by omega)

/-- (helper) What the register gate run admits in round `t`. -/
theorem regAdm_eq (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    regAdm r_lo g_hi sStar U0 req Δ t =
      if (1 - r_lo) * regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 req Δ) Δ t
          + regR g_hi (regAdm r_lo g_hi sStar U0 req Δ) Δ t + g_hi * req t ≤ sStar then req t else 0 := by
  have hc := reg_congr r_lo g_hi U0 (regAdmUpTo r_lo g_hi sStar U0 req Δ t) (regAdm r_lo g_hi sStar U0 req Δ) Δ t
    (regAdmUpTo_eq r_lo g_hi sStar U0 req Δ t)
  rw [regAdm, regAdmUpTo, Function.update_self, hc.1, hc.2]

/-- **The register gate, run, keeps the stock below its threshold (Proposition 11.4(d)).** For any nonnegative
requests with recorded latest landing steps, the stock built from what the register gate admits, landing in any split
over each admission's window and summing to at most `g_hi` times it, with recovery in `[r_lo, 1]`, `0 ≤ r_lo`,
`g_hi ≥ 0` and `0 ≤ S 0 ≤ U0 ≤ sStar`, satisfies `0 ≤ S t ≤ U t + R t ≤ sStar` in every round. -/
theorem register_run_keeps_below (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ)
    (r_lo g_hi sStar U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : 0 ≤ g_hi) (hreq : ∀ t, 0 ≤ req t)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0) (hU0 : U0 ≤ sStar)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * regAdm r_lo g_hi sStar U0 req Δ s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 req Δ) Δ t
        + regR g_hi (regAdm r_lo g_hi sStar U0 req Δ) Δ t ∧
      regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 req Δ) Δ t
        + regR g_hi (regAdm r_lo g_hi sStar U0 req Δ) Δ t ≤ sStar := by
  have he : ∀ s, 0 ≤ regAdm r_lo g_hi sStar U0 req Δ s := fun s => by
    rw [regAdm_eq]; split_ifs; exacts [hreq s, le_rfl]
  refine register_keeps_below S r y L _ Δ r_lo g_hi sStar U0 hr_lo hr hg he hS0 hSU hU0 hL0 hLwin hLsum hy hstep ?_
  intro t hpos
  rw [register_step]
  have h := regAdm_eq r_lo g_hi sStar U0 req Δ t
  split_ifs at h with hc
  · rw [h]; exact hc
  · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)

/-- **With no delays the register is the gate of Proposition 11.4(a).** With every `Δ s = 0` the reserve is `0` and
the decayed part follows the upper-stock recursion `U (t+1) = (1 − r_lo) · U t + g_hi · e t` of `Veil.Stock`. -/
theorem register_reduces (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) :
    ∀ t, regR g_hi e (fun _ => 0) t = 0 ∧
      regU r_lo g_hi U0 e (fun _ => 0) (t + 1) = (1 - r_lo) * regU r_lo g_hi U0 e (fun _ => 0) t + g_hi * e t := by
  intro t
  refine ⟨?_, ?_⟩
  · rw [regR]
    rw [Finset.sum_eq_zero fun s hs => ite_eq_right (by have := Finset.mem_range.mp hs; omega)]
    simp
  · rw [regU, Finset.sum_range_succ, Finset.sum_eq_zero fun s hs => ite_eq_right (by have := Finset.mem_range.mp hs; omega)]
    simp

/-- **The register gate run reduces to the gate of `Veil.Stock` with no delays.** With every `Δ s = 0` the register
gate run admits in round `t + 1` exactly what `Veil.Stock.gateAdm` admits in round `t + 1`, and its decayed part is
`Veil.Stock.gateU` (requests shifted to `Veil.Stock`'s numbering, which asks `req (t + 1)` in round `t + 1`). -/
theorem register_run_reduces (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) :
    ∀ t, regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 (fun s => req (s + 1)) (fun _ => 0)) (fun _ => 0) t
        = gateU r_lo g_hi sStar U0 req t ∧
      regAdm r_lo g_hi sStar U0 (fun s => req (s + 1)) (fun _ => 0) t = gateAdm r_lo g_hi sStar U0 req t := by
  intro t
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [regAdm_eq, (register_reduces r_lo g_hi U0 _ 0).1]
    simp [gateAdm, regU, gateU]
  | succ t ih =>
    have hU : regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 (fun s => req (s + 1)) (fun _ => 0)) (fun _ => 0) (t + 1)
        = gateU r_lo g_hi sStar U0 req (t + 1) := by
      rw [(register_reduces r_lo g_hi U0 _ t).2, ih.1, ih.2, gateU_succ]
    refine ⟨hU, ?_⟩
    rw [regAdm_eq, (register_reduces r_lo g_hi U0 _ (t + 1)).1, hU]
    simp [gateAdm]

/-- **A restart or transfer from the register's record (Proposition 11.4(d) and the text after it).** From round `T`
on, the register's two parts depend only on `U T`, on the records still outstanding at `T` (admissions `s < T` with
`T ≤ s + Δ s`: the increment and the latest step) and on the admissions from `T` on. So a holder that takes over at
`T` with that record computes the same register, and the same gate, in every later round. -/
theorem register_restart (r_lo g_hi U0 U0' : ℝ) (e e' : ℕ → ℝ) (Δ Δ' : ℕ → ℕ) (T : ℕ)
    (hU : regU r_lo g_hi U0 e Δ T = regU r_lo g_hi U0' e' Δ' T)
    (hout : ∀ s, s < T → (T ≤ s + Δ s ↔ T ≤ s + Δ' s))
    (hrec : ∀ s, s < T → T ≤ s + Δ s → e s = e' s ∧ Δ s = Δ' s)
    (hlater : ∀ s, T ≤ s → e s = e' s ∧ Δ s = Δ' s) :
    ∀ t, T ≤ t → regU r_lo g_hi U0 e Δ t = regU r_lo g_hi U0' e' Δ' t ∧
      regR g_hi e Δ t = regR g_hi e' Δ' t := by
  have hterm : ∀ t, T ≤ t → ∀ s, s < t → ∀ k, T ≤ k →
      (if k ≤ s + Δ s then e s else 0) = (if k ≤ s + Δ' s then e' s else 0) ∧
      (if s + Δ s = k then e s else 0) = (if s + Δ' s = k then e' s else 0) := by
    intro t _ s _ k hk
    by_cases hsT : T ≤ s
    · obtain ⟨h1, h2⟩ := hlater s hsT
      rw [h1, h2]; exact ⟨rfl, rfl⟩
    · have hsT' : s < T := by omega
      by_cases ho : T ≤ s + Δ s
      · obtain ⟨h1, h2⟩ := hrec s hsT' ho
        rw [h1, h2]; exact ⟨rfl, rfl⟩
      · have ho' : ¬ T ≤ s + Δ' s := fun h => ho ((hout s hsT').mpr h)
        refine ⟨?_, ?_⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  intro t ht
  refine ⟨?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, t = T + n := ⟨t - T, by omega⟩
    induction n with
    | zero => simpa using hU
    | succ n ih =>
      rw [show T + (n + 1) = (T + n) + 1 by ring, regU, regU, ih (by omega)]
      congr 2
      exact Finset.sum_congr rfl fun s hs =>
        (hterm (T + n + 1) (by omega) s (Finset.mem_range.mp hs) (T + n) (by omega)).2
  · rw [regR, regR]
    congr 1
    exact Finset.sum_congr rfl fun s hs => (hterm t ht s (Finset.mem_range.mp hs) t ht).1

/-! ### The link to the alarm: the reserve read from the register (Proposition 11.4(c) with (d)) -/

/-- **After the alarm the stock rises by at most the register's reserve (Proposition 11.4(c), discharged by (d)).**
In the model of `register_tracks` with recovery only in `[0, 1]`, if no exposure is admitted from step `n` on (the
alarm stops exposure at the end of round `n`), then in every round `m ≥ n` the stock is at most its value at `n` plus
the register's reserve `R n`: the premise `X s ≤ X n + R` of `Veil.Stock.alarm_path` holds with `R = R n`. -/
theorem register_after_stop (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (g_hi : ℝ) (n : ℕ)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hS0 : 0 ≤ S 0)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t)
    (hstop : ∀ s, n ≤ s → e s = 0) :
    ∀ m, n ≤ m → S m ≤ S n + regR g_hi e Δ n := by
  have hpart := reg_partial_le L Δ e g_hi
  have hy0 : ∀ t, 0 ≤ y t := fun t => by rw [hy]; exact Finset.sum_nonneg fun s _ => hL0 s t
  have hSn : ∀ t, 0 ≤ S t := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih =>
      rw [hstep]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hr t).2) ih, hy0 t]
  -- after the stop, only admissions before n land
  have hlate : ∀ s t, n ≤ s → L s t = 0 := by
    intro s t hs
    have h := hpart s hL0 hLwin hLsum (t + 1)
    rw [hstop s hs, mul_zero] at h
    have hsum0 : ∑ j ∈ Finset.range (t + 1), L s j = 0 :=
      le_antisymm h (Finset.sum_nonneg fun j _ => hL0 s j)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hL0 s j).mp hsum0 t (Finset.mem_range.mpr (by omega))
  refine after_stop_le S r y n (regR g_hi e Δ n) (fun t => (hr t).1) hSn
    (fun t _ => hstep t) ?_
  intro t hnt
  -- swap the order of summation and bound each admission's late landings
  have h1 : ∑ k ∈ Finset.Ico n t, y k = ∑ s ∈ Finset.range n, ∑ k ∈ Finset.Ico n t, L s k := by
    have : ∀ k ∈ Finset.Ico n t, y k = ∑ s ∈ Finset.range n, L s k := by
      intro k hk
      have hk' := (Finset.mem_Ico.mp hk).1
      rw [hy k, ← Finset.sum_range_add_sum_Ico _ (show n ≤ k + 1 by omega)]
      rw [Finset.sum_eq_zero fun s hs => hlate s k (Finset.mem_Ico.mp hs).1]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
  rw [h1, regR, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsn := Finset.mem_range.mp hs
  split_ifs with ho
  · have hsub : ∑ k ∈ Finset.Ico n t, L s k ≤ ∑ k ∈ Finset.range t, L s k := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le n))
        fun j _ _ => hL0 s j
    exact le_trans hsub (hpart s hL0 hLwin hLsum t)
  · rw [mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun k hk => hLwin s k (Or.inr (by
      have := (Finset.mem_Ico.mp hk).1; omega)))

/-- **The register's reserve with bounded delays and admissions.** If no recorded delay exceeds `D` and no round
admits more than `ebar`, the reserve is at most `g_hi · ebar · D` in every round: the `R = ν̄ ē Δ` of the text. -/
theorem regR_le (g_hi ebar : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (D : ℕ) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hebar : ∀ s, e s ≤ ebar) (hΔ : ∀ s, Δ s ≤ D) (t : ℕ) :
    regR g_hi e Δ t ≤ g_hi * ebar * D := by
  classical
  have hebar0 : 0 ≤ ebar := le_trans (he 0) (hebar 0)
  rw [regR, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg
  calc ∑ s ∈ Finset.range t, (if t ≤ s + Δ s then e s else 0)
      ≤ ∑ s ∈ Finset.Ico (t - D) t, ebar := by
        rw [← Finset.sum_range_add_sum_Ico _ (show t - D ≤ t by omega)]
        have h0 : ∑ s ∈ Finset.range (t - D), (if t ≤ s + Δ s then e s else 0) = 0 :=
          Finset.sum_eq_zero fun s hs => ite_eq_right (by
            have := Finset.mem_range.mp hs; have := hΔ s; omega)
        rw [h0, zero_add]
        exact Finset.sum_le_sum fun s _ => by split_ifs; exacts [hebar s, hebar0]
    _ ≤ ebar * D := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show t - (t - D) ≤ D by omega)) hebar0

/-- **One round's rise with bounded delays and admissions.** In the model of `register_tracks`, if no recorded delay
exceeds `D`, no round admits more than `ebar`, and recovery is in `[0, 1]`, the stock rises by at most
`g_hi · ebar · (D + 1)` in any round: the `v = ν̄ ē (Δ + 1)` of the text. -/
theorem register_rise_le (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (g_hi ebar : ℝ) (D : ℕ)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hS0 : 0 ≤ S 0) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hebar : ∀ s, e s ≤ ebar) (hΔ : ∀ s, Δ s ≤ D)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) (t : ℕ) :
    S (t + 1) ≤ S t + g_hi * ebar * ((D : ℝ) + 1) := by
  have hpart := reg_partial_le L Δ e g_hi
  have hy0 : ∀ t, 0 ≤ y t := fun t => by rw [hy]; exact Finset.sum_nonneg fun s _ => hL0 s t
  have hSn : ∀ t, 0 ≤ S t := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih =>
      rw [hstep]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hr t).2) ih, hy0 t]
  have hebar0 : 0 ≤ ebar := le_trans (he 0) (hebar 0)
  have hone : ∀ s, L s t ≤ g_hi * ebar := by
    intro s
    have h := hpart s hL0 hLwin hLsum (t + 1)
    have h2 : L s t ≤ ∑ j ∈ Finset.range (t + 1), L s j :=
      Finset.single_le_sum (fun j _ => hL0 s j) (Finset.mem_range.mpr (by omega))
    nlinarith [hebar s]
  have hyle : y t ≤ g_hi * ebar * ((D : ℝ) + 1) := by
    rw [hy t, ← Finset.sum_range_add_sum_Ico _ (show t - D ≤ t + 1 by omega)]
    have h0 : ∑ s ∈ Finset.range (t - D), L s t = 0 :=
      Finset.sum_eq_zero fun s hs => hLwin s t (Or.inr (by
        have := Finset.mem_range.mp hs; have := hΔ s; omega))
    rw [h0, zero_add]
    calc ∑ s ∈ Finset.Ico (t - D) (t + 1), L s t ≤ ∑ s ∈ Finset.Ico (t - D) (t + 1), g_hi * ebar :=
          Finset.sum_le_sum fun s _ => hone s
      _ ≤ g_hi * ebar * ((D : ℝ) + 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hg hebar0)
          have : t + 1 - (t - D) ≤ D + 1 := by omega
          exact_mod_cast this
  rw [hstep]
  nlinarith [mul_nonneg (hr t).1 (hSn t)]

/-- **The alarm with its reserve read from the register (Proposition 11.4(c) and (d) together).** On any measure
space of outcomes, let each outcome's stock follow the register model of `register_tracks` (recovery only in
`[0, 1]`, landings within each admission's recorded window and summing to at most `g_hi` times it), with no recorded
delay above `D` and no round admitting more than `ebar`, and let the alarm stop all exposure from the end of its
round `A ω` (`⊤`: never). With `v = g_hi · ebar · (D + 1)` and `R = g_hi · ebar · D` the premises of
`Veil.Stock.alarm_chance` on the rise and on what lands after the stop are then theorems, not assumptions: if the
stock starts at most `xa`, `xa + v · (ℓ + 1) + R ≤ xStar`, and the outcomes on which the alarm comes late have
measure at most `δa`, then the outcomes on which the stock ever exceeds `xStar` have measure at most `δa`. -/
theorem alarm_chance_register {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S r y : Ω → ℕ → ℝ) (L : Ω → ℕ → ℕ → ℝ) (e : Ω → ℕ → ℝ) (Δ : Ω → ℕ → ℕ) (A : Ω → ℕ∞)
    (g_hi ebar xa xStar : ℝ) (D ℓ : ℕ) (δa : ℝ≥0∞) (hg : 0 ≤ g_hi) (hebar0 : 0 ≤ ebar)
    (hr : ∀ ω t, 0 ≤ r ω t ∧ r ω t ≤ 1) (he : ∀ ω s, 0 ≤ e ω s) (hebar : ∀ ω s, e ω s ≤ ebar)
    (hΔ : ∀ ω s, Δ ω s ≤ D) (hS0 : ∀ ω, 0 ≤ S ω 0)
    (hL0 : ∀ ω s t, 0 ≤ L ω s t) (hLwin : ∀ ω s t, (t < s ∨ s + Δ ω s < t) → L ω s t = 0)
    (hLsum : ∀ ω s, ∑ t ∈ Finset.Icc s (s + Δ ω s), L ω s t ≤ g_hi * e ω s)
    (hy : ∀ ω t, y ω t = ∑ s ∈ Finset.range (t + 1), L ω s t)
    (hstep : ∀ ω t, S ω (t + 1) = (1 - r ω t) * S ω t + y ω t)
    (hstop : ∀ ω (s : ℕ), A ω ≤ s → e ω s = 0)
    (hmargin : xa + g_hi * ebar * ((D : ℝ) + 1) * ((ℓ : ℝ) + 1) + g_hi * ebar * D ≤ xStar)
    (h0 : ∀ ω, S ω 0 ≤ xa)
    (hdet : μ {ω | ∃ t : ℕ, xa < S ω t ∧ (∀ s, s < t → S ω s ≤ xa) ∧ ((t + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < S ω t} ≤ δa := by
  exact alarm_chance μ S A (g_hi * ebar * ((D : ℝ) + 1)) xa xStar (g_hi * ebar * D) ℓ δa
      (mul_nonneg (mul_nonneg hg hebar0) (by positivity)) (mul_nonneg (mul_nonneg hg hebar0) (by positivity)) hmargin
      (fun ω t => register_rise_le (S ω) (r ω) (y ω) (L ω) (e ω) (Δ ω) g_hi ebar D (hr ω) (hS0 ω) hg (he ω)
        (hebar ω) (hΔ ω) (hL0 ω) (hLwin ω) (hLsum ω) (hy ω) (hstep ω) t)
      h0
      (fun ω n hn s hs => by
        have h1 := register_after_stop (S ω) (r ω) (y ω) (L ω) (e ω) (Δ ω) g_hi n (hr ω) (hS0 ω) (hL0 ω)
          (hLwin ω) (hLsum ω) (hy ω) (hstep ω) (fun s hs => hstop ω s (by rw [hn]; exact_mod_cast hs)) s hs
        have h2 := regR_le g_hi ebar (e ω) (Δ ω) D hg (he ω) (hebar ω) (hΔ ω) n
        linarith)
      hdet

end Reg

/-! ## Proposition 11.4, text: the leaky bucket and Lorden's delay; Proposition 11.7, the room shared -/

section Misc

open MeasureTheory
open scoped ENNReal BigOperators
open Veil.Stock


/-! ### The gate as a leaky bucket, and Lorden's delay (the text after Proposition 11.4) -/

/-- **Every flow the gate admits fits a leaky bucket (Proposition 11.4(a), the text after it).** If an upper stock
`xbar` follows `xbar (t + 1) = (1 − ρ) · xbar t + ν · adm t` with `0 ≤ ρ ≤ 1`, `ν > 0`, a nonnegative start and
nonnegative admissions, and stays at most `x` in every round, then over any rounds `s … t − 1`
`ν · Σ adm ≤ x + ρ · x · (t − s)`: the arrival curve of a leaky bucket of size `x / ν` and rate `ρ · x / ν`. -/
theorem gate_arrival_curve (ρ ν x : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hν : 0 < ν)
    (xbar adm : ℕ → ℝ) (h0 : 0 ≤ xbar 0) (hadm : ∀ k, 0 ≤ adm k) (hx : ∀ t, xbar t ≤ x)
    (hstep : ∀ t, xbar (t + 1) = (1 - ρ) * xbar t + ν * adm t) (s t : ℕ) (hst : s ≤ t) :
    ν * ∑ k ∈ Finset.Ico s t, adm k ≤ x + ρ * x * ((t : ℝ) - s) := by
  have hnn : ∀ t, 0 ≤ xbar t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => rw [hstep]; nlinarith [mul_nonneg (sub_nonneg.mpr hρ1) ih, hadm t]
  have key : ∀ n, ν * ∑ k ∈ Finset.Ico s (s + n), adm k
      = xbar (s + n) - xbar s + ρ * ∑ k ∈ Finset.Ico s (s + n), xbar k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), mul_add, ih,
        hstep]
      ring
  obtain ⟨n, rfl⟩ : ∃ n, t = s + n := ⟨t - s, by omega⟩
  rw [key n]
  have hsum : ∑ k ∈ Finset.Ico s (s + n), xbar k ≤ x * n := by
    calc ∑ k ∈ Finset.Ico s (s + n), xbar k ≤ ∑ k ∈ Finset.Ico s (s + n), x :=
          Finset.sum_le_sum fun k _ => hx k
      _ = x * n := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp [mul_comm]
  have hc : ((s + n : ℕ) : ℝ) - s = n := by push_cast; ring
  rw [hc]
  nlinarith [hx (s + n), hnn s, mul_le_mul_of_nonneg_left hsum hρ0]

/-- **The gate of `Veil.Stock`, run, fits the leaky bucket.** For the gate run with `0 ≤ r_lo ≤ 1`, `g_hi > 0`,
nonnegative requests and `0 ≤ U0 ≤ sStar`, the exposure it admits over rounds `s + 1 … t` satisfies
`g_hi · Σ ≤ sStar + r_lo · sStar · (t − s)`. -/
theorem gate_run_arrival_curve (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (h0 : 0 ≤ r_lo) (h1 : r_lo ≤ 1)
    (hg : 0 < g_hi) (hreq : ∀ t, 0 ≤ req t) (hU0 : 0 ≤ U0) (hU0s : U0 ≤ sStar) (s t : ℕ) (hst : s ≤ t) :
    g_hi * ∑ k ∈ Finset.Ico s t, gateAdm r_lo g_hi sStar U0 req k ≤ sStar + r_lo * sStar * ((t : ℝ) - s) := by
  have hb := gateU_bounds r_lo g_hi sStar U0 req h0 h1 hg.le hreq hU0 hU0s
  refine gate_arrival_curve r_lo g_hi sStar h0 h1 hg (gateU r_lo g_hi sStar U0 req) (gateAdm r_lo g_hi sStar U0 req)
    hU0 (fun k => ?_) (fun t => (hb t).2) (gateU_succ r_lo g_hi sStar U0 req) s t hst
  simp only [gateAdm]; split_ifs; exacts [hreq (k + 1), le_rfl]

/-- **Lorden's delay gives the premise of Proposition 11.4(c) (Markov's inequality).** For an alarm round `N`
(measurable) and a change in round `τ`, if `E[(N − τ + 1)⁺] ≤ A` under a law `μ` (the law given the history before
the change, in Lorden's model), the chance that the alarm comes after round `τ + ℓ` is at most `A / (ℓ + 2)`, since
`(N − τ + 1)⁺ ≥ ℓ + 2` exactly then. The expectation is a lower Lebesgue integral, so no integrability is assumed. -/
theorem lorden_delay_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (hN : Measurable N)
    (τ ℓ : ℕ) (A : ℝ)
    (hA : ∫⁻ ω, ENNReal.ofReal (max ((N ω : ℝ) - τ + 1) 0) ∂μ ≤ ENNReal.ofReal A) :
    μ {ω | τ + ℓ < N ω} ≤ ENNReal.ofReal (A / ((ℓ : ℝ) + 2)) := by
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (max ((N ω : ℝ) - τ + 1) 0) with hf
  have hfm : AEMeasurable f μ := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact (((measurable_from_top.comp hN).sub_const _).add_const _).max measurable_const
  have hpos : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
  have hsub : {ω | τ + ℓ < N ω} ⊆ {ω | ENNReal.ofReal ((ℓ : ℝ) + 2) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((τ + ℓ + 1 : ℕ) : ℝ) ≤ N ω := by exact_mod_cast hω
    push_cast at this
    exact le_max_of_le_left (by linarith)
  have hne : ENNReal.ofReal ((ℓ : ℝ) + 2) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
  calc μ {ω | τ + ℓ < N ω} ≤ μ {ω | ENNReal.ofReal ((ℓ : ℝ) + 2) ≤ f ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂μ) / ENNReal.ofReal ((ℓ : ℝ) + 2) :=
        meas_ge_le_lintegral_div hfm hne ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A / ENNReal.ofReal ((ℓ : ℝ) + 2) := by gcongr
    _ = ENNReal.ofReal (A / ((ℓ : ℝ) + 2)) := by
        rcases le_or_gt A 0 with hA0 | hA0
        · rw [ENNReal.ofReal_of_nonpos hA0, ENNReal.zero_div,
            ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hA0 hpos.le)]
        · rw [ENNReal.ofReal_div_of_pos hpos]

/-! ### A stock's room shared by a common cap (Proposition 11.7) -/

/-- **The room keeps the upper stock below the threshold (Proposition 11.7(a)).** If each round admits a total
`e t` with `0 ≤ e t` and `g_hi · e t ≤ sStar − (1 − r_lo) · U t` (at most the round's room `E t`), the upper stock
`U (t+1) = (1 − r_lo) · U t + g_hi · e t` stays at most `sStar` from `U 0 ≤ sStar`; and a stock with recovery in
`[r_lo, 1]`, potency in `[0, g_hi]` and `0 ≤ S 0 ≤ U 0` satisfies `0 ≤ S t ≤ U t ≤ sStar` in every round. -/
theorem shared_keeps_below (S U r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hU : ∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hroom : ∀ t, g_hi * e t ≤ sStar - (1 - r_lo) * U t)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U 0) (hU0 : U 0 ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ U t ∧ U t ≤ sStar := by
  have htr := upper_tracks S U r g e r_lo g_hi hS hU hr hg he hS0 hSU
  have hnn := stock_nonneg S r g e hS (fun t => (hr t).2) (fun t => (hg t).1) he hS0
  intro t
  refine ⟨hnn t, htr t, ?_⟩
  cases t with
  | zero => exact hU0
  | succ t => rw [hU]; linarith [hroom t]

/-- **The room is at least the steady rate (Proposition 11.7(b), first part).** With `r_lo ≤ 1`, `g_hi > 0` and an
upper stock at most `sStar`, the round's room `(sStar − (1 − r_lo) · U) / g_hi` is at least `r_lo · sStar / g_hi`. -/
theorem room_ge (r_lo g_hi sStar U : ℝ) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) (hU : U ≤ sStar) :
    r_lo * sStar / g_hi ≤ (sStar - (1 - r_lo) * U) / g_hi := by
  refine div_le_div_of_nonneg_right ?_ hg.le
  nlinarith [mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hr1)]

/-- **The common level of the room (Proposition 11.7).** For demands `D p ≥ 0` and a room `E ≥ 0`, `θ` is the
common level when either it is the largest level at which `Σ_p min (D p) θ ≤ E`, or every demand fits
(`Σ_p D p ≤ E`) and `θ` is at least every demand. -/
def IsRoomLevel {ι : Type*} [Fintype ι] (D : ι → ℝ) (E θ : ℝ) : Prop :=
  (∑ p, min (D p) θ ≤ E ∧ ∀ θ', ∑ p, min (D p) θ' ≤ E → θ' ≤ θ) ∨ (∑ p, D p ≤ E ∧ ∀ p, D p ≤ θ)

/-- **The common level exists (Proposition 11.7).** For nonnegative demands and a nonnegative room there is a level
`θ` as `IsRoomLevel` asks, and what it admits fits the room. -/
theorem room_level_exists {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (E : ℝ) (hD : ∀ p, 0 ≤ D p)
    (hE : 0 ≤ E) : ∃ θ, IsRoomLevel D E θ ∧ ∑ p, min (D p) θ ≤ E := by
  classical
  set M := Finset.univ.sup' Finset.univ_nonempty D with hM
  have hDM : ∀ p, D p ≤ M := fun p => Finset.le_sup' D (Finset.mem_univ p)
  by_cases hfit : ∑ p, D p ≤ E
  · refine ⟨M, Or.inr ⟨hfit, hDM⟩, ?_⟩
    simpa [min_eq_left (hDM _)] using hfit
  · push Not at hfit
    set A := {θ : ℝ | ∑ p, min (D p) θ ≤ E} with hA
    have hcont : Continuous fun θ : ℝ => ∑ p, min (D p) θ := by fun_prop
    have hclosed : IsClosed A := isClosed_le hcont continuous_const
    have hne : A.Nonempty := ⟨0, by
      show ∑ p, min (D p) 0 ≤ E
      simp [min_eq_right (hD _), hE]⟩
    have hbdd : BddAbove A := ⟨M, fun θ hθ => by
      by_contra h
      push Not at h
      have : ∑ p, min (D p) θ = ∑ p, D p := Finset.sum_congr rfl fun p _ => min_eq_left (le_trans (hDM p) h.le)
      have hθ' : ∑ p, min (D p) θ ≤ E := hθ
      linarith⟩
    have hmem := hclosed.csSup_mem hne hbdd
    exact ⟨sSup A, Or.inl ⟨hmem, fun θ' h => le_csSup hbdd h⟩, hmem⟩

/-- **Each party's floor (Proposition 11.7(b)).** At the common level, each of `n ≥ 1` parties with nonnegative
demands is admitted at least `min (D p) (E / n)` (no sign premise is needed), whatever the others state. -/
theorem room_floor {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (E θ : ℝ)
    (hθ : IsRoomLevel D E θ) (p : ι) :
    min (D p) (E / Fintype.card ι) ≤ min (D p) θ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases hθ with ⟨_, hmax⟩ | ⟨_, hall⟩
  · refine min_le_min le_rfl (hmax _ ?_)
    calc ∑ q, min (D q) (E / Fintype.card ι) ≤ ∑ _q : ι, E / Fintype.card ι :=
          Finset.sum_le_sum fun q _ => min_le_right _ _
      _ = E := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  · rw [min_eq_left (hall p)]
    exact min_le_left _ _

/-- **The shared gate's floor in every round (Proposition 11.7(b)).** With `g_hi > 0`, an upper stock at
most `sStar`, `r_lo ≤ 1`, and the room `E = (sStar − (1 − r_lo) · U) / g_hi` shared at a common level, each of `n` parties with a
nonnegative demand receives at least `min (D p) (r_lo · sStar / (g_hi · n))`. -/
theorem shared_floor {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (r_lo g_hi sStar U θ : ℝ)
    (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) (hU : U ≤ sStar)
    (hθ : IsRoomLevel D ((sStar - (1 - r_lo) * U) / g_hi) θ) (p : ι) :
    min (D p) (r_lo * sStar / (g_hi * Fintype.card ι)) ≤ min (D p) θ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hroom := room_ge r_lo g_hi sStar U hr1 hg hU
  refine le_trans (min_le_min le_rfl ?_) (room_floor D _ θ hθ p)
  rw [← div_div]
  exact div_le_div_of_nonneg_right hroom hn.le

/-- **Lowering exposures keeps the plan's charge (Proposition 11.7(c)).** With `c ≥ 0` and `u p ≥ 0`, the charge
`c · Top_m(e) + Σ_p u p · e p` does not rise when every exposure is lowered; so giving each party the lesser of its
cap from the round's plan and its share of the room keeps the plan's charge within its allotment. -/
theorem charge_mono {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c a : ℝ) (u e e' : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p)
    (h : ∀ p, e' p ≤ e p) (hplan : c * Veil.topSum m e + ∑ p, u p * e p ≤ a) :
    c * Veil.topSum m e' + ∑ p, u p * e' p ≤ a := by
  have h1 := mul_le_mul_of_nonneg_left (Veil.topSum_mono m e' e h) hc
  have h2 : ∑ p, u p * e' p ≤ ∑ p, u p * e p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (hu p)
  linarith

/-- **The worked shared room (examples/stock_shares.out).** `sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20`; ten parties
state `1/25` and one states `x*/ν̄ + 1/100 = 1001/100`. From an empty upper stock the room is `10` and the common level
is `48/5` (the stating party gets `9.6`, the ten their full `1/25`); the upper stock then reaches `1`, the room is
`1/2` and the level `1/10` (the stating party gets `0.1`, the ten in full), and the upper stock stays `1`. Each of
the eleven is owed at least `r_lo · sStar / (g_hi · 11) = 1/22 ≈ 0.045`. -/
theorem worked_shared :
    let D : Fin 11 → ℝ := fun p => if (p : ℕ) < 10 then 1 / 25 else 1001 / 100
    IsRoomLevel D ((1 - (1 - 1 / 20) * 0) / (1 / 10)) (48 / 5) ∧
    (1 - 1 / 20) * 0 + 1 / 10 * ∑ p, min (D p) (48 / 5) = (1 : ℝ) ∧
    IsRoomLevel D ((1 - (1 - 1 / 20) * 1) / (1 / 10)) (1 / 10) ∧
    (1 - 1 / 20) * 1 + 1 / 10 * ∑ p, min (D p) (1 / 10) = (1 : ℝ) ∧
    (1 / 20 : ℝ) * 1 / (1 / 10 * 11) = 1 / 22 := by
  intro D
  have hsum : ∀ θ : ℝ, 1 / 25 ≤ θ → θ ≤ 1001 / 100 → ∑ p, min (D p) θ = 2 / 5 + θ := by
    intro θ h1 h2
    simp only [D, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [Fin.succ]
    rw [min_eq_left (show (25 : ℝ)⁻¹ ≤ θ by norm_num; linarith), min_eq_right h2]
    ring
  have hmono : ∀ θ : ℝ, 1 / 25 ≤ θ → ∑ p, min (D p) θ ≥ 2 / 5 + min θ (1001 / 100) := by
    intro θ h1
    simp only [D, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [Fin.succ]
    rw [min_eq_left (show (25 : ℝ)⁻¹ ≤ θ by norm_num; linarith), min_comm (1001 / 100 : ℝ) θ]
    linarith
  have hlev : ∀ E θ : ℝ, 1 / 25 ≤ θ → θ ≤ 1001 / 100 → 2 / 5 + θ = E → θ < 1001 / 100 →
      IsRoomLevel D E θ := by
    intro E θ h1 h2 hE hlt
    refine Or.inl ⟨by rw [hsum θ h1 h2]; linarith, fun θ' h' => ?_⟩
    by_contra hc
    push Not at hc
    have := hmono θ' (by linarith)
    rcases le_total θ' (1001 / 100) with h3 | h3
    · rw [min_eq_left h3] at this; linarith
    · rw [min_eq_right h3] at this; linarith
  refine ⟨hlev _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_,
    hlev _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, by norm_num⟩
  · rw [hsum _ (by norm_num) (by norm_num)]; norm_num
  · rw [hsum _ (by norm_num) (by norm_num)]; norm_num

end Misc

/-! ## Proposition 11.5: stocks that feed each other -/

section Coupled

open scoped BigOperators
open Filter Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weights of Proposition 11.5: the column sums of `N`, `w' = 1'N`. -/
def coupledW (N : Matrix ι ι ℝ) : ι → ℝ := fun j => ∑ i, N i j

/-- (helper) `N (1 − Abar) = 1` gives `N = 1 + N Abar` entrywise. -/
theorem coupled_N_eq (N Abar : Matrix ι ι ℝ) (hinv : N * (1 - Abar) = 1) (k j : ι) :
    N k j = (1 : Matrix ι ι ℝ) k j + ∑ i, N k i * Abar i j := by
  have h := congrFun (congrFun hinv k) j
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply] at h
  linarith

/-- **The weights (Proposition 11.5(a), first claim).** If `N (1 − Abar) = 1` with `N` and `Abar` nonnegative, the
weights `w' = 1'N` are at least `1`, and `w' Abar = w' − 1'`; so for every `ρ` with `ρ · w j ≤ 1` for all `j` (as
`ρ = 1 / max_i w_i` is), `w' Abar ≤ (1 − ρ) w'`. -/
theorem coupled_weights (N Abar : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (ρ : ℝ) (hρw : ∀ j, ρ * coupledW N j ≤ 1) :
    (∀ j, 1 ≤ coupledW N j) ∧ (∀ j, ∑ i, coupledW N i * Abar i j = coupledW N j - 1) ∧
    (∀ j, ∑ i, coupledW N i * Abar i j ≤ (1 - ρ) * coupledW N j) := by
  have hsum : ∀ j, ∑ i, coupledW N i * Abar i j = coupledW N j - 1 := by
    intro j
    simp only [coupledW, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ i, N k i * Abar i j = N k j - (1 : Matrix ι ι ℝ) k j := by
      intro k; rw [coupled_N_eq N Abar hinv k j]; ring
    simp only [this, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨fun j => ?_, hsum, fun j => ?_⟩
  · have hjj : 1 ≤ N j j := by
      rw [coupled_N_eq N Abar hinv j j, Matrix.one_apply_eq]
      have : 0 ≤ ∑ i, N j i * Abar i j := Finset.sum_nonneg fun i _ => mul_nonneg (hN j i) (hA i j)
      linarith
    have : N j j ≤ coupledW N j :=
      Finset.single_le_sum (f := fun i => N i j) (fun i _ => hN i j) (Finset.mem_univ j)
    linarith
  · rw [hsum j]; nlinarith [hρw j]

omit [DecidableEq ι] in
/-- (helper) One round of the weighted stock: with `X ≥ 0`, `0 ≤ A ≤ Abar`, `0 ≤ b ≤ bbar`, `e ≥ 0`, `w ≥ 0` and
`w' Abar ≤ (1 − ρ) w'`, `w' (A X + e b) ≤ (1 − ρ) w' X + (w' bbar) e`. -/
theorem coupled_step (w : ι → ℝ) (A Abar : Matrix ι ι ℝ) (b bbar X : ι → ℝ) (e ρ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Abar i j) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ bbar i)
    (he : 0 ≤ e) (hX : ∀ i, 0 ≤ X i) (hwA : ∀ j, ∑ i, w i * Abar i j ≤ (1 - ρ) * w j) :
    ∑ i, w i * (∑ j, A i j * X j + e * b i) ≤ (1 - ρ) * ∑ j, w j * X j + (∑ i, w i * bbar i) * e := by
  have h1 : ∑ i, w i * (∑ j, A i j * X j + e * b i) ≤ ∑ i, w i * (∑ j, Abar i j * X j + e * bbar i) := by
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply add_le_add
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).2 (hX j)
    · exact mul_le_mul_of_nonneg_left (hb i).2 he
  have h2 : ∑ i, w i * (∑ j, Abar i j * X j + e * bbar i) =
      ∑ j, (∑ i, w i * Abar i j) * X j + (∑ i, w i * bbar i) * e := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; ring
  have h3 : ∑ j, (∑ i, w i * Abar i j) * X j ≤ ∑ j, ((1 - ρ) * w j) * X j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwA j) (hX j)
  rw [Finset.mul_sum]
  have h4 : ∑ j, ((1 - ρ) * w j) * X j = ∑ j, (1 - ρ) * (w j * X j) :=
    Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Every stock below its threshold (Proposition 11.5(a)).** Let `N (1 − Abar) = 1` with `N, Abar ≥ 0`,
`w' = 1'N`, `0 ≤ ρ` with `ρ · w j ≤ 1` (e.g. `ρ = 1 / max_i w_i`), and `ystar ≤ w i · xstar i` for every `i` (e.g.
`ystar = min_i w_i x*_i`). Let the stocks follow `X (t + 1) i = Σ_j A t i j X t j + e t · b t i` with
`0 ≤ A t ≤ Abar`, `0 ≤ b t ≤ bbar`, `e t ≥ 0`, `X 0 ≥ 0`, and let the gate keep
`ȳ (t + 1) = (1 − ρ) ȳ t + (w' bbar) e t` from `w' X 0 ≤ ȳ 0 ≤ ystar`, admitting a positive exposure only if
`ȳ (t + 1) ≤ ystar`. Then on every path, in every round and for every stock,
`0 ≤ X t i ≤ w' X t / w i ≤ ȳ t / w i ≤ xstar i`, and `ȳ t ≤ ystar`. -/
theorem coupled_path [Nonempty ι] (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar : ι → ℝ) (e : ℕ → ℝ) (X : ℕ → ι → ℝ) (ybar : ℕ → ℝ) (ρ ystar : ℝ) (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (he : ∀ t, 0 ≤ e t) (hX0 : ∀ i, 0 ≤ X 0 i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + e t * b t i)
    (hy : ∀ t, ybar (t + 1) = (1 - ρ) * ybar t + (∑ i, coupledW N i * bbar i) * e t)
    (hy0 : ∑ i, coupledW N i * X 0 i ≤ ybar 0) (hstart : ybar 0 ≤ ystar)
    (hgate : ∀ t, 0 < e t → ybar (t + 1) ≤ ystar) (hys : ∀ i, ystar ≤ coupledW N i * xstar i) :
    ∀ t, ybar t ≤ ystar ∧ ∀ i, 0 ≤ X t i ∧ X t i ≤ (∑ j, coupledW N j * X t j) / coupledW N i ∧
      (∑ j, coupledW N j * X t j) / coupledW N i ≤ ybar t / coupledW N i ∧
      ybar t / coupledW N i ≤ xstar i := by
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA 0 i j).1 (hA 0 i j).2
  obtain ⟨hw1, -, hwA⟩ := coupled_weights N Abar hN hAbar hinv ρ hρw
  set w := coupledW N with hwdef
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw1 i)
  have hρ1 : ρ ≤ 1 := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    nlinarith [hρw j, hw1 j]
  have hXn : ∀ t i, 0 ≤ X t i := by
    intro t; induction t with
    | zero => exact hX0
    | succ t ih =>
      intro i; rw [hX t i]
      exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA t i j).1 (ih j))
        (mul_nonneg (he t) (hb t i).1)
  have htrack : ∀ t, ∑ j, w j * X t j ≤ ybar t := by
    intro t; induction t with
    | zero => exact hy0
    | succ t ih =>
      have hs := coupled_step w (A t) Abar (b t) bbar (X t) (e t) ρ hw0 (hA t) (hb t) (he t) (hXn t) hwA
      have heq : ∑ i, w i * X (t + 1) i = ∑ i, w i * (∑ j, A t i j * X t j + e t * b t i) :=
        Finset.sum_congr rfl fun i _ => by rw [hX t i]
      rw [heq, hy t]
      nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 - ρ)]
  have hynn : ∀ t, 0 ≤ ybar t := fun t =>
    le_trans (Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hXn t j)) (htrack t)
  have hyle : ∀ t, ybar t ≤ ystar := by
    intro t; induction t with
    | zero => exact hstart
    | succ t ih =>
      rcases lt_or_eq_of_le (he t) with hpos | hz
      · exact hgate t hpos
      · rw [hy t, ← hz, mul_zero, add_zero]
        nlinarith [hynn t]
  intro t
  refine ⟨hyle t, fun i => ⟨hXn t i, ?_, ?_, ?_⟩⟩
  · rw [le_div_iff₀ (by linarith [hw1 i])]
    have : w i * X t i ≤ ∑ j, w j * X t j :=
      Finset.single_le_sum (f := fun j => w j * X t j) (fun j _ => mul_nonneg (hw0 j) (hXn t j))
        (Finset.mem_univ i)
    linarith
  · exact div_le_div_of_nonneg_right (htrack t) (hw0 i)
  · rw [div_le_iff₀ (by linarith [hw1 i])]
    linarith [hyle t, hys i]

/-- The scalar gate on the weighted stock: from `y0`, round `t` (from `t` to `t + 1`) admits the request `req t`
when `(1 − ρ) ȳ + k · req t ≤ ystar`, and nothing otherwise; `coupledGateY` is the gate's `ȳ`. -/
noncomputable def coupledGateY (ρ k ystar y0 : ℝ) (req : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 =>
    if (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t ≤ ystar then
      (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t
    else (1 - ρ) * coupledGateY ρ k ystar y0 req t

/-- What the gate on the weighted stock admits in round `t`. -/
noncomputable def coupledGateAdm (ρ k ystar y0 : ℝ) (req : ℕ → ℝ) (t : ℕ) : ℝ :=
  if (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t ≤ ystar then req t else 0

/-- (helper) The gate's `ȳ` follows `(1 − ρ) ȳ + k · (what it admits)`. -/
theorem coupledGateY_succ (ρ k ystar y0 : ℝ) (req : ℕ → ℝ) (t : ℕ) :
    coupledGateY ρ k ystar y0 req (t + 1) =
      (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * coupledGateAdm ρ k ystar y0 req t := by
  simp only [coupledGateY, coupledGateAdm]; split_ifs <;> ring

/-- **The gate on the weighted stock, run (Proposition 11.5(a)).** For any nonnegative requests, the gate on
`ȳ` with `k = w' bbar` admits a nonnegative exposure, keeps `ȳ` within `ystar` whenever it admits a positive one,
and so, with the other premises of `coupled_path`, keeps every stock below its threshold on every path:
`0 ≤ X t i ≤ ȳ t / w i ≤ xstar i`. -/
theorem coupled_gate_run [Nonempty ι] (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar : ι → ℝ) (req : ℕ → ℝ) (X : ℕ → ι → ℝ) (ρ ystar y0 : ℝ) (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (hreq : ∀ t, 0 ≤ req t) (hX0 : ∀ i, 0 ≤ X 0 i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j +
      coupledGateAdm ρ (∑ i, coupledW N i * bbar i) ystar y0 req t * b t i)
    (hy0 : ∑ i, coupledW N i * X 0 i ≤ y0) (hstart : y0 ≤ ystar) (hys : ∀ i, ystar ≤ coupledW N i * xstar i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ coupledGateY ρ (∑ i, coupledW N i * bbar i) ystar y0 req t / coupledW N i ∧
      coupledGateY ρ (∑ i, coupledW N i * bbar i) ystar y0 req t / coupledW N i ≤ xstar i := by
  have he : ∀ t, 0 ≤ coupledGateAdm ρ (∑ i, coupledW N i * bbar i) ystar y0 req t := by
    intro t; simp only [coupledGateAdm]; split_ifs
    · exact hreq t
    · exact le_refl 0
  have hgate : ∀ t, 0 < coupledGateAdm ρ (∑ i, coupledW N i * bbar i) ystar y0 req t →
      coupledGateY ρ (∑ i, coupledW N i * bbar i) ystar y0 req (t + 1) ≤ ystar := by
    intro t hpos
    simp only [coupledGateAdm] at hpos
    split_ifs at hpos with h
    · simp only [coupledGateY, h, ↓reduceIte]
    · exact absurd hpos (lt_irrefl 0)
  have hp := coupled_path A Abar N b bbar _ X _ ρ ystar xstar hN hinv hρ0 hρw hA hb he hX0 hX
    (coupledGateY_succ ρ _ ystar y0 req) hy0 hstart hgate hys
  intro t i
  obtain ⟨-, h⟩ := hp t
  obtain ⟨h1, h2, h3, h4⟩ := h i
  exact ⟨h1, le_trans h2 h3, h4⟩

/-- **A constant exposure admitted forever (Proposition 11.5(a), last claim).** With `ρ ≤ 1`, `k ≥ 0`, a start
`0 ≤ y0 ≤ ystar` and a constant request `e ≥ 0` with `k · e ≤ ρ · ystar` (that is, `e ≤ ρ y* / (w' bbar)`), the
gate on the weighted stock admits `e` in every round. -/
theorem coupled_constant_admitted (ρ k ystar y0 e : ℝ) (hρ1 : ρ ≤ 1) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hy0 : 0 ≤ y0) (hstart : y0 ≤ ystar) (hke : k * e ≤ ρ * ystar) :
    ∀ t, coupledGateAdm ρ k ystar y0 (fun _ => e) t = e := by
  have hb : ∀ t, 0 ≤ coupledGateY ρ k ystar y0 (fun _ => e) t ∧
      coupledGateY ρ k ystar y0 (fun _ => e) t ≤ ystar := by
    intro t; induction t with
    | zero => exact ⟨hy0, hstart⟩
    | succ t ih =>
      have hc : (1 - ρ) * coupledGateY ρ k ystar y0 (fun _ => e) t + k * e ≤ ystar := by
        nlinarith [mul_le_mul_of_nonneg_left ih.2 (by linarith : (0:ℝ) ≤ 1 - ρ)]
      simp only [coupledGateY]
      split_ifs
      exact ⟨add_nonneg (mul_nonneg (by linarith) ih.1) (mul_nonneg hk he), hc⟩
  intro t
  have hc : (1 - ρ) * coupledGateY ρ k ystar y0 (fun _ => e) t + k * e ≤ ystar := by
    nlinarith [mul_le_mul_of_nonneg_left (hb t).2 (by linarith : (0:ℝ) ≤ 1 - ρ)]
  simp only [coupledGateAdm, hc, ↓reduceIte]

/-- **With the rates at their bounds the stocks tend to `N bbar e` (Proposition 11.5(b)).** Let `N (1 − Abar) = 1`
with `N, Abar ≥ 0`, `0 < ρ` with `ρ · w j ≤ 1`, and let the stocks follow `X (t + 1) = Abar X t + e · bbar` from
any start, with a constant exposure `e`. Writing `L = N (e · bbar)`, every stock is within
`(1 − ρ)^t · Σ_j w j |X 0 j − L j|` of `L` in round `t`, so `X t i → L i`. -/
theorem coupled_tends [Nonempty ι] (Abar N : Matrix ι ι ℝ) (bbar : ι → ℝ) (e ρ : ℝ) (X : ℕ → ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hX : ∀ t i, X (t + 1) i = ∑ j, Abar i j * X t j + e * bbar i) :
    (∀ t i, |X t i - ∑ k, N i k * (e * bbar k)| ≤
        (1 - ρ) ^ t * ∑ j, coupledW N j * |X 0 j - ∑ k, N j k * (e * bbar k)|) ∧
    ∀ i, Tendsto (fun t => X t i) atTop (𝓝 (∑ k, N i k * (e * bbar k))) := by
  obtain ⟨hw1, -, hwA⟩ := coupled_weights N Abar hN hA hinv ρ hρw
  set w := coupledW N with hwdef
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw1 i)
  have hρ1 : ρ ≤ 1 := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    nlinarith [hρw j, hw1 j]
  set v : ι → ℝ := fun k => e * bbar k with hv
  set L : ι → ℝ := fun i => ∑ k, N i k * v k with hL
  have hinv' : (1 - Abar) * N = 1 := (mul_eq_one_comm_of_card_eq ι ι ℝ rfl).mp hinv
  have hLfix : ∀ i, L i = ∑ j, Abar i j * L j + v i := by
    intro i
    have h := congrFun (congrArg (fun M => M *ᵥ v) hinv') i
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec] at h
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at h
    simp only [hL]
    linarith
  set Y : ℕ → ι → ℝ := fun t i => X t i - L i with hY
  have hYs : ∀ t i, Y (t + 1) i = ∑ j, Abar i j * Y t j := by
    intro t i
    simp only [hY, hX t i, mul_sub, Finset.sum_sub_distrib]
    rw [hLfix i]; ring
  have habs : ∀ t i, |Y (t + 1) i| ≤ ∑ j, Abar i j * |Y t j| := by
    intro t i
    rw [hYs t i]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hA i j)]
  have hW : ∀ t, ∑ j, w j * |Y t j| ≤ (1 - ρ) ^ t * ∑ j, w j * |Y 0 j| := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have h1 : ∑ i, w i * |Y (t + 1) i| ≤ ∑ i, w i * (∑ j, Abar i j * |Y t j|) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (habs t i) (hw0 i)
      have h2 : ∑ i, w i * (∑ j, Abar i j * |Y t j|) = ∑ j, (∑ i, w i * Abar i j) * |Y t j| := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have h3 : ∑ j, (∑ i, w i * Abar i j) * |Y t j| ≤ ∑ j, ((1 - ρ) * w j) * |Y t j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwA j) (abs_nonneg _)
      have h4 : ∑ j, ((1 - ρ) * w j) * |Y t j| = (1 - ρ) * ∑ j, w j * |Y t j| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 - ρ)]
  have hpt : ∀ t i, |Y t i| ≤ (1 - ρ) ^ t * ∑ j, w j * |Y 0 j| := by
    intro t i
    have h1 : |Y t i| ≤ w i * |Y t i| := by nlinarith [hw1 i, abs_nonneg (Y t i)]
    have h2 : w i * |Y t i| ≤ ∑ j, w j * |Y t j| :=
      Finset.single_le_sum (f := fun j => w j * |Y t j|) (fun j _ => mul_nonneg (hw0 j) (abs_nonneg _))
        (Finset.mem_univ i)
    linarith [hW t]
  refine ⟨hpt, fun i => ?_⟩
  have hlim : Tendsto (fun t : ℕ => (1 - ρ) ^ t * ∑ j, w j * |Y 0 j|) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ 1 - ρ) (by linarith : 1 - ρ < 1)
    simpa using this.mul_const (∑ j, w j * |Y 0 j|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun t => norm_nonneg _) (fun t => by
    simpa [Real.norm_eq_abs, hY, hL, hv] using hpt t i) hlim

/-- **No sound gate admits more (Proposition 11.5(b)).** Under the premises of `coupled_tends`, if
`(N bbar e)_i > xstar i` for some stock `i`, then the path with every rate at its bound and the constant exposure
`e` admitted in every round passes `xstar i` in some round; so no gate that keeps every path within the bounds below
the thresholds admits `e` forever. -/
theorem coupled_no_sound_gate [Nonempty ι] (Abar N : Matrix ι ι ℝ) (bbar : ι → ℝ) (e ρ : ℝ) (X : ℕ → ι → ℝ)
    (xstar : ι → ℝ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hX : ∀ t i, X (t + 1) i = ∑ j, Abar i j * X t j + e * bbar i)
    (hover : xstar i < ∑ k, N i k * (e * bbar k)) :
    ∃ t, xstar i < X t i := by
  have h := (coupled_tends Abar N bbar e ρ X hN hA hinv hρ0 hρw hX).2 i
  exact (h.eventually (lt_mem_nhds hover)).exists

/-! ### Part (c): modes certified one at a time -/

/-- The first mode of Proposition 11.5(c): rows `(0.95, 1)` and `(0, 0.95)`. -/
noncomputable def coupledM1 : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 1; 0, 19 / 20]

/-- The second mode of Proposition 11.5(c): rows `(0.95, 0)` and `(1, 0.95)`. -/
noncomputable def coupledM2 : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 0; 1, 19 / 20]

/-- The two modes alternated: round `t + 1` (from `t` to `t + 1`) uses the first mode when `t` is even. -/
noncomputable def coupledAlt (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := if t % 2 = 0 then coupledM1 else coupledM2

/-- (helper) A complex eigenvalue `μ` of the real 2 × 2 matrix `!![a, b; c, d]` is a root of
`μ² − (a + d) μ + (a d − b c)`. -/
theorem coupled_eig2 (a b c d : ℝ) (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v) :
    μ ^ 2 - ((a : ℂ) + d) * μ + ((a : ℂ) * d - (b : ℂ) * c) = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_contra hP
  have e1 : (μ ^ 2 - ((a : ℂ) + d) * μ + ((a : ℂ) * d - (b : ℂ) * c)) * v 1 = 0 := by
    linear_combination (-(μ - (a : ℂ))) * h1 + (-(c : ℂ)) * h0
  have e0 : (μ ^ 2 - ((a : ℂ) + d) * μ + ((a : ℂ) * d - (b : ℂ) * c)) * v 0 = 0 := by
    linear_combination (-(μ - (d : ℂ))) * h0 + (-(b : ℂ)) * h1
  have v0 : v 0 = 0 := (mul_eq_zero.mp e0).resolve_left hP
  have v1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left hP
  exact hv (funext fun i => by fin_cases i <;> simp [v0, v1])

/-- **Each mode is stable alone (Proposition 11.5(c)).** Every complex eigenvalue of either mode is `19/20`, and
`19/20` is an eigenvalue of each: their spectral radii are `0.95`. -/
theorem coupled_modes_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → coupledM1.map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v → μ = 19 / 20) ∧
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → coupledM2.map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v → μ = 19 / 20) ∧
    coupledM1 *ᵥ ![1, 0] = (19 / 20 : ℝ) • ![1, 0] ∧ coupledM2 *ᵥ ![0, 1] = (19 / 20 : ℝ) • ![0, 1] := by
  refine ⟨fun μ v hv h => ?_, fun μ v hv h => ?_, ?_, ?_⟩
  · have := coupled_eig2 (19 / 20) 1 0 (19 / 20) μ v hv h
    have h2 : (μ - 19 / 20) ^ 2 = 0 := by push_cast at this; linear_combination this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linear_combination this
  · have := coupled_eig2 (19 / 20) 0 1 (19 / 20) μ v hv h
    have h2 : (μ - 19 / 20) ^ 2 = 0 := by push_cast at this; linear_combination this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linear_combination this
  · ext i; fin_cases i <;> simp [coupledM1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [coupledM2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The entrywise upper matrix of the two modes (Proposition 11.5(c), prose).** `!![0.95, 1; 1, 0.95]` has every
complex eigenvalue of modulus at most `39/20`, and `39/20` is an eigenvalue (eigenvector `(1, 1)`): its spectral
radius is `1.95`. -/
theorem coupled_upper_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (!![19 / 20, 1; 1, 19 / 20] : Matrix (Fin 2) (Fin 2) ℝ).map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v →
      ‖μ‖ ≤ 39 / 20) ∧
    (!![19 / 20, 1; 1, 19 / 20] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] = (39 / 20 : ℝ) • ![1, 1] := by
  refine ⟨fun μ v hv h => ?_, ?_⟩
  · have := coupled_eig2 (19 / 20) 1 1 (19 / 20) μ v hv h
    have hf : (μ - 39 / 20) * (μ + 1 / 20) = 0 := by push_cast at this; linear_combination this
    rcases mul_eq_zero.mp hf with h1 | h1
    · rw [sub_eq_zero.mp h1]; norm_num [Complex.norm_real]
    · rw [eq_neg_of_add_eq_zero_left h1]; norm_num [Complex.norm_real]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The product of two rounds, the first mode then the second: `M2 · M1`. -/
theorem coupled_product : coupledM2 * coupledM1 = !![361 / 400, 19 / 20; 19 / 20, 761 / 400] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coupledM1, coupledM2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The largest eigenvalue of `M2 · M1`: `(561/200 + √4.61) / 2`. -/
noncomputable def coupledRadius : ℝ := (561 / 200 + Real.sqrt (461 / 100)) / 2

/-- **Alternating the modes (Proposition 11.5(c)).** The product of two rounds, `M2 · M1`, has every complex
eigenvalue of modulus at most `r = (561/200 + √4.61)/2`, and `r` is an eigenvalue with eigenvector
`(19/20, r − 361/400)`, so `r` is its spectral radius; and `2.4755 ≤ r < 2.4765` (the paper's `2.476`). -/
theorem coupled_product_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → (coupledM2 * coupledM1).map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v →
      ‖μ‖ ≤ coupledRadius) ∧
    (coupledM2 * coupledM1) *ᵥ ![19 / 20, coupledRadius - 361 / 400] =
      coupledRadius • ![19 / 20, coupledRadius - 361 / 400] ∧
    (24755 / 10000 : ℝ) ≤ coupledRadius ∧ coupledRadius < 24765 / 10000 := by
  set s := Real.sqrt (461 / 100) with hs
  have hs2 : s ^ 2 = 461 / 100 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hslo : (2146 / 1000 : ℝ) ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; norm_num
  have hshi : s < 2148 / 1000 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨fun μ v hv h => ?_, ?_, ?_, ?_⟩
  · rw [coupled_product] at h
    have := coupled_eig2 (361 / 400) (19 / 20) (19 / 20) (761 / 400) μ v hv h
    have hf : (μ - (((561 / 200 + s) / 2 : ℝ) : ℂ)) * (μ - (((561 / 200 - s) / 2 : ℝ) : ℂ)) = 0 := by
      have hs2c : ((s : ℂ)) ^ 2 = 461 / 100 := by
        have e : ((s : ℂ)) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [e, hs2]; push_cast; ring
      push_cast at this ⊢
      linear_combination this + (-1 / 4 : ℂ) * hs2c
    rcases mul_eq_zero.mp hf with h1 | h1
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp [coupledRadius, hs]
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      simp only [coupledRadius, ← hs]; linarith
  · rw [coupled_product]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coupledRadius, ← hs]
    · ring
    · nlinarith [hs2]
  · simp only [coupledRadius, ← hs]; linarith
  · simp only [coupledRadius, ← hs]; linarith

/-- **Alternation grows the stock without bound (Proposition 11.5(c)).** For any path alternating the two modes
(round `t + 1` applies the first mode when `t` is even, the second otherwise), with no exposure, from a start at
least `c · (1, 2)` with `c ≥ 0`, the stock after `2k` rounds is at least `c · 2^k · (1, 2)`. -/
theorem coupled_alternation_grows (X : ℕ → Fin 2 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hX : ∀ t i, X (t + 1) i = ∑ j, coupledAlt t i j * X t j) (h0 : c ≤ X 0 0 ∧ 2 * c ≤ X 0 1) :
    ∀ k, c * 2 ^ k ≤ X (2 * k) 0 ∧ 2 * (c * 2 ^ k) ≤ X (2 * k) 1 := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hm1 : coupledAlt (2 * k) = coupledM1 := by simp [coupledAlt]
    have hm2 : coupledAlt (2 * k + 1) = coupledM2 := by simp [coupledAlt, Nat.add_mod]
    have ha0 := hX (2 * k) 0
    have ha1 := hX (2 * k) 1
    have hb0 := hX (2 * k + 1) 0
    have hb1 := hX (2 * k + 1) 1
    rw [hm1] at ha0 ha1
    rw [hm2] at hb0 hb1
    simp [coupledM1, coupledM2, Fin.sum_univ_two] at ha0 ha1 hb0 hb1
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, hb0, hb1, ha0, ha1]
    have hp : 0 ≤ c * 2 ^ k := by positivity
    rw [pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- **The alternated stock after 20 rounds (Proposition 11.5, prose).** From `(1/100, 0)` with no exposure,
alternating the two modes (the first in odd rounds) gives after `20` rounds a stock in `[23.13, 23.14) × [38.32, 38.33)`
(the paper's `(23.1, 38.3)`), the exact values being
`242607157408884603277997293601 / 10485760000000000000000000000` and
`2009228447766144578102849379 / 52428800000000000000000000`. -/
theorem worked_coupled_alternation (X : ℕ → Fin 2 → ℝ)
    (hX : ∀ t i, X (t + 1) i = ∑ j, coupledAlt t i j * X t j) (h0 : X 0 0 = 1 / 100 ∧ X 0 1 = 0) :
    X 20 0 = 242607157408884603277997293601 / 10485760000000000000000000000 ∧
    X 20 1 = 2009228447766144578102849379 / 52428800000000000000000000 ∧
    (2313 / 100 : ℝ) ≤ X 20 0 ∧ X 20 0 < 2314 / 100 ∧ (3832 / 100 : ℝ) ≤ X 20 1 ∧ X 20 1 < 3833 / 100 := by
  have h1 : X 1 0 = 19/2000 ∧ X 1 1 = 0 := by
    have hm : coupledAlt 0 = coupledM1 := by simp [coupledAlt]
    rw [hX 0 0, hX 0 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h0.1, h0.2]
    norm_num
  have h2 : X 2 0 = 361/40000 ∧ X 2 1 = 19/2000 := by
    have hm : coupledAlt 1 = coupledM2 := by simp [coupledAlt]
    rw [hX 1 0, hX 1 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h1.1, h1.2]
    norm_num
  have h3 : X 3 0 = 14459/800000 ∧ X 3 1 = 361/40000 := by
    have hm : coupledAlt 2 = coupledM1 := by simp [coupledAlt]
    rw [hX 2 0, hX 2 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h2.1, h2.2]
    norm_num
  have h4 : X 4 0 = 274721/16000000 ∧ X 4 1 = 10659/400000 := by
    have hm : coupledAlt 3 = coupledM2 := by simp [coupledAlt]
    rw [hX 3 0, hX 3 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h3.1, h3.2]
    norm_num
  have h5 : X 5 0 = 13746899/320000000 ∧ X 5 1 = 202521/8000000 := by
    have hm : coupledAlt 4 = coupledM1 := by simp [coupledAlt]
    rw [hX 4 0, hX 4 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h4.1, h4.2]
    norm_num
  have h6 : X 6 0 = 261191081/6400000000 ∧ X 6 1 = 21442697/320000000 := by
    have hm : coupledAlt 5 = coupledM2 := by simp [coupledAlt]
    rw [hX 5 0, hX 5 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h5.1, h5.2]
    norm_num
  have h7 : X 7 0 = 13539709339/128000000000 ∧ X 7 1 = 407411243/6400000000 := by
    have hm : coupledAlt 6 = coupledM1 := by simp [coupledAlt]
    rw [hX 6 0, hX 6 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h6.1, h6.2]
    norm_num
  have h8 : X 8 0 = 257254477441/2560000000000 ∧ X 8 1 = 5320130739/32000000000 := by
    have hm : coupledAlt 7 = coupledM2 := by simp [coupledAlt]
    rw [hX 7 0, hX 7 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h7.1, h7.2]
    norm_num
  have h9 : X 9 0 = 13400044253779/51200000000000 ∧ X 9 1 = 101082484041/640000000000 := by
    have hm : coupledAlt 8 = coupledM1 := by simp [coupledAlt]
    rw [hX 8 0, hX 8 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h8.1, h8.2]
    norm_num
  have h10 : X 10 0 = 254600840821801/1024000000000000 ∧ X 10 1 = 4216462608179/10240000000000 := by
    have hm : coupledAlt 9 = coupledM2 := by simp [coupledAlt]
    rw [hX 9 0, hX 9 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h9.1, h9.2]
    norm_num
  have h11 : X 11 0 = 13270341191972219/20480000000000000 ∧ X 11 1 = 80112789555401/204800000000000 := by
    have hm : coupledAlt 10 = coupledM1 := by simp [coupledAlt]
    rw [hX 10 0, hX 10 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h10.1, h10.2]
    norm_num
  have h12 : X 12 0 = 252136482647472161/409600000000000000 ∧ X 12 1 = 10440528099867657/10240000000000000 := by
    have hm : coupledAlt 11 = coupledM2 := by simp [coupledAlt]
    rw [hX 11 0, hX 11 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h11.1, h11.2]
    norm_num
  have h13 : X 13 0 = 13143015650196096659/8192000000000000000 ∧ X 13 1 = 198370033897485483/204800000000000000 := by
    have hm : coupledAlt 12 = coupledM1 := by simp [coupledAlt]
    rw [hX 12 0, hX 12 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h12.1, h12.2]
    norm_num
  have h14 : X 14 0 = 249717297353725836521/163840000000000000000 ∧ X 14 1 = 20681076938300545013/8192000000000000000 := by
    have hm : coupledAlt 13 = coupledM2 := by simp [coupledAlt]
    rw [hX 13 0, hX 13 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h13.1, h13.2]
    norm_num
  have h15 : X 15 0 = 13017059425041008899099/3276800000000000000000 ∧ X 15 1 = 392940461827710355247/163840000000000000000 := by
    have hm : coupledAlt 14 = coupledM1 := by simp [coupledAlt]
    rw [hX 14 0, hX 14 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h14.1, h14.2]
    norm_num
  have h16 : X 16 0 = 247324129075779169082881/65536000000000000000000 ∧ X 16 1 = 2560366024970938206099/409600000000000000000 := by
    have hm : coupledAlt 15 = coupledM2 := by simp [coupledAlt]
    rw [hX 15 0, hX 15 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h15.1, h15.2]
    norm_num
  have h17 : X 17 0 = 12892329732346806472091539/1310720000000000000000000 ∧ X 17 1 = 48646954474447825915881/8192000000000000000000 := by
    have hm : coupledAlt 16 = coupledM1 := by simp [coupledAlt]
    rw [hX 16 0, hX 16 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h16.1, h16.2]
    norm_num
  have h18 : X 18 0 = 244954264914589322969739241/26214400000000000000000000 ∧ X 18 1 = 20286666812462876011305451/1310720000000000000000000 := by
    have hm : coupledAlt 17 = coupledM2 := by simp [coupledAlt]
    rw [hX 17 0, hX 17 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h17.1, h17.2]
    norm_num
  have h19 : X 19 0 = 12768797758362347540947225979/524288000000000000000000000 ∧ X 19 1 = 385446669436794644214803569/26214400000000000000000000 := by
    have hm : coupledAlt 18 = coupledM1 := by simp [coupledAlt]
    rw [hX 18 0, hX 18 1, hm]
    simp [Fin.sum_univ_two, coupledM1, h18.1, h18.2]
    norm_num
  have h20 : X 20 0 = 242607157408884603277997293601/10485760000000000000000000000 ∧ X 20 1 = 2009228447766144578102849379/52428800000000000000000000 := by
    have hm : coupledAlt 19 = coupledM2 := by simp [coupledAlt]
    rw [hX 19 0, hX 19 1, hm]
    simp [Fin.sum_univ_two, coupledM2, h19.1, h19.2]
    norm_num
  rw [h20.1, h20.2]
  norm_num

/-! ### The worked example of Proposition 11.5 -/

/-- The example's upper matrix: recovery `1/20` for each stock, feeding up to `1/50` each way. -/
noncomputable def coupledAbarEx : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 1 / 50; 1 / 50, 19 / 20]

/-- The example's `N = (1 − Abar)⁻¹`. -/
noncomputable def coupledNEx : Matrix (Fin 2) (Fin 2) ℝ := !![500 / 21, 200 / 21; 200 / 21, 500 / 21]

/-- The example's potency bound: exposure adds `1/10` to the first stock and nothing to the second. -/
noncomputable def coupledBEx : Fin 2 → ℝ := ![1 / 10, 0]

/-- The example's thresholds `1` and `1/2`. -/
noncomputable def coupledXEx : Fin 2 → ℝ := ![1, 1 / 2]

/-- **The worked example (Proposition 11.5, examples/coupled_stocks.py).** `N` is the nonnegative inverse of
`1 − Abar`; the weights are `(100/3, 100/3)`, so `ρ = 3/100` (`ρ · w j = 1`); `y* = min_i w_i x*_i = 50/3` (attained
at the second stock); `w' bbar = 10/3`; the weighted gate sustains `ρ y* / (w' bbar) = 3/20 = 0.15` a round;
`N bbar = (50/21, 20/21)`, so a constant exposure `e ≥ 0` has `N bbar e ≤ x*` exactly when `e ≤ 21/50 = 0.42`; at
`e = 1/2` the stocks tend to `(25/21, 10/21)`, the first above its threshold `1` (`1.19 ≤ 25/21 < 1.195`); and the
first stock gated alone by Proposition 11.4 (recovery `1/20`, potency `1/10`, threshold `1`) admits
`(1/20) · 1 / (1/10) = 1/2` a round. -/
theorem worked_coupled_example :
    coupledNEx * (1 - coupledAbarEx) = 1 ∧ (∀ i j, 0 ≤ coupledNEx i j) ∧ (∀ i j, 0 ≤ coupledAbarEx i j) ∧
    (∀ j, coupledW coupledNEx j = 100 / 3) ∧ (∀ j, (3 / 100 : ℝ) * coupledW coupledNEx j = 1) ∧
    (∀ i, (50 / 3 : ℝ) ≤ coupledW coupledNEx i * coupledXEx i) ∧ coupledW coupledNEx 1 * coupledXEx 1 = 50 / 3 ∧
    ∑ i, coupledW coupledNEx i * coupledBEx i = 10 / 3 ∧
    (3 / 100 : ℝ) * (50 / 3) / (10 / 3) = 3 / 20 ∧
    (∑ k, coupledNEx 0 k * coupledBEx k = 50 / 21 ∧ ∑ k, coupledNEx 1 k * coupledBEx k = 20 / 21) ∧
    (∀ e : ℝ, 0 ≤ e → ((∀ i, ∑ k, coupledNEx i k * (e * coupledBEx k) ≤ coupledXEx i) ↔ e ≤ 21 / 50)) ∧
    (∑ k, coupledNEx 0 k * (1 / 2 * coupledBEx k) = 25 / 21 ∧
      ∑ k, coupledNEx 1 k * (1 / 2 * coupledBEx k) = 10 / 21) ∧
    (1 : ℝ) < 25 / 21 ∧ (119 / 100 : ℝ) ≤ 25 / 21 ∧ (25 / 21 : ℝ) < 1195 / 1000 ∧
    (1 / 20 : ℝ) * 1 / (1 / 10) = 1 / 2 := by
  have hw : ∀ j, coupledW coupledNEx j = 100 / 3 := by
    intro j; fin_cases j <;> simp [coupledW, coupledNEx, Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, ?_, ?_, hw, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledNEx, coupledAbarEx, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [coupledNEx] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [coupledAbarEx] <;> norm_num
  · intro j; rw [hw]; norm_num
  · intro i; rw [hw]; fin_cases i <;> simp [coupledXEx] <;> norm_num
  · rw [hw]; simp [coupledXEx]; norm_num
  · simp only [Fin.sum_univ_two, hw]; simp [coupledBEx]; norm_num
  · constructor <;> simp [coupledNEx, coupledBEx, Fin.sum_univ_two] <;> norm_num
  · intro e he
    simp only [Fin.forall_fin_two, Fin.sum_univ_two]
    simp [coupledNEx, coupledBEx, coupledXEx]
    constructor
    · intro h; linarith [h.1]
    · intro h; constructor <;> linarith
  · constructor <;> simp [coupledNEx, coupledBEx, Fin.sum_univ_two] <;> norm_num

/-- **The example's gate sustains `0.15` and no sound gate more than `0.42` (Proposition 11.5(a)–(b)).** In the
worked example, the weighted gate with `ρ = 3/100`, `k = w' bbar = 10/3` and `y* = 50/3` admits a constant request
`3/20` in every round from any start `0 ≤ y0 ≤ 50/3`; and for any constant exposure `e > 21/50`, the path with
every rate at its bound passes the first stock's threshold `1` in some round, from any start. -/
theorem worked_coupled_rates :
    (∀ y0 : ℝ, 0 ≤ y0 → y0 ≤ 50 / 3 → ∀ t,
      coupledGateAdm (3 / 100) (10 / 3) (50 / 3) y0 (fun _ => 3 / 20) t = 3 / 20) ∧
    (∀ (e : ℝ) (X : ℕ → Fin 2 → ℝ), 21 / 50 < e →
      (∀ t i, X (t + 1) i = ∑ j, coupledAbarEx i j * X t j + e * coupledBEx i) →
      ∃ t, coupledXEx 0 < X t 0) := by
  obtain ⟨hinv, hN, hA, hw, hρw, -⟩ := worked_coupled_example
  refine ⟨fun y0 h0 h1 => coupled_constant_admitted (3 / 100) (10 / 3) (50 / 3) y0 (3 / 20)
    (by norm_num) (by norm_num) (by norm_num) h0 h1 (by norm_num), fun e X he hX => ?_⟩
  refine coupled_no_sound_gate coupledAbarEx coupledNEx coupledBEx e (3 / 100) X coupledXEx 0 hN hA hinv
    (by norm_num) (fun j => le_of_eq (hρw j)) hX ?_
  simp [coupledNEx, coupledBEx, coupledXEx, Fin.sum_univ_two]
  linarith

end Coupled

/-! ## Proposition 11.6: a stock bounded only in mean -/

section Mean

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators unitInterval

/-- (helper) The factors after round `t` through round `T`: `∏_{u = t+1}^{T} (1 − c u / xs)`. -/
noncomputable def meanPi (c : ℕ → ℝ) (xs : ℝ) (T t : ℕ) : ℝ :=
  ∏ u ∈ Finset.range (T - t), (1 - c (t + 1 + u) / xs)

/-- (helper) `meanPi` at the horizon. -/
theorem meanPi_self (c : ℕ → ℝ) (xs : ℝ) (T : ℕ) : meanPi c xs T T = 1 := by
  simp [meanPi]

/-- (helper) One factor peeled off. -/
theorem meanPi_succ (c : ℕ → ℝ) (xs : ℝ) (T t : ℕ) (ht : t < T) :
    meanPi c xs T t = (1 - c (t + 1) / xs) * meanPi c xs T (t + 1) := by
  unfold meanPi
  rw [show T - t = (T - (t + 1)) + 1 by omega, Finset.prod_range_succ', mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun k _ => by rw [show t + 1 + (k + 1) = t + 1 + 1 + k by omega])

/-- (helper) `meanPi` lies in `[0, 1]` when every factor does. -/
theorem meanPi_bounds (c : ℕ → ℝ) (xs : ℝ) (hxs : 0 < xs) (hc : ∀ u, 0 ≤ c u ∧ c u ≤ xs) (T t : ℕ) :
    0 ≤ meanPi c xs T t ∧ meanPi c xs T t ≤ 1 := by
  have h : ∀ u, 0 ≤ 1 - c u / xs ∧ 1 - c u / xs ≤ 1 := fun u => by
    have h1 : c u / xs ≤ 1 := (div_le_one hxs).2 (hc u).2
    have h2 : 0 ≤ c u / xs := div_nonneg (hc u).1 hxs.le
    constructor <;> linarith
  exact ⟨Finset.prod_nonneg fun u _ => (h _).1, Finset.prod_le_one₀ (fun u _ => (h _).1) (fun u _ => (h _).2)⟩

/-- (helper) A product over rounds `1 … T` as a product over `range T`. -/
theorem mean_prod_Icc_one (f : ℕ → ℝ) (T : ℕ) : ∏ t ∈ Finset.Icc 1 T, f t = ∏ t ∈ Finset.range T, f (t + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- (helper) `meanPi` from round `0` is the product over rounds `1 … T`. -/
theorem meanPi_zero (c : ℕ → ℝ) (xs : ℝ) (T : ℕ) :
    meanPi c xs T 0 = ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := by
  rw [mean_prod_Icc_one]
  unfold meanPi
  simp only [Nat.sub_zero]
  exact Finset.prod_congr rfl (fun k _ => by rw [show 0 + 1 + k = k + 1 by omega])

/-- (helper) The paths alive at round `t`: below `xs` in every round through `t`. -/
def meanAlive {Ω : Type*} (X : ℕ → Ω → ℝ) (xs : ℝ) (t : ℕ) : Set Ω := {ω | ∀ s ≤ t, X s ω < xs}

/-- (helper) Alive at `t + 1` is alive at `t` and below `xs` at `t + 1`. -/
theorem meanAlive_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (xs : ℝ) (t : ℕ) :
    meanAlive X xs (t + 1) = meanAlive X xs t ∩ {ω | X (t + 1) ω < xs} := by
  ext ω
  simp only [meanAlive, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h; exact ⟨fun s hs => h s (by omega), h (t + 1) le_rfl⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact h1 s (by omega)
    · rw [show s = t + 1 by omega]; exact h2

/-- (helper) Being alive at `t` is an event of the history through `t`. -/
theorem meanAlive_meas {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (xs : ℝ)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (t : ℕ) : MeasurableSet[ℱ t] (meanAlive X xs t) := by
  induction t with
  | zero =>
    have : meanAlive X xs 0 = X 0 ⁻¹' Set.Iio xs := by
      ext ω; simp [meanAlive]
    rw [this]; exact (hadapt 0).measurable measurableSet_Iio
  | succ t ih =>
    rw [meanAlive_succ]
    exact MeasurableSet.inter (ℱ.mono (Nat.le_succ t) _ ih) ((hadapt (t + 1)).measurable measurableSet_Iio)

/-- (helper) The killed potential of the proof: `1` once the stock has reached `xs`, else
`(1 − π_t) + (π_t / xs) · X_t`. -/
noncomputable def meanZ {Ω : Type*} (X : ℕ → Ω → ℝ) (xs : ℝ) (c : ℕ → ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  (meanAlive X xs t)ᶜ.indicator (fun _ => (1 : ℝ)) ω +
    (meanAlive X xs t).indicator (fun ω => (1 - meanPi c xs T t) + (meanPi c xs T t / xs) * X t ω) ω

/-- (helper) Integral of a function of the form of `meanZ`. -/
theorem meanZform_integral {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set Ω) (hB : MeasurableSet B) (Y : Ω → ℝ) (hY : Integrable Y μ) (a b : ℝ) :
    Integrable (fun ω => Bᶜ.indicator (fun _ => (1 : ℝ)) ω + B.indicator (fun ω => a + b * Y ω) ω) μ ∧
    ∫ ω, (Bᶜ.indicator (fun _ => (1 : ℝ)) ω + B.indicator (fun ω => a + b * Y ω) ω) ∂μ =
      μ.real Bᶜ + a * μ.real B + b * ∫ ω in B, Y ω ∂μ := by
  have i1 : Integrable (Bᶜ.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hB.compl
  have i2 : Integrable (fun ω => a + b * Y ω) μ := (integrable_const a).add (hY.const_mul b)
  have i3 : Integrable (B.indicator (fun ω => a + b * Y ω)) μ := i2.indicator hB
  refine ⟨i1.add i3, ?_⟩
  rw [integral_add i1 i3, integral_indicator hB.compl, integral_indicator hB, setIntegral_const,
    integral_add (integrable_const a).integrableOn (hY.const_mul b).integrableOn, setIntegral_const,
    integral_const_mul]
  simp [smul_eq_mul]
  ring

/-- (helper) The potential of the next round is at most the potential computed on the paths alive now. -/
theorem meanZ_le_step {Ω : Type*} (B B' : Set Ω) (hBB : B' ⊆ B) (Y : Ω → ℝ) (xs p : ℝ) (hxs : 0 < xs)
    (hp : 0 ≤ p) (hY : ∀ ω, ω ∈ B → ω ∉ B' → xs ≤ Y ω) (ω : Ω) :
    B'ᶜ.indicator (fun _ => (1 : ℝ)) ω + B'.indicator (fun ω => (1 - p) + p / xs * Y ω) ω ≤
      Bᶜ.indicator (fun _ => (1 : ℝ)) ω + B.indicator (fun ω => (1 - p) + p / xs * Y ω) ω := by
  by_cases h1 : ω ∈ B'
  · have h2 : ω ∈ B := hBB h1
    rw [Set.indicator_of_notMem (show ω ∉ B'ᶜ from fun h => h h1), Set.indicator_of_mem h1,
      Set.indicator_of_notMem (show ω ∉ Bᶜ from fun h => h h2), Set.indicator_of_mem h2]
  · by_cases h2 : ω ∈ B
    · rw [Set.indicator_of_mem (show ω ∈ B'ᶜ from h1), Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (show ω ∉ Bᶜ from fun h => h h2), Set.indicator_of_mem h2]
      have hx := hY ω h2 h1
      have : p / xs * xs ≤ p / xs * Y ω := mul_le_mul_of_nonneg_left hx (div_nonneg hp hxs.le)
      rw [div_mul_cancel₀ _ hxs.ne'] at this
      linarith
    · rw [Set.indicator_of_mem (show ω ∈ B'ᶜ from h1), Set.indicator_of_notMem h1,
        Set.indicator_of_mem (show ω ∈ Bᶜ from h2), Set.indicator_of_notMem h2]

/-- **A stock bounded only in mean, finite horizon (Proposition 11.6(a)).** On a probability space with a
filtration `ℱ`, let the stock `X t ≥ 0` be adapted and integrable, let `xs > 0`, `0 ≤ ρ ≤ 1`, and let the
increments `c t` (the paper's `ν̄ ē_t`, for round `t ≥ 1`) satisfy `0 ≤ c t ≤ ρ · xs`. If, given every past, the
next stock is at most `(1 − ρ) X_t + c_{t+1}` in mean, stated as `∫_A X_{t+1} ≤ ∫_A ((1 − ρ) X_t + c_{t+1})` for every
event `A` of the history through `t`, then for every horizon `T` the chance that the stock reaches `xs` in some
round `t ≤ T` is at most `1 − (1 − E[X_0]/xs) · ∏_{t=1}^{T} (1 − c_t/xs)`, and that is at most
`E[X_0]/xs + Σ_{t=1}^{T} c_t/xs`. -/
theorem mean_cross_le {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ) (T : ℕ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hstep : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫ ω in A, X (t + 1) ω ∂μ ≤ ∫ ω in A, ((1 - ρ) * X t ω + c (t + 1)) ∂μ) :
    μ.real {ω | ∃ t ≤ T, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤
        (∫ ω, X 0 ω ∂μ) / xs + ∑ t ∈ Finset.Icc 1 T, c t / xs := by
  have hcx : ∀ u, 0 ≤ c u ∧ c u ≤ xs := fun u => ⟨(hc u).1, le_trans (hc u).2 (by nlinarith)⟩
  have hπ := meanPi_bounds c xs hxs hcx T
  set π := meanPi c xs T with hπdef
  have hAm : ∀ t, MeasurableSet (meanAlive X xs t) := fun t => ℱ.le t _ (meanAlive_meas ℱ X xs hadapt t)
  have hZ : ∀ t, Integrable (meanZ X xs c T t) μ ∧
      ∫ ω, meanZ X xs c T t ω ∂μ = μ.real (meanAlive X xs t)ᶜ + (1 - π t) * μ.real (meanAlive X xs t) +
        (π t / xs) * ∫ ω in meanAlive X xs t, X t ω ∂μ := fun t =>
    meanZform_integral μ _ (hAm t) (X t) (hint t) (1 - π t) (π t / xs)
  -- one round: the potential does not rise in mean
  have hdec : ∀ t, t < T → ∫ ω, meanZ X xs c T (t + 1) ω ∂μ ≤ ∫ ω, meanZ X xs c T t ω ∂μ := by
    intro t ht
    set A := meanAlive X xs t
    have hW := meanZform_integral μ A (hAm t) (X (t + 1)) (hint (t + 1)) (1 - π (t + 1)) (π (t + 1) / xs)
    have hp1 := hπ (t + 1)
    have hle : ∀ ω, meanZ X xs c T (t + 1) ω ≤
        Aᶜ.indicator (fun _ => (1 : ℝ)) ω + A.indicator (fun ω => (1 - π (t + 1)) + (π (t + 1) / xs) * X (t + 1) ω) ω := by
      intro ω
      unfold meanZ
      refine meanZ_le_step A (meanAlive X xs (t + 1)) ?_ (X (t + 1)) xs (π (t + 1)) hxs hp1.1 ?_ ω
      · intro ω h; rw [meanAlive_succ] at h; exact h.1
      · intro ω h1 h2
        rw [meanAlive_succ] at h2
        by_contra h3
        exact h2 ⟨h1, not_le.mp h3⟩
    have hI := integral_mono (hZ (t + 1)).1 hW.1 hle
    rw [hW.2] at hI
    rw [(hZ t).2]
    have hs := hstep t A (meanAlive_meas ℱ X xs hadapt t)
    rw [integral_add ((hint t).const_mul (1 - ρ)).integrableOn (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul] at hs
    have hJ : 0 ≤ ∫ ω in A, X t ω ∂μ := setIntegral_nonneg (hAm t) (fun ω _ => hX t ω)
    have hrec := meanPi_succ c xs T t ht
    rw [← hπdef] at hrec
    have hk : c (t + 1) / xs ≤ ρ := (div_le_iff₀ hxs).2 (hc (t + 1)).2
    have hmono : π (t + 1) / xs * ∫ ω in A, X (t + 1) ω ∂μ ≤
        π (t + 1) / xs * ((1 - ρ) * ∫ ω in A, X t ω ∂μ + μ.real A * c (t + 1)) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg hp1.1 hxs.le)
    have key : (1 - π (t + 1)) * μ.real A + π (t + 1) / xs * ((1 - ρ) * ∫ ω in A, X t ω ∂μ + μ.real A * c (t + 1))
        + π (t + 1) * ((∫ ω in A, X t ω ∂μ) / xs) * (ρ - c (t + 1) / xs)
        = (1 - π t) * μ.real A + π t / xs * ∫ ω in A, X t ω ∂μ := by
      rw [hrec]; field_simp; ring
    have hpos : 0 ≤ π (t + 1) * ((∫ ω in A, X t ω ∂μ) / xs) * (ρ - c (t + 1) / xs) :=
      mul_nonneg (mul_nonneg hp1.1 (div_nonneg hJ hxs.le)) (by linarith)
    linarith
  have hchain : ∀ k, k ≤ T → ∫ ω, meanZ X xs c T k ω ∂μ ≤ ∫ ω, meanZ X xs c T 0 ω ∂μ := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact (hdec k (by omega)).trans (ih (by omega))
  -- the start
  have h0 : ∫ ω, meanZ X xs c T 0 ω ∂μ ≤ 1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * π 0 := by
    have hp0 := hπ 0
    have hle : ∀ ω, meanZ X xs c T 0 ω ≤ (1 - π 0) + (π 0 / xs) * X 0 ω := by
      intro ω
      have h := meanZ_le_step Set.univ (meanAlive X xs 0) (Set.subset_univ _) (X 0) xs (π 0) hxs hp0.1
        (fun ω _ h1 => by
          simp only [meanAlive, Set.mem_ofPred_eq, not_forall, not_lt] at h1
          obtain ⟨s, hs, h⟩ := h1
          rwa [show s = 0 by omega] at h) ω
      unfold meanZ
      simpa using h
    have hint' : Integrable (fun ω => (1 - π 0) + (π 0 / xs) * X 0 ω) μ :=
      (integrable_const _).add ((hint 0).const_mul _)
    have := integral_mono (hZ 0).1 hint' hle
    rw [integral_add (integrable_const _) ((hint 0).const_mul _), integral_const, integral_const_mul] at this
    simp only [probReal_univ, smul_eq_mul, one_mul] at this
    have e : 1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * π 0 = 1 - π 0 + π 0 / xs * ∫ ω, X 0 ω ∂μ := by ring
    linarith
  -- the end
  have hend : μ.real {ω | ∃ t ≤ T, xs ≤ X t ω} ≤ ∫ ω, meanZ X xs c T T ω ∂μ := by
    have hev : {ω | ∃ t ≤ T, xs ≤ X t ω} = (meanAlive X xs T)ᶜ := by
      ext ω; simp [meanAlive]
    have hone : μ.real (meanAlive X xs T)ᶜ = ∫ ω, (meanAlive X xs T)ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator (hAm T).compl, setIntegral_const, smul_eq_mul, mul_one]
    rw [hev, hone]
    refine integral_mono ((integrable_const 1).indicator (hAm T).compl) (hZ T).1 (fun ω => ?_)
    unfold meanZ
    have hpT : π T = 1 := meanPi_self c xs T
    have : 0 ≤ (meanAlive X xs T).indicator (fun ω => (1 - π T) + (π T / xs) * X T ω) ω := by
      apply Set.indicator_nonneg
      intro ω _
      rw [hpT]
      have := hX T ω
      have : 0 ≤ 1 / xs * X T ω := mul_nonneg (by positivity) this
      linarith
    linarith
  have hfirst := hend.trans ((hchain T le_rfl).trans h0)
  rw [hπdef, meanPi_zero] at hfirst
  refine ⟨hfirst, ?_⟩
  -- the union bound
  have hm0 : 0 ≤ (∫ ω, X 0 ω ∂μ) / xs := div_nonneg (integral_nonneg (hX 0)) hxs.le
  have hy : ∀ t, 0 ≤ c t / xs ∧ c t / xs ≤ 1 := fun t =>
    ⟨div_nonneg (hcx t).1 hxs.le, (div_le_one hxs).2 (hcx t).2⟩
  generalize (∫ ω, X 0 ω ∂μ) / xs = e at hm0 ⊢
  induction (Finset.Icc 1 T) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ t ∈ s, (1 - c t / xs) with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun t _ => by linarith [(hy t).2]
    have hP1 : P ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => by linarith [(hy t).2]) (fun t _ => by linarith [(hy t).1])
    have h1 : (1 - e) * P * (c a / xs) ≤ c a / xs := by
      rcases le_total e 1 with he | he
      · have : (1 - e) * P ≤ 1 := by nlinarith
        nlinarith [(hy a).1]
      · have : (1 - e) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hP0
        nlinarith [(hy a).1]
    have e2 : 1 - (1 - e) * ((1 - c a / xs) * P) = (1 - (1 - e) * P) + (1 - e) * P * (c a / xs) := by ring
    rw [e2]
    linarith

/-- **The same with the premise as a conditional expectation (Proposition 11.6(a)).** With every hypothesis of
`mean_cross_le` except the premise, which is now `E[X_{t+1} | ℱ_t] ≤ (1 − ρ) X_t + c_{t+1}` almost surely, the same
two bounds hold. -/
theorem mean_cross_le_condExp {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ) (T : ℕ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hce : ∀ t, μ[X (t + 1) | ℱ t] ≤ᵐ[μ] fun ω => (1 - ρ) * X t ω + c (t + 1)) :
    μ.real {ω | ∃ t ≤ T, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤
        (∫ ω, X 0 ω ∂μ) / xs + ∑ t ∈ Finset.Icc 1 T, c t / xs := by
  refine mean_cross_le μ ℱ X c xs ρ T hxs hρ1 hc hadapt hX hint (fun t A hA => ?_)
  rw [← setIntegral_condExp (ℱ.le t) (hint (t + 1)) hA]
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (((hint t).const_mul _).add (integrable_const _)).integrableOn (hce t)

/-- (helper) The products over rounds `1 … T` lie in `[0, 1]` and do not rise with `T`. -/
theorem mean_prod_props (c : ℕ → ℝ) (xs : ℝ) (hxs : 0 < xs) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ xs) :
    (∀ T, 0 ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤ 1) ∧
    Antitone (fun T => ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) := by
  have h : ∀ u, 0 ≤ 1 - c u / xs ∧ 1 - c u / xs ≤ 1 := fun u => by
    have h1 : c u / xs ≤ 1 := (div_le_one hxs).2 (hc u).2
    have h2 : 0 ≤ c u / xs := div_nonneg (hc u).1 hxs.le
    constructor <;> linarith
  have hb : ∀ T, 0 ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤ 1 :=
    fun T => ⟨Finset.prod_nonneg fun u _ => (h _).1, Finset.prod_le_one₀ (fun u _ => (h _).1) (fun u _ => (h _).2)⟩
  refine ⟨hb, antitone_nat_of_succ_le fun T => ?_⟩
  rw [Finset.prod_Icc_succ_top (by omega)]
  exact mul_le_of_le_one_right (hb T).1 (h _).2

/-- **A stock bounded only in mean, unbounded horizon (Proposition 11.6(a)).** Under the hypotheses of
`mean_cross_le` and `E[X_0] ≤ xs`, the chance that the stock ever reaches `xs` is at most
`1 − (1 − E[X_0]/xs) · P∞`, with `P∞ = inf_T ∏_{t=1}^{T} (1 − c_t/xs)`, the infinite product, which is also the
limit of the finite products. -/
theorem mean_cross_unbounded {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hstart : ∫ ω, X 0 ω ∂μ ≤ xs)
    (hstep : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫ ω in A, X (t + 1) ω ∂μ ≤ ∫ ω in A, ((1 - ρ) * X t ω + c (t + 1)) ∂μ) :
    μ.real {ω | ∃ t, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      Tendsto (fun T => ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) atTop
        (𝓝 (⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs))) := by
  have hcx : ∀ u, 0 ≤ c u ∧ c u ≤ xs := fun u => ⟨(hc u).1, le_trans (hc u).2 (by nlinarith [(hc u).1])⟩
  obtain ⟨hb, hanti⟩ := mean_prod_props c xs hxs hcx
  have hbdd : BddBelow (Set.range fun T => ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact (hb T).1⟩
  refine ⟨?_, tendsto_atTop_ciInf hanti hbdd⟩
  set S : ℕ → Set Ω := fun T => {ω | ∃ t ≤ T, xs ≤ X t ω}
  have hS : Monotone S := fun a b hab ω ⟨t, ht, h⟩ => ⟨t, le_trans ht hab, h⟩
  have hU : {ω | ∃ t, xs ≤ X t ω} = ⋃ T, S T := by
    ext ω; simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, h⟩ => ⟨t, t, le_rfl, h⟩, fun ⟨_, t, _, h⟩ => ⟨t, h⟩⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hS)
  rw [hU]
  refine le_of_tendsto' ht (fun T => ?_)
  have h1 := (mean_cross_le μ ℱ X c xs ρ T hxs hρ1 hc hadapt hX hint hstep).1
  have hm : 0 ≤ 1 - (∫ ω, X 0 ω ∂μ) / xs := by rw [sub_nonneg, div_le_one hxs]; exact hstart
  have hinf : (⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) :=
    ciInf_le hbdd T
  have := mul_le_mul_of_nonneg_left hinf hm
  simp only [Function.comp_apply]
  change μ.real (S T) ≤ _
  linarith

/-- (helper) `∏ (1 − z) ≥ 1 − Σ z` for `z` in `[0, 1]`. -/
theorem mean_weierstrass (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (m : ℕ) :
    1 - ∑ k ∈ Finset.range m, z k ≤ ∏ k ∈ Finset.range m, (1 - z k) ∧ ∏ k ∈ Finset.range m, (1 - z k) ≤ 1 ∧
      0 ≤ ∏ k ∈ Finset.range m, (1 - z k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    obtain ⟨h1, h2, h3⟩ := ih
    have := hz m
    refine ⟨?_, ?_, mul_nonneg h3 (by linarith)⟩
    · nlinarith
    · nlinarith

/-- **When the infinite product is positive (Proposition 11.6(c)).** For `xs > 0` and `0 ≤ c t ≤ xs`, the infinite
product `inf_T ∏_{t=1}^{T} (1 − c_t/xs)` is positive exactly when every factor is (`c t < xs` for `t ≥ 1`) and the
increments are summable. -/
theorem mean_prod_pos_iff_summable (c : ℕ → ℝ) (xs : ℝ) (hxs : 0 < xs) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ xs) :
    0 < ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ↔ (∀ t, 1 ≤ t → c t < xs) ∧ Summable c := by
  obtain ⟨hb, hanti⟩ := mean_prod_props c xs hxs hc
  have hbdd : BddBelow (Set.range fun T => ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact (hb T).1⟩
  set y : ℕ → ℝ := fun k => c (k + 1) / xs with hy
  have hy01 : ∀ k, 0 ≤ y k ∧ y k ≤ 1 := fun k =>
    ⟨div_nonneg (hc _).1 hxs.le, (div_le_one hxs).2 (hc _).2⟩
  have hQ : ∀ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) = ∏ k ∈ Finset.range T, (1 - y k) := fun T =>
    mean_prod_Icc_one _ T
  have hsumc : Summable c ↔ Summable y := by
    rw [← summable_nat_add_iff 1]
    constructor
    · intro h; exact h.div_const xs
    · intro h
      have := h.mul_right xs
      refine this.congr (fun k => ?_)
      simp only [hy]; field_simp
  constructor
  · intro hpos
    set p := ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)
    have hle : ∀ T, p ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := fun T => ciInf_le hbdd T
    refine ⟨fun t ht => ?_, ?_⟩
    · by_contra h
      have hct : c t = xs := le_antisymm (hc t).2 (not_lt.mp h)
      have h0 : ∏ u ∈ Finset.Icc 1 t, (1 - c u / xs) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨ht, le_rfl⟩) (by rw [hct, div_self hxs.ne', sub_self])
      have := hle t
      linarith
    · rw [hsumc]
      refine summable_of_sum_range_le (fun k => (hy01 k).1) (c := -Real.log p) (fun n => ?_)
      have h1 : ∏ k ∈ Finset.range n, (1 - y k) ≤ ∏ k ∈ Finset.range n, Real.exp (-y k) :=
        Finset.prod_le_prod₀ (fun k _ => by linarith [(hy01 k).2]) (fun k _ => by
          have := Real.add_one_le_exp (-y k); linarith)
      rw [← Real.exp_sum, Finset.sum_neg_distrib] at h1
      have h2 := (hle n).trans ((hQ n).le.trans h1)
      have h3 := Real.log_le_log hpos h2
      rw [Real.log_exp] at h3
      linarith
  · rintro ⟨hlt, hsum⟩
    rw [hsumc] at hsum
    have hpos : ∀ k, 0 < 1 - y k := fun k => by
      have := hlt (k + 1) (by omega)
      have : y k < 1 := (div_lt_one hxs).2 this
      linarith
    have htail := tendsto_sum_nat_add y
    obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).exists
    have hsN : Summable (fun k => y (k + N)) := (summable_nat_add_iff N).mpr hsum
    have hQN : 0 < ∏ k ∈ Finset.range N, (1 - y k) := Finset.prod_pos fun k _ => hpos k
    have hlow : ∀ T, (∏ k ∈ Finset.range N, (1 - y k)) / 2 ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := by
      intro T
      rcases le_total T N with hT | hT
      · have h1 : ∏ t ∈ Finset.Icc 1 N, (1 - c t / xs) ≤ ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := hanti hT
        rw [hQ N] at h1
        linarith
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
        rw [hQ, Finset.prod_range_add]
        have hw := mean_weierstrass (fun k => y (N + k)) (fun k => hy01 _) m
        have hs : ∑ k ∈ Finset.range m, y (N + k) ≤ 1 / 2 := by
          have h1 := hsN.sum_le_tsum (Finset.range m) (fun k _ => (hy01 _).1)
          have h2 : ∑ k ∈ Finset.range m, y (N + k) = ∑ k ∈ Finset.range m, y (k + N) :=
            Finset.sum_congr rfl (fun k _ => by rw [add_comm])
          have h3 := hN

          linarith
        have : (1 : ℝ) / 2 ≤ ∏ k ∈ Finset.range m, (1 - y (N + k)) := by linarith [hw.1]
        nlinarith
    exact lt_of_lt_of_le (by linarith) (le_ciInf hlow)

/-- **When the unbounded bound is below one (Proposition 11.6(c)).** With `xs > 0`, `0 ≤ c t ≤ xs` and
`0 ≤ m ≤ xs` (`m` the mean start `E[X_0]`), the bound `1 − (1 − m/xs) · P∞` of `mean_cross_unbounded` is below one
exactly when `m < xs`, every `c t < xs` (`t ≥ 1`), and `Σ c t < ∞`. -/
theorem mean_bound_lt_one_iff (c : ℕ → ℝ) (xs m : ℝ) (hxs : 0 < xs) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ xs)
    (hm : m ≤ xs) :
    1 - (1 - m / xs) * (⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) < 1 ↔
      m < xs ∧ (∀ t, 1 ≤ t → c t < xs) ∧ Summable c := by
  obtain ⟨hb, -⟩ := mean_prod_props c xs hxs hc
  have hI : 0 ≤ ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := le_ciInf fun T => (hb T).1
  have hm' : 0 ≤ 1 - m / xs := by rw [sub_nonneg, div_le_one hxs]; exact hm
  rw [← mean_prod_pos_iff_summable c xs hxs hc]
  have e : m < xs ↔ 0 < 1 - m / xs := by rw [sub_pos, div_lt_one hxs]
  rw [e]
  constructor
  · intro h
    have hp : 0 < (1 - m / xs) * ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) := by linarith
    refine ⟨lt_of_le_of_ne hm' ?_, lt_of_le_of_ne hI ?_⟩
    · intro h0; rw [← h0, zero_mul] at hp; exact lt_irrefl _ hp
    · intro h0; rw [← h0, mul_zero] at hp; exact lt_irrefl _ hp
  · rintro ⟨h1, h2⟩
    have := mul_pos h1 h2
    linarith

/-- **A constant inflow is reached with certainty (Proposition 11.6(c)).** For `0 < q ≤ 1` and any `p0`, the
crossing chance `1 − (1 − p0)(1 − q)^T` of the jump process tends to `1`. -/
theorem mean_constant_certain (p0 q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun T : ℕ => 1 - (1 - p0) * (1 - q) ^ T) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - q by linarith) (show 1 - q < 1 by linarith)
  have := (h.const_mul (1 - p0)).const_sub 1
  simpa using this

/-- **The law of one round of the jump process (Proposition 11.6(b)).** On `Bool` (`true`: the stock is at `xs`),
`true` with chance `p0` in round `0` and with chance `q` in every later round. -/
noncomputable def jumpLaw (p0 q : unitInterval) (t : ℕ) : Measure Bool :=
  bernoulliMeasure true false (if t = 0 then p0 else q)

/-- (helper) Each round's law is a probability measure. -/
instance jumpLaw_prob (p0 q : unitInterval) (t : ℕ) : IsProbabilityMeasure (jumpLaw p0 q t) := by
  unfold jumpLaw; infer_instance

/-- **The jump process's law on paths (Proposition 11.6(b)).** The rounds are independent, with the laws
`jumpLaw p0 q`. -/
noncomputable def jumpMeasure (p0 q : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi (jumpLaw p0 q)

/-- **The jump process (Proposition 11.6(b)).** The stock in round `t` is `xs` when the round's draw is `true`,
and `0` otherwise. -/
def jumpX (xs : ℝ) (t : ℕ) (ω : ℕ → Bool) : ℝ := if ω t then xs else 0

/-- (helper) The law on paths is a probability measure. -/
instance jumpMeasure_prob (p0 q : unitInterval) : IsProbabilityMeasure (jumpMeasure p0 q) := by
  unfold jumpMeasure; infer_instance

/-- (helper) The jump process as an indicator. -/
theorem jumpX_eq (xs : ℝ) (t : ℕ) : jumpX xs t = {ω : ℕ → Bool | ω t = true}.indicator (fun _ => xs) := by
  funext ω
  by_cases h : ω t = true <;> simp [jumpX, h, Set.indicator]

/-- (helper) A coordinate event is measurable. -/
theorem jump_coord_meas (t : ℕ) (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω t = b} := by
  change MeasurableSet ((fun f : ℕ → Bool => f t) ⁻¹' {b})
  exact (measurable_pi_apply t) (measurableSet_singleton b)

/-- (helper) The chance of a coordinate event. -/
theorem jump_coord_real (p0 q : unitInterval) (t : ℕ) :
    (jumpMeasure p0 q).real {ω : ℕ → Bool | ω (t + 1) = true} = q := by
  have e : {ω : ℕ → Bool | ω (t + 1) = true} = (↑({t + 1} : Finset ℕ) : Set ℕ).pi (fun _ => {true}) := by
    ext ω; simp
  rw [e, measureReal_def, jumpMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [jumpLaw]

/-- (helper) The chance of no jump through round `T`. -/
theorem jump_none_real (p0 q : unitInterval) (T : ℕ) :
    (jumpMeasure p0 q).real {ω : ℕ → Bool | ∀ t ≤ T, ω t = false} = (1 - (p0 : ℝ)) * (1 - (q : ℝ)) ^ T := by
  have e : {ω : ℕ → Bool | ∀ t ≤ T, ω t = false} =
      (↑(Finset.range (T + 1)) : Set ℕ).pi (fun _ => {false}) := by
    ext ω; simp
  rw [e, measureReal_def, jumpMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_range_succ']
  simp [jumpLaw, ENNReal.toReal_mul]
  ring

/-- **The jump process attains the bound (Proposition 11.6(b)).** For `xs > 0`, `p0, q ∈ [0, 1]` and every
recovery `ρ` with `q ≤ ρ ≤ 1` (full recovery `ρ = 1` included), the jump process under its law, with the filtration
of the first rounds (`Filtration.piLE`), meets every hypothesis of `mean_cross_le` with `c t = q · xs`: it is adapted,
nonnegative and integrable, `0 ≤ q xs ≤ ρ xs`, and `∫_A X_{t+1} ≤ ∫_A ((1 − ρ) X_t + q xs)` for every event `A` of the
first `t` rounds; its mean start is `p0 · xs`; and its chance of reaching `xs` within `T` rounds is exactly
`1 − (1 − p0)(1 − q)^T`, which is the bound `1 − (1 − E[X_0]/xs) ∏_{t=1}^{T} (1 − c_t/xs)` of part (a). -/
theorem mean_jump_attains (xs : ℝ) (hxs : 0 < xs) (p0 q : unitInterval) (ρ : ℝ) (hqρ : (q : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1)
    (T : ℕ) :
    (∀ t, StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => Bool) t] (jumpX xs t)) ∧
    (∀ t ω, 0 ≤ jumpX xs t ω) ∧ (∀ t, Integrable (jumpX xs t) (jumpMeasure p0 q)) ∧
    (0 ≤ (q : ℝ) * xs ∧ (q : ℝ) * xs ≤ ρ * xs) ∧
    (∀ t (A : Set (ℕ → Bool)), MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Bool) t] A →
      ∫ ω in A, jumpX xs (t + 1) ω ∂(jumpMeasure p0 q) ≤
        ∫ ω in A, ((1 - ρ) * jumpX xs t ω + (q : ℝ) * xs) ∂(jumpMeasure p0 q)) ∧
    ∫ ω, jumpX xs 0 ω ∂(jumpMeasure p0 q) = (p0 : ℝ) * xs ∧
    (jumpMeasure p0 q).real {ω | ∃ t ≤ T, xs ≤ jumpX xs t ω} = 1 - (1 - (p0 : ℝ)) * (1 - (q : ℝ)) ^ T ∧
    1 - (1 - (p0 : ℝ)) * (1 - (q : ℝ)) ^ T =
      1 - (1 - ((p0 : ℝ) * xs) / xs) * ∏ _t ∈ Finset.Icc 1 T, (1 - (q : ℝ) * xs / xs) := by
  set μ := jumpMeasure p0 q
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hX0 : ∀ t ω, 0 ≤ jumpX xs t ω := fun t ω => by unfold jumpX; split_ifs <;> linarith
  have hint : ∀ t, Integrable (jumpX xs t) μ := fun t => by
    rw [jumpX_eq]; exact (integrable_const xs).indicator (jump_coord_meas t true)
  refine ⟨?_, hX0, hint, ⟨mul_nonneg hq0 hxs.le, mul_le_mul_of_nonneg_right hqρ hxs.le⟩,
    fun t A hA => ?_, ?_, ?_, ?_⟩
  · -- adapted
    intro t
    have hg : Measurable (fun v : Set.Iic t → Bool => if v ⟨t, Set.mem_Iic.2 le_rfl⟩ then xs else 0) :=
      (Measurable.of_discrete (f := fun b : Bool => if b then xs else 0)).comp (measurable_pi_apply _)
    have hr : Measurable[Filtration.piLE (X := fun _ : ℕ => Bool) t] (Preorder.restrictLe (π := fun _ : ℕ => Bool) t) :=
      measurable_iff_comap_le.2 le_rfl
    have : jumpX xs t = (fun v : Set.Iic t → Bool => if v ⟨t, Set.mem_Iic.2 le_rfl⟩ then xs else 0) ∘
        Preorder.restrictLe (π := fun _ : ℕ => Bool) t := by
      funext ω; rfl
    rw [this]
    exact (hg.comp hr).stronglyMeasurable
  · -- the premise
    set B := {ω : ℕ → Bool | ω (t + 1) = true}
    have hind := iIndepFun_infinitePi (P := jumpLaw p0 q) (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
    have hif := hind.indepFun_set (Set.Iic t) {t + 1}
      (Set.disjoint_singleton_right.2 (by simp)) (fun i => measurable_pi_apply i)
    have hB' : MeasurableSet[MeasurableSpace.comap (fun ω (i : ({t + 1} : Set ℕ)) => ω i) MeasurableSpace.pi] B :=
      ⟨{v | v ⟨t + 1, Set.mem_singleton _⟩ = true}, by
        change MeasurableSet ((fun v : ({t + 1} : Set ℕ) → Bool => v ⟨t + 1, Set.mem_singleton _⟩) ⁻¹' {true})
        exact (measurable_pi_apply _) (measurableSet_singleton true), rfl⟩
    have hAB : μ (A ∩ B) = μ A * μ B := hif.meas_inter hA hB'
    have hAB' : μ.real (A ∩ B) = μ.real A * q := by
      rw [← jump_coord_real p0 q t, measureReal_def, measureReal_def, measureReal_def, hAB, ENNReal.toReal_mul]
    have hAm : MeasurableSet A := (Filtration.piLE (X := fun _ : ℕ => Bool)).le t _ hA
    rw [jumpX_eq, setIntegral_indicator (jump_coord_meas (t + 1) true), setIntegral_const, smul_eq_mul, hAB']
    calc μ.real A * q * xs = ∫ ω in A, (q : ℝ) * xs ∂μ := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ ω in A, ((1 - ρ) * jumpX xs t ω + (q : ℝ) * xs) ∂μ := by
        refine setIntegral_mono (integrable_const _).integrableOn
          (((hint t).const_mul _).add (integrable_const _)).integrableOn (fun ω => ?_)
        have := mul_nonneg (show 0 ≤ 1 - ρ by linarith) (hX0 t ω)
        linarith
  · -- the mean start
    rw [jumpX_eq, integral_indicator (jump_coord_meas 0 true), setIntegral_const, smul_eq_mul]
    have e : {ω : ℕ → Bool | ω 0 = true} = (↑({0} : Finset ℕ) : Set ℕ).pi (fun _ => {true}) := by
      ext ω; simp
    rw [e, measureReal_def]
    simp only [μ, jumpMeasure]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp [jumpLaw]
  · -- the crossing chance
    have e : {ω | ∃ t ≤ T, xs ≤ jumpX xs t ω} = {ω : ℕ → Bool | ∀ t ≤ T, ω t = false}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall]
      constructor
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, fun hf => ?_⟩
        simp [jumpX, hf] at h; linarith
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        simp only [Bool.not_eq_false] at h
        simp [jumpX, h]
    have hmeas : MeasurableSet {ω : ℕ → Bool | ∀ t ≤ T, ω t = false} := by
      have : {ω : ℕ → Bool | ∀ t ≤ T, ω t = false} = ⋂ t ∈ Finset.range (T + 1), {ω | ω t = false} := by
        ext ω; simp
      rw [this]
      exact Finset.measurableSet_biInter _ (fun t _ => jump_coord_meas t false)
    rw [e, measureReal_compl hmeas, jump_none_real, probReal_univ]
  · -- the bound of (a) at these values
    rw [mul_div_assoc, div_self hxs.ne', mul_one, Finset.prod_const, Nat.card_Icc,
      mul_div_assoc, div_self hxs.ne', mul_one]
    simp

set_option maxRecDepth 100000 in
/-- (helper) A nonnegative sixtieth root of `99/100` lies in `(0.9998325, 0.9998326)`. -/
theorem mean_root_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr60 : r ^ 60 = 99 / 100) :
    (9998325 / 10000000 : ℝ) < r ∧ r < (9998326 / 10000000 : ℝ) := by
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hr0 (not_lt.mp h) 60
    rw [hr60] at this
    norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 60
    rw [hr60] at this
    norm_num at this

/-- **The numbers of the example (Proposition 11.6, examples/stock_mean.out).** With `x* = 1`, `ν̄ = 1/10` and the
exposure `1/2` that pathwise bounds sustain forever at `ϱ = 1/20`, so `c_t = ν̄ ē = 1/20`, from `E[X_0] = 0` the bound
of part (a) is `1 − (19/20)^T`: `0.40` within `10` rounds (`0.401263`) and `0.954` within `60` (`0.953930`). The
largest constant exposure whose bound within `60` rounds is at most `1/100` is
`e* = 10 · (1 − (99/100)^(1/60))`: its bound is exactly `1/100`, an exposure `e ∈ [0, 10]` has bound at most `1/100`
exactly when `e ≤ e*`, and `0.001674 < e* < 0.001675` (printed `0.0017`), which is between `0.003348` and `0.00335`
of the steady `1/2` (printed "a third of one percent"). -/
theorem worked_mean :
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 10, (1 - (1 / 10 * (1 / 2) : ℝ) / 1) = 1 - (19 / 20) ^ 10 ∧
      (0.4012 : ℝ) ≤ 1 - (19 / 20) ^ 10 ∧ (1 : ℝ) - (19 / 20) ^ 10 < 0.4013) ∧
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60, (1 - (1 / 10 * (1 / 2) : ℝ) / 1) = 1 - (19 / 20) ^ 60 ∧
      (0.9539 : ℝ) ≤ 1 - (19 / 20) ^ 60 ∧ (1 : ℝ) - (19 / 20) ^ 60 < 0.9540) ∧
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60,
        (1 - (1 / 10 * (10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹)) : ℝ) / 1) = 1 / 100) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 10 →
      (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60, (1 - (1 / 10 * e : ℝ) / 1) ≤ 1 / 100 ↔
        e ≤ 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹))) ∧
    ((0.001674 : ℝ) < 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) ∧
      10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) < 0.001675) ∧
    ((0.003348 : ℝ) < 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) / (1 / 2) ∧
      10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) / (1 / 2) < 0.00335) := by
  set r : ℝ := (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹ with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr60 : r ^ 60 = 99 / 100 := Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  obtain ⟨hlo, hhi⟩ := mean_root_bounds r hr0 hr60
  have hprod : ∀ e : ℝ, ∏ _t ∈ Finset.Icc 1 60, (1 - (1 / 10 * e : ℝ) / 1) = (1 - e / 10) ^ 60 := by
    intro e
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    ring_nf
  refine ⟨⟨?_, by norm_num, by norm_num⟩, ⟨?_, by norm_num, by norm_num⟩, ?_, fun e he0 he1 => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Finset.prod_const, Nat.card_Icc]; norm_num
  · rw [Finset.prod_const, Nat.card_Icc]; norm_num
  · rw [hprod, show 1 - 10 * (1 - r) / 10 = r by ring, hr60]; norm_num
  · rw [hprod]
    have h1 : 0 ≤ 1 - e / 10 := by linarith
    constructor
    · intro h
      have h2 : r ^ 60 ≤ (1 - e / 10) ^ 60 := by rw [hr60]; norm_num at h ⊢; linarith
      have := (pow_le_pow_iff_left₀ hr0 h1 (by norm_num : (60 : ℕ) ≠ 0)).1 h2
      linarith
    · intro h
      have h2 : r ≤ 1 - e / 10 := by linarith
      have := pow_le_pow_left₀ hr0 h2 60
      rw [hr60] at this
      norm_num
      linarith
  · linarith
  · linarith
  · rw [show 10 * (1 - r) / (1 / 2) = 20 * (1 - r) by ring]; linarith
  · rw [show 10 * (1 - r) / (1 / 2) = 20 * (1 - r) by ring]; linarith

end Mean

/-! ## Propositions 11.1, 11.2, 11.11 and the size of a harm -/

section Design

open scoped BigOperators

/-! ### Proposition 11.1: a window moved forward -/

/-- (helper) A risk that rises by at most `d` a round rises by at most `d · n` over `n` rounds. -/
theorem window_rise_le (p : ℤ → ℝ) (d : ℝ) (hrise : ∀ s, p (s + 1) ≤ p s + d) :
    ∀ (n : ℕ) (s : ℤ), p (s + n) ≤ p s + d * n := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have h1 := hrise (s + n)
    have h2 := ih s
    have e : s + ((n + 1 : ℕ) : ℤ) = s + n + 1 := by push_cast; ring
    rw [e]
    push_cast
    linarith

/-- (helper) `∑_{i < n} i = n (n − 1) / 2` in the reals. -/
theorem window_sum_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **A window moved forward (Proposition 11.1).** Let `p s ≤ 1` (the paper's `p_s ∈ [0, 1]`) be the conditional
risk of round `s : ℤ`, rising by at most `d` a round, `p (s + 1) ≤ p s + d`. If `U` bounds the mean of `p` over the
`w ≥ 1` rounds `s = t − L − i`, `i < w` (the rounds `t − L − w + 1, …, t − L`, which end `L` rounds before `t`), then
`p (t + 1) ≤ min 1 (U + d · (L + (w + 1) / 2))`. Neither `d ≥ 0` nor `p ≥ 0` is needed. -/
theorem window_moved (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (L w : ℕ) (hw : 0 < w)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d)
    (hmean : (∑ i ∈ Finset.range w, p (t - L - i)) / w ≤ U) :
    p (t + 1) ≤ min 1 (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2)) := by
  have hi : ∀ i ∈ Finset.range w, p (t + 1) ≤ p (t - L - i) + d * ((L : ℝ) + i + 1) := by
    intro i _
    have h := window_rise_le p d hrise (L + i + 1) (t - L - i)
    have e : t - L - i + ((L + i + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
    rw [e] at h
    push_cast at h
    linarith
  have hsum := Finset.sum_le_sum hi
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hs2 : ∑ i ∈ Finset.range w, ((L : ℝ) + i + 1) = (w : ℝ) * ((L : ℝ) + ((w : ℝ) + 1) / 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, window_sum_id]
    simp
    ring
  rw [hs2] at hsum
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have hm : ∑ i ∈ Finset.range w, p (t - L - i) ≤ U * w := (div_le_iff₀ hwpos).mp hmean
  have hmul : (w : ℝ) * p (t + 1) ≤ (w : ℝ) * (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2)) := by
    nlinarith
  exact le_min (hp _).2 (le_of_mul_le_mul_left hmul hwpos)

/-- **A window moved forward, with weights (Proposition 11.1).** With weights `ω s ≥ 0` summing to `1` over a finite
set `S` of past rounds `s ≤ t`, a risk that rises by at most `d` a round satisfies
`p (t + 1) ≤ Σ_s ω s · p s + d · Σ_s ω s · (t + 1 − s)`: the weighted mean plus `d` times the weighted mean age. -/
theorem window_weighted (p : ℤ → ℝ) (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s) (hω1 : ∑ s ∈ S, ω s = 1)
    (hS : ∀ s ∈ S, s ≤ t) :
    p (t + 1) ≤ ∑ s ∈ S, ω s * p s + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) := by
  have hi : ∀ s ∈ S, ω s * p (t + 1) ≤ ω s * (p s + d * ((t + 1 - s : ℤ) : ℝ)) := by
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (hω s hs)
    have hn : (0 : ℤ) ≤ t + 1 - s := by linarith [hS s hs]
    have h := window_rise_le p d hrise (t + 1 - s).toNat s
    have e1 : (((t + 1 - s).toNat : ℕ) : ℤ) = t + 1 - s := Int.toNat_of_nonneg hn
    have e2 : (((t + 1 - s).toNat : ℕ) : ℝ) = ((t + 1 - s : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, e1]
    rw [e1, e2, show s + (t + 1 - s) = t + 1 by ring] at h
    exact h
  calc p (t + 1) = ∑ s ∈ S, ω s * p (t + 1) := by rw [← Finset.sum_mul, hω1, one_mul]
    _ ≤ ∑ s ∈ S, ω s * (p s + d * ((t + 1 - s : ℤ) : ℝ)) := Finset.sum_le_sum hi
    _ = ∑ s ∈ S, ω s * p s + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- **A window moved forward, with weights and a bound (Proposition 11.1).** If moreover `p s ≤ 1` and `U` bounds the
weighted mean, `p (t + 1) ≤ min 1 (U + d · Σ_s ω s · (t + 1 − s))`. -/
theorem window_weighted_min (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s)
    (hω1 : ∑ s ∈ S, ω s = 1) (hS : ∀ s ∈ S, s ≤ t) (hU : ∑ s ∈ S, ω s * p s ≤ U) :
    p (t + 1) ≤ min 1 (U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ)) := by
  have := window_weighted p d t S ω hrise hω hω1 hS
  exact le_min (hp _).2 (by linarith)

/-- (helper) Clamping to `[0, 1]` keeps a rise of at most `d ≥ 0`. -/
theorem window_clamp_rise (a d : ℝ) (hd : 0 ≤ d) :
    min 1 (max 0 (a + d)) ≤ min 1 (max 0 a) + d := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **The window bound is attained (Proposition 11.1).** For `w ≥ 1`, `d ≥ 0`, `U ≥ d (w − 1) / 2` and
`U + d · (L + (w + 1) / 2) ≤ 1`, some risk path with values in `[0, 1]`, rising by at most `d` a round, has mean exactly
`U` on the window and `p (t + 1) = min 1 (U + d · (L + (w + 1) / 2))`. The path is the linear rise
`U + d · (s − s̄)`, `s̄` the window's mean round, clamped to `[0, 1]` (the clamp is inactive on the window and at
`t + 1`). -/
theorem window_attained (d U : ℝ) (t : ℤ) (L w : ℕ) (hw : 0 < w) (hd : 0 ≤ d)
    (hU : d * ((w : ℝ) - 1) / 2 ≤ U) (hb : U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2) ≤ 1) :
    ∃ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ (∀ s, p (s + 1) ≤ p s + d) ∧
      (∑ i ∈ Finset.range w, p (t - L - i)) / w = U ∧
      p (t + 1) = min 1 (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2)) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hU0 : 0 ≤ U := le_trans (by nlinarith) hU
  let lin : ℤ → ℝ := fun s => U + d * ((s : ℝ) - ((t : ℝ) - L - ((w : ℝ) - 1) / 2))
  refine ⟨fun s => min 1 (max 0 (lin s)), fun s => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    fun s => ?_, ?_, ?_⟩
  · have e : lin (s + 1) = lin s + d := by simp only [lin]; push_cast; ring
    show min 1 (max 0 (lin (s + 1))) ≤ min 1 (max 0 (lin s)) + d
    rw [e]
    exact window_clamp_rise _ _ hd
  · have hwin : ∀ i ∈ Finset.range w,
        min 1 (max 0 (lin (t - L - i))) = U + d * (((w : ℝ) - 1) / 2 - i) := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ w := by exact_mod_cast Finset.mem_range.mp hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have e : lin (t - L - i) = U + d * (((w : ℝ) - 1) / 2 - i) := by simp only [lin]; push_cast; ring
      rw [e]
      have h0 : 0 ≤ U + d * (((w : ℝ) - 1) / 2 - i) := by nlinarith
      have h1 : U + d * (((w : ℝ) - 1) / 2 - i) ≤ 1 := by nlinarith
      rw [max_eq_right h0, min_eq_right h1]
    show (∑ i ∈ Finset.range w, min 1 (max 0 (lin (t - L - i)))) / w = U
    rw [Finset.sum_congr rfl hwin]
    have hsum : ∑ i ∈ Finset.range w, (U + d * (((w : ℝ) - 1) / 2 - i)) = w * U := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, window_sum_id]
      ring
    rw [hsum]
    field_simp
  · show min 1 (max 0 (lin (t + 1))) = min 1 (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2))
    have e : lin (t + 1) = U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2) := by simp only [lin]; push_cast; ring
    rw [e, max_eq_right (by nlinarith)]

/-- **The worked windows (Proposition 11.1, examples/design_screens.out part C).** With `U = 6/1000`, `d = 2/10000`
and `w = 20`, a reporting lag of `5` rounds gives the bound `91/10000` and a lag of `15` gives `111/10000` (the paper's
`0.0091` and `0.0111`): every path that meets the premises with those inputs is below them in the next round. -/
theorem worked_window :
    min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((5 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 91 / 10000 ∧
    min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((15 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 111 / 10000 ∧
    (∀ (p : ℤ → ℝ) (t : ℤ), (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + 2 / 10000) →
      (∑ i ∈ Finset.range 20, p (t - (5 : ℕ) - i)) / (20 : ℕ) ≤ 6 / 1000 → p (t + 1) ≤ 91 / 10000) ∧
    (∀ (p : ℤ → ℝ) (t : ℤ), (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + 2 / 10000) →
      (∑ i ∈ Finset.range 20, p (t - (15 : ℕ) - i)) / (20 : ℕ) ≤ 6 / 1000 → p (t + 1) ≤ 111 / 10000) := by
  have h5 : min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((5 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 91 / 10000 := by
    rw [min_eq_right (by norm_num)]; norm_num
  have h15 : min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((15 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 111 / 10000 := by
    rw [min_eq_right (by norm_num)]; norm_num
  refine ⟨h5, h15, fun p t hp hr hm => ?_, fun p t hp hr hm => ?_⟩
  · have := window_moved p (2 / 10000) (6 / 1000) t 5 20 (by norm_num) hp hr hm
    rw [h5] at this; exact this
  · have := window_moved p (2 / 10000) (6 / 1000) t 15 20 (by norm_num) hp hr hm
    rw [h15] at this; exact this

/-- The window trade-off of examples/design_screens.py part C: `100` clean observations a round over a window of `w`
rounds certify a mean risk below `1 − δ^{1/(100 w)}` at level `δ = 1/8000` (the zero-event bound), and with
`d = 2/10000` and a lag of `5` Proposition 11.1 adds `d · (5 + (w + 1)/2)`. -/
noncomputable def windowBound (w : ℕ) : ℝ :=
  1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / (100 * w)) + 2 / 10000 * (5 + ((w : ℝ) + 1) / 2)

/-- (helper) `8.98 < log 8000 < 9.02`, from `log 2` to nine places. -/
theorem window_log8000 : 8.98 < Real.log 8000 ∧ Real.log 8000 < 9.02 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have e : Real.log 8192 = 13 * Real.log 2 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]; norm_num
  have hlt : Real.log 8000 < Real.log 8192 := Real.log_lt_log (by norm_num) (by norm_num)
  have hdiv : Real.log (8192 / 8000) ≤ 8192 / 8000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
  constructor <;> nlinarith

/-- (helper) `windowBound w = 1 − exp(−a / w) + d · (5 + (w + 1)/2)` with `a = log 8000 / 100`. -/
theorem window_bound_exp (w : ℕ) (hw : 0 < w) :
    windowBound w = 1 - Real.exp (-(Real.log 8000 / 100) / w) + 2 / 10000 * (5 + ((w : ℝ) + 1) / 2) := by
  unfold windowBound
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 8000)]
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  congr 3
  rw [one_div, Real.log_inv]
  field_simp

/-- (helper) `1 − exp(−x)` lies in `[x − x², x]` for `x ≥ 0`. -/
theorem window_one_sub_exp (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have hpos := Real.exp_pos (-x)
  have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  constructor
  · have hE : Real.exp (-x) * (1 + x) ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hx]
  · linarith

/-- **The window trade-off (Proposition 11.1, examples/design_screens.out part C).** With `100` clean observations a
round at level `1/8000`, `d = 2/10000` and a lag of `5`, the bound of a window of `30` rounds lies in
`[0.00705, 0.00715)` (the paper's `0.0071`), that of a window of `200` in `[0.02150, 0.02160)` (the paper's `0.0216`),
and the window of `30` rounds is the best: every other window `w ≥ 1` gives a strictly larger bound. -/
theorem worked_window_tradeoff :
    (0.00705 ≤ windowBound 30 ∧ windowBound 30 < 0.00715) ∧
    (0.02150 ≤ windowBound 200 ∧ windowBound 200 < 0.02160) ∧
    (∀ w : ℕ, 1 ≤ w → w ≠ 30 → windowBound 30 < windowBound w) := by
  obtain ⟨hl, hu⟩ := window_log8000
  set a := Real.log 8000 / 100 with ha
  have hal : 0.0898 < a := by rw [ha]; linarith
  have hau : a < 0.0902 := by rw [ha]; linarith
  have h30 := window_bound_exp 30 (by norm_num)
  have h200 := window_bound_exp 200 (by norm_num)
  rw [← ha] at h30 h200
  refine ⟨?_, ?_, ?_⟩
  · have hx := window_one_sub_exp (a / ((30 : ℕ) : ℝ)) (by positivity)
    rw [neg_div] at h30
    rw [h30]
    push_cast at hx ⊢
    constructor <;> nlinarith
  · have hx := window_one_sub_exp (a / ((200 : ℕ) : ℝ)) (by positivity)
    rw [neg_div] at h200
    rw [h200]
    push_cast at hx ⊢
    constructor <;> nlinarith
  · intro w hw1 hne
    have hw := window_bound_exp w (by omega)
    rw [← ha] at hw
    rw [hw, h30]
    have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have hwpos : (0 : ℝ) < w := by linarith
    set u := a / ((30 : ℕ) : ℝ) with hu_def
    set v := a / (w : ℝ) with hv_def
    -- convexity of exp: exp(−y) ≥ exp(−x) (1 + x − y)
    have hconv : ∀ x y : ℝ, Real.exp (-x) * (1 + (x - y)) ≤ Real.exp (-y) := by
      intro x y
      have h := Real.add_one_le_exp (x - y)
      have hp := Real.exp_pos (-x)
      have e : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
      rw [e]
      nlinarith
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- w ≤ 29
      have hw29 : (w : ℝ) ≤ 29 := by exact_mod_cast (show w ≤ 29 by omega)
      have h1 := hconv v u
      have h2 : 1 - v ≤ Real.exp (-v) := by have := Real.add_one_le_exp (-v); linarith
      have hvu : v - u = a * (30 - w) / (30 * w) := by
        rw [hv_def, hu_def]; push_cast; field_simp
      have hv : v = a / w := hv_def
      have hvle : v ≤ 1 := by rw [hv, div_le_one hwpos]; linarith
      have hvu0 : 0 ≤ v - u := by rw [hvu]; apply div_nonneg <;> nlinarith
      -- key: (1 − v)(v − u) > (30 − w)/10000
      have hkey : (30 - (w : ℝ)) / 10000 < (1 - v) * (v - u) := by
        have hq : 30 * (w : ℝ) ^ 2 < 10000 * a * (w - a) := by
          have hwa : (w : ℝ) - 0.0902 ≤ w - a := by linarith
          have h3 : 0.0898 * ((w : ℝ) - 0.0902) ≤ a * (w - a) := by nlinarith
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ w - 1 by linarith) (show (0 : ℝ) ≤ 29 - w by linarith)]
        have e : (1 - v) * (v - u) = a * (w - a) * (30 - w) / (30 * w ^ 2) := by
          rw [hvu, hv]; field_simp
        rw [e, lt_div_iff₀ (by positivity)]
        have h30w : (0 : ℝ) < 30 - w := by linarith
        nlinarith [mul_lt_mul_of_pos_right hq h30w]
      have hE : Real.exp (-v) * (v - u) ≥ (1 - v) * (v - u) := mul_le_mul_of_nonneg_right h2 hvu0
      rw [neg_div, neg_div, ← hv_def, ← hu_def]
      push_cast
      nlinarith
    · -- w ≥ 31
      have hw31 : (31 : ℝ) ≤ w := by exact_mod_cast (show 31 ≤ w by omega)
      have h1 := hconv v u
      have hEv : Real.exp (-v) ≤ 1 := by
        rw [Real.exp_le_one_iff]; rw [hv_def]; have : 0 ≤ a / (w : ℝ) := by positivity
        linarith
      have huv : u - v = a * (w - 30) / (30 * w) := by
        rw [hv_def, hu_def]; push_cast; field_simp
      have huv0 : 0 ≤ u - v := by rw [huv]; apply div_nonneg <;> nlinarith
      have hkey : u - v < ((w : ℝ) - 30) / 10000 := by
        rw [huv, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h30w : (0 : ℝ) < w - 30 := by linarith
        nlinarith [mul_lt_mul_of_pos_right (show 10000 * a < 30 * (w : ℝ) by nlinarith) h30w]
      have hE : Real.exp (-v) * (u - v) ≤ u - v := by nlinarith
      rw [neg_div, neg_div, ← hv_def, ← hu_def]
      push_cast
      nlinarith

/-! ### Proposition 11.2: a pooled record at one site -/

/-- **A pooled record at one site (Proposition 11.2(1)).** Sites `s` carry shares `w s > 0` of the reference work,
with rates `p s ∈ [0, 1]` and `Σ_s w s · p s ≤ U`. Then `p s ≤ min 1 (U / w s)` at every site. The shares need not
sum to `1`. -/
theorem pooled_site {ι : Type*} [Fintype ι] (w p : ι → ℝ) (U : ℝ) (hw : ∀ s, 0 < w s)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) (s : ι) : p s ≤ min 1 (U / w s) := by
  refine le_min (hp s).2 ?_
  rw [le_div_iff₀ (hw s)]
  have : w s * p s ≤ ∑ s', w s' * p s' :=
    Finset.single_le_sum (fun s' _ => mul_nonneg (hw s').le (hp s').1) (Finset.mem_univ s)
  linarith [mul_comm (p s) (w s)]

/-- **The site bound is attained (Proposition 11.2(1)).** For `U ≥ 0`, the rates `min 1 (U / w s₀)` at `s₀` and `0`
elsewhere lie in `[0, 1]`, meet the pooled premise, and reach the bound at `s₀`. -/
theorem pooled_site_attained {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hU : 0 ≤ U) (s₀ : ι) :
    ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, w s * p s ≤ U ∧ p s₀ = min 1 (U / w s₀) := by
  refine ⟨fun s => if s = s₀ then min 1 (U / w s₀) else 0, ?_, ?_, by simp⟩
  · intro s
    dsimp only
    split_ifs
    · exact ⟨le_min zero_le_one (div_nonneg hU (hw s₀).le), min_le_left _ _⟩
    · exact ⟨le_refl _, zero_le_one⟩
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc w s₀ * min 1 (U / w s₀) ≤ w s₀ * (U / w s₀) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hw s₀).le
      _ = U := by field_simp [(hw s₀).ne']

/-- The dual value of the moved-mix problem at a price `lam`: `lam · U + Σ_s max 0 (w' s − lam · w s)`. -/
noncomputable def pooledDual {ι : Type*} [Fintype ι] (w w' : ι → ℝ) (U lam : ℝ) : ℝ :=
  lam * U + ∑ s, max 0 (w' s - lam * w s)

/-- **Weak duality for a moved mix (Proposition 11.2(2)).** For rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U` and
any `lam ≥ 0`, `Σ_s w' s · p s ≤ lam · U + Σ_s max 0 (w' s − lam · w s)`. -/
theorem pooled_dual_bound {ι : Type*} [Fintype ι] (w w' p : ι → ℝ) (U : ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ s, w' s * p s ≤ pooledDual w w' U lam := by
  unfold pooledDual
  have hs : ∀ s, w' s * p s ≤ max 0 (w' s - lam * w s) + lam * (w s * p s) := by
    intro s
    have h1 : (w' s - lam * w s) * p s ≤ max 0 (w' s - lam * w s) := by
      rcases le_total 0 (w' s - lam * w s) with h | h
      · rw [max_eq_right h]; nlinarith [(hp s).1, (hp s).2]
      · rw [max_eq_left h]; nlinarith [(hp s).1]
    nlinarith
  calc ∑ s, w' s * p s ≤ ∑ s, (max 0 (w' s - lam * w s) + lam * (w s * p s)) :=
        Finset.sum_le_sum fun s _ => hs s
    _ = ∑ s, max 0 (w' s - lam * w s) + lam * ∑ s, w s * p s := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ lam * U + ∑ s, max 0 (w' s - lam * w s) := by nlinarith

/-- **The moved mix, sharp (Proposition 11.2(2)).** For shares `w s > 0`, new shares `w' s ≥ 0` and `U ≥ 0` there is a
price `lam ≥ 0` and rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U` that are the greedy vector: `p s = 1` where
`w' s / w s > lam`, `p s = 0` where `w' s / w s < lam`, and either the pooled premise binds (`Σ_s w s · p s = U`) or
`lam = 0` (everything fits); its value `Σ_s w' s · p s` equals the dual value at `lam`, so by weak duality it is the
largest value of `Σ_s w' s · q s` over every `q` that meets the premise. This is the paper's "setting `p_s = 1` at
the sites in decreasing order of `w'_s / w_s` until `Σ_s w_s p_s = U`, the last site partly": sites above the
critical ratio `lam` are set to `1`, sites below to `0`, and the sites at `lam` share what remains (any split of it
over sites at the same ratio has the same value). -/
theorem pooled_moved_sharp {ι : Type*} [Fintype ι] [Nonempty ι] (w w' : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hw' : ∀ s, 0 ≤ w' s) (hU : 0 ≤ U) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, w s * p s ≤ U ∧
      ∑ s, w' s * p s = pooledDual w w' U lam ∧
      (∀ s, lam < w' s / w s → p s = 1) ∧ (∀ s, w' s / w s < lam → p s = 0) ∧
      (lam = 0 ∨ ∑ s, w s * p s = U) ∧
      (∀ q : ι → ℝ, (∀ s, 0 ≤ q s ∧ q s ≤ 1) → ∑ s, w s * q s ≤ U → ∑ s, w' s * q s ≤ ∑ s, w' s * p s) := by
  classical
  set r : ι → ℝ := fun s => w' s / w s with hr
  have hr0 : ∀ s, 0 ≤ r s := fun s => div_nonneg (hw' s) (hw s).le
  have hrw : ∀ s, r s * w s = w' s := fun s => div_mul_cancel₀ (w' s) (hw s).ne'
  -- the sharp property follows from weak duality once the value equals the dual
  suffices H : ∃ lam : ℝ, 0 ≤ lam ∧ ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, w s * p s ≤ U ∧
      ∑ s, w' s * p s = pooledDual w w' U lam ∧
      (∀ s, lam < r s → p s = 1) ∧ (∀ s, r s < lam → p s = 0) ∧ (lam = 0 ∨ ∑ s, w s * p s = U) by
    obtain ⟨lam, hlam, p, hp, hpool, hval, h1, h2, h3⟩ := H
    exact ⟨lam, hlam, p, hp, hpool, hval, h1, h2, h3, fun q hq hqU => by
      rw [hval]; exact pooled_dual_bound w w' q U hq hqU lam hlam⟩
  by_cases hall : ∑ s, w s ≤ U
  · refine ⟨0, le_refl 0, fun _ => 1, fun _ => ⟨zero_le_one, le_refl 1⟩, by simpa using hall, ?_,
      fun _ _ => rfl, fun s hs => absurd hs (not_lt.mpr (hr0 s)), Or.inl rfl⟩
    unfold pooledDual
    simp only [mul_one, zero_mul, sub_zero, zero_add]
    exact Finset.sum_congr rfl fun s _ => (max_eq_right (hw' s)).symm
  push Not at hall
  let G : ℝ → ℝ := fun l => ∑ s, if l ≤ r s then w s else 0
  let F : ℝ → ℝ := fun l => ∑ s, if l < r s then w s else 0
  let R : Finset ℝ := Finset.univ.image r
  have hRne : R.Nonempty := Finset.univ_nonempty.image r
  let S : Finset ℝ := R.filter (fun l => U ≤ G l)
  have hmS : R.min' hRne ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, ?_⟩
    have : G (R.min' hRne) = ∑ s, w s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [ite_eq_left (Finset.min'_le _ _ (Finset.mem_image_of_mem r (Finset.mem_univ s)))]
    rw [this]; exact hall.le
  have hSne : S.Nonempty := ⟨_, hmS⟩
  set lam := S.max' hSne with hlam_def
  have hlamS : lam ∈ S := Finset.max'_mem _ _
  have hlamR : lam ∈ R := (Finset.mem_filter.mp hlamS).1
  have hGlam : U ≤ G lam := (Finset.mem_filter.mp hlamS).2
  obtain ⟨s₀, -, hs₀⟩ := Finset.mem_image.mp hlamR
  have hlam0 : 0 ≤ lam := hs₀ ▸ hr0 s₀
  have hF : F lam ≤ U := by
    by_contra hgt
    push Not at hgt
    let T : Finset ℝ := R.filter (fun l => lam < l)
    have hTne : T.Nonempty := by
      by_contra hT
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      have : F lam = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        rw [ite_eq_right]
        intro hlt
        have : r s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem r (Finset.mem_univ s), hlt⟩
        rw [hT] at this
        exact absurd this (Finset.notMem_empty _)
      linarith
    set r' := T.min' hTne
    have hr'T : r' ∈ T := Finset.min'_mem _ _
    have hr'R : r' ∈ R := (Finset.mem_filter.mp hr'T).1
    have hlr' : lam < r' := (Finset.mem_filter.mp hr'T).2
    have hG' : G r' = F lam := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : lam < r s
      · rw [ite_eq_left h, ite_eq_left (Finset.min'_le _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem r (Finset.mem_univ s), h⟩))]
      · rw [ite_eq_right h, ite_eq_right]
        intro h'
        exact h (lt_of_lt_of_le hlr' h')
    have : r' ∈ S := Finset.mem_filter.mpr ⟨hr'R, by rw [hG']; exact hgt.le⟩
    have := Finset.le_max' S r' this
    linarith
  let E : ℝ := ∑ s, if r s = lam then w s else 0
  have hGFE : G lam = F lam + E := by
    simp only [G, F, E, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h1 : lam < r s
    · rw [ite_eq_left h1.le, ite_eq_left h1, ite_eq_right (ne_of_gt h1)]; ring
    · by_cases h2 : r s = lam
      · rw [ite_eq_left h2.ge, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h => h2 (le_antisymm (not_lt.mp h1) h)), ite_eq_right h1, ite_eq_right h2]; ring
  have hEpos : 0 < E := by
    have : w s₀ ≤ E := by
      have := Finset.single_le_sum (f := fun s => if r s = lam then w s else 0)
        (fun s _ => by by_cases h : r s = lam <;> simp [h, (hw s).le]) (Finset.mem_univ s₀)
      simpa [hs₀] using this
    linarith [hw s₀]
  set θ := (U - F lam) / E with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hEpos.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hEpos]; linarith
  have hθE : θ * E = U - F lam := by rw [hθ]; field_simp
  refine ⟨lam, hlam0, fun s => if lam < r s then 1 else if r s = lam then θ else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    dsimp only
    split_ifs
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact ⟨hθ0, hθ1⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · -- the pooled sum equals U
    have : ∑ s, w s * (if lam < r s then 1 else if r s = lam then θ else 0) = F lam + θ * E := by
      simp only [F, E, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h1 : lam < r s
      · simp only [h1, ne_of_gt h1, ↓reduceIte]; ring
      · by_cases h2 : r s = lam
        · rw [h2]; simp only [lt_self_iff_false, ↓reduceIte]; ring
        · simp only [h1, h2, ↓reduceIte]; ring
    rw [this, hθE]; linarith
  · unfold pooledDual
    have hmax : ∀ s, max 0 (w' s - lam * w s) = if lam < r s then w' s - lam * w s else 0 := by
      intro s
      have e : w' s - lam * w s = (r s - lam) * w s := by rw [← hrw s]; ring
      split_ifs with h
      · exact max_eq_right (by rw [e]; exact mul_nonneg (by linarith) (hw s).le)
      · exact max_eq_left (by rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp h]) (hw s).le)
    have hval : ∑ s, w' s * (if lam < r s then 1 else if r s = lam then θ else 0) =
        ∑ s, (if lam < r s then w' s - lam * w s else 0) + lam * F lam + lam * (θ * E) := by
      simp only [F, E, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h1 : lam < r s
      · simp only [h1, ne_of_gt h1, ↓reduceIte]; ring
      · by_cases h2 : r s = lam
        · rw [← hrw s, h2]; simp only [lt_self_iff_false, ↓reduceIte]; ring
        · simp only [h1, h2, ↓reduceIte]; ring
    rw [hval, Finset.sum_congr rfl fun s _ => hmax s, hθE]
    ring
  · intro s hs; dsimp only; rw [ite_eq_left hs]
  · intro s hs; dsimp only; rw [ite_eq_right (not_lt.mpr hs.le), ite_eq_right (ne_of_lt hs)]
  · right
    have : ∑ s, w s * (if lam < r s then 1 else if r s = lam then θ else 0) = F lam + θ * E := by
      simp only [F, E, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h1 : lam < r s
      · simp only [h1, ne_of_gt h1, ↓reduceIte]; ring
      · by_cases h2 : r s = lam
        · rw [h2]; simp only [lt_self_iff_false, ↓reduceIte]; ring
        · simp only [h1, h2, ↓reduceIte]; ring
    rw [this, hθE]; ring

/-- **The moved mix, by the ratio alone (Proposition 11.2(2)).** For shares `w s > 0`, new shares `w' s ≥ 0` summing
to `1`, rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U`:
`Σ_s w' s · p s ≤ min 1 (U · max_s w' s / w s)`. -/
theorem pooled_moved_ratio {ι : Type*} [Fintype ι] [Nonempty ι] (w w' p : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hw' : ∀ s, 0 ≤ w' s) (hw'1 : ∑ s, w' s = 1)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) :
    ∑ s, w' s * p s ≤ min 1 (U * Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / w s)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / w s)
  have hM : ∀ s, w' s / w s ≤ M := fun s => Finset.le_sup' (fun s => w' s / w s) (Finset.mem_univ s)
  obtain ⟨s₀⟩ := (inferInstance : Nonempty ι)
  have hM0 : 0 ≤ M := le_trans (div_nonneg (hw' s₀) (hw s₀).le) (hM s₀)
  refine le_min ?_ ?_
  · calc ∑ s, w' s * p s ≤ ∑ s, w' s := Finset.sum_le_sum fun s _ =>
          mul_le_of_le_one_right (hw' s) (hp s).2
      _ = 1 := hw'1
  · have h := pooled_dual_bound w w' p U hp hpool M hM0
    unfold pooledDual at h
    have h0 : ∀ s, max 0 (w' s - M * w s) = 0 := by
      intro s
      apply max_eq_left
      have := hM s
      rw [div_le_iff₀ (hw s)] at this
      linarith
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    linarith [mul_comm M U]

/-- **The worked pooled records (Proposition 11.2, examples/design_screens.out part B).** (i) A site with `1/100` of
the work and a rate of `2/100`, beside one with `99/100` and a rate of `0`, pools to `1/5000`. (ii) Moving all the work
to the small site, every pair of rates in `[0, 1]` that pools to at most `1/5000` gives at most `1/50` there, and the
rates `(2/100, 0)` give `1/50`. (iii) With three sites `(1/2, 3/10, 1/5)`, `U = 3/10` and the work moved to
`(0, 1/2, 1/2)`: every admissible vector of rates gives at most `2/3`, the rates `(0, 1/3, 1)` meet the premise and
give `2/3`, while the ratio alone gives `U · max_s w'_s / w_s = 3/10 · 5/2 = 3/4`. -/
theorem worked_pooled :
    (1 / 100 : ℝ) * (2 / 100) + 99 / 100 * 0 = 1 / 5000 ∧
    (∀ p : Fin 2 → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → ∑ s, ![(1 / 100 : ℝ), 99 / 100] s * p s ≤ 1 / 5000 →
      ∑ s, ![(1 : ℝ), 0] s * p s ≤ 1 / 50) ∧
    ∑ s, ![(1 : ℝ), 0] s * ![(2 / 100 : ℝ), 0] s = 1 / 50 ∧
    (∀ p : Fin 3 → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → ∑ s, ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s * p s ≤ 3 / 10 →
      ∑ s, ![(0 : ℝ), 1 / 2, 1 / 2] s * p s ≤ 2 / 3) ∧
    ∑ s, ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s * ![(0 : ℝ), 1 / 3, 1] s ≤ 3 / 10 ∧
    ∑ s, ![(0 : ℝ), 1 / 2, 1 / 2] s * ![(0 : ℝ), 1 / 3, 1] s = 2 / 3 ∧
    Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 3 => ![(0 : ℝ), 1 / 2, 1 / 2] s / ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s)
      = 5 / 2 ∧
    min (1 : ℝ) (3 / 10 * (5 / 2)) = 3 / 4 := by
  refine ⟨by norm_num, fun p hp hpool => ?_, ?_, fun p hp hpool => ?_, ?_, ?_, ?_, ?_⟩
  · have h := pooled_dual_bound ![(1 / 100 : ℝ), 99 / 100] ![(1 : ℝ), 0] p (1 / 5000) hp hpool 100 (by norm_num)
    unfold pooledDual at h
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    simp only [max_def] at h
    norm_num at h
    linarith
  · simp [Fin.sum_univ_two]; norm_num
  · have h := pooled_dual_bound ![(1 / 2 : ℝ), 3 / 10, 1 / 5] ![(0 : ℝ), 1 / 2, 1 / 2] p (3 / 10) hp hpool (5 / 3)
      (by norm_num)
    unfold pooledDual at h
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h ⊢
    simp only [max_def] at h
    norm_num at h
    linarith
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · apply le_antisymm
    · apply Finset.sup'_le
      intro s _
      fin_cases s <;> simp <;> norm_num
    · have := Finset.le_sup' (fun s : Fin 3 => ![(0 : ℝ), 1 / 2, 1 / 2] s / ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s)
        (Finset.mem_univ 2)
      simp at this
      norm_num at this
      linarith
  · rw [min_eq_right (by norm_num)]; norm_num

/-! ### Proposition 11.11: the size of a harm -/

/-- The envelope `Ū_k = min(1, U_1, …, U_k)`, with `Ū_0 = 1`. -/
noncomputable def layerEnv (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => min (layerEnv U k) (U (k + 1))

/-- The tail `Pr(Y ≥ k) = Σ_{j=k}^{K} P j` of a law `P` on `{0, …, K}`. -/
noncomputable def layerTail (P : ℕ → ℝ) (K k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (K + 1), P j

/-- (helper) Summation by parts: `Σ_{j ≤ K} P j · g j = g 0 · Σ_{j ≤ K} P j + Σ_{k < K} (g (k+1) − g k) ·
Pr(Y ≥ k + 1)`. -/
theorem layer_cake_abel (K : ℕ) (P g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (K + 1), P j * g j =
      g 0 * ∑ j ∈ Finset.range (K + 1), P j + ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerTail P K (k + 1) := by
  induction K with
  | zero => simp [mul_comm]
  | succ K ih =>
    have htail : ∀ k ∈ Finset.range K, layerTail P (K + 1) (k + 1) = layerTail P K (k + 1) + P (K + 1) := by
      intro k hk
      have hk' : k + 1 ≤ K + 1 := by have := Finset.mem_range.mp hk; omega
      unfold layerTail
      rw [Finset.sum_Ico_succ_top hk']
    have hlast : layerTail P (K + 1) (K + 1) = P (K + 1) := by
      unfold layerTail; simp
    have htel : ∑ k ∈ Finset.range K, (g (k + 1) - g k) = g K - g 0 := Finset.sum_range_sub g K
    have hs : ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerTail P (K + 1) (k + 1) =
        ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerTail P K (k + 1) + (g K - g 0) * P (K + 1) := by
      rw [← htel, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [htail k hk]
      ring
    rw [Finset.sum_range_succ (fun j => P j * g j) (K + 1), ih, Finset.sum_range_succ (fun j => P j) (K + 1),
      Finset.sum_range_succ (fun k => (g (k + 1) - g k) * layerTail P (K + 1) (k + 1)) K, hlast, hs]
    ring

/-- (helper) Tails of a law fall: `Pr(Y ≥ k) ≤ Ū_k` for `k ≤ K` when the tails are bounded by `U`. -/
theorem layer_tail_le_env (K : ℕ) (P U : ℕ → ℝ) (hP : ∀ k, 0 ≤ P k)
    (hsum : ∑ k ∈ Finset.range (K + 1), P k = 1) (htail : ∀ k, 1 ≤ k → k ≤ K → layerTail P K k ≤ U k) :
    ∀ k, k ≤ K → layerTail P K k ≤ layerEnv U k := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold layerTail
    rw [← Finset.range_eq_Ico, hsum]
    simp [layerEnv]
  | succ k ih =>
    intro hk
    have hdrop : layerTail P K (k + 1) ≤ layerTail P K k := by
      unfold layerTail
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < K + 1)]
      linarith [hP k]
    exact le_min (le_trans hdrop (ih (by omega))) (htail (k + 1) (by omega) hk)

/-- **The size of a harm (Proposition 11.11).** Let `Y ∈ {0, …, K}` have law `P` (nonnegative, summing to `1`), let
`U k` bound `Pr(Y ≥ k)` for `k = 1, …, K`, and let `Ū_k = min(1, U_1, …, U_k)`. For every nondecreasing `g`,
`E[g(Y)] = Σ_{k ≤ K} P k · g k ≤ g 0 + Σ_{k=1}^{K} (g k − g (k − 1)) · Ū_k` (the sum written over `k < K` with
`k + 1` in place of `k`). -/
theorem layer_cake_le (K : ℕ) (P U g : ℕ → ℝ) (hP : ∀ k, 0 ≤ P k)
    (hsum : ∑ k ∈ Finset.range (K + 1), P k = 1) (htail : ∀ k, 1 ≤ k → k ≤ K → layerTail P K k ≤ U k)
    (hg : Monotone g) :
    ∑ k ∈ Finset.range (K + 1), P k * g k ≤ g 0 + ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerEnv U (k + 1) := by
  rw [layer_cake_abel, hsum, mul_one]
  have henv := layer_tail_le_env K P U hP hsum htail
  have hS : ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerTail P K (k + 1) ≤
      ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerEnv U (k + 1) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k + 1 ≤ K := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_left (henv (k + 1) hk') (by linarith [hg (Nat.le_succ k)])
  linarith

/-- **The size of a harm, attained (Proposition 11.11).** For bounds `U k ≥ 0` (`k ≥ 1`) the law
`Pr(Y = k) = Ū_k − Ū_{k+1}` (`Ū_{K+1} = 0`) on `{0, …, K}` is a law, has `Pr(Y ≥ k) = Ū_k ≤ U k` for `1 ≤ k ≤ K`, and
for every `g` its mean `E[g(Y)]` equals `g 0 + Σ_{k=1}^{K} (g k − g (k − 1)) · Ū_k`. -/
theorem layer_cake_attained (K : ℕ) (U g : ℕ → ℝ) (hU : ∀ k, 1 ≤ k → 0 ≤ U k) :
    ∃ P : ℕ → ℝ, (∀ k, 0 ≤ P k) ∧ ∑ k ∈ Finset.range (K + 1), P k = 1 ∧
      (∀ k, 1 ≤ k → k ≤ K → layerTail P K k ≤ U k) ∧ (∀ k, k ≤ K → layerTail P K k = layerEnv U k) ∧
      ∑ k ∈ Finset.range (K + 1), P k * g k =
        g 0 + ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerEnv U (k + 1) := by
  have henv0 : ∀ k, 0 ≤ layerEnv U k := by
    intro k
    induction k with
    | zero => simp [layerEnv]
    | succ k ih => exact le_min ih (hU (k + 1) (by omega))
  have henvle : ∀ k, layerEnv U (k + 1) ≤ layerEnv U k := fun k => min_le_left _ _
  let Q : ℕ → ℝ := fun j => if j ≤ K then layerEnv U j else 0
  let P : ℕ → ℝ := fun j => Q j - Q (j + 1)
  have hPnn : ∀ k, 0 ≤ P k := by
    intro k
    simp only [P, Q]
    split_ifs with h1 h2
    · linarith [henvle k]
    · linarith [henv0 k]
    · omega
    · simp
  have htailQ : ∀ k, k ≤ K → layerTail P K k = layerEnv U k := by
    intro k hk
    unfold layerTail
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun i => Q (k + i)) (K + 1 - k)
    simp only [P]
    rw [show (∑ i ∈ Finset.range (K + 1 - k), (Q (k + i) - Q (k + i + 1))) =
        ∑ i ∈ Finset.range (K + 1 - k), ((fun i => Q (k + i)) i - (fun i => Q (k + i)) (i + 1)) from rfl, h]
    simp only [Q, add_zero, ite_eq_left hk]
    rw [ite_eq_right (by omega)]
    ring
  have hsumP : ∑ k ∈ Finset.range (K + 1), P k = 1 := by
    have := htailQ 0 (Nat.zero_le K)
    unfold layerTail at this
    rw [← Finset.range_eq_Ico] at this
    rw [this]; simp [layerEnv]
  refine ⟨P, hPnn, hsumP, fun k hk1 hkK => ?_, htailQ, ?_⟩
  · rw [htailQ k hkK]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact min_le_right _ _
  · rw [layer_cake_abel, hsumP, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [htailQ (k + 1) (by have := Finset.mem_range.mp hk; omega)]

/-- The worked bounds `(1/100, 2/100, 1/1000)` at one, two and three people. -/
noncomputable def sizeU (k : ℕ) : ℝ := if k = 1 then 1 / 100 else if k = 2 then 2 / 100 else 1 / 1000

/-- **The worked envelope (Proposition 11.11, examples/design_screens.out part H).** For the bounds
`(1/100, 2/100, 1/1000)` on `Pr(Y ≥ 1), Pr(Y ≥ 2), Pr(Y ≥ 3)`: summed as they stand they give `31/1000`; the envelope is
`(1/100, 1/100, 1/1000)`, so every law on `{0, …, 3}` that meets the bounds has `E[Y] ≤ 21/1000`, and a law that meets
them has `E[Y] = 21/1000`. -/
theorem worked_size_envelope :
    sizeU 1 + sizeU 2 + sizeU 3 = 31 / 1000 ∧
    layerEnv sizeU 1 = 1 / 100 ∧ layerEnv sizeU 2 = 1 / 100 ∧ layerEnv sizeU 3 = 1 / 1000 ∧
    (∀ P : ℕ → ℝ, (∀ k, 0 ≤ P k) → ∑ k ∈ Finset.range 4, P k = 1 →
      (∀ k, 1 ≤ k → k ≤ 3 → layerTail P 3 k ≤ sizeU k) → ∑ k ∈ Finset.range 4, P k * k ≤ 21 / 1000) ∧
    (∃ P : ℕ → ℝ, (∀ k, 0 ≤ P k) ∧ ∑ k ∈ Finset.range 4, P k = 1 ∧
      (∀ k, 1 ≤ k → k ≤ 3 → layerTail P 3 k ≤ sizeU k) ∧ ∑ k ∈ Finset.range 4, P k * k = 21 / 1000) := by
  have e1 : layerEnv sizeU 1 = 1 / 100 := by
    simp only [layerEnv, sizeU]; norm_num
  have e2 : layerEnv sizeU 2 = 1 / 100 := by
    rw [show layerEnv sizeU 2 = min (layerEnv sizeU 1) (sizeU 2) from rfl, e1]; simp only [sizeU]; norm_num
  have e3 : layerEnv sizeU 3 = 1 / 1000 := by
    rw [show layerEnv sizeU 3 = min (layerEnv sizeU 2) (sizeU 3) from rfl, e2]; simp only [sizeU]; norm_num
  have hbound : ∑ k ∈ Finset.range 3, (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * layerEnv sizeU (k + 1) = 21 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl, e1, e2, e3]
    norm_num
  have hUnn : ∀ k, 1 ≤ k → 0 ≤ sizeU k := by
    intro k _; simp only [sizeU]; split_ifs <;> norm_num
  refine ⟨by simp only [sizeU]; norm_num, e1, e2, e3, fun P hP hs ht => ?_, ?_⟩
  · have := layer_cake_le 3 P sizeU (fun k => (k : ℝ)) hP hs ht Nat.mono_cast
    simp only [Nat.cast_zero, zero_add] at this
    linarith
  · obtain ⟨P, hP, hs, ht, -, hv⟩ := layer_cake_attained 3 sizeU (fun k => (k : ℝ)) hUnn
    refine ⟨P, hP, hs, ht, ?_⟩
    rw [hv]
    simp only [Nat.cast_zero, zero_add]
    exact hbound

/-- **Two plans of equal chance (Proposition 11.11's example, examples/design_screens.out part H).** On
`{0, …, 100}`, one plan harms one person with chance `1/1000` and another harms `100` with chance `1/1000`. Both have
`Pr(Y ≥ 1) = 1/1000`; `Pr(Y ≥ 10)` is `0` for the first and `1/1000` for the second; and the expected number reached
is `1/1000` against `1/10`. -/
theorem worked_size_plans :
    let P1 : ℕ → ℝ := fun j => (if j = 0 then 999 / 1000 else 0) + (if j = 1 then 1 / 1000 else 0)
    let P2 : ℕ → ℝ := fun j => (if j = 0 then 999 / 1000 else 0) + (if j = 100 then 1 / 1000 else 0)
    layerTail P1 100 1 = 1 / 1000 ∧ layerTail P2 100 1 = 1 / 1000 ∧
    layerTail P1 100 10 = 0 ∧ layerTail P2 100 10 = 1 / 1000 ∧
    ∑ k ∈ Finset.range 101, P1 k * k = 1 / 1000 ∧ ∑ k ∈ Finset.range 101, P2 k * k = 1 / 10 := by
  intro P1 P2
  simp only [P1, P2, layerTail, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_Ico, Finset.mem_range]
  norm_num

/-! ### "The size of a harm": two losses to one person -/

/-- An outcome of the two-period example: the fair draw `b` (which person), and whether a loss occurs in period 1 and
in period 2. -/
abbrev RepOut := Bool × Bool × Bool

/-- Its chance: the draw is fair, and each period has a loss with chance `1/100`, independently. -/
noncomputable def repW (o : RepOut) : ℝ :=
  1 / 2 * (if o.2.1 then 1 / 100 else 99 / 100) * (if o.2.2 then 1 / 100 else 99 / 100)

/-- The chance of an event of the two-period example. -/
noncomputable def repProb (E : RepOut → Prop) [DecidablePred E] : ℝ := ∑ o, if E o then repW o else 0

/-- **Two losses to one person ("The size of a harm", examples/repeat_burden.out).** Two people share two periods,
each with chance `1/100` of one loss, independently. Policy R gives person `b` (a fair draw) period 1 and the other
person period 2; policy F gives both periods to person `b`. The chances sum to `1`. Under both: the chance of a loss in
each period is `1/100` and of at least one loss `199/10000` (`0.0199`), and each person's chance of a loss in each
period is `1/200`. Without R's draw (person `false` always takes period 1) that person's chances are `1/100` and `0`.
Only F gives one person two losses: some person has two with chance `1/10000` (100 per million), a given person with
chance `1/20000` (50 per million); under R both chances are `0`. -/
theorem worked_repeat :
    repProb (fun _ => True) = 1 ∧
    repProb (fun o => o.2.1 = true) = 1 / 100 ∧ repProb (fun o => o.2.2 = true) = 1 / 100 ∧
    repProb (fun o => o.2.1 = true ∨ o.2.2 = true) = 199 / 10000 ∧
    -- policy R: period 1 to person b, period 2 to person !b
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true) = 1 / 200 ∧
      repProb (fun o => (!o.1) = i ∧ o.2.2 = true) = 1 / 200) ∧
    -- policy F: both periods to person b
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true) = 1 / 200 ∧
      repProb (fun o => o.1 = i ∧ o.2.2 = true) = 1 / 200) ∧
    -- R without its draw: person false takes period 1, person true period 2
    repProb (fun o => o.2.1 = true) = 1 / 100 ∧ repProb (fun _ => False) = 0 ∧
    -- two losses to one person: under R the owners of the two periods differ
    repProb (fun o => ∃ i : Bool, o.1 = i ∧ (!o.1) = i ∧ o.2.1 = true ∧ o.2.2 = true) = 0 ∧
    repProb (fun o => o.2.1 = true ∧ o.2.2 = true) = 1 / 10000 ∧
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true ∧ o.2.2 = true) = 1 / 20000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intro i) <;> (try cases i) <;>
    simp [repProb, repW, Fintype.sum_prod_type] <;> norm_num

end Design

end Veil.Stock2
