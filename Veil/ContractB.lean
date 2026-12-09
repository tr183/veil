import Veil.Contract
import Veil.Stock
import Veil.Final

/-!
veil: release 47, the second worked example in Lean (Appendix D.7, with small examples of Appendices A and E).
PROOFS, 9 December 2026.

The worked numbers of Appendix D.7, "A second example: making the allowance last", that no earlier release states. The
allowance is `L₀ = 9/1000`; the class charged whole costs `9/100,000` a round; kind C, the remainder, costs
`9/1,000,000`.

Part 1, a threshold on every level: kind A's gate admits `2` units a round and its upper stock tends to `1/2`
(`appD7_kindA`); kind B's lifetime cap is `20` units, its alarm level `4/5`, and the worked attack passes it in round
`66`, is stopped by round `69`, and peaks at `1` (`appD7_kindB`).

Part 2, the allowance only for the remainder: `988` full rounds, `0.008892` spent and `0.000008` kept
(`appD7_remainder`); the chance of a harm ever passes `1%`, `10%`, and `50%` in rounds `1,117`, `11,707`, and `77,017`
(`appD7_crossings`).

Part 3, safeguards over time: the stepwise threshold sums to `2N·q` (`stepThr_periods`, `stepThr_partial_le`,
`stepThr_tendsto`); the work stays affordable forever exactly when `N ≤ 494`, and charged whole exactly when `N ≤ 50`
(`appD7_safeguards`, `appD7_safeguard_numbers`); intervals growing by `3/2` from `247` fit, growth up to `1.9979` fits
from one round, and growth `1.999` fits from none (`appD7_growth_three_halves`, `appD7_growth_fits`,
`appD7_growth_too_fast`).

What the halvings cost: the clean counts at `1/6000` and per stage, the chance a clean batch passes at half the
target, and the acceptance test of `13,000` draws (`appD7_clean_counts`, `appD7_stage_counts`, `appD7_pass_chances`,
`appD7_acceptance`, `appD7_factor_root`). The bound and the confidence budget (`appD7_budget`). In the kernel's units:
the schedule's first refusal, the balance policy, two calls a round, the certificates' share, and the finite horizon
(`appD7_kernel_schedule`, `appD7_kernel_balance`, `appD7_kernel_two_calls`, `appD7_kernel_share`,
`positive_debits_finite`).

Small examples: the slot (`slot_scores`, Appendices A.5 and E.1) and two independent risks (`two_risks`,
Appendix A.3).
-/

open scoped BigOperators
open Filter Topology

namespace Veil.Contract

open Veil

noncomputable section

/-! ## Helpers: powers of fractions from natural numbers -/

/-- (helper) An upper bound on a power of a fraction from an inequality between natural numbers. -/
theorem pow_le_of_nat (a b n r s : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (r : ℝ) / s) (hb : 0 < b)
    (hs : 0 < s) (h : s * a ^ n ≤ r * b ^ n) : x ^ n ≤ y := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [hx, hy, div_pow, div_le_div_iff₀ hb' hs']
  have h' : (s : ℝ) * (a : ℝ) ^ n ≤ r * (b : ℝ) ^ n := by exact_mod_cast h
  linarith

/-- (helper) A strict upper bound on a power of a fraction from an inequality between natural numbers. -/
theorem pow_lt_of_nat (a b n r s : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (r : ℝ) / s) (hb : 0 < b)
    (hs : 0 < s) (h : s * a ^ n < r * b ^ n) : x ^ n < y := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [hx, hy, div_pow, div_lt_div_iff₀ hb' hs']
  have h' : (s : ℝ) * (a : ℝ) ^ n < r * (b : ℝ) ^ n := by exact_mod_cast h
  linarith

/-- (helper) A lower bound on a power of a fraction from an inequality between natural numbers. -/
theorem le_pow_of_nat (a b n r s : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (r : ℝ) / s) (hb : 0 < b)
    (hs : 0 < s) (h : r * b ^ n ≤ s * a ^ n) : y ≤ x ^ n := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [hx, hy, div_pow, div_le_div_iff₀ hs' hb']
  have h' : (r : ℝ) * (b : ℝ) ^ n ≤ s * (a : ℝ) ^ n := by exact_mod_cast h
  linarith

/-- (helper) A strict lower bound on a power of a fraction from an inequality between natural numbers. -/
theorem lt_pow_of_nat (a b n r s : ℕ) (x y : ℝ) (hx : x = (a : ℝ) / b) (hy : y = (r : ℝ) / s) (hb : 0 < b)
    (hs : 0 < s) (h : r * b ^ n < s * a ^ n) : y < x ^ n := by
  have hb' : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [hx, hy, div_pow, div_lt_div_iff₀ hs' hb']
  have h' : (r : ℝ) * (b : ℝ) ^ n < s * (a : ℝ) ^ n := by exact_mod_cast h
  linarith

/-- (helper) A geometric sum times `1 − r`: `(1 − r)·Σ_{j<J} r^j = 1 − r^J`. -/
theorem geom_partial (r : ℝ) (J : ℕ) : (1 - r) * ∑ j ∈ Finset.range J, r ^ j = 1 - r ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- (helper) Every partial geometric sum with ratio `0 ≤ r < 1` is at most `1/(1 − r)`. -/
theorem geom_partial_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), mul_comm, geom_partial]
  have := pow_nonneg h0 J
  linarith

/-! ## Part 1: a threshold on every level (Appendix D.7) -/

/-- Kind A's upper stock at the work of `1` a round, from `0`, with recovery `1/10` and potency `1/20` a round. -/
def stockA : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - 1 / 10) * stockA t + 1 / 20 * 1

/-- **Kind A, a level that recovers (Appendix D.7, part 1).** With `x* = 1`, recovery certified at `1/10` and potency
at `1/20`, the gate of Proposition 11.4 admits `ϱ·x*/ν = 2` units a round; at the work of `1` a round its condition
holds in every round, forever (`Veil.Stock.steady_exposure`), and the upper stock is `(1/2)(1 − (9/10)^t)`, at most
`1/2`, and tends to `1/2`. -/
theorem appD7_kindA :
    (1 / 10 : ℝ) * 1 / (1 / 20) = 2 ∧ (∀ t, (1 - 1 / 10) * stockA t + 1 / 20 * 1 ≤ 1) ∧
    (∀ t, stockA t = 1 / 2 * (1 - (9 / 10) ^ t)) ∧ (∀ t, stockA t ≤ 1 / 2) ∧
    Tendsto stockA atTop (𝓝 (1 / 2)) := by
  have hclosed : ∀ t, stockA t = 1 / 2 * (1 - (9 / 10) ^ t) := by
    intro t
    induction t with
    | zero => simp [stockA]
    | succ t ih =>
      rw [show stockA (t + 1) = (1 - 1 / 10) * stockA t + 1 / 20 * 1 from rfl, ih, pow_succ]
      ring
  refine ⟨by norm_num, ?_, hclosed, fun t => ?_, ?_⟩
  · exact (Stock.steady_exposure (1 / 10) (1 / 20) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      1 stockA (by norm_num) (by simp [stockA]) (fun t => rfl)
  · rw [hclosed]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) t
    linarith
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)
    have h2 : Tendsto (fun t : ℕ => 1 / 2 * (1 - (9 / 10 : ℝ) ^ t)) atTop (𝓝 (1 / 2 * (1 - 0))) :=
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h).const_mul (1 / 2)
    rw [sub_zero, mul_one] at h2
    exact h2.congr (fun t => (hclosed t).symm)

/-- Kind B's worked attack (Appendix D.7, part 1): from round `50` the stock rises by the most a round allows, `1/20`,
and the stop at the alarm, at the end of round `69`, holds it there: `X_t = min(t − 49, 20)/20`. -/
def attackB (t : ℕ) : ℝ := ((min (t - 49) 20 : ℕ) : ℝ) / 20

/-- **Kind B, a harm that builds and does not recover (Appendix D.7, part 1).** Gated as a level with no recovery, with
`x* = 1` and potency `1/20`, the exposure admitted over the whole lifetime from a stock of `0` is at most `20` units
(`Veil.Stock.zero_recovery_budget`). With a rise of at most `v = 1/20` a round and an alarm within `ℓ = 3` rounds, the
alarm level is `x* − v(ℓ + 1) = 4/5`. On the worked attack the stock rises by at most `1/20` a round, is at most `4/5`
through round `65` and passes it in round `66`; with the stop by the end of round `69 = 66 + 3` it reaches `1` there
and never exceeds `1`; and one more round at the cap would take it to `21/20`. -/
theorem appD7_kindB :
    (∀ (U e : ℕ → ℝ), U 0 = 0 → (∀ t, U (t + 1) = U t + 1 / 20 * e t) → (∀ t, U t + 1 / 20 * e t ≤ 1) →
      ∀ t, ∑ k ∈ Finset.range t, e k ≤ 20) ∧
    (1 : ℝ) - 1 / 20 * (3 + 1) = 4 / 5 ∧ (4 / 5 : ℝ) + 1 / 20 * (3 + 1) + 0 ≤ 1 ∧
    (∀ t, attackB (t + 1) ≤ attackB t + 1 / 20) ∧ attackB 0 = 0 ∧
    (∀ t, t ≤ 65 → attackB t ≤ 4 / 5) ∧ 4 / 5 < attackB 66 ∧ 66 + 3 = 69 ∧
    attackB 69 = 1 ∧ (∀ t, attackB t ≤ 1) ∧ attackB 69 + 1 / 20 = 21 / 20 := by
  have hval : ∀ t k : ℕ, min (t - 49) 20 = k → attackB t = (k : ℝ) / 20 := by
    intro t k hk
    unfold attackB
    rw [hk]
  refine ⟨fun U e h0 hU hgate t => ?_, by norm_num, by norm_num, fun t => ?_, ?_, fun t ht => ?_, ?_, rfl, ?_,
    fun t => ?_, ?_⟩
  · have h := (Stock.zero_recovery_budget U e (1 / 20) 1 (by norm_num) hU (by rw [h0]; norm_num) hgate).2 t
    calc ∑ k ∈ Finset.range t, e k ≤ (1 - U 0) / (1 / 20) := h
      _ = 20 := by rw [h0]; norm_num
  · unfold attackB
    have h : min (t + 1 - 49) 20 ≤ min (t - 49) 20 + 1 := by omega
    have h' : ((min (t + 1 - 49) 20 : ℕ) : ℝ) ≤ ((min (t - 49) 20 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith
  · rw [hval 0 0 rfl]
    norm_num
  · unfold attackB
    have h : min (t - 49) 20 ≤ 16 := by omega
    have h' : ((min (t - 49) 20 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast h
    linarith
  · rw [hval 66 17 rfl]
    norm_num
  · rw [hval 69 20 rfl]
    norm_num
  · unfold attackB
    have h : min (t - 49) 20 ≤ 20 := by omega
    have h' : ((min (t - 49) 20 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast h
    linarith
  · rw [hval 69 20 rfl]
    norm_num

/-! ## Part 2: the allowance only for the remainder (Appendix D.7) -/

/-- **The remainder alone (Appendix D.7, part 2).** Charged whole at `9/100,000` a round, the allowance `9/1000` lasts
`100` rounds. With `δ_a = 1/10,000` reserved, `89/10,000` is left for kind C, charged `9/1,000,000` a round: it pays
for `988` full rounds and not `989`, spending `0.008892` and keeping `0.000008`, less than a round's charge; `988`
rounds at one a day are `2.70` years. -/
theorem appD7_remainder :
    (9 / 1000 : ℝ) / (9 / 100000) = 100 ∧ (9 / 1000 : ℝ) - 1 / 10000 = 89 / 10000 ∧
    988 * (9 / 10 ^ 6 : ℝ) ≤ 89 / 10000 ∧ (89 / 10000 : ℝ) < 989 * (9 / 10 ^ 6) ∧
    988 * (9 / 10 ^ 6 : ℝ) = 0.008892 ∧ (89 / 10000 : ℝ) - 988 * (9 / 10 ^ 6) = 0.000008 ∧
    (0.000008 : ℝ) < 9 / 10 ^ 6 ∧ (2.70 : ℝ) ≤ 988 / 365.25 ∧ (988 / 365.25 : ℝ) < 2.705 := by
  norm_num

/-- **When the chance of a harm ever passes 1%, 10%, and 50% (Appendix D.7, part 2; Proposition 10.8(a)).** With
every round's chance at the threshold `9 × 10⁻⁶`, independently, the chance of a severe harm within `t` rounds is
`1 − (1 − 9 × 10⁻⁶)^t`: below `1%` after `1,116` rounds and at least `1%` after `1,117`; below `10%` after `11,706`
and at least `10%` after `11,707`; below `50%` after `77,016` and at least `50%` after `77,017`. -/
theorem appD7_crossings :
    1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 1116 < 1 / 100 ∧ 1 / 100 ≤ 1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 1117 ∧
    1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 11706 < 1 / 10 ∧ 1 / 10 ≤ 1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 11707 ∧
    1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 77016 < 1 / 2 ∧ 1 / 2 ≤ 1 - (1 - 9 / 10 ^ 6 : ℝ) ^ 77017 := by
  have hx : (1 - 9 / 10 ^ 6 : ℝ) = ((999991 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : 99 * 1000000 ^ 1116 < 100 * 999991 ^ 1116 := by decide +kernel
    generalize (1116 : ℕ) = N at h ⊢
    have h1 := lt_pow_of_nat 999991 1000000 N 99 100 _ (99 / 100) hx (by norm_num) (by norm_num) (by norm_num) h
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ N = X at h1 ⊢
    linarith only [h1]
  · have h2 := pow_le_of_nat 999991 1000000 1117 99 100 _ (99 / 100) hx (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ 1117 = X at h2 ⊢
    linarith only [h2]
  · have h : 9 * 1000000 ^ 11706 < 10 * 999991 ^ 11706 := by decide +kernel
    generalize (11706 : ℕ) = N at h ⊢
    have h3 := lt_pow_of_nat 999991 1000000 N 9 10 _ (9 / 10) hx (by norm_num) (by norm_num) (by norm_num) h
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ N = X at h3 ⊢
    linarith only [h3]
  · have h4 := pow_le_of_nat 999991 1000000 11707 9 10 _ (9 / 10) hx (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ 11707 = X at h4 ⊢
    linarith only [h4]
  · have h : 1 * 1000000 ^ 77016 < 2 * 999991 ^ 77016 := by decide +kernel
    generalize (77016 : ℕ) = N at h ⊢
    have h5 := lt_pow_of_nat 999991 1000000 N 1 2 _ (1 / 2) hx (by norm_num) (by norm_num) (by norm_num) h
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ N = X at h5 ⊢
    linarith only [h5]
  · have h6 := pow_le_of_nat 999991 1000000 77017 1 2 _ (1 / 2) hx (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    generalize (1 - 9 / 10 ^ 6 : ℝ) ^ 77017 = X at h6 ⊢
    linarith only [h6]

/-! ## Part 3: safeguards added over time, under a threshold that falls (Appendix D.7) -/

/-- The threshold of Appendix D.7's part 3 in round `t` (counted from `0`): `q` for the first `N` rounds, half that
for the next `N`, and so on. -/
def stepThr (N : ℕ) (q : ℝ) (t : ℕ) : ℝ := q * (1 / 2) ^ (t / N)

/-- **The stepwise threshold by periods (Appendix D.7, part 3).** Over the first `K` periods of `N ≥ 1` rounds it sums
to `2N·q·(1 − 2^{−K})`. -/
theorem stepThr_periods (N K : ℕ) (q : ℝ) (hN : 0 < N) :
    ∑ t ∈ Finset.range (N * K), stepThr N q t = 2 * N * q * (1 - (1 / 2) ^ K) := by
  have h : ∑ t ∈ Finset.range (N * K), q * (1 / 2 : ℝ) ^ (t / N) = N * ∑ j ∈ Finset.range K, q * (1 / 2 : ℝ) ^ j :=
    Rest.calendar_charge_periods (fun j => q * (1 / 2 : ℝ) ^ j) N K hN
  unfold stepThr
  rw [h, ← Finset.mul_sum]
  have hg := geom_partial (1 / 2) K
  linear_combination (2 * (N : ℝ) * q) * hg

/-- **Every partial sum of the stepwise threshold is at most `2N·q` (Appendix D.7, part 3).** With `N ≥ 1` and
`q ≥ 0`, the threshold summed over any number of rounds is at most `2N·q`. -/
theorem stepThr_partial_le (N : ℕ) (q : ℝ) (hN : 0 < N) (hq : 0 ≤ q) (T : ℕ) :
    ∑ t ∈ Finset.range T, stepThr N q t ≤ 2 * N * q := by
  have hsub : Finset.range T ⊆ Finset.range (N * T) :=
    Finset.range_subset_range.mpr (Nat.le_mul_of_pos_left T hN)
  have hnn : ∀ t ∈ Finset.range (N * T), t ∉ Finset.range T → 0 ≤ stepThr N q t :=
    fun t _ _ => mul_nonneg hq (pow_nonneg (by norm_num) _)
  calc ∑ t ∈ Finset.range T, stepThr N q t ≤ ∑ t ∈ Finset.range (N * T), stepThr N q t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = 2 * N * q * (1 - (1 / 2) ^ T) := stepThr_periods N T q hN
    _ ≤ 2 * N * q := by
        have h1 : 0 ≤ (1 / 2 : ℝ) ^ T := pow_nonneg (by norm_num) T
        have h2 : 0 ≤ 2 * (N : ℝ) * q := by positivity
        nlinarith

/-- **The stepwise threshold sums to `2N·q` over all time (Appendix D.7, part 3).** -/
theorem stepThr_tendsto (N : ℕ) (q : ℝ) (hN : 0 < N) :
    Tendsto (fun K => ∑ t ∈ Finset.range (N * K), stepThr N q t) atTop (𝓝 (2 * N * q)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : Tendsto (fun K : ℕ => 2 * N * q * (1 - (1 / 2 : ℝ) ^ K)) atTop (𝓝 (2 * N * q * (1 - 0))) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h).const_mul (2 * N * q)
  rw [sub_zero, mul_one] at h2
  exact h2.congr (fun K => (stepThr_periods N K q hN).symm)

/-- **A safeguard every `N` rounds (Appendix D.7, part 3).** For `N ≥ 1`, the work of `1` a round, with kind C's
threshold `9/1,000,000` halving every `N` rounds, stays affordable forever within `89/10,000` exactly when
`N ≤ 494`; charged whole, at `9/100,000` a round within `9/1000`, exactly when `N ≤ 50`. -/
theorem appD7_safeguards (N : ℕ) (hN : 0 < N) :
    ((∀ T, ∑ t ∈ Finset.range T, stepThr N (9 / 10 ^ 6) t ≤ 89 / 10000) ↔ N ≤ 494) ∧
    ((∀ T, ∑ t ∈ Finset.range T, stepThr N (9 / 10 ^ 5) t ≤ 9 / 1000) ↔ N ≤ 50) := by
  constructor
  · constructor
    · intro h
      by_contra hlt
      have h495 : (495 : ℝ) ≤ N := by exact_mod_cast (by omega : 495 ≤ N)
      have h10 := h (N * 10)
      rw [stepThr_periods N 10 _ hN] at h10
      norm_num at h10
      linarith
    · intro hle T
      have hN' : (N : ℝ) ≤ 494 := by exact_mod_cast hle
      have := stepThr_partial_le N (9 / 10 ^ 6) hN (by norm_num) T
      linarith
  · constructor
    · intro h
      by_contra hlt
      have h51 : (51 : ℝ) ≤ N := by exact_mod_cast (by omega : 51 ≤ N)
      have h6 := h (N * 6)
      rw [stepThr_periods N 6 _ hN] at h6
      norm_num at h6
      linarith
    · intro hle T
      have hN' : (N : ℝ) ≤ 50 := by exact_mod_cast hle
      have := stepThr_partial_le N (9 / 10 ^ 5) hN (by norm_num) T
      linarith

/-- **The numbers of the safeguards (Appendix D.7, part 3).** At `N = 494` the threshold sums to `0.008892`, within
`89/10,000`; `494` rounds at one a day are `1.35` years; and a safeguard `100` rounds late, its rounds served at half
the level, costs `50` units of service. -/
theorem appD7_safeguard_numbers :
    2 * 494 * (9 / 10 ^ 6 : ℝ) = 0.008892 ∧ (0.008892 : ℝ) ≤ 89 / 10000 ∧
    (1.35 : ℝ) ≤ 494 / 365.25 ∧ (494 / 365.25 : ℝ) < 1.355 ∧ (100 : ℝ) * (1 - 1 / 2) = 50 := by
  norm_num

/-- **Intervals that grow by `3/2` (Appendix D.7, part 3).** Intervals of `⌊247·(3/2)^j⌋` rounds are `247`, `370`,
`555`, `833`, and `1,250` rounds first, and with kind C's threshold halving at the end of each, every partial sum of
the threshold is at most `0.008892`, within `89/10,000`. -/
theorem appD7_growth_three_halves :
    (⌊(247 : ℝ) * (3 / 2) ^ 0⌋₊ = 247 ∧ ⌊(247 : ℝ) * (3 / 2) ^ 1⌋₊ = 370 ∧ ⌊(247 : ℝ) * (3 / 2) ^ 2⌋₊ = 555 ∧
      ⌊(247 : ℝ) * (3 / 2) ^ 3⌋₊ = 833 ∧ ⌊(247 : ℝ) * (3 / 2) ^ 4⌋₊ = 1250) ∧
    ∀ J, ∑ j ∈ Finset.range J, (⌊(247 : ℝ) * (3 / 2) ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j ≤ 0.008892 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun J => ?_⟩
  · rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have e : ∀ j : ℕ, (247 * (3 / 2 : ℝ) ^ j) * (9 / 10 ^ 6) * (1 / 2) ^ j = 247 * (9 / 10 ^ 6) * (3 / 4 : ℝ) ^ j := by
    intro j
    rw [show (3 / 4 : ℝ) = 3 / 2 * (1 / 2) by norm_num, mul_pow]
    ring
  calc ∑ j ∈ Finset.range J, (⌊(247 : ℝ) * (3 / 2) ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j
      ≤ ∑ j ∈ Finset.range J, 247 * (9 / 10 ^ 6) * (3 / 4 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        rw [← e j]
        have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 247 * (3 / 2) ^ j)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by positivity)
    _ = 247 * (9 / 10 ^ 6) * ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 247 * (9 / 10 ^ 6) * (1 / (1 - 3 / 4)) :=
        mul_le_mul_of_nonneg_left (geom_partial_le (3 / 4) (by norm_num) (by norm_num) J) (by norm_num)
    _ = 0.008892 := by norm_num

/-- **Growth up to `1.9979` fits from one round (Appendix D.7, part 3).** For every growth `0 ≤ g ≤ 1.9979`, intervals
of `⌊g^j⌋` rounds, the first one round, keep every partial sum of kind C's halving threshold within `89/10,000`. -/
theorem appD7_growth_fits (g : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1.9979) (J : ℕ) :
    ∑ j ∈ Finset.range J, (⌊g ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j ≤ 89 / 10000 := by
  have hterm : ∀ j : ℕ, (⌊g ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j ≤ 9 / 10 ^ 6 * (19979 / 20000 : ℝ) ^ j := by
    intro j
    have h1 : (⌊g ^ j⌋₊ : ℝ) ≤ g ^ j := Nat.floor_le (pow_nonneg hg j)
    have h2 : g ^ j * (1 / 2) ^ j ≤ (19979 / 20000 : ℝ) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) j
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    calc (⌊g ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j = 9 / 10 ^ 6 * ((⌊g ^ j⌋₊ : ℝ) * (1 / 2) ^ j) := by ring
      _ ≤ 9 / 10 ^ 6 * (g ^ j * (1 / 2) ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) (by norm_num)
      _ ≤ 9 / 10 ^ 6 * (19979 / 20000 : ℝ) ^ j := mul_le_mul_of_nonneg_left h2 (by norm_num)
  calc ∑ j ∈ Finset.range J, (⌊g ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j
      ≤ ∑ j ∈ Finset.range J, 9 / 10 ^ 6 * (19979 / 20000 : ℝ) ^ j := Finset.sum_le_sum (fun j _ => hterm j)
    _ = 9 / 10 ^ 6 * ∑ j ∈ Finset.range J, (19979 / 20000 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 9 / 10 ^ 6 * (1 / (1 - 19979 / 20000)) :=
        mul_le_mul_of_nonneg_left (geom_partial_le (19979 / 20000) (by norm_num) (by norm_num) J) (by norm_num)
    _ ≤ 89 / 10000 := by norm_num

/-- **Growth of `1.999` fits from no first interval (Appendix D.7, part 3).** With intervals of `⌊n₀·1.999^j⌋` whole
rounds, `n₀ ≥ 1`, kind C's halving threshold sums over the first `J` intervals to at least
`9 × 10⁻⁶·(2000(1 − (1999/2000)^J) − 2(1 − 2^{−J}))`, which tends to `0.017982`, and over the first `1,400` intervals
it already exceeds the `89/10,000` left. -/
theorem appD7_growth_too_fast (n0 : ℕ) (hn : 1 ≤ n0) :
    (∀ J, 9 / 10 ^ 6 * (2000 * (1 - (1999 / 2000 : ℝ) ^ J) - 2 * (1 - (1 / 2) ^ J)) ≤
      ∑ j ∈ Finset.range J, (⌊(n0 : ℝ) * 1.999 ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j) ∧
    Tendsto (fun J : ℕ => 9 / 10 ^ 6 * (2000 * (1 - (1999 / 2000 : ℝ) ^ J) - 2 * (1 - (1 / 2) ^ J))) atTop
      (𝓝 0.017982) ∧
    89 / 10000 < ∑ j ∈ Finset.range 1400, (⌊(n0 : ℝ) * 1.999 ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j := by
  have hterm : ∀ j : ℕ, 9 / 10 ^ 6 * ((1999 / 2000 : ℝ) ^ j - (1 / 2) ^ j) ≤
      (⌊(n0 : ℝ) * 1.999 ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j := by
    intro j
    have h1 := Nat.lt_floor_add_one ((n0 : ℝ) * 1.999 ^ j)
    have hn0 : (1 : ℝ) ≤ n0 := by exact_mod_cast hn
    have hg : (0 : ℝ) ≤ 1.999 ^ j := by positivity
    have h2 : (1.999 : ℝ) ^ j ≤ n0 * 1.999 ^ j := by nlinarith
    have e : (1999 / 2000 : ℝ) ^ j = 1.999 ^ j * (1 / 2) ^ j := by
      rw [← mul_pow]
      norm_num
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) h3, mul_nonneg (sub_nonneg.2 h2) h3]
  have hsum : ∀ J, 9 / 10 ^ 6 * (2000 * (1 - (1999 / 2000 : ℝ) ^ J) - 2 * (1 - (1 / 2) ^ J)) =
      ∑ j ∈ Finset.range J, 9 / 10 ^ 6 * ((1999 / 2000 : ℝ) ^ j - (1 / 2) ^ j) := by
    intro J
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 := geom_partial (1999 / 2000) J
    have h2 := geom_partial (1 / 2) J
    linarith
  have hlow : ∀ J, 9 / 10 ^ 6 * (2000 * (1 - (1999 / 2000 : ℝ) ^ J) - 2 * (1 - (1 / 2) ^ J)) ≤
      ∑ j ∈ Finset.range J, (⌊(n0 : ℝ) * 1.999 ^ j⌋₊ : ℝ) * (9 / 10 ^ 6) * (1 / 2) ^ j := by
    intro J
    rw [hsum J]
    exact Finset.sum_le_sum (fun j _ => hterm j)
  refine ⟨hlow, ?_, ?_⟩
  · have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1999 / 2000)
      (by norm_num : (1999 / 2000 : ℝ) < 1)
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (((hc.sub hr).const_mul 2000).sub ((hc.sub hh).const_mul 2)).const_mul (9 / 10 ^ 6 : ℝ)
    have e : (0.017982 : ℝ) = 9 / 10 ^ 6 * (2000 * (1 - 0) - 2 * (1 - 0)) := by norm_num
    rw [e]
    exact h
  · have hp := pow_le_of_nat 1999 2000 1400 1 2 (1999 / 2000) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
    generalize (1400 : ℕ) = J at hp ⊢
    have hq : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
    have := hlow J
    linarith only [hp, hq, this]

/-! ## What the halvings cost (Appendix D.7) -/

/-- **Clean counts at `1/6000` (Appendix D.7, "What the halvings cost"; Proposition 8.3(a)).** With none blind,
`3,476` draws of the common cause certify a joint miss of at most `1/400` at `δ_s = 1/6000`, and `3,475` do not:
`(399/400)^{3476} ≤ 1/6000 < (399/400)^{3475}`. (The counts `866` and `1,736` are
`Veil.Mixtures.plants_for_one_percent` and `Veil.Records.worked_panel_cases`.) -/
theorem appD7_clean_counts :
    (399 / 400 : ℝ) ^ 3476 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (399 / 400) ^ 3475 := by
  have hx : (399 / 400 : ℝ) = ((399 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) := by norm_num
  refine ⟨pow_le_of_nat 399 400 3476 1 6000 _ _ hx (by norm_num) (by norm_num) (by norm_num) (by decide +kernel), ?_⟩
  have h : 1 * 400 ^ 3475 < 6000 * 399 ^ 3475 := by decide +kernel
  generalize (3475 : ℕ) = N at h ⊢
  exact lt_pow_of_nat 399 400 N 1 6000 _ _ hx (by norm_num) (by norm_num) (by norm_num) h

/-- **The clean counts of the stream of halvings (Appendix D.7, "What the halvings cost").** At one share `1/6000` for
the whole stream, stage `j` is certified at level `2^{−(j+1)}/6000` for a joint miss of `1/(100·2^j)`; the least
clean counts are `935`, `2,013`, `4,307`, `9,172`, and `19,459` for stages `0` to `4`: each suffices and one fewer
does not. -/
theorem appD7_stage_counts :
    ((99 / 100 : ℝ) ^ 935 ≤ 1 / 12000 ∧ (1 / 12000 : ℝ) < (99 / 100) ^ 934) ∧
    ((199 / 200 : ℝ) ^ 2013 ≤ 1 / 24000 ∧ (1 / 24000 : ℝ) < (199 / 200) ^ 2012) ∧
    ((399 / 400 : ℝ) ^ 4307 ≤ 1 / 48000 ∧ (1 / 48000 : ℝ) < (399 / 400) ^ 4306) ∧
    ((799 / 800 : ℝ) ^ 9172 ≤ 1 / 96000 ∧ (1 / 96000 : ℝ) < (799 / 800) ^ 9171) ∧
    ((1599 / 1600 : ℝ) ^ 19459 ≤ 1 / 192000 ∧ (1 / 192000 : ℝ) < (1599 / 1600) ^ 19458) := by
  have h0 : (99 / 100 : ℝ) = ((99 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by norm_num
  have h1 : (199 / 200 : ℝ) = ((199 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
  have h2 : (399 / 400 : ℝ) = ((399 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) := by norm_num
  have h3 : (799 / 800 : ℝ) = ((799 : ℕ) : ℝ) / ((800 : ℕ) : ℝ) := by norm_num
  have h4 : (1599 / 1600 : ℝ) = ((1599 : ℕ) : ℝ) / ((1600 : ℕ) : ℝ) := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact pow_le_of_nat 99 100 935 1 12000 _ _ h0 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 1 * 100 ^ 934 < 12000 * 99 ^ 934 := by decide +kernel
    generalize (934 : ℕ) = N at h ⊢
    exact lt_pow_of_nat 99 100 N 1 12000 _ _ h0 (by norm_num) (by norm_num) (by norm_num) h
  · exact pow_le_of_nat 199 200 2013 1 24000 _ _ h1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 1 * 200 ^ 2012 < 24000 * 199 ^ 2012 := by decide +kernel
    generalize (2012 : ℕ) = N at h ⊢
    exact lt_pow_of_nat 199 200 N 1 24000 _ _ h1 (by norm_num) (by norm_num) (by norm_num) h
  · exact pow_le_of_nat 399 400 4307 1 48000 _ _ h2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 1 * 400 ^ 4306 < 48000 * 399 ^ 4306 := by decide +kernel
    generalize (4306 : ℕ) = N at h ⊢
    exact lt_pow_of_nat 399 400 N 1 48000 _ _ h2 (by norm_num) (by norm_num) (by norm_num) h
  · exact pow_le_of_nat 799 800 9172 1 96000 _ _ h3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 1 * 800 ^ 9171 < 96000 * 799 ^ 9171 := by decide +kernel
    generalize (9171 : ℕ) = N at h ⊢
    exact lt_pow_of_nat 799 800 N 1 96000 _ _ h3 (by norm_num) (by norm_num) (by norm_num) h
  · exact pow_le_of_nat 1599 1600 19459 1 192000 _ _ h4 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · have h : 1 * 1600 ^ 19458 < 192000 * 1599 ^ 19458 := by decide +kernel
    generalize (19458 : ℕ) = N at h ⊢
    exact lt_pow_of_nat 1599 1600 N 1 192000 _ _ h4 (by norm_num) (by norm_num) (by norm_num) h

/-- **A clean batch at half the target (Appendix D.7, "What the halvings cost").** If a configuration's true miss is
half its target, a clean batch of the least size passes with chance `(1 − 1/(200·2^j))^{n_j}`: `0.922%`, `0.648%`,
`0.458%`, and `0.323%` in stages `0` to `3`, to three places. -/
theorem appD7_pass_chances :
    ((9215 / 10 ^ 6 : ℝ) ≤ (199 / 200) ^ 935 ∧ (199 / 200 : ℝ) ^ 935 < 9225 / 10 ^ 6) ∧
    ((6475 / 10 ^ 6 : ℝ) ≤ (399 / 400) ^ 2013 ∧ (399 / 400 : ℝ) ^ 2013 < 6485 / 10 ^ 6) ∧
    ((4575 / 10 ^ 6 : ℝ) ≤ (799 / 800) ^ 4307 ∧ (799 / 800 : ℝ) ^ 4307 < 4585 / 10 ^ 6) ∧
    ((3225 / 10 ^ 6 : ℝ) ≤ (1599 / 1600) ^ 9172 ∧ (1599 / 1600 : ℝ) ^ 9172 < 3235 / 10 ^ 6) := by
  have h1 : (199 / 200 : ℝ) = ((199 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
  have h2 : (399 / 400 : ℝ) = ((399 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) := by norm_num
  have h3 : (799 / 800 : ℝ) = ((799 : ℕ) : ℝ) / ((800 : ℕ) : ℝ) := by norm_num
  have h4 : (1599 / 1600 : ℝ) = ((1599 : ℕ) : ℝ) / ((1600 : ℕ) : ℝ) := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_pow_of_nat 199 200 935 9215 (10 ^ 6) _ _ h1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 10 ^ 6 * 199 ^ 935 < 9225 * 200 ^ 935 := by decide +kernel
    generalize (935 : ℕ) = N at h ⊢
    exact pow_lt_of_nat 199 200 N 9225 (10 ^ 6) _ _ h1 (by norm_num) (by norm_num) (by norm_num) h
  · exact le_pow_of_nat 399 400 2013 6475 (10 ^ 6) _ _ h2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 10 ^ 6 * 399 ^ 2013 < 6485 * 400 ^ 2013 := by decide +kernel
    generalize (2013 : ℕ) = N at h ⊢
    exact pow_lt_of_nat 399 400 N 6485 (10 ^ 6) _ _ h2 (by norm_num) (by norm_num) (by norm_num) h
  · exact le_pow_of_nat 799 800 4307 4575 (10 ^ 6) _ _ h3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  · have h : 10 ^ 6 * 799 ^ 4307 < 4585 * 800 ^ 4307 := by decide +kernel
    generalize (4307 : ℕ) = N at h ⊢
    exact pow_lt_of_nat 799 800 N 4585 (10 ^ 6) _ _ h3 (by norm_num) (by norm_num) (by norm_num) h
  · exact le_pow_of_nat 1599 1600 9172 3225 (10 ^ 6) _ _ h4 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · have h : 10 ^ 6 * 1599 ^ 9172 < 3235 * 1600 ^ 9172 := by decide +kernel
    generalize (9172 : ℕ) = N at h ⊢
    exact pow_lt_of_nat 1599 1600 N 3235 (10 ^ 6) _ _ h4 (by norm_num) (by norm_num) (by norm_num) h

/-- **An acceptance test with a margin (Appendix D.7, "What the halvings cost").** At stage `0`, `13,000` independent
draws accepting at most `87` misses pass a configuration at its target of `1/100` with chance `0.00003641` (to four
significant figures), below `1/12,000`, and fail one at half its target, `1/200`, with chance `0.003723`. -/
theorem appD7_acceptance :
    (36405 / 10 ^ 9 : ℝ) ≤ Final.binCdf 13000 87 (1 / 100) ∧ Final.binCdf 13000 87 (1 / 100) ≤ 36415 / 10 ^ 9 ∧
    Final.binCdf 13000 87 (1 / 100) < 1 / 12000 ∧
    (37225 / 10 ^ 7 : ℝ) ≤ 1 - Final.binCdf 13000 87 (1 / 200) ∧ 1 - Final.binCdf 13000 87 (1 / 200) ≤ 37235 / 10 ^ 7 := by
  have hv1 : (1 / 100 : ℝ) = ((1 : ℕ) : ℝ) / ((1 : ℕ) + (99 : ℕ)) := by norm_num
  have hv2 : (1 / 200 : ℝ) = ((1 : ℕ) : ℝ) / ((1 : ℕ) + (199 : ℕ)) := by norm_num
  have a1 : (36405 / 10 ^ 9 : ℝ) ≤ Final.binCdf 13000 87 (1 / 100) :=
    Final.binCdf_ge_of_nat 13000 87 1 99 36405 (10 ^ 9) _ _ hv1 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have a2 : Final.binCdf 13000 87 (1 / 100) ≤ 36415 / 10 ^ 9 :=
    Final.binCdf_le_of_nat 13000 87 1 99 36415 (10 ^ 9) _ _ hv1 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have a3 : (9962765 / 10 ^ 7 : ℝ) ≤ Final.binCdf 13000 87 (1 / 200) :=
    Final.binCdf_ge_of_nat 13000 87 1 199 9962765 (10 ^ 7) _ _ hv2 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  have a4 : Final.binCdf 13000 87 (1 / 200) ≤ 9962775 / 10 ^ 7 :=
    Final.binCdf_le_of_nat 13000 87 1 199 9962775 (10 ^ 7) _ _ hv2 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  refine ⟨a1, a2, by linarith, by linarith, by linarith⟩

/-- **One factor's share of the fall (Appendix D.7, "What the halvings cost"; Proposition 8.4).** Spread equally over
`F = 3` factors, each factor's target falls by `2^{1/3}` a halving, which is `1.26` to two places. -/
theorem appD7_factor_root : (1255 / 1000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ (2 : ℝ) ^ ((1 : ℝ) / 3) < 1265 / 1000 := by
  have hc : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num) ((1 : ℝ) / 3) 3]
    norm_num
  have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = c at hc hpos ⊢
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hpos.le (by rw [hc]; norm_num),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hc]; norm_num)⟩

/-! ## The bound and the budget (Appendix D.7) -/

/-- **The bound and its confidence budget (Appendix D.7, "The bound").** `0.008892` from kind C, `δ_a = 1/10,000`
from kind B and `δ = 1/1000` make `0.009992`, within `ε = 1/100`; the stream's `1/6000` leaves `1/1200` of a fresh
`δ = 1/1000` for all other certificates; added to D.2's registrations, `59/144,000` of `δ_stat = 1/2000`, it would
exceed `δ_stat` by `11/144,000`; booked whole, the `0.0089` left for kind C makes the bound `0.010000`; and
`89/10,000` is `8.9 × 10¹²` units of `10⁻¹⁵`. -/
theorem appD7_budget :
    (0.008892 : ℝ) + 1 / 10000 + 1 / 1000 = 0.009992 ∧ (0.009992 : ℝ) ≤ 1 / 100 ∧
    (1 / 1000 : ℝ) - 1 / 6000 = 1 / 1200 ∧ (59 / 144000 : ℝ) + 1 / 6000 - 1 / 2000 = 11 / 144000 ∧
    (0.0089 : ℝ) + 1 / 10000 + 1 / 1000 = 0.010000 ∧ (89 / 10000 : ℝ) * 10 ^ 15 = 8.9 * 10 ^ 12 := by
  norm_num

/-! ## In the kernel's units (Appendix D.7) -/

/-- **The schedule rounded (Appendix D.7, "In the kernel's units").** Kind C's charge, `9 × 10⁹` units of `10⁻¹⁵`
a round, halves every `494` rounds. Charged as one call a round, the charge rounded up and the allotment rounded
down agree while `2^j` divides `9 × 10⁹`, for stages `0` to `9`; in stage `10` the charge rounds up to `8,789,063`
and the allotment down to `8,789,062`, so the work is first refused in that stage's first round, `4,941`. Charged as
two calls, each rounded up, they agree for stages `0` to `8`; in stage `9` the round costs `17,578,126` against
`17,578,125`, first refused in round `4,447`. -/
theorem appD7_kernel_schedule :
    (∀ j < 10, 9000000000 % 2 ^ j = 0) ∧ (9000000000 + 2 ^ 10 - 1) / 2 ^ 10 = 8789063 ∧
    9000000000 / 2 ^ 10 = 8789062 ∧ 10 * 494 + 1 = 4941 ∧
    (∀ j < 9, 4500000000 % 2 ^ j = 0) ∧ 2 * ((4500000000 + 2 ^ 9 - 1) / 2 ^ 9) = 17578126 ∧
    9000000000 / 2 ^ 9 = 17578125 ∧ 9 * 494 + 1 = 4447 := by
  decide +kernel

/-- (helper) Once `2^j` exceeds the charge, a charge rounded up is one unit. -/
theorem ceil_div_one (a j : ℕ) (ha : 0 < a) (h : a < 2 ^ j) : (a + 2 ^ j - 1) / 2 ^ j = 1 := by
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

/-- **The balance policy (Appendix D.7, "In the kernel's units").** Drawing each round's allotment from the balance of
`8.9 × 10¹²` units, kind C's work is charged `⌈9 × 10⁹/2^j⌉` units a round in stage `j`: at least `2` through stage
`33` (whose charge is `2`), so through round `34·494 = 16,796`, at a total of `8,892,000,006,916`; and `1` from
stage `34` on, for the `7,999,993,084` rounds the rest pays, `8,000,009,880` in all. -/
theorem appD7_kernel_balance :
    ∑ j ∈ Finset.range 34, 494 * ((9000000000 + 2 ^ j - 1) / 2 ^ j) = 8892000006916 ∧
    (∀ j < 34, 2 ≤ (9000000000 + 2 ^ j - 1) / 2 ^ j) ∧ (9000000000 + 2 ^ 33 - 1) / 2 ^ 33 = 2 ∧
    (∀ j, 34 ≤ j → (9000000000 + 2 ^ j - 1) / 2 ^ j = 1) ∧
    8900000000000 - 8892000006916 = 7999993084 ∧ 34 * 494 = 16796 ∧ 16796 + 7999993084 = 8000009880 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_, by norm_num, by norm_num,
    by norm_num⟩
  apply ceil_div_one 9000000000 j (by norm_num)
  calc 9000000000 < 2 ^ 34 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

/-- **Two calls a round, from the balance (Appendix D.7, "In the kernel's units").** Charged as two calls, each
`⌈4.5 × 10⁹/2^j⌉` units, a round costs at least `4` units through stage `32` and `2` from stage `33` on; the first
`33` stages cost `8,892,000,013,832` units, and the rest pays `3,999,993,084` more full rounds, `4,000,009,386` in
all. -/
theorem appD7_kernel_two_calls :
    ∑ j ∈ Finset.range 33, 494 * (2 * ((4500000000 + 2 ^ j - 1) / 2 ^ j)) = 8892000013832 ∧
    (∀ j < 33, 2 ≤ (4500000000 + 2 ^ j - 1) / 2 ^ j) ∧
    (∀ j, 33 ≤ j → (4500000000 + 2 ^ j - 1) / 2 ^ j = 1) ∧
    (8900000000000 - 8892000013832) / 2 = 3999993084 ∧ (8900000000000 - 8892000013832) % 2 = 0 ∧
    33 * 494 + 3999993084 = 4000009386 := by
  refine ⟨by decide +kernel, by decide +kernel, fun j hj => ?_, by norm_num, by norm_num, by norm_num⟩
  apply ceil_div_one 4500000000 j (by norm_num)
  calc 4500000000 < 2 ^ 33 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

/-- **The certificates' share in whole units (Appendix D.7, "In the kernel's units").** The share `2^{−(j+1)}/6000`,
rounded down to units of `10⁻¹⁵`, is `1` unit at stage `36` and `0` from stage `37` on. -/
theorem appD7_kernel_share :
    10 ^ 15 / (6000 * 2 ^ (36 + 1)) = 1 ∧ ∀ j, 37 ≤ j → 10 ^ 15 / (6000 * 2 ^ (j + 1)) = 0 := by
  refine ⟨by decide +kernel, fun j hj => Nat.div_eq_of_lt ?_⟩
  calc 10 ^ 15 < 6000 * 2 ^ 38 := by norm_num
    _ ≤ 6000 * 2 ^ (j + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **An allowance in whole units pays for finitely many positive debits (Appendix D.7, "In the kernel's units").** If
every debit is at least one unit and the debits of `T` rounds fit an allowance of `L` units, then `T ≤ L`. -/
theorem positive_debits_finite (d : ℕ → ℕ) (L T : ℕ) (hpos : ∀ t, 0 < d t)
    (hsum : ∑ t ∈ Finset.range T, d t ≤ L) : T ≤ L := by
  have h : ∑ t ∈ Finset.range T, 1 ≤ ∑ t ∈ Finset.range T, d t := Finset.sum_le_sum (fun t _ => hpos t)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  omega

/-! ## Small examples (Appendices A.3, A.5, and E.1) -/

/-- **One slot, two requests (Section 1; Appendices A.5 and E.1).** Served, A goes wrong with chance `1/100` and B with
`9/100`; refused, A has a safe alternative and B goes wrong elsewhere with chance `r`. Per request, serving A scores
`(1/100 + r)/2`, serving B `9/200`, and the lottery their mean: `0.5%`, `4.5%`, and `2.5%` at `r = 0`; all `4.5%` at
`r = 8%`; `6.5%`, `4.5%`, and `5.5%` at `r = 12%`; serving A scores at most serving B exactly when `r ≤ 8%`. Counted as
the chance of at least one wrong outcome, outcomes independent, at `r = 8%` serving A gives `8.92%` and serving B
`9%`. -/
theorem slot_scores :
    ((1 / 100 + 0 : ℝ) / 2 = 0.005 ∧ (9 / 100 : ℝ) / 2 = 0.045 ∧ ((1 / 100 + 0 : ℝ) / 2 + 9 / 200) / 2 = 0.025) ∧
    ((1 / 100 + 8 / 100 : ℝ) / 2 = 0.045 ∧ ((1 / 100 + 8 / 100 : ℝ) / 2 + 9 / 200) / 2 = 0.045) ∧
    ((1 / 100 + 12 / 100 : ℝ) / 2 = 0.065 ∧ ((1 / 100 + 12 / 100 : ℝ) / 2 + 9 / 200) / 2 = 0.055) ∧
    (∀ r : ℝ, (1 / 100 + r) / 2 ≤ 9 / 200 ↔ r ≤ 8 / 100) ∧
    (1 - (1 - 1 / 100) * (1 - 8 / 100) : ℝ) = 0.0892 ∧ (0.0892 : ℝ) < 9 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun r => ?_, by norm_num, by norm_num⟩
  constructor <;> intro h <;> linarith

/-- **Two independent risks (Appendix A.3).** Two independent risks of `5%` give `1 − (19/20)² = 9.75%`, less than
their sum `10%`. -/
theorem two_risks : (1 - (1 - 1 / 20) ^ 2 : ℝ) = 0.0975 ∧ (0.0975 : ℝ) < 1 / 20 + 1 / 20 := by
  norm_num

end

end Veil.Contract
